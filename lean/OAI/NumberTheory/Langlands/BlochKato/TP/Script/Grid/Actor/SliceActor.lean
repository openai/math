module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Slice
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-!
# Actors on slices

Images on slices; constructing actors by solving a uniquely
solvable linear equation modulo constraints with bounded witnesses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]

open scoped Ac

namespace Actor

variable {g : Grid C P} {p q : P}

/-- Realize two actor restrictions with common target wire. -/
lemma exists_realize (a b : g.Actor) (p q : P) :
    ∃ r, a.Sends p r ∧ b.Sends q r := by
  obtain ⟨r, ha⟩ := a.exists_sends p
  obtain ⟨s, hb⟩ := b.exists_sends q
  exact ⟨r ⊔ s, fun _ h => g.wire_mono le_sup_left (ha h),
    fun _ h => g.wire_mono le_sup_right (hb h)⟩

variable {a : g.Actor}

lemma Sends.exists_image (ha : a.Sends p q) (s : Sb (g.obj p)) (y : g.Space) :
    y ∈ g.send (ha.mor.push s) ↔ ∃ x ∈ g.send s, a x = y := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (ha.incl_mor x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, ha.incl_mor x⟩

def image (a : g.Actor) (S : g.Slice) : g.Slice :=
  ⟨{y | ∃ x ∈ S, a x = y}, by
    obtain ⟨p, s, rfl⟩ := S.exists_send
    obtain ⟨q, h⟩ := a.exists_sends p
    exact ⟨q, h.mor.push s, fun y => (h.exists_image s y).symm⟩⟩

lemma mem_image {S : g.Slice} {y} : y ∈ a.image S ↔ ∃ x ∈ S, a x = y := .rfl

lemma Sends.image_send (ha : a.Sends p q) (s : Sb (g.obj p)) :
    a.image (g.send s) = g.send (ha.mor.push s) :=
  (Slice.ext (ha.exists_image s)).symm

lemma image_le_iff {S T : g.Slice} : a.image S ≤ T ↔ ∀ ⦃x⦄, x ∈ S → a x ∈ T := by
  constructor
  · exact fun h x hx => h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩; exact h hx

lemma image_piece_le : a.image (g.piece p) ≤ g.piece q ↔ a.Sends p q :=
  image_le_iff

lemma image_mem (a : g.Actor) {S : g.Slice} {x} (hx : x ∈ S) : a x ∈ a.image S :=
  ⟨x, hx, rfl⟩

lemma image_mono (a : g.Actor) : Monotone a.image :=
  fun _ _ h => image_le_iff.mpr fun _ hx => a.image_mem (h hx)

lemma image_mul (a b : g.Actor) (S : g.Slice) :
    (a * b).image S = a.image (b.image S) := by
  ext x
  simp only [mem_image, mul_apply]
  simp

lemma image_one (S : g.Slice) : image 1 S = S := by
  ext x
  simp [mem_image]

lemma image_le_image (ha : Function.Injective a) {S T : g.Slice} :
    a.image S ≤ a.image T ↔ S ≤ T := by
  refine ⟨?_, fun h => a.image_mono h⟩
  intro h x hx
  obtain ⟨y, hy, e⟩ := h (a.image_mem hx)
  exact ha e ▸ hy

lemma image_injective (ha : Function.Injective a) : Function.Injective a.image :=
  fun _ _ h => le_antisymm ((image_le_image ha).mp h.le) ((image_le_image ha).mp h.ge)

lemma image_bot (a : g.Actor) : a.image ⊥ = ⊥ := by
  ext x
  simp [mem_image, eq_comm]

lemma image_sup (a : g.Actor) (S T) :
    a.image (S ⊔ T) = a.image S ⊔ a.image T := by
  refine le_antisymm (image_le_iff.mpr ?_)
    (sup_le (a.image_mono le_sup_left) (a.image_mono le_sup_right))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨_, a.image_mem hx, _, a.image_mem hy, (a.act.map_add x y).symm⟩

section rank
variable [Measured C]

lemma rank_image_sub (a : g.Actor) {S T : g.Slice} (h : S ≤ T) :
    (a.image T).rank - (a.image S).rank ≤ T.rank - S.rank := by
  obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
  obtain ⟨q, ha⟩ := a.exists_sends p
  rw [send_le_send] at h
  rw [ha.image_send, ha.image_send, rank_send, rank_send, rank_send, rank_send]
  rw [← (len C).sb_push_add ha.mor s, ← (len C).sb_push_add ha.mor t]
  linarith [(len C).sb_mono (inf_le_inf h (le_refl ha.mor.ker))]

lemma rank_image_eq_iff (a : g.Actor) (S : g.Slice) :
    (a.image S).rank = S.rank ↔ ∀ ⦃x⦄, x ∈ S → a x = 0 → x = 0 := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  obtain ⟨q, ha⟩ := a.exists_sends p
  rw [ha.image_send, rank_send, rank_send, ← (len C).sb_push_add ha.mor s,
    left_eq_add, (len_faithful C).sb_eq_zero]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ hx'
    rw [← ha.incl_mor, map_eq_zero_iff _ (g.incl_injective _)] at hx'
    have : x ∈ s ⊓ ha.mor.ker := ⟨hx, hx'⟩
    rw [h, Sb.mem_bot] at this
    rw [this, map_zero]

  · intro h
    apply le_bot_iff.mp
    rintro x ⟨hx, hx'⟩
    change ha.mor x = 0 at hx'
    change x = 0
    apply g.incl_injective p
    rw [map_zero]
    apply h ⟨x, hx, rfl⟩
    rw [← ha.incl_mor, hx', map_zero]

lemma rank_image_eq {a : g.Actor} (h : Function.Injective a) (S : g.Slice) :
    (a.image S).rank = S.rank :=
  (rank_image_eq_iff a S).mpr fun _ _ hx => h (hx.trans (a.act.map_zero).symm)

end rank

open bip

/-- Synthesize an actor satisfying a uniquely solvable relation,
given per-wire solutions. -/
lemma patch (R : g.Space → g.Space → Prop)
    (hu : ∀ ⦃x y z⦄, R x y → R x z → y = z)
    (hex : ∀ p, ∃ q, ∃ f : Mor (g.obj p) (g.obj q),
      ∀ x, R (g.incl p x) (g.incl q (f x))) :
    ∃ b : g.Actor, ∀ x, R x (b x) := by
  choose q f hf using hex
  have natural : g.Natural q f := by
    intro p p' h
    apply Mor.ext
    intro x
    apply g.incl_injective _
    simp only [Mor.seq_apply, incl_inc]
    refine hu ?_ (hf p x)
    rw [← g.incl_inc h x]
    exact hf _ _
  use g.actor q f natural
  intro x
  obtain ⟨p, y, rfl⟩ := g.exists_incl x
  rw [actor_incl]
  exact hf p y

/-- Solve a linear relation, assuming uniformly bounded solutions on
each wire and injectivity modulo the two global subgroups. -/
lemma solve (a b : g.Actor) (U V : AddSubgroup g.Space)
    (huniq : ∀ ⦃y⦄, y ∈ U → b y ∈ V → y = 0)
    (hex : ∀ p, ∃ S T : g.Slice, S.sub ≤ U ∧ T.sub ≤ V ∧
      a.image (g.piece p) ≤ b.image S ⊔ T) :
    ∃ c : g.Actor, ∀ x, c x ∈ U ∧ a x - b (c x) ∈ V := by
  have hu : ∀ ⦃x y z⦄, y ∈ U ∧ a x - b y ∈ V → z ∈ U ∧ a x - b z ∈ V → y = z := by
    intro x y z hy hz
    apply sub_eq_zero.mp (huniq (U.sub_mem hy.1 hz.1) ?_)
    simpa only [b.act.map_sub, sub_sub_sub_cancel_left] using V.sub_mem hz.2 hy.2
  apply patch (fun x y => y ∈ U ∧ a x - b y ∈ V) hu
  intro p
  obtain ⟨S, T, hS, hT, h⟩ := hex p
  obtain ⟨q, hq⟩ := S.exists_piece
  obtain ⟨r, ha, hb⟩ := exists_realize a b p q
  let G : Sb (bip (g.obj p) (g.obj q)) :=
    snd.pull (S.atWire q) ⊓ ((fst ≫ₐ ha.mor) - (snd ≫ₐ hb.mor)).pull (T.atWire r)
  have mem (x y) : pair x y ∈ G ↔ g.incl q y ∈ S ∧ a (g.incl p x) - b (g.incl q y) ∈ T := by
    simp [G, Slice.mem_atWire, ha.incl_mor, hb.incl_mor]

  have good x y (h : pair x y ∈ G) :
      g.incl q y ∈ U ∧ a (g.incl p x) - b (g.incl q y) ∈ V :=
    ⟨hS ((mem x y).mp h).1, hT ((mem x y).mp h).2⟩
  have graph (x) : ∃! y, pair x y ∈ G := by
    obtain ⟨_, ⟨y, hy, rfl⟩, t, ht, e⟩ := h (a.image_mem (S := g.piece p) ⟨x, rfl⟩)
    obtain ⟨z, rfl⟩ := hq hy
    have hz := (mem x z).mpr ⟨hy, by rw [← e, add_sub_cancel_left]; exact ht⟩
    exact ⟨z, hz, fun w hw => g.incl_injective q (hu (good x w hw) (good x z hz))⟩
  obtain ⟨f, hf⟩ := G.isSb.exists_mor graph
  exact ⟨q, f, fun x => good x _ (hf x)⟩

lemma split (a : g.Actor) (U V : AddSubgroup g.Space) (hd : Disjoint U V)
    (hex : ∀ p, ∃ S T : g.Slice, S.sub ≤ U ∧ T.sub ≤ V ∧
      a.image (g.piece p) ≤ S ⊔ T) :
    ∃ b : g.Actor, ∀ x, b x ∈ U ∧ a x - b x ∈ V := by
  simpa only [one_apply] using solve a 1 U V
    (fun _ hy hy' => AddSubgroup.disjoint_def.mp hd hy (by simpa only [one_apply] using hy'))
    (by simpa only [image_one])

lemma divide {a b : g.Actor} (hb : Function.Injective b)
    (h : ∀ p, ∃ S, a.image (g.piece p) ≤ b.image S) :
    ∃ c, b * c = a := by
  have uniq : ∀ ⦃y⦄, y ∈ (⊤ : AddSubgroup g.Space) →
      b y ∈ (⊥ : AddSubgroup g.Space) → y = 0 :=
    fun _ _ e => hb ((AddSubgroup.mem_bot.mp e).trans b.act.map_zero.symm)
  obtain ⟨c, hc⟩ := solve a b ⊤ ⊥ uniq fun p =>
    let ⟨S, hS⟩ := h p
    ⟨S, ⊥, le_top, fun _ hx => AddSubgroup.mem_bot.mpr hx, hS.trans le_sup_left⟩
  exact ⟨c, Actor.ext fun x => (mul_apply ..).trans (sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hc x).2)).symm⟩

end Actor
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
