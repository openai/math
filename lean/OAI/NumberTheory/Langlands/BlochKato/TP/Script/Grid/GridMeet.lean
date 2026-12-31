module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Grid meets and lengths
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C] {P : Type} [Nonempty P]
variable {p q r : P}

section

variable [SemilatticeSup P] (g : Grid C P) [Measured C]

theorem wire_bot_iff (p) : g.wire p = ⊥ ↔ len C (g.obj p) = 0 := by
  rw [(len_faithful C).eq_zero]
  constructor
  · intro h
    apply Mor.ext
    intro x
    rw [Mor.aid_apply, Mor.zero_apply, ← g.incl_eq_zero]
    have := g.incl_mem _ x
    rwa [h, AddSubgroup.mem_bot] at this
  · intro h
    refine bot_unique ?_
    rintro _ ⟨x, rfl⟩
    rw [AddSubgroup.mem_bot, incl_eq_zero]
    change aid _ = 0 at h
    rw [← Mor.aid_apply x, h, Mor.zero_apply]

theorem sb_range_inc (h : p ≤ q) :
    (len C).sb (g.inc h).range = len C (g.obj p) :=
  (len C).rk_monic (g.monic h)

end

section

variable [Lattice P] (g : Grid C P)

/-- Exact intersections in a grid. -/
@[expose] def Meet : Prop :=
  ∀ p q, g.wire (p ⊓ q) = g.wire p ⊓ g.wire q

theorem incl_mem_iff (h : p ≤ r) (x) :
    g.incl r x ∈ g.wire p ↔ x ∈ (g.inc h).range :=
  incl_mem_wire_iff h

theorem Meet.range_inf {g : Grid C P} (h : g.Meet) (hp : p ≤ r) (hq : q ≤ r) :
    (g.inc hp).range ⊓ (g.inc hq).range =
      (g.inc ((inf_le_left (b := q)).trans hp)).range := by
  apply Sb.ext
  intro x
  change x ∈ _ ∧ x ∈ _ ↔ _
  rw [← incl_mem_iff, ← incl_mem_iff, ← incl_mem_iff, h]
  rfl

theorem meet_iff :
    g.Meet ↔ ∀ {p q r} (hp : p ≤ r) (hq : q ≤ r),
      (g.inc hp).range ⊓ (g.inc hq).range =
        (g.inc ((inf_le_left (b := q)).trans hp)).range := by
  refine ⟨fun h => h.range_inf, fun h p q => ?_⟩
  refine le_antisymm (le_inf (g.wire_mono inf_le_left) (g.wire_mono inf_le_right)) ?_
  rintro x ⟨hx, hx'⟩
  have hp : p ≤ p ⊔ q := le_sup_left
  have hq : q ≤ p ⊔ q := le_sup_right
  obtain ⟨y, rfl⟩ := g.wire_mono hp hx
  rw [g.incl_mem_iff (inf_le_left.trans hp), ← h hp hq]
  exact ⟨(g.incl_mem_iff hp y).mp hx, (g.incl_mem_iff hq y).mp hx'⟩

variable {g} [Measured C]

/-- Splitting a wire at a place of additivity. -/
theorem Meet.wire_sup (h : g.Meet) (hp : p ≤ r) (hq : q ≤ r)
    (hlen : len C (g.obj r) + len C (g.obj (p ⊓ q)) =
            len C (g.obj p) + len C (g.obj q)) :
    g.wire r = g.wire p ⊔ g.wire q := by
  have hr : (g.inc hp).range ⊔ (g.inc hq).range = ⊤ := by
    apply (len_faithful C).sb_eq le_top
    rw [(len C).sb_top]
    have e := (len C).modular (g.inc hp).range (g.inc hq).range
    rw [h.range_inf, sb_range_inc, sb_range_inc, sb_range_inc, ← hlen] at e
    exact add_right_cancel e
  refine le_antisymm ?_ (sup_le (g.wire_mono hp) (g.wire_mono hq))
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ (g.inc hp).range ⊔ (g.inc hq).range := by rw [hr]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [map_add]
  exact add_mem
    (AddSubgroup.mem_sup_left ((g.incl_mem_iff hp _).mpr hy))
    (AddSubgroup.mem_sup_right ((g.incl_mem_iff hq _).mpr hz))

end

namespace Actor

variable [SemilatticeSup P] {g : Grid C P} {a : g.Actor}

theorem Sends.monic (h : a.Sends p q) (ha : Function.Injective a) : h.mor.Monic := by
  intro x y e
  apply g.incl_injective p
  apply ha
  rw [← h.incl_mor, ← h.incl_mor, e]

variable [Measured C]

/-- Invert an injective actor when wire lengths match. -/
theorem exists_inverse (ha : Function.Injective a) (v : P → P)
    (h : ∀ p, a.Sends (v p) p)
    (hl : ∀ p, len C (g.obj (v p)) = len C (g.obj p)) :
    ∃ b, a * b = 1 ∧ b * a = 1 ∧ ∀ p, b.Sends p (v p) := by
  have hp p : ∃ f : Mor (g.obj p) (g.obj (v p)),
      ∀ x, a (g.incl _ (f x)) = g.incl _ x := by
    have hm := (h p).monic ha
    have he := (len_faithful C).epic_of_rk (((len C).rk_monic hm).trans (hl p))
    obtain ⟨f, _, hf⟩ := hm.isIso he
    exact ⟨f, fun x => by rw [← (h p).incl_mor, ← Mor.seq_apply, hf, Mor.aid_apply]⟩
  choose f hf using hp
  have hn : g.Natural v f := by
    intro p q k
    apply Mor.ext
    intro x
    apply g.incl_injective _
    apply ha
    simp only [Mor.seq_apply, incl_inc, hf]
  have he : a * g.actor v f hn = 1 :=
    Actor.ext_incl (fun p x => by rw [mul_apply, actor_incl, hf, one_apply])
  refine ⟨_, he, ?_, g.actor_sends _ _ _⟩
  exact Actor.ext fun x => ha (by rw [mul_apply, one_apply, ← mul_apply, he, one_apply])

theorem Shifts.exists_inverse [AddCommGroup P] {s : P} (h : a.Shifts s)
    (ha : Function.Injective a)
    (hl : ∀ p, len C (g.obj (p + s)) = len C (g.obj p)) :
    ∃ b, a * b = 1 ∧ b * a = 1 ∧ b.Shifts (-s) :=
  Actor.exists_inverse ha (fun p => p + -s)
    (fun p => by simpa using h (p + -s))
    (fun p => by simpa using (hl (p + -s)).symm)

end Actor
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
