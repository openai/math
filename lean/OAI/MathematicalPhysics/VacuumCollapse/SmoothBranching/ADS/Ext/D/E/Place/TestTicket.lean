module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Vandermonde
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground.TestSampler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Tickets for momentum and chirp rank

This part of the annulus placements (F.D3) is linear algebra for the
specializations we will use in polynomial tests. A ticket places some
velocities and makes a pledge about some weights. This ensures that:

* channel weights can be paid to meet all moment constraints, even
  with the pledge;
* if the pledge is redeemed, any targets can be paid in the joint system
  needed for chirping.

There is also a masked version where the payments are repairs off an
interior stripe or subpacket. The mechanism is the same throughout:
distribute vector targets among rank bags only needing to pay out scalars.
This will apply over the priced field with *no breakdown of prices*;
here we track membership in real subspaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

namespace Dim
open Finset
open scoped Matrix

variable {d : Dim} {k : Kind}
abbrev Optical (k : Kind) := { _u : Unit // k = .star }
abbrev Box (d : Dim) (k : Kind) := d.Edge k ⊕ Optical k

def touches (e : d.Box k) (i : d.Leg k) :=
  e.elim (d.On · i) (fun _ => d.part i ∈ d.half)

instance : DecidableRel (@touches d k) := by
  rintro (a|a) i <;> unfold touches <;> dsimp <;> infer_instance

variable {R : Type} [Field R]

/-- Bills, also with half bills if in a star. -/
def tab (e : d.Box k) (x : d.Leg k → R) := ∑ i, if touches e i then x i else 0

lemma tab_edge (x : d.Leg k → R) (e : d.Edge k) :
    tab (.inl e) x = d.bill x e := (bill_eq ..).symm

variable [Algebra ℝ R]

structure Valid (m : d.Mask k) (S : Submodule ℝ R) (y : d.Box k → R) : Prop where
  price (e) : y e ∈ S
  balanced : d.Balanced (y ∘ .inl)
  dead : ∀ e ∈ m.dead, y (.inl e) = 0

section
variable {m : d.Mask k} {S : Submodule ℝ R}

set_option backward.isDefEq.respectTransparency.types false in
private theorem scalar {t} (b : d.Bag k t) (star : k = .star → m = .clear)
    (y : d.Box k → R) (hy : Valid m S y) :
    ∃ x : d.Leg k → R, (∀ i, x i ∈ S) ∧ Function.support x ⊆ b.set ∩ m.safe ∧
      ∀ e, tab e x = y e := by
  by_cases kstar : k=.star
  · subst k; cases star rfl
    obtain ⟨i, hi, hl⟩ := b.left
    obtain ⟨j, hj, hr⟩ := b.right
    let a := y (.inr ⟨(), rfl⟩)
    refine ⟨fun l => (if l = i then a else 0) + (if l = j then y (.inl ()) - a else 0), ?_, ?_, ?_⟩
    · intro l
      exact S.add_mem (by split; exact hy.price _; exact S.zero_mem)
        (by split; exact S.sub_mem (hy.price _) (hy.price _); exact S.zero_mem)
    · intro v hv
      refine ⟨?_, fun e h => False.elim h⟩
      by_cases h : v = i
      · exact h ▸ hi
      by_cases h' : v = j
      · exact h' ▸ hj
      simp [Function.mem_support, h, h'] at hv
    · intro e
      rw [tab]
      simp_rw [← sum_filter, sum_add_distrib]
      cases e
      · have all (s : d.Edge .star) i : touches (.inl s) i := rfl
        simp [all]
      simp [touches, hl, hr, a]
  obtain ⟨r, hs, h⟩ := b.strips m
  refine ⟨fun i => ∑ e, r e i • y (.inl e), ?_, ?_, ?_⟩
  · intro
    apply S.sum_mem; intros; exact zsmul_mem (hy.price _) _
  · intro v hv; by_contra hn
    exact hv (sum_eq_zero fun e _ =>
      have : r e v = 0 := Classical.byContradiction fun hz => hn (hs e hz)
      by rw [this, zero_smul])
  · rintro (e|e)
    · rw [tab_edge]
      exact congrFun (h _ hy.balanced hy.dead) _
    · exact (kstar e.2).elim

/-- Ability to pay vector bills with a single vector of leg weights. -/
def Pays {G : Type} (m : d.Mask k) (U : Set (d.Leg k)) (C : G → d.Leg k → R) : Prop :=
  ∀ {S : Submodule ℝ R} (y : G → d.Box k → R), (∀ g, Valid m S (y g)) →
    ∃ x : d.Leg k → R, (∀ i, x i ∈ S) ∧ Function.support x ⊆ U ∩ m.safe ∧
      ∀ g e, tab e (fun i => C g i * x i) = y g e

private theorem spread {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
    {tag : I → Option d.Tag} (b : ∀ i, d.Bag k (tag i)) (star : k=.star → m=.clear)
    {U : Set (d.Leg k)} (mem : ∀ i, (b i).set ∩ m.safe ⊆ U)
    {C : G → d.Leg k → R} (col : G → I → R)
    (on : ∀ g i, ∀ j ∈ (b i).set ∩ m.safe, C g j = col g i)
    (rank : ∀ g' : G, ∃ l : I → ℝ, ∀ g,
       ∑ i, col g i * algebraMap ℝ R (l i) = if g = g' then 1 else 0) :
    Pays m U C := by
  intro S y hy
  choose l hl using rank
  choose x hx sub pay using fun g i => scalar (b i) star (y g) (hy g)
  refine ⟨fun j => ∑ g, ∑ i, l g i • x g i j,
    fun _ => S.sum_mem fun _ _ => S.sum_mem fun _ _ => S.smul_mem _ (hx _ _ _), ?_, ?_⟩
  · intro j hj; by_contra hn
    exact hj (sum_eq_zero fun g _ => sum_eq_zero fun i _ =>
      have : x g i j = 0 := Classical.byContradiction fun hz =>
        let h := sub g i hz
        hn ⟨mem i h, h.2⟩
      by rw [this, smul_zero])
  intro g e
  rw [tab, ← sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ g', (∑ i, col g i * algebraMap ℝ R (l g' i)) * y g' e := by
      apply sum_congr rfl; intro g' _
      rw [sum_comm, sum_mul]
      apply sum_congr rfl; intro i _
      rw [← pay g' i, tab, ← sum_filter, mul_sum]
      apply sum_congr rfl; intro j _
      by_cases h : x g' i j = 0
      · simp [h]
      rw [on g i j (sub g' i h), Algebra.smul_def, mul_assoc]
    _ = _ := by simp [hl]

end

/-- Pitch in units where the second entry may be scaled. -/
def note (h x z : R) : Fin 4 → R :=
  ![1, -z, -x, (x ^ 2 + (h * z) ^ 2) / 2]

private def axes : Fin 5 → ℝ × ℝ := ![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]

variable [CharZero R]

private theorem rank_axes (h : R) (g' : Fin 4) :
    ∃ l : Fin 5 → ℝ, ∀ g,
      ∑ i, note h (algebraMap ℝ R (axes i).1) (algebraMap ℝ R (axes i).2) g *
        algebraMap ℝ R (l i) = if g = g' then 1 else 0 := by
  let a (j : Fin 4) : ℝ := if j = g' then 1 else 0
  refine ⟨![a 0 - 2 * a 3, a 3 - a 2 / 2, a 3 + a 2 / 2, -a 1 / 2, a 1 / 2], ?_⟩
  intro g
  rw [show (if g = g' then (1 : R) else 0) = algebraMap ℝ R (a g) by simp [a, apply_ite]]
  simp [Fin.sum_univ_succ, axes, map_ofNat]
  fin_cases g <;> simp [note] <;> ring

abbrev Drum (d : Dim) := d.Channel × d.Peak

private def stripe (g i : d.Drum) : ℝ :=
  if g.1 = i.1 then (i.2.val : ℝ) ^ g.2.val else 0

omit [CharZero R] in
private theorem rank_drum (g' : d.Drum) :
    ∃ l : d.Drum → ℝ, ∀ g,
      ∑ i, algebraMap ℝ R (stripe g i) * algebraMap ℝ R (l i) = if g = g' then 1 else 0 := by
  let V : Matrix d.Peak d.Peak ℝ :=
    (Matrix.vandermonde fun i => (i.val : ℝ)).transpose
  have hd : IsUnit V.det := by
    unfold V; rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact Nat.cast_injective.comp Fin.val_injective
  refine ⟨fun p => if p.1 = g'.1 then V⁻¹ p.2 g'.2 else 0, ?_⟩
  intro g
  simp_rw [← map_mul]; rw [← map_sum]
  rw [Fintype.sum_prod_type, sum_eq_single g'.1]
  · by_cases h : g.1 = g'.1
    · simp only [stripe, h, ↓reduceIte]
      change algebraMap ℝ R ((V * V⁻¹) g.2 g'.2) = _
      simp [V.mul_nonsing_inv hd, Matrix.one_apply, apply_ite, Prod.ext_iff, h]
    simp [stripe, h, Prod.ext_iff]
  · simp +contextual
  · simp

def Channel.tag : d.Channel → Option d.Tag
  | .foil t => some t
  | _ => none

lemma Channel.vis (γ : d.Channel) (p : d.Part) :
    d.vis p γ.tag ↔ d.Holds p γ := by cases γ <;> rfl

lemma total_channel {A : Type} [AddCommMonoid A] (F : d.Channel → A) :
    ∑ γ, F γ = F .head + F .mix + F .knot + F .tick + F .bid + ∑ t, F (.foil t) := by
  let tail := univ.image (@Channel.foil d)
  have : univ = insert .head (insert .mix (insert .knot (insert .tick (insert .bid tail)))) := by
    ext γ; cases γ <;> simp [tail]
  rw [this]
  simp [tail, add_assoc]
  rw [sum_image]
  rintro _ _ _ _ h; cases h; rfl

private abbrev Stamp (d : Dim) := d.Channel × (Fin 5 ⊕ d.Peak)

private theorem count (wide : d.Wide) : 32 * Fintype.card (Stamp d) ≤ d.order := by
  have card := total_channel (fun _ : d.Channel => (1 : ℕ))
  simp [d.card_tag] at card
  apply le_trans _ wide
  simp [Stamp, Peak, card]
  nlinarith [NeZero.pos d.base]

/-- Support appropriate to the channel. -/
def Shows (γ : d.Channel) (f : d.Leg k → R) : Prop :=
  ∀ i, ¬ d.Holds (d.part i) γ → f i = 0

structure Ticket (m : d.Mask k) (x z : d.Leg k → R) where
  pledge : Set (d.Leg k)
  safe : pledge ⊆ m.safe
  seed : d.Channel → d.Leg k → R
  bit (γ i) : seed γ i = 0 ∨ seed γ i = 1
  shows (γ) : Shows γ (seed γ)
  moment (h : R) (γ) :
    Pays m {i | d.Holds (d.part i) γ ∧ i ∉ pledge}
      (fun g i => note h (x i) (z i) g)
  joint (w : d.Channel → d.Leg k → R) :
    (∀ γ, ∀ i ∈ pledge, w γ i = seed γ i) →
    Pays m Set.univ (fun g : d.Drum => fun i => w g.1 i * (-x i) ^ g.2.val)

private def source (s : Stamp d) : ℝ × ℝ :=
  s.2.elim axes fun j => (-(j.val : ℝ), 0)

/-- Find velocity samples and a ticket. Where not using the defaults,
only standard constants are needed. -/
theorem issue [Lace] (wide : d.Wide) (m : d.Mask k)
    (star : k=.star → m=.clear)
    (S : Finset d.Part) (hs : S.card ≤ 100)
    (x₀ z₀ : d.Leg k → R) :
    ∃ x z, Nonempty (Ticket m x z) ∧
      ∀ i, (x i = x₀ i ∧ z i = z₀ i) ∨
        i ∈ m.safe ∧ d.part i ∉ S ∧
        x i ∈ Set.range (algebraMap ℝ R) ∧ z i ∈ Set.range (algebraMap ℝ R) := by
  classical
  obtain ⟨b, hdis, havoid⟩ :=
    d.packAvoid k (fun s : Stamp d => s.1.tag) (count wide) S hs
  have mark (i : d.Leg k) : ∃ o : Option (Stamp d),
      ∀ s, o = some s ↔ i ∈ (b s).set ∩ m.safe := by
    by_cases h : ∃ s, i ∈ (b s).set ∩ m.safe
    · obtain ⟨s, hs⟩ := h
      refine ⟨some s, fun s' => ⟨by rintro h; cases h; exact hs, fun hi => ?_⟩⟩
      by_contra hn
      exact Set.disjoint_left.mp (hdis (mt (congrArg some) hn)) hs.1 hi.1
    · exact ⟨none, fun _ => ⟨nofun, fun hi => False.elim (h ⟨_, hi⟩)⟩⟩
  choose id label using mark
  let x i := (id i).elim (x₀ i) (fun s => algebraMap ℝ R (source s).1)
  let z i := (id i).elim (z₀ i) (fun s => algebraMap ℝ R (source s).2)
  refine ⟨x, z, ?_, ?_⟩
  swap
  · intro i
    simp only [x, z]
    cases h : id i with
    | none => exact .inl ⟨rfl, rfl⟩
    | some s =>
      have hi := (label i s).mp h
      exact .inr ⟨hi.2, havoid s i hi.1, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have holds {i s} (hi : i ∈ (b s).set) :=
    (Channel.vis ..).mp ((b s).visible _ hi)
  refine ⟨{
    pledge := {i | ∃ g : d.Drum, id i = some (g.1, .inr g.2)}
    seed := fun γ i => if ∃ j, id i = some (γ, .inr j) then 1 else 0
    safe := by rintro i ⟨g, h⟩; exact ((label _ _).mp h).2
    bit := by intros; split <;> simp
    shows := by
      intro γ i h; apply ite_eq_right
      rintro ⟨j, hj⟩; exact h (holds ((label _ _).mp hj).1)
    moment := ?_
    joint := ?_ }⟩
  · intro h γ
    refine spread (fun j => b (γ, .inl j)) star ?_ _ ?_ (rank_axes h)
    · intro j i hi; refine ⟨holds hi.1, ?_⟩
      rintro ⟨g, e⟩; rw [(label _ _).mpr hi] at e; cases e
    · intro g j i hi; simp [x, z, (label _ _).mpr hi, source]
  · intro w hw
    refine spread (fun g : d.Drum => b (g.1, .inr g.2)) star (fun _ => Set.subset_univ _) _ ?_
      rank_drum
    intro g g' i hi
    have h := (label _ _).mpr hi
    rw [hw _ i ⟨g', h⟩]
    by_cases he : g.1 = g'.1 <;> simp [x, h, source, stripe, @eq_comm _ g'.1 g.1, he]

/-! ## Rectangular trial matrices -/

end Dim
namespace Dim
open Finset
open scoped Matrix

variable {d : Dim} {k : Kind} {R : Type} [Field R]

/-- Full half-row system (when in an optical packet). -/
abbrev Stop (d : Dim) (k : Kind) := d.Seat k ⊕ Optical k
abbrev Stand (d : Dim) (k : Kind) := d.Stop k × Fin 4

def Stop.box : d.Stop k → d.Box k := Sum.map Subtype.val id

def Row.full : d.Row k → d.Stand k
  | .inl (a, j) => (.inl a, j)
  | .inr a => (.inr a, 0)

def Row.join (y : d.Row k → R) : d.Stand k → R
  | (.inl a, j) => y (.inl (a, j))
  | (.inr a, _) => y (.inr a)

omit [Field R] in
lemma Row.join_full (y : d.Row k → R) (r) : Row.join y (Row.full r) = y r :=
  by cases r <;> rfl

section
variable (h : R) (x z : d.Leg k → R) (γ : d.Channel)

/-- Normalized moment matrix, including all four optical pitches in the star case. -/
def spanMat : Matrix (d.Stand k) (d.Leg k) R :=
  Matrix.of fun b i => if d.Holds (d.part i) γ ∧ touches (Stop.box b.1) i
    then note h (x i) (z i) b.2 else 0

/-- Standard row set in the chamber. -/
def mat : Matrix (d.Row k) (d.Leg k) R :=
  (spanMat h x z γ).submatrix Row.full id

set_option backward.isDefEq.respectTransparency.types false in
lemma mat_one : mat 1 x z γ = d.moment x z γ := by
  ext (⟨a, j⟩|_) i <;>
    simp [mat, spanMat, Row.full, Stop.box, touches, note, moment, pitch, ite_and]

lemma span_apply {v} (hv : Shows γ v) (r) :
    (spanMat h x z γ *ᵥ v) r =
    tab (Stop.box r.1) (fun i => note h (x i) (z i) r.2 * v i) := by
  apply sum_congr rfl; intro i _
  by_cases t : d.Holds (d.part i) γ
  · simp [spanMat, t]
  · simp [hv i t]

lemma mat_seat {v} (hv : Shows γ v) (a : d.Seat k) (j) :
    (mat h x z γ *ᵥ v) (.inl (a, j)) =
    d.bill (fun i => v i * note h (x i) (z i) j) a.val := by
  change (spanMat _ _ _ _ *ᵥ v) (.inl a, j) = _
  rw [span_apply _ _ _ _ hv, ← tab_edge]
  simp [Stop.box, mul_comm]

lemma mat_star {v} (hv : Shows γ v) (a) :
    (mat h x z γ *ᵥ v) (.inr a) = tab (.inr a) v := by
  change (spanMat _ _ _ _ *ᵥ v) (.inr a, 0) = _
  rw [span_apply _ _ _ _ hv]
  simp [Stop.box, note]

end

/-- Same formula as Voice.chords, without bundling and companion fields. -/
abbrev band (x : d.Leg k → R) (w : d.Channel → d.Leg k → R) :=
  Voice.chords ({x, z := x, w} : d.Voice k R)

/-! ## Repair off a clean mask -/

/-- Skipped dead rows can be restored by balancing since their entire fiber is dead. -/
def Clean (m : d.Mask k) : Prop :=
  ∀ f, d.skip f ∈ m.dead → ∀ s, d.stitch f s ∈ m.dead

lemma clean : Clean (.clear : d.Mask k) := fun _ h => False.elim h

def cashOut (y : d.Stop k → R) : d.Box k → R :=
  Sum.elim (d.settle (fun e => if h : d.Keep e then y (.inl ⟨e, h⟩) else 0))
    (y ∘ .inr)

lemma cashOut_stop (y : d.Stop k → R) (a) : cashOut y (Stop.box a) = y a := by
  cases a
  · rename_i a
    simp [Stop.box, cashOut, d.settle_keep _ a.2, a.2]
  rfl

lemma cashOut_bal (y : d.Stop k → R) :
    d.Balanced (cashOut y ∘ .inl) := d.balanced_settle _

variable [Algebra ℝ R] {m : d.Mask k} {S : Submodule ℝ R}

lemma cashOut_valid (cl : Clean m)
    (y : d.Stop k → R) (price : ∀ a, y a ∈ S)
    (dead : ∀ a : d.Seat k, a.val ∈ m.dead → y (.inl a) = 0) :
    Valid m S (cashOut y) := by
  let z e := if h : d.Keep e then y (.inl ⟨e, h⟩) else 0
  have fee e : z e ∈ S := by unfold z; split; exact price _; exact S.zero_mem
  have dn e (he : e ∈ m.dead) : z e = 0 := by unfold z; split; exact dead _ he; rfl
  refine ⟨?_, cashOut_bal _, ?_⟩
  · rintro (e|e)
    · change d.settle z e ∈ S
      rw [settle]; split
      · exact fee e
      · exact S.sub_mem (S.sum_mem fun _ _ => fee _) (S.sum_mem fun _ _ => fee _)
    exact price _
  · intro e he
    change d.settle z e = 0
    rw [settle]; split
    · exact dn _ he
    rename_i n
    simp [saved, fun s => dn _ (cl _ ((((d.not_keep e).mp n).choose_spec) ▸ he) s)]

namespace Ticket
variable {x z : d.Leg k → R}

theorem span (t : Ticket m x z) (cl : Clean m) (h : R) (γ)
    (y : d.Stand k → R) (price : ∀ a, y a ∈ S)
    (dead : ∀ a : d.Seat k, a.val ∈ m.dead → ∀ j, y (.inl a, j) = 0) :
    ∃ v, spanMat h x z γ *ᵥ v = y ∧ (∀ i, v i ∈ S) ∧ Shows γ v ∧
      ∀ i, i ∉ m.safe ∨ i ∈ t.pledge → v i = 0 := by
  obtain ⟨v, p, s, ok⟩ := t.moment h γ (fun g => cashOut (fun a => y (a, g)))
    (fun _ => cashOut_valid cl _ (fun _ => price _) (fun a h => dead a h _))
  have vis : Shows γ v := by intro i hi; by_contra h; exact hi (s h).1.1
  refine ⟨v, ?_, p, vis, fun i hi => ?_⟩
  · funext r
    rw [span_apply _ _ _ _ vis, ok, cashOut_stop]
  · by_contra h
    exact hi.elim (· (s h).2) (s h).1.2

theorem pay (t : Ticket m x z) (cl : Clean m) (h : R) (γ)
    (y : d.Row k → R) (price : ∀ a, y a ∈ S)
    (dead : ∀ a : d.Seat k, a.val ∈ m.dead → ∀ j, y (.inl (a, j)) = 0) :
    ∃ v, mat h x z γ *ᵥ v = y ∧ (∀ i, v i ∈ S) ∧ Shows γ v ∧
      ∀ i, i ∉ m.safe ∨ i ∈ t.pledge → v i = 0 := by
  obtain ⟨v, hv, hv'⟩ := t.span cl h γ (Row.join y) (S := S)
    (by rintro ⟨_|_, _⟩ <;> exact price _) dead
  exact ⟨v, funext fun r => (congrFun hv (Row.full r)).trans (Row.join_full ..), hv'⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem bandPay (t : Ticket m x z) (cl : Clean m)
    (w) (hw : ∀ γ, ∀ i ∈ t.pledge, w γ i = t.seed γ i)
    (y : d.Beat k → R) (price : ∀ a, y a ∈ S)
    (dead : ∀ a : d.Seat k, a.val ∈ m.dead → ∀ γ j, y ((a, γ), j) = 0) :
    ∃ v, band x w *ᵥ v = y ∧ (∀ i, v i ∈ S) ∧
      ∀ i, i ∉ m.safe → v i = 0 := by
  let pay (g : d.Drum) : d.Stop k → R := Sum.elim (fun a => y ((a, g.1), g.2)) (fun _ => 0)
  obtain ⟨v, p, s, ok⟩ := t.joint w hw (fun g => cashOut (pay g)) (S := S)
    (fun _ => cashOut_valid cl _ (by rintro (_|_); exact price _; exact S.zero_mem)
      (fun a h => dead a h _ _))
  refine ⟨v, ?_, p, fun _ hi => Classical.byContradiction fun nz => hi (s nz).2⟩
  funext ⟨⟨a, γ⟩, j⟩
  change _ = pay (γ, j) (.inl a)
  rw [← cashOut_stop (pay (γ, j)), ← ok]
  simp [Matrix.mulVec, dotProduct, band, Voice.chords, tab, touches, Stop.box]

end Ticket

section
variable {A B : Type} [DecidableEq A] [Fintype B] {M : Matrix A B R}

theorem safeRight (one : (1 : R) ∈ S)
    (surj : ∀ y, (∀ i, y i ∈ S) → ∃ x, M *ᵥ x = y ∧ ∀ i, x i ∈ S) :
    ∃ P : Matrix B A R, M * P = 1 ∧ ∀ i j, P i j ∈ S := by
  choose x hx fee using fun j => surj (Pi.single j 1)
    (fun i => by rw [Pi.single_apply]; split; exact one; exact S.zero_mem)
  refine ⟨Matrix.of fun i j => x j i, ?_, fun i j => fee j i⟩
  ext i j
  change (M *ᵥ x j) i = _
  rw [hx, Pi.single_apply, Matrix.one_apply]

theorem right (surj : ∀ y, ∃ x, M *ᵥ x = y) : ∃ P : Matrix B A R, M * P = 1 := by
  obtain ⟨P, hP, -⟩ := safeRight (S := ⊤) (M := M) trivial (by simpa using surj)
  exact ⟨P, hP⟩

end

namespace Ticket
variable {x z : d.Leg k → R}

theorem full (t : Ticket .clear x z) (one : (1 : R) ∈ S) (h : R) (γ) :
    ∃ P : Matrix (d.Leg k) (d.Row k) R, mat h x z γ * P = 1 ∧ ∀ i j, P i j ∈ S := by
  apply safeRight one
  intro y hy
  obtain ⟨v, p, s, -⟩ := t.pay clean h γ y hy (fun _ h => False.elim h)
  exact ⟨v, p, s⟩

/-- We can fulfill all moment targets and get joint rank at once. -/
theorem redeem (t : Ticket .clear x z) (one : (1 : R) ∈ S) (h : R)
    (ms : ∀ γ i j, mat h x z γ i j ∈ S)
    (goal : d.Channel → d.Row k → R) (hg : ∀ γ i, goal γ i ∈ S) :
    ∃ w, (∀ γ, Shows γ (w γ)) ∧ (∀ γ, mat h x z γ *ᵥ w γ = goal γ) ∧
      (∀ γ i, w γ i ∈ S) ∧
      ∃ P : Matrix (d.Leg k) (d.Beat k) R, band x w * P = 1 ∧ ∀ i j, P i j ∈ S := by
  have price γ i : (goal γ - mat h x z γ *ᵥ t.seed γ) i ∈ S := by
    refine S.sub_mem (hg γ i) (S.sum_mem ?_)
    intro j _
    rcases t.bit γ j with b|b
    · rw [b, mul_zero]; exact S.zero_mem
    · rw [b, mul_one]; exact ms ..
  choose v hv pv vis ren using fun γ => t.pay clean h γ _ (price γ) (fun _ h => False.elim h)
  let w γ := v γ + t.seed γ
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro γ i hi
    simp [w, vis _ _ hi, t.shows _ _ hi]
  · intro γ
    simp [w, Matrix.mulVec_add, hv]
  · intro γ i; refine S.add_mem (pv γ i) ?_
    rcases t.bit γ i with b|b
    · rw [b]; exact S.zero_mem
    · rw [b]; exact one
  apply safeRight one
  intro y hy
  have sat γ i (hi : i ∈ t.pledge) : w γ i = t.seed γ i := by simp [w, ren _ _ (.inr hi)]
  obtain ⟨v', p, s, -⟩ := t.bandPay clean w sat y hy (fun _ h => False.elim h)
  exact ⟨v', p, s⟩

end Ticket
end Dim
end

/-!
# Trial coordinates

Layout of the knob space and degrees for the placements. Using a
forecast gate for costs that depend only on the design. In
particular knob count does not involve the length of the calendar.
This also introduces the momentum solve and band inverse
in these coordinates.

-/

section

open ZoomCalc

namespace Dim
variable (d : Dim) (k : Kind)

/-- Chirp height plus one. -/
abbrev tall := 10 * d.freq + 1

inductive Handle (d : Dim) (k : Kind)
  | x (i : d.Leg k)
  | z (i : d.Leg k)
  | f (γ : d.Channel) (i : d.Leg k)
  | t (γ : d.Channel) (i : d.Leg k) (j : d.Row k)
  | turn (t : d.Tag)
  | r (i : d.Leg k) (j : d.Beat k)
  | a (i : d.Leg k)
  | u (i : d.Leg k)
  | note (i : d.Leg k) (order : Fin d.tall) (power : d.Peak)
  deriving Fintype

abbrev Chart (R : Type) := d.Handle k → R

/-- Write cost of one momentum determinant, trial columns included. -/
def dM := Fintype.card (d.Row k) * 3

/-- Page degree for inverting the indicated momentum trials. -/
def dPage (s : Finset d.Channel) := s.card * d.dM k

/-- Weight cost allowance. -/
def dW := d.dM k + 20

/-- Cost of one entry in the trial for the chirp. -/
def dE := d.dW k + Fintype.card d.Peak + 1
def dB := Fintype.card (d.Beat k) * d.dE k

end Dim

namespace Fairground
open scoped ForecastGate
open Finset
variable [Request] [Design] (k : Kind)

abbrev Knob := dims.Chart k

/-- Costs used on a page in momentum determinants. -/
def dSurface := Voltage.cap * dims.dW k
def dSpeed := (dims.dW k + 20) + (dims.dW k + 20)

/-- Final page degree after also inverting the chirp trial. -/
def dFull := dims.dPage k univ + dims.dB k * (dims.dPage k univ + 1)

/-- Costs on the final page. -/
def dInput := dims.dW k + dims.dB k + 20
def dStrike := dInput k + Song.cost height * dInput k
def dDelta := Voltage.cap * dStrike k

def budget : List ℕ :=
  [dSurface k * (dims.dPage k {.head} + 1),
   dSpeed k * (dims.dPage k univ + 1),
   dims.dB k * (dims.dPage k univ + 1),
   dDelta k * (dFull k + 1)]

structure Fund [Forecast] (m : Menu) (k : Kind) : Prop where
  tests : ∀ j ∈ budget k, j ≤ m.K
  knobs : Nat.card (dims.Handle k) ≤ m.K
  legs : Fintype.card (Leg k) ≤ m.K
  dots : Fintype.card Dot ≤ m.K

private theorem fund : ForecastGate (∀ m k, Fund m k) := by
  let pool := univ.biUnion fun k => (Nat.card (dims.Handle k) ::
    Fintype.card (Leg k) :: Fintype.card Dot :: budget k).toFinset
  refine (ForecastGate.large (pool.sup id)).mono ?_
  intro _ h m k
  have big n (hn : n ∈ Nat.card (dims.Handle k) ::
      Fintype.card (Leg k) :: Fintype.card Dot :: budget k) : n ≤ m.K :=
    le_trans (le_sup (f := id) (mem_biUnion.mpr ⟨k, mem_univ _, List.mem_toFinset.mpr hn⟩))
      (h m _ (by decide +kernel))
  exact ⟨fun _ hi => big _ (by simp [hi]), big _ (by simp), big _ (by simp), big _ (by simp)⟩

/-- Forecast-stage sizing guarantee to pay for all chamber tests. -/
class Funded [Forecast] : Prop where
  enough (m : Menu) (k : Kind) : Fund m k

@[forecast_gate]
theorem funded : ForecastGate Funded :=
  fund.mono fun h => ⟨h⟩

variable [Forecast] [Zoom] {k}

/-- Funded at the current kind. -/
structure Ready (b : Book) (k : Kind) : Prop extends Fund b.page k where
  pos : 0 < b.f

variable {b : Book}

namespace Ready

private theorem small (h : Ready b k) {j} (hj : j ∈ budget k) :
    tax (dims.Handle k) j (b.i 7) ≤ b.i 8 / 2 := by
  unfold tax
  eprice [h.knobs, h.pos, h.tests j hj]

theorem cost (h : Ready b k) {j} (hj : j ∈ budget k) :
    Cost (dims.Handle k) (b.i 7) j (b.i 7) (b.i 8) (b.i 8) := by
  constructor
  · eprice [h.pos]
  · eprice [h.pos, h.small hj, h.tests j hj]
  · eprice [h.pos, h.small hj]

theorem storm (h : Ready b k) {j} (hj : j ∈ budget k) :
    Cost (dims.Handle k) (b.i 7) j (b.i 30) (b.i 31) (b.i 8) := by
  constructor
  · eprice [h.pos]
  · eprice [h.pos, h.small hj, h.tests j hj]
  · eprice [h.pos, h.small hj]

/-- The calendar length also enters the mixer code. -/
theorem digits (h : Ready b k) :
    Fintype.card (Index b.page) * (2 * b.i 4) ≤ b.i 7 := by
  simp only [Index, Date, Fintype.card_prod, Fintype.card_fin]
  eprice [h.pos, h.dots, Rung.steps_bound b.page]

end Ready

/-- Challenge alphabet to pay for. -/
abbrev Address (m : Menu) (k : Kind) := Option (Leg k) × Index m

open scoped ZoomCalc.Tablet

abbrev Pool (b : Book) (k : Kind) : Tablet :=
  .of (Address b.page k → grid (2 * b.i 4))

theorem Pool.nonempty (b k) : Nonempty (Pool b k) :=
  ⟨fun _ => Classical.choice (grid_nonempty _)⟩

def decode (y : Pool b k) (a) := letter (y a)

theorem decode_read (a : Address b.page k) : Lifts (fun y : Pool b k => decode y a) :=
  (LiftsOn.id.apply a).post (letter_lifts _)

theorem encode (hb : 0 < b.f) (w : Address b.page k → K)
    (int : ∀ i, IntK (w i)) (size : ∀ i, Price (-b.i 4) (w i)) :
    ∃ y : Pool b k, decode y = w := by
  choose y hy using fun i => letter_of (s := 2 * b.i 4) (int i) (size i) (by eprice [hb])
  exact ⟨y, funext hy⟩

theorem Pool.card (h : Ready b k) :
    Price (-(b.i 7 / 2)) (tabCard (Pool b k)) := by
  change Price _ (tabCard (Address b.page k → grid (2 * b.i 4)))
  rw [tabCard_pi, prod_const, card_univ]
  apply ((grid_card (by eprice [h.pos])).price.pow _).mono
  simp only [Address, Index, Date, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  eprice [h.pos, h.legs, h.dots, Rung.steps_bound b.page]

omit [Forecast] [Zoom] in
theorem wide : dims.Wide := by
  simp only [Dim.Wide, Dim.base, dims]
  eprice [Nat.sqrt_le Rung.order]

theorem boost (hb : 0 < b.f) (d : Date b.page) :
    Price (-b.i 19) (b.boost d) ∧ Low (-b.i 16) (b.boost d) := by
  unfold Book.boost
  have := d.isLt
  ezprice [hb, this, Rung.steps_bound b.page]

end Fairground

/-! ## Momentum chamber -/

namespace Dim
open scoped Matrix
variable {d : Dim} {k : Kind} {R : Type}

/-- Knobs grouped together. -/
structure Deck (d : Dim) (k : Kind) (R : Type) where
  x : d.Leg k → R
  z : d.Leg k → R
  f : d.Channel → d.Leg k → R
  t : d.Channel → Matrix (d.Leg k) (d.Row k) R
  turn : d.Tag → R
  r : Matrix (d.Leg k) (d.Beat k) R
  a : d.Leg k → R
  u : d.Leg k → R
  note : d.Leg k → Fin d.tall → d.Peak → R

def unpack (x : d.Chart k R) : d.Deck k R where
  x i := x (.x i)
  z i := x (.z i)
  f γ i := x (.f γ i)
  t γ := Matrix.of fun i j => x (.t γ i j)
  turn i := x (.turn i)
  r := Matrix.of fun i j => x (.r i j)
  a i := x (.a i)
  u i := x (.u i)
  note i j n := x (.note i j n)

def Deck.pack (p : d.Deck k R) : d.Chart k R
  | .x i => p.x i
  | .z i => p.z i
  | .f γ i => p.f γ i
  | .t γ i j => p.t γ i j
  | .turn i => p.turn i
  | .r i j => p.r i j
  | .a i => p.a i
  | .u i => p.u i
  | .note i j n => p.note i j n

instance [Zero R] : Zero (d.Deck k R) := ⟨unpack 0⟩

lemma pack_unpack (x : d.Chart k R) : (unpack x).pack = x := by funext i; cases i <;> rfl
lemma unpack_pack (p : d.Deck k R) : unpack p.pack = p := rfl

variable [Field R]

section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]

def via (M : Matrix A B R) (T : Matrix B A R) := T * (M * T)⁻¹

variable {M : Matrix A B R} {T : Matrix B A R}

theorem via_mul (h : (M * T).det ≠ 0) : M * via M T = 1 := by
  rw [via, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]

theorem via_id (h : M * T = 1) : via M T = T := by simp [via, h]

end

/-- Cut to the visible legs. -/
def shutter (γ : d.Channel) (v : d.Leg k → R) (i : d.Leg k) :=
  if d.Holds (d.part i) γ then v i else 0

lemma Shows.id {γ : d.Channel} {v : d.Leg k → R} (h : Shows γ v) :
    shutter γ v = v := by funext; unfold shutter; split; rfl; exact (h _ ‹_›).symm

lemma mat_shutter (h : R) (x z : d.Leg k → R) γ v :
    mat h x z γ *ᵥ shutter γ v = mat h x z γ *ᵥ v := by
  funext r
  apply Finset.sum_congr rfl; intro i _
  by_cases t : d.Holds (d.part i) γ
  · rw [shutter, ite_eq_left t]
  simp [mat, spanMat, t]

abbrev Due (d : Dim) (k : Kind) (R : Type) := d.Channel → d.Row k → R

namespace Deck
variable (p : d.Deck k R) (h : R)

abbrev M (γ) := mat h p.x p.z γ
def fee (γ) := (p.M h γ * p.t γ).det
def key (γ) := via (p.M h γ) (p.t γ)

variable (g : d.Due k R)

/-- Channel weights paying specified moment targets. -/
def wt (γ) :=
  shutter γ (p.f γ + p.key h γ *ᵥ (g γ - p.M h γ *ᵥ p.f γ))

abbrev bandMat := band p.x (p.wt h g)
def toll := (p.bandMat h g * p.r).det
def ladder := via (p.bandMat h g) p.r

lemma shows (γ) : Shows γ (p.wt h g γ) := fun _ h => ite_eq_right h

lemma momentum (γ) (nz : p.fee h γ ≠ 0) : p.M h γ *ᵥ p.wt h g γ = g γ := by
  rw [wt, mat_shutter, Matrix.mulVec_add, key, Matrix.mulVec_mulVec,
    via_mul nz, Matrix.one_mulVec, add_sub_cancel]

lemma fixed (γ) (hv : Shows γ (p.f γ)) (pay : p.M h γ *ᵥ p.f γ = g γ) :
    p.wt h g γ = p.f γ := by
  rw [wt, pay, sub_self, Matrix.mulVec_zero, add_zero, hv.id]

/-- Denominator using only some of the momentum trials. -/
def bill (s : Finset d.Channel) := ∏ γ ∈ s, p.fee h γ

lemma free (s : Finset d.Channel) (z : ∀ γ ∈ s, p.M h γ * p.t γ = 1) :
    p.bill h s = 1 :=
  Finset.prod_eq_one (fun _ hi => by rw [fee, z _ hi, Matrix.det_one])

end Deck

end Dim

namespace Fairground
open scoped Matrix
open Finset Dim

variable {A B I R : Type} [Reps A B] [Field R] [Reps R ℝ] [Media R] {D : ℕ}

namespace Writes
variable {P : Page A I R D}
variable {J L V : Type} [Fintype L] {m n : ℕ}
variable {M : A × (I → R) → Matrix J L R}

lemma mm {T : A × (I → R) → Matrix L V R}
    (hm : ∀ i j, Writes P m (fun w => M w i j)) (ht : ∀ i j, Writes P n (fun w => T w i j)) (i j) :
    Writes P (m + n) (fun w => (M w * T w) i j) :=
  sum fun _ _ => mul (hm ..) (ht ..)

lemma mv {x : A × (I → R) → L → R}
    (hm : ∀ i j, Writes P m (fun w => M w i j)) (hx : ∀ i, Writes P n (fun w => x w i)) (i) :
    Writes P (m + n) (fun w => (M w *ᵥ x w) i) :=
  sum fun _ _ => mul (hm ..) (hx ..)

lemma note {x z : A × (I → R) → R}
    (hx : Writes P 1 x) (hz : Writes P 1 z) (h : R) (j) :
    Writes P 2 (fun w => Dim.note h (x w) (z w) j) := by
  fin_cases j
  · exact .const _
  · exact hz.neg.mono (by decide)
  · exact hx.neg.mono (by decide)
  · exact ((hx.pow 2).add ((scale (.const h) hz).pow 2)).div 2

lemma span {d : Dim} {k : Kind} {x z : A × (I → R) → d.Leg k → R}
    (hx : ∀ i, Writes P 1 (fun w => x w i)) (hz : ∀ i, Writes P 1 (fun w => z w i))
    (h : R) (γ : d.Channel) (j i) :
    Writes P 2 (fun w => spanMat h (x w) (z w) γ j i) :=
  cond (fun _ => note (hx _) (hz _) _ _) (fun _ => .const _)

end Writes

variable {d : Dim} {k : Kind}
variable {P : Page A (d.Handle k) R D}
variable (h : R) (s : Finset d.Channel)

lemma write_mat (γ j i) : Writes P 2 (fun w => (unpack w.2).M h γ j i) :=
  Writes.span (x := fun w => (unpack w.2).x) (z := fun w => (unpack w.2).z)
    (fun _ => .coord _) (fun _ => .coord _) h γ (Row.full j) i

lemma write_trial (γ j i) :
    Writes P 3 (fun w => ((unpack w.2).M h γ * (unpack w.2).t γ) j i) :=
  Writes.mm (write_mat h γ) (fun _ _ => .coord _) j i

lemma ink_fee (γ : d.Channel) :
    Ink (A := A) (I := d.Handle k) (d.dM k) (fun w => (unpack w.2).fee h γ) :=
  (Writes.det (write_trial h γ)).white

def page : Page A (d.Handle k) R (d.dPage k s) :=
  .bundle s (ink_fee h)

lemma write_key (γ) (mem : γ ∈ s) (i j) :
    Writes (A := A) (I := d.Handle k) (page h s) (d.dM k + 3)
      (fun w => (unpack w.2).key h γ i j) := by
  apply Writes.mono
  · exact Writes.mm (fun _ _ => .coord _) (Writes.matInv (write_trial h γ)
      (Page.bundle_inv (ink_fee h) γ mem)) i j
  · unfold Dim.dM; omega

def Given (g : A → d.Due k R) := ∀ γ i, Lifts fun a => g a γ i
omit [Field R] [Media R] in
lemma given (g : d.Due k R) : Given (A := A) (fun _ => g) := fun _ _ => .const _

variable {g : A → d.Due k R}

lemma write_wt (hg : Given g) (γ) (mem : γ ∈ s) (i) :
    Writes (page h s) (d.dW k) (fun w => (unpack w.2).wt h (g w.1) γ i) := by
  apply Writes.cond _ (fun _ => .const _)
  intro
  apply Writes.add
  · exact (Writes.coord _).mono (by unfold Dim.dW; omega)
  apply Writes.mono
  · apply Writes.mv (write_key h s γ mem)
    intro j; apply Writes.sub (.backdrop (hg _ _))
    exact Writes.mv (write_mat h γ) (fun _ => .coord _) j
  · unfold Dim.dW; omega

lemma write_band (hg : Given g) (i j) :
    Writes (page h univ) (d.dW k + Fintype.card d.Peak)
      (fun w => (unpack w.2).bandMat h (g w.1) i j) := by
  apply Writes.mul
  · exact .cond (fun _ => write_wt _ _ hg _ (mem_univ _) j) (fun _ => .const _)
  · apply Writes.mono
    · exact (Writes.coord _).neg.pow i.2.val
    · rw [mul_one, Fintype.card_fin]
      exact i.2.isLt.le

lemma write_test (hg : Given g) (i j) :
    Writes (page h univ) (d.dE k)
      (fun w => ((unpack w.2).bandMat h (g w.1) * (unpack w.2).r) i j) :=
  Writes.mm (write_band h hg) (fun _ _ => .coord _) i j

lemma write_toll (hg : Given g) :
    Writes (page h univ) (d.dB k) (fun w => (unpack w.2).toll h (g w.1)) :=
  Writes.det (write_test h hg)

def finalPage (hg : Given g) := Page.extend (write_toll h hg)

lemma write_ladder (hg : Given g) (i j) :
    Writes (finalPage h hg) (d.dB k + 3) (fun w => (unpack w.2).ladder h (g w.1) i j) := by
  apply Writes.mono
  · exact Writes.mm (fun _ _ => .coord _) (Writes.matInv (fun i j =>
      (write_test h hg i j).extend (write_toll h hg))
      (Writes.extended_inv (write_toll h hg))) i j
  · unfold Dim.dB; omega

end Fairground
end

/-!
# Panels

The subpackets used in extending test witnesses in F.D3: featured
edges or single copies of the square; we also include the whole as an
option. Linear algebra passes exactly between interior (panel) and
exterior via seating.
-/

section

namespace Dim

open Function
open scoped Matrix

/-- A panel of packet `k`, of shape `l`. -/
structure Panel (d : Dim) (k l : Kind) where
  leg : d.Leg l ↪ d.Leg k
  edge : d.Edge l ↪ d.Edge k
  part (i) : d.part (leg i) = d.part i
  hit (e p) : d.hit (edge e) p = leg (d.hit e p)
  keep (e) : d.Keep (edge e) ↔ d.Keep e
  star : k=.star ↔ l=.star
  regime : (Surjective leg ∧ Surjective edge) ∨
    (k≠.star ∧ ∃ m : d.Mask k, Clean m ∧ m.dead = Set.range edge ∧
      ∀ i, leg i ∉ m.safe)

variable {d : Dim} {k l : Kind}
namespace Panel

def whole (d k) : Panel d k k where
  leg := .refl _
  edge := .refl _
  part _ := rfl
  hit _ _ := rfl
  keep _ := Iff.rfl
  star := Iff.rfl
  regime := .inl ⟨surjective_id, surjective_id⟩

def feature (d : Dim) : Panel d .pair .cut where
  leg := ⟨fun i => d.glued i.1 i.2, by rintro _ _ h; exact congrArg Prod.fst h⟩
  edge := ⟨Sum.inr, Sum.inr_injective⟩
  part i := zero_add _
  hit _ _ := rfl
  keep e := ⟨fun _ (_ : Empty) => by contradiction, fun _ _ => nofun⟩
  star := by decide
  regime := by
    refine .inr ⟨nofun, .features, ?_, ?_, ?_⟩
    · exact fun f h => False.elim (d.not_feature_stitch f (true, 0) h)
    · ext e
      exact d.feature_pair.trans (exists_congr fun _ => eq_comm)
    · rintro ⟨b, p⟩ h
      exact h (.inr b) rfl (d.on_hit ..)

lemma notStar (f : d.Fiber k) : k ≠ .star := by rintro rfl; cases f

def cloth (f : d.Fiber k) : Panel d k .square where
  leg := ⟨d.patch f, fun _ _ h => (d.patch_inj.mp h).2⟩
  edge := ⟨d.stitch f, fun _ _ h => (d.stitch_inj.mp h).2⟩
  part _ := d.part_patch ..
  hit _ _ := d.hit_stitch ..
  keep e := (d.keep_stitch f e).trans (d.keep_stitch (k := .square) () e).symm
  star := iff_of_false (notStar f) nofun
  regime := by
    refine .inr ⟨notStar f, .fiber f, ?_, rfl, ?_⟩
    · rintro f' ⟨e, h⟩ s
      cases (d.stitch_inj.mp h).1
      exact ⟨_, rfl⟩
    · intro i h
      have hh := d.on_hit (d.stitch f (false, i.1)) (d.pointPart i)
      rw [d.hit_stitch, d.atStripe_row] at hh
      exact h _ ⟨_, rfl⟩ hh

variable (p : d.Panel k l)

def seat : d.Seat l ↪ d.Seat k :=
  ⟨fun e => ⟨p.edge e.val, (p.keep _).mpr e.2⟩, fun _ _ h =>
    Subtype.ext (p.edge.injective (congrArg Subtype.val h))⟩

def row : d.Row l ↪ d.Row k :=
  (p.seat.prodMap (.refl _)).sumMap
    ⟨fun i => ⟨(), p.star.mpr i.2⟩, fun _ _ _ => Subsingleton.elim ..⟩

def beat : d.Beat l ↪ d.Beat k :=
  (p.seat.prodMap (.refl _)).prodMap (.refl _)

lemma seat_image {a : d.Seat k} (h : a.val ∈ Set.range p.edge) : a ∈ Set.range p.seat := by
  rcases a with ⟨a, ha⟩; obtain ⟨e, rfl⟩ := h
  exact ⟨⟨e, (p.keep e).mp ha⟩, rfl⟩

lemma bill {R : Type} [AddCommMonoid R] (v : d.Leg k → R) (e) :
    d.bill v (p.edge e) = d.bill (v ∘ p.leg) e := by simp [Dim.bill, p.hit]

end Panel

variable {R : Type} [Field R]

lemma band_apply (x : d.Leg k → R) w v (i : d.Beat k) :
    (band x w *ᵥ v) i = d.bill (fun j => w i.1.2 j * (-x j) ^ i.2.val * v j) i.1.1.val := by
  rw [d.bill_eq]
  apply Finset.sum_congr rfl
  simp [band, Voice.chords]

lemma mat_seat' (h : R) (x z : d.Leg k → R) γ v (a : d.Seat k) (j) :
    (mat h x z γ *ᵥ v) (.inl (a, j)) =
    d.bill (fun i => shutter γ v i * note h (x i) (z i) j) a.val := by
  rw [← mat_shutter, mat_seat]
  exact fun _ h => ite_eq_right h

namespace Panel
variable (p : d.Panel k l)

lemma band_in (x : d.Leg k → R) w v i :
    (band x w *ᵥ v) (p.beat i) =
    (band (x ∘ p.leg) (fun γ => w γ ∘ p.leg) *ᵥ (v ∘ p.leg)) i := by
  rw [band_apply, band_apply]; exact p.bill _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma mat_in (h : R) (x z : d.Leg k → R) γ v i :
    (mat h x z γ *ᵥ v) (p.row i) =
    (mat h (x ∘ p.leg) (z ∘ p.leg) γ *ᵥ (v ∘ p.leg)) i := by
  rcases i with ⟨a, j⟩|s
  · change (mat h x z γ *ᵥ v) (.inl (p.seat a, j)) = _
    rw [mat_seat', mat_seat']
    change d.bill _ (p.edge _) = _
    rw [p.bill]
    simp [shutter, Function.comp_def, p.part]
  obtain ⟨sur, -⟩ := p.regime.resolve_right (fun h => h.1 (p.star.mpr s.2))
  change (mat h x z γ *ᵥ v) (.inr _) = _
  unfold Matrix.mulVec dotProduct
  rw [← Fintype.sum_bijective p.leg ⟨p.leg.injective, sur⟩]
  simp [mat, spanMat, Row.full, touches, Stop.box, p.part]

/-! ## Repair services -/
variable [Algebra ℝ R]

/-- Service made available on the exterior of a panel. -/
structure Service (x z : d.Leg k → R) where
  pledge : Set (d.Leg k)
  out (i) : p.leg i ∉ pledge
  seed : d.Channel → d.Leg k → R
  bit (γ i) : seed γ i = 0 ∨ seed γ i = 1
  shows (γ) : Shows γ (seed γ)
  pay (h : R) (γ) {S : Submodule ℝ R} (y : d.Row k → R)
    (price : ∀ i, y i ∈ S)
    (dead : ∀ i, y (p.row i) = 0) :
    ∃ v, mat h x z γ *ᵥ v = y ∧ (∀ i, v i ∈ S) ∧ Shows γ v ∧
      (∀ i, v (p.leg i) = 0) ∧ ∀ i ∈ pledge, v i = 0
  bandPay (w) (hw : ∀ γ, ∀ i ∈ pledge, w γ i = seed γ i)
    {S : Submodule ℝ R} (y : d.Beat k → R)
    (price : ∀ i, y i ∈ S)
    (dead : ∀ i, y (p.beat i) = 0) :
    ∃ v, band x w *ᵥ v = y ∧ (∀ i, v i ∈ S) ∧ ∀ i, v (p.leg i) = 0

theorem serve [CharZero R] [Lace] (wide : d.Wide) (x₀ z₀ : d.Leg l → R) :
    ∃ x z, Nonempty (p.Service x z) ∧ x ∘ p.leg = x₀ ∧ z ∘ p.leg = z₀ ∧
      ∀ i, i ∉ Set.range p.leg →
        x i ∈ Set.range (algebraMap ℝ R) ∧ z i ∈ Set.range (algebraMap ℝ R) := by
  let x := extend p.leg x₀ 0
  let z := extend p.leg z₀ 0
  have fx i : x (p.leg i) = x₀ i := p.leg.injective.extend_apply ..
  have fz i : z (p.leg i) = z₀ i := p.leg.injective.extend_apply ..
  rcases p.regime with ⟨sur, se⟩|⟨ns, m, cl, range, out⟩
  · have seat (a) := p.seat_image (a := a) (se _)
    refine ⟨x, z, ⟨⟨∅, fun _ => id, fun _ => 0, fun _ _ => .inl rfl,
      fun _ _ _ => rfl, ?_, ?_⟩⟩, funext fx, funext fz, fun i hi => False.elim (hi (sur i))⟩
    · intro h γ S y _ dead
      refine ⟨0, ?_, fun _ => S.zero_mem, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
      rw [Matrix.mulVec_zero]; symm; apply funext
      rintro (⟨a, j⟩|b)
      · obtain ⟨a, rfl⟩ := seat a; exact dead (.inl (a, j))
      · exact dead (.inr ⟨(), p.star.mp b.2⟩)
    · intro w hw S y _ dead
      refine ⟨0, ?_, fun _ => S.zero_mem, fun _ => rfl⟩
      rw [Matrix.mulVec_zero]; symm; funext ⟨⟨a, γ⟩, j⟩
      obtain ⟨a, rfl⟩ := seat a; exact dead ((a, γ), j)
  obtain ⟨x', z', ⟨t⟩, fix⟩ := issue wide m (fun h => False.elim (ns h)) ∅ (by simp) x z
  have loc i := (fix (p.leg i)).resolve_right fun h => out i h.1
  refine ⟨x', z', ⟨⟨t.pledge, fun i h => out i (t.safe h), t.seed, t.bit, t.shows, ?_, ?_⟩⟩,
    funext fun i => (loc i).1.trans (fx i), funext fun i => (loc i).2.trans (fz i), ?_⟩
  · intro h γ S y fee dead
    obtain ⟨v, a, b, c, f⟩ := t.pay cl h γ y fee (by
      intro e he j; rw [range] at he
      obtain ⟨e, rfl⟩ := p.seat_image he; exact dead (.inl (e, j)))
    exact ⟨v, a, b, c, fun i => f _ (.inl (out i)), fun i h => f i (.inr h)⟩
  · intro w hw S y fee dead
    obtain ⟨v, a, b, f⟩ := t.bandPay cl w hw y fee (by
      intro e he γ j; rw [range] at he
      obtain ⟨e, rfl⟩ := p.seat_image he; exact dead ((e, γ), j))
    exact ⟨v, a, b, fun i => f _ (out i)⟩
  · intro i hi
    rcases fix i with ⟨f, g⟩|h
    · unfold x z at *
      rw [f, g, extend_apply' _ _ _ hi, extend_apply' _ _ _ hi]
      exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩
    exact h.2.2

end Panel

/-! ## Extending inverses -/
open ZoomCalc
variable [Zoom]

def purse (r : ℝ) : Submodule ℝ K where
  carrier := {x|Price r x}
  zero_mem' := show Price r (0 : K) from .zero
  add_mem' := by intro x y; change Price r x → Price r y → Price r (x + y); exact Price.add
  smul_mem' a x hx := by
    change Price r x at hx
    change Price r (a • x)
    rw [Algebra.smul_def]
    change Price r (K.real a * x)
    zprice [hx]

lemma purse_one : (1 : K) ∈ purse 0 := show Price 0 (1 : K) from .one

theorem price_extend {A B : Type} {p : ℝ} (f : A → B)
    {x : A → K} {y : B → K} (hx : Price p x) (hy : Price p y) :
    Price p (extend f x y) := by
  intro i; unfold extend
  split
  · exact hx _
  · exact hy i

section
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J] [DecidableEq I]
variable (a : A ↪ I) (b : B ↪ J)
variable (M : Matrix I J K) (L : Matrix B A K)

def Upgrade (p : ℝ) : Prop :=
  ∃ P : Matrix J I K, M * P = 1 ∧ Price p P ∧
    ∀ y, (P *ᵥ y) ∘ b = L *ᵥ (y ∘ a)

private theorem upgrade (N : Matrix A B K)
    (inv : ∀ v, N *ᵥ (L *ᵥ v) = v)
    (conn : ∀ v, (M *ᵥ v) ∘ a = N *ᵥ (v ∘ b))
    {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) (hm : Price s M) (hl : Price t L)
    (fix : ∀ y, Price (s + t) y → (∀ i, y (a i) = 0) →
      ∃ v, M *ᵥ v = y ∧ Price (s + t) v ∧ ∀ i, v (b i) = 0) :
    Upgrade a b M L (s + t) := by
  have sur y (hy : Price 0 y) :
      ∃ v, M *ᵥ v = y ∧ Price (s + t) v ∧ v ∘ b = L *ᵥ (y ∘ a) := by
    let u := extend b (L *ᵥ (y ∘ a)) 0
    have full : u ∘ b = L *ᵥ (y ∘ a) := funext (b.injective.extend_apply _ _)
    have pu : Price t u :=
      price_extend _ ((hl.mulVec (q := 0) (fun i => hy _)).mono (by simp)) .zero
    have lok : (M *ᵥ u) ∘ a = y ∘ a := by rw [conn, full, inv]
    obtain ⟨w, hw, pw, zero⟩ := fix (y - M *ᵥ u) ((hy.mono (add_nonpos hs ht)).sub (hm.mulVec pu))
      (fun i => sub_eq_zero.mpr (congrFun lok i).symm)
    refine ⟨w + u, ?_, pw.add (pu.mono (by linarith)), ?_⟩
    · rw [Matrix.mulVec_add, hw, sub_add_cancel]
    rw [← full]; funext; simp [zero]
  choose v hv pv loc using fun j => sur (Pi.single j 1)
    (fun i => by rw [Pi.single_apply]; split; exact .one; exact .zero)
  refine ⟨Matrix.of fun i j => v j i, ?_, fun i j => pv j i, ?_⟩
  · ext i j; change (M *ᵥ v j) i = _
    rw [hv, Pi.single_apply, Matrix.one_apply]
  · intro y; funext i
    change ∑ j, v j (b i) * y j = _
    have e j : v j (b i) = _ := congrFun (loc j) i
    simp_rw [e, Matrix.mulVec, dotProduct, Function.comp_apply, Pi.single_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp

end

namespace Panel.Service
variable {p : d.Panel k l} {x z : d.Leg k → K} (t : p.Service x z)
variable {r s : ℝ}
include t

theorem upMat {h γ} {L : Matrix (d.Leg l) (d.Row l) K}
    (inv : mat h (x ∘ p.leg) (z ∘ p.leg) γ * L = 1)
    (hr : r ≤ 0) (hs : s ≤ 0) (hm : Price r (mat h x z γ)) (hl : Price s L) :
    Upgrade p.row p.leg (mat h x z γ) L (r + s) := by
  refine upgrade _ _ _ _ _ (fun v => ?_) (fun v => funext (p.mat_in _ _ _ _ v)) hr hs hm hl ?_
  · rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
  · intro y hy dead
    obtain ⟨v, pay, fee, -, off, -⟩ := t.pay h γ y (S := purse _) hy dead
    exact ⟨v, pay, fee, off⟩

theorem upBand {w} {L : Matrix (d.Leg l) (d.Beat l) K}
    (hw : ∀ γ, ∀ i ∈ t.pledge, w γ i = t.seed γ i)
    (inv : band (x ∘ p.leg) (fun γ => w γ ∘ p.leg) * L = 1)
    (hr : r ≤ 0) (hs : s ≤ 0) (hm : Price r (band x w)) (hl : Price s L) :
    Upgrade p.beat p.leg (band x w) L (r + s) := by
  refine upgrade _ _ _ _ _ (fun v => ?_) (fun v => funext (p.band_in _ _ v)) hr hs hm hl
    (fun y hy => t.bandPay w hw y (S := purse _) hy)
  rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]

/-- Upgrade a moment payment, also fulfilling the pledge. -/
theorem upWeight (h γ) {y : d.Row k → K} {u : d.Leg l → K}
    (in_pay : mat h (x ∘ p.leg) (z ∘ p.leg) γ *ᵥ u = y ∘ p.row)
    (vis : Shows γ u)
    (hr : r ≤ 0) (hs : s ≤ 0) (hm : Price r (mat h x z γ)) (hu : Price s u)
    (hy : Price (r + s) y) :
    ∃ v, Shows γ v ∧ mat h x z γ *ᵥ v = y ∧ Price (r + s) v ∧ v ∘ p.leg = u ∧
      ∀ i ∈ t.pledge, v i = t.seed γ i := by
  let f := extend p.leg u (t.seed γ)
  have loc : f ∘ p.leg = u := funext (p.leg.injective.extend_apply _ _)
  have price : Price s f := price_extend _ hu (by
    intro i; rcases t.bit γ i with h|h
    · rw [h]; exact .zero
    · rw [h]; exact Price.one.mono hs)
  have dead i : (y - mat h x z γ *ᵥ f) (p.row i) = 0 := by
    rw [Pi.sub_apply, p.mat_in, loc, in_pay]; exact sub_self _
  obtain ⟨w, pay, pw, vw, left, right⟩ :=
    t.pay h γ _ (S := purse _) (hy.sub (hm.mulVec price)) dead
  refine ⟨f + w, ?_, ?_, (price.mono (by linarith)).add pw, ?_, ?_⟩
  · intro i hi; rw [Pi.add_apply, vw _ hi, add_zero]
    by_cases inside : i ∈ Set.range p.leg
    · obtain ⟨j, rfl⟩ := inside
      rw [p.part] at hi
      exact (congrFun loc j).trans (vis _ hi)
    exact (extend_apply' _ _ _ inside).trans (t.shows γ _ hi)
  · rw [Matrix.mulVec_add, pay, add_sub_cancel]
  · funext i; simpa [left] using congrFun loc i
  · intro i hi; rw [Pi.add_apply, right _ hi, add_zero]
    apply extend_apply'; rintro ⟨j, rfl⟩; exact t.out _ hi

end Panel.Service

end Dim
end

/-!
# Real simultaneous tests

Proof of `Onion`. In the rational chamber with homogeneous
targets, joint rank is a generic condition (by a ticket); we mix it
with the other generic conditions, including any plausible stripe test.
For the latter, an arbitrary witness extends to the full cloth via a
ticket in the exterior of the stripe. We only need to extend the head
momentum data; there is no claim that the entire chamber is regular
at this specialization.
-/

section

open ZoomCalc
namespace Fairground

namespace Play
open Filter Dim Finset
open scoped Matrix

local instance : Reps ℝ ℝ := .standard _

open Ultra in
local instance : Media ℝ where
  zero := Ev.of_forall rfl
  add a b := (Ev.and a b).mono fun ⟨h, h'⟩ => congrArg₂ (·+·) h h'
  neg a := Ev.mono a fun h => congrArg Neg.neg h
  mul a b := (Ev.and a b).mono fun ⟨h, h'⟩ => congrArg₂ (·*·) h h'

variable {d : Dim}

local notation "here" => Generic.keep (d.Handle Kind.square) ℝ

def song (p : d.Deck .square ℝ) : d.Voice .square ℝ where
  x := p.x
  z := p.z
  w := p.wt 1 0

theorem hum [Lace] (wide : d.Wide) :
    ∀ᶠ c in here, (song (unpack c)).Hum := by
  obtain ⟨x, z, ⟨t⟩, -⟩ := issue (k := .square) (R := ℝ) wide .clear (fun _ => rfl)
    ∅ (by simp) 0 0
  choose T ht _ using t.full (S := ⊤) trivial 1
  obtain ⟨w, vis, pay, -, B, hb, -⟩ := t.redeem (S := ⊤) trivial 1 (by simp) 0 (by simp)
  let p : d.Deck .square ℝ := { (0 : d.Deck .square ℝ) with x, z, f := w, r := B, t := T }
  have wt : p.wt 1 0 = w := funext fun γ => p.fixed 1 0 γ (vis γ) (pay γ)
  have tol : ∀ᶠ c in here, (unpack c).toll 1 0 ≠ 0 := by
    apply Generic.avoid (write_toll 1 (given 0)) p.pack
    · exact ne_zero_of_eq_one (p.free 1 univ (fun _ _ => ht _))
    · change (band x (p.wt 1 0) * B).det ≠ 0
      rw [wt, hb, Matrix.det_one]
      exact one_ne_zero
  have fees : ∀ᶠ c in here, ∀ γ, (unpack c).fee 1 γ ≠ 0 := by
    refine eventually_all.mpr fun γ => ⟨_, _, ink_fee 1 γ, ⟨p.pack, ?_⟩, fun _ h => h⟩
    change (mat 1 x z γ * T γ).det ≠ 0
    rw [ht, Matrix.det_one]; exact one_ne_zero
  filter_upwards [fees, tol] with c mf bt
  refine ⟨fun i γ => Deck.shows _ _ _ γ i, ?_, ?_, _, via_mul bt⟩
  · intro γ
    rw [Voice.m, ← mat_one]
    exact (unpack c).momentum 1 0 γ (mf γ)
  · intro γ
    rw [Voice.m, ← mat_one]
    exact ⟨_, via_mul (mf γ)⟩

def tracePair (p : d.Deck .square ℝ) (i : d.Point × Fin 2) := ![p.x, p.z] i.2 i.1

theorem pair (P : d.OpenTest) (h : P ≠ 0) :
    ∀ᶠ c in here, MvPolynomial.eval (tracePair (unpack c)) P ≠ 0 := by
  rw [Ne, MvPolynomial.funext_iff] at h
  obtain ⟨v, hv⟩ := not_forall.mp h
  let p := { (0 : d.Deck .square ℝ) with x i := v (i, 0), z i := v (i, 1) }
  apply Generic.avoid
    (Writes.polynomial (P := .white) (k := 1)
      (x := fun w => tracePair (unpack w.2)) P le_rfl (by
        rintro ⟨i, j⟩; fin_cases j <;> exact .coord _)) p.pack one_ne_zero
  have e : tracePair p = v := by funext ⟨i, j⟩; fin_cases j <;> rfl
  change MvPolynomial.eval (tracePair p) P ≠ 0
  simpa [e] using hv

private theorem head (f : d.Leg .square → ℝ) : Shows .head f :=
  fun _ h => False.elim (h trivial)

variable (e : d.Edge .square)

private theorem unsafe_leg (p) : d.hit e p ∉ (Mask.edge e).safe :=
  fun h => h e rfl (d.on_hit ..)

/-- Extend a stripe payment. Input targets on *all* edges to
accommodate even an erased stripe. -/
private theorem extend {x z} (t : Ticket (.edge e) x z)
    (v : d.Part × Fin 3 → ℝ)
    (loc : ∀ p, x (d.hit e p) = v (p, 0) ∧ z (d.hit e p) = v (p, 1))
    (y : Fin 4 → d.Box .square → ℝ)
    (bal : ∀ j, d.Balanced (y j ∘ .inl))
    (f : d.Part → ℝ)
    (pay : d.stripeMat v *ᵥ f = fun j => y j (.inl e)) :
    ∃ w, (∀ (a : d.Seat .square) j, (mat 1 x z .head *ᵥ w) (.inl (a, j)) =
      y j (.inl a.val)) ∧ ∀ p, w (d.hit e p) = f p := by
  let u := f ∘ d.part (k := .square)
  let payU j i := note 1 (x i) (z i) j * u i
  let cost j b := y j b - tab b (payU j)
  have ok j : Valid (.edge e) ⊤ (cost j) := by
    refine ⟨fun _ => trivial, ?_, ?_⟩
    · intro a
      have h := bal j a
      simp only [cost, Function.comp_apply, tab_edge (payU j), sum_sub_distrib] at h ⊢
      rw [h, d.balanced_bill (payU j) a]
    · intro b hb
      rw [show b = e from hb]
      dsimp only [cost]; have h := congrFun pay j
      rw [sub_eq_zero, ← h, tab_edge]
      apply sum_congr rfl; intro p _
      simp [stripeMat, Dim.pitch, payU, note, loc, u, d.part_hit]
  obtain ⟨r, -, sub, hr⟩ := t.moment 1 .head cost ok
  refine ⟨r + u, ?_, ?_⟩
  · intro a j
    change (spanMat 1 x z _ *ᵥ _) (.inl a, j) = _
    rw [Matrix.mulVec_add, Pi.add_apply,
      span_apply _ _ _ _ (head r), span_apply _ _ _ _ (head u), hr]
    exact sub_add_cancel ..
  · intro p
    have h : r (d.hit e p) = 0 := by
      by_contra nz
      exact unsafe_leg e p (sub nz).2
    simp [h, u, d.part_hit]

lemma page_val (s) (p : d.Deck .square ℝ) :
    (page 1 s).h ((), p.pack) = p.bill 1 s := rfl

theorem edge [Lace] (wide : d.Wide) (P : d.StripeTest) (hp : d.Plausible P) :
    ∀ᶠ c in here, MvPolynomial.eval ((song (unpack c)).edge e) P ≠ 0 := by
  obtain ⟨v, hv, ⟨T, hT⟩, nz⟩ := hp
  obtain ⟨x, z, ⟨t⟩, fix⟩ := issue wide (.edge e) nofun ∅ (by simp)
    (fun i => v (d.part i, 0)) (fun i => v (d.part i, 1))
  have loc p : x (d.hit e p) = v (p, 0) ∧ z (d.hit e p) = v (p, 1) := by
    simpa [d.part_hit] using (fix (d.hit e p)).resolve_right (fun h => unsafe_leg _ _ h.1)
  have sur (y) : ∃ w, mat 1 x z .head *ᵥ w = y := by
    let q j a := Row.join y (a, j)
    let r j := cashOut (q j)
    let f j := r j (.inl e)
    obtain ⟨w, hw, -⟩ := extend e t v loc r (fun _ => cashOut_bal _) (T *ᵥ f)
      (by rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec])
    refine ⟨w, funext ?_⟩
    rintro (⟨a, j⟩|⟨_, _⟩)
    · exact (hw a j).trans (cashOut_stop (q j) (.inl a))
    contradiction
  obtain ⟨B, hB⟩ := Dim.right sur
  obtain ⟨w, hw, on⟩ := extend e t v loc (fun _ _ => 0) (fun _ _ => rfl) _ hv
  let p := { (0 : d.Deck .square ℝ) with x, z, t _ := B, f _ := w }
  apply Generic.avoid
    (Writes.polynomial (P := page 1 {.head}) (k := d.dW .square)
      (x := fun w => (song (unpack w.2)).edge e) P le_rfl (by
        have le : 1 ≤ d.dW .square := by unfold Dim.dW; omega
        rintro ⟨i, j⟩; fin_cases j
        · exact (Writes.coord _).mono le
        · exact (Writes.coord _).mono le
        · exact write_wt 1 _ (given 0) .head (by simp) _))
    p.pack
  · rw [page_val]
    apply ne_zero_of_eq_one
    apply Deck.free
    intro γ h; rw [mem_singleton.mp h]; exact hB
  · have eq : p.wt 1 0 .head = w := p.fixed _ _ _ (head _) (by
      funext r; rcases r with ⟨_, _⟩|⟨_, _⟩; exact hw ..; contradiction)
    change MvPolynomial.eval ((song p).edge e) P ≠ 0
    have trace : (song p).edge e = v := by
      funext ⟨i, j⟩; fin_cases j
      · exact (loc i).1
      · exact (loc i).2
      · exact (congrFun eq _).trans (on i)
    rwa [trace]

/-! ## Disjoint union -/

private abbrev lane (f : d.Lane) := Panel.cloth (k := .loom) f

private lemma cover (a : d.Seat .loom) : ∃ f : d.Lane, a ∈ Set.range (lane f).seat :=
  ⟨a.val.1, (lane _).seat_image ⟨a.val.2, rfl⟩⟩

private lemma rows {u v : d.Row .loom → ℝ}
    (h : ∀ f : d.Lane, ∀ i, u ((lane f).row i) = v ((lane f).row i)) : u = v := by
  apply funext
  rintro (⟨a, j⟩|⟨_, _⟩)
  · obtain ⟨f, a, rfl⟩ := cover a
    exact h f (.inl (a, j))
  contradiction

private lemma mat_lane (v : d.Lane → d.Voice .square ℝ) γ u f i :
    ((Voice.loom v).m γ *ᵥ u) ((lane f).row i) =
    ((v f).m γ *ᵥ (u ∘ (lane f).leg)) i := by
  simp only [Voice.m, ← mat_one]; exact (lane f).mat_in ..

theorem joint (v : d.Lane → d.Voice .square ℝ) (hv : ∀ f, (v f).Hum) :
    (Voice.loom v).Hum := by
  refine ⟨fun i => (hv i.1).visible i.2, ?_, ?_, ?_⟩
  · intro γ; refine rows (fun f i => ?_)
    rw [mat_lane]; exact congrFun ((hv f).momentum γ) i
  · intro γ; choose M hm using fun f => (hv f).full γ
    apply Dim.right; intro y
    let z f := y ∘ (lane f).row
    refine ⟨fun i => (M i.1 *ᵥ z i.1) i.2, rows (fun f i => ?_)⟩
    rw [mat_lane]
    change (_ *ᵥ (M f *ᵥ z f)) i = _
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]; rfl
  · choose M hm using fun f => (hv f).joint
    apply Dim.right; intro y
    let z f := y ∘ (lane f).beat
    let w (i : d.Leg .loom) := (M i.1 *ᵥ z i.1) i.2
    refine ⟨w, ?_⟩
    funext ⟨⟨a, γ⟩, j⟩
    obtain ⟨f, a, rfl⟩ := cover a
    refine Eq.trans ((lane f).band_in (Voice.loom v).x (Voice.loom v).w w ((a, γ), j)) ?_
    change ((v f).chords *ᵥ (M f *ᵥ z f)) _ = _
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]; rfl

theorem result [Lace] : Onion where
  joint _ := joint
  filler d wide S T := by
    have op : ∀ᶠ c in Generic.keep (d.Handle .square) ℝ, ∀ P ∈ S, P ≠ 0 →
        MvPolynomial.eval (tracePair (unpack c)) P ≠ 0 :=
      (eventually_all_finite S.finite_toSet).mpr fun P _ => eventually_all.mpr (pair P)
    have stripes : ∀ᶠ c in Generic.keep (d.Handle .square) ℝ, ∀ e, ∀ P ∈ T e,
        d.Plausible P → MvPolynomial.eval ((song (unpack c)).edge e) P ≠ 0 :=
      eventually_all.mpr fun e => (eventually_all_finite (T e).finite_toSet).mpr fun P _ =>
        eventually_all.mpr (edge e wide P)
    obtain ⟨c, h⟩ := ((hum wide).and (op.and stripes)).exists
    exact ⟨_, h⟩

end Play
end Fairground
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.Fairground.Play.result

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
