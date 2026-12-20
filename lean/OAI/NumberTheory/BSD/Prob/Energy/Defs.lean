module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
import OAI.NumberTheory.ShaFiniteness.Flags.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}

/-- Extension of a degree from cuts to flags.

For flags in either of the domains `D.Simple` or `D.Regular`. **Outside** the regular
domain, avoid interpreting the value: the mathematical convention is −∞. -/
def spread (P : F L) : ℝ := ShaFiniteness.spread D.d P

structure Simple (P : F L) : Prop where
  simple : ShaFiniteness.Simple P
  reg (t : ℝ) : D.reg (cut P t)

structure Regular (P : F L) : Prop where
  reg : ∀ᵐ t ∂volume, D.reg (cut P t)
  int : Integrable (layer D.d P)

def obj (P : F L) : ℝ := D.spread P - size P ^ 2 / 2

def Bound (b : ℝ) : Prop := ∀ P, D.Simple P → D.obj P ≤ b

def Finite : Prop := ∃ b : ℝ, D.Bound b

/-- When `D.Finite`, the supremum. Half the second moment of the slope law. -/
def energy : ℝ := sSup (D.obj '' {P | D.Simple P})

def Growth (c : ℝ) : Prop := ∀ P, D.Simple P → D.spread P ≤ c * size P

/-- Global support on the simple domain. -/
def Supports (P : F L) : Prop := ∀ Q, D.Simple Q → D.spread Q ≤ pair P Q

/-- When `D.Finite`, the limit of all maximizing sequences.

When `D.Closed` too, this is an actual optimizer over regular flags. -/
def probe : F L :=
  haveI : Nonempty (F L) := ⟨0⟩
  Classical.epsilon fun P => D.Supports P ∧ size P ^ 2 = 2 * D.energy

structure Maximizer (P : F L) : Prop where
  regular : D.Regular P
  bound : D.Bound (D.obj P)

/-! ## Simple flag API -/

lemma simple_zero : D.Simple 0 :=
  ⟨ShaFiniteness.simple_zero, fun t => by rw [cut_zero]; split; exact D.reg_top; exact D.reg_bot⟩

lemma simple_ind (hx : D.reg x) : D.Simple (indic x) :=
  ⟨ShaFiniteness.simple_ind _, fun t => by
    rw [indic, cut_ind]; split
    · exact D.reg_top
    · split
      · exact hx
      · exact D.reg_bot⟩

@[simp] lemma spread_zero : D.spread 0 = 0 := ShaFiniteness.spread_zero D.d_bot
@[simp] lemma obj_zero : D.obj 0 = 0 := by simp [obj]

lemma spread_ind (x : L) : D.spread (indic x) = D.d x := ShaFiniteness.spread_ind (X := F L) D.d_bot x

lemma spread_anchor (a : ℝ) : D.spread (anchor a) = a * D.d ⊤ :=
  ShaFiniteness.spread_anchor D.d_bot a

lemma spread_dil (P : F L) (hb : 0 ≤ b) : D.spread (dil b P) = b * D.spread P :=
  ShaFiniteness.spread_dil D.d_bot hb P

variable {D}

lemma Simple.regular (h : D.Simple P) : D.Regular P :=
  ⟨.of_forall h.reg, h.simple.integrable_layer D.d_bot⟩

private lemma Simple.to (h : D.Simple P) : SimpleOn {x | D.reg x} P := ⟨h.simple,h.reg⟩

private lemma ofSimpleOn (h : SimpleOn {x | D.reg x} P) : D.Simple P := ⟨h.simple,h.mem⟩

private lemma sublat (D : Degree L) : IsSublattice {x | D.reg x} where
  infClosed := fun _ hx _ => D.reg_inf hx
  supClosed := fun _ hx _ => D.reg_sup hx

lemma Simple.shift (h : D.Simple P) (a : ℝ) : D.Simple (HeckeWeil.AR.shift P a) :=
  ofSimpleOn (h.to.shift a)

lemma Simple.spread_shift (h : D.Simple P) (a : ℝ) :
    D.spread (HeckeWeil.AR.shift P a) = D.spread P + a * D.d ⊤ :=
  h.simple.spread_shift D.d_bot a

lemma simple_anchor (D : Degree L) (a : ℝ) : D.Simple (anchor a) :=
  D.simple_zero.shift a

lemma Simple.dil (h : D.Simple P) (a : ℝ) : D.Simple (dil a P) :=
  ofSimpleOn (h.to.dil a)

lemma Simple.inf (hp : D.Simple P) (hq : D.Simple Q) : D.Simple (P ⊓ Q) :=
  ofSimpleOn (hp.to.inf hq.to (sublat D))

lemma Simple.sup (hp : D.Simple P) (hq : D.Simple Q) : D.Simple (P ⊔ Q) :=
  ofSimpleOn (hp.to.sup hq.to (sublat D))

lemma Simple.cadd (hp : D.Simple P) (hq : D.Simple Q) : D.Simple (cadd P Q) :=
  ofSimpleOn (hp.to.cadd hq.to (sublat D))

lemma Simple.chord (hp : D.Simple P) (hq : D.Simple Q) (t : I) : D.Simple (chord P Q t) :=
  ofSimpleOn (hp.to.chord hq.to (sublat D) t)

lemma Simple.le_spread_cadd (hp : D.Simple P) (hq : D.Simple Q) :
    D.spread P + D.spread Q ≤ D.spread (HeckeWeil.AR.cadd P Q) :=
  hp.to.le_spread_cadd hq.to (sublat D) D.d_bot (fun _ hx _ => D.supermod hx)

lemma Simple.le_spread_chord (hp : D.Simple P) (hq : D.Simple Q) (t : I) :
    (1-(t : ℝ))*D.spread P + t*D.spread Q ≤ D.spread (HeckeWeil.AR.chord P Q t) :=
  hp.to.le_spread_chord hq.to (sublat D) D.d_bot (fun _ hx _ => D.supermod hx) t

/-! ## Energy via supremum -/

lemma Bound.nonneg (h : D.Bound b) : 0 ≤ b := by simpa using h _ D.simple_zero

lemma Bound.finite (h : D.Bound b) : D.Finite := ⟨_,h⟩

lemma Bound.energy_le (h : D.Bound b) : D.energy ≤ b := by
  refine csSup_le ⟨_, mem_image_of_mem _ D.simple_zero⟩ ?_
  rintro _ ⟨P,hp,rfl⟩
  exact h _ hp

lemma Finite.bound (h : D.Finite) : D.Bound D.energy := by
  obtain ⟨b,hb⟩ := h
  refine fun P hp => le_csSup ⟨b, ?_⟩ (mem_image_of_mem _ hp)
  rintro _ ⟨Q,hq,rfl⟩
  exact hb _ hq

lemma Finite.energy_nonneg (h : D.Finite) : 0 ≤ D.energy := h.bound.nonneg

lemma bound_iff : D.Bound b ↔ D.Finite ∧ D.energy ≤ b :=
  ⟨fun h => ⟨h.finite, h.energy_le⟩, fun h _ hp => (h.1.bound _ hp).trans h.2⟩

lemma Finite.exists_seq (h : D.Finite) :
    ∃ P : ℕ → F L, (∀ n, D.Simple (P n)) ∧ Tendsto (fun n => D.obj (P n)) atTop (𝓝 D.energy) := by
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sSup (S := D.obj '' {P | D.Simple P})
    ⟨_, mem_image_of_mem _ D.simple_zero⟩
    ⟨D.energy, by rintro _ ⟨P,hp,rfl⟩; exact h.bound _ hp⟩
  choose P hp he using hs
  exact ⟨P,hp,hu.congr (fun n => (he n).symm)⟩

lemma exists_obj_gt (h : b < D.energy) : ∃ P, D.Simple P ∧ b < D.obj P := by
  by_contra! hh
  exact h.not_ge (Bound.energy_le hh)

/-! ## Growth equivalence -/

lemma Growth.bound (h : D.Growth b) : D.Bound (b^2/2) := by
  intro P hp
  rw [obj]
  linarith [h _ hp, sq_nonneg (b-size P)]

lemma Growth.finite (h : D.Growth b) : D.Finite := h.bound.finite

lemma growth_iff {c : ℝ} (hc : 0 ≤ c) : D.Growth c ↔ D.Bound (c^2/2) := by
  refine ⟨Growth.bound, fun h P hp => ?_⟩
  rcases (size_nonneg P).eq_or_lt with hs|hs
  · rw [size_eq_zero.mp hs.symm]; simp
  by_contra! h₀
  have ht : 0 ≤ D.spread P / size P ^ 2 := div_nonneg (le_trans (by positivity) h₀.le) (by positivity)
  have hb := h _ (hp.dil (D.spread P / size P ^ 2))

  rw [obj, size_dil ht, spread_dil _ _ ht] at hb
  field_simp at hb
  linarith [pow_lt_pow_left₀ h₀ (mul_nonneg hc hs.le) (show 2 ≠ 0 by decide)]

lemma Bound.growth (h : D.Bound b) : D.Growth √(2*b) := by
  rw [growth_iff (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [h.nonneg]),
    show 2*b/2 = b by ring]
  exact h

lemma Finite.growth (h : D.Finite) : D.Growth √(2*D.energy) := h.bound.growth

lemma finite_iff_growth : D.Finite ↔ ∃ c, D.Growth c :=
  ⟨fun h => ⟨_, h.growth⟩, by rintro ⟨_,h⟩; exact h.finite⟩

lemma Supports.growth (h : D.Supports P) : D.Growth (size P) :=
  fun _ hq => (h _ hq).trans (pair_le ..)

lemma Supports.bound (h : D.Supports P) : D.Bound (size P ^ 2 / 2) := h.growth.bound

lemma Supports.finite (h : D.Supports P) : D.Finite := h.bound.finite

lemma Maximizer.finite (h : D.Maximizer P) : D.Finite := h.bound.finite

end OAI.NumberTheory.BSD.Degree
