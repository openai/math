module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Commute

/-!
# The algebra of marker operations

Rewrite/Taylor operations on a polynomial marker. These occur both over algebraic
points globally (as shifting operators of rectangles), and over Cp locally on
finite windows over p (as actual endomorphisms). Here we collect the identities,
formal consequences, etc. in an abstract ring, with no mention of either realization
or even any module/action.

Convention: in a product `f * g`, *g* is applied first.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker

/-- Operators in a ring `S`:
* `proj u I`: Frequency projection. Total, implicitly clipped to aperture.
* `repl u c I`: Rewrite at *c* to *I* (project onto the frequencies in *I*,
  along the kernel of the jet at *c* through depth the length of *I*).
  Specified assuming `I ≤ u.span` and either `I.fst = 0` or *c* is a unit.

Globally, centers in Qbar, units are the nonzero centers.
Locally, centers in Cp, units are those of norm one. For convenience, nonintegral
centers are allowed but treated as 0.
-/
@[ext]
structure Ops (K : Type*) (S : Type*) where
  proj : Ori → NonemptyInterval ℝ → S
  repl : Ori → K → NonemptyInterval ℝ → S

variable {K S T : Type*}

namespace Ops

/-- Initial Taylor section (total; depth is clipped). -/
def tay (O : Ops K S) (u : Ori) (c : K) (d : ℝ) : S := O.repl u c (u.head d)

def map (O : Ops K S) (f : S → T) : Ops K T where
  proj u I := f (O.proj u I)
  repl u c I := f (O.repl u c I)

variable [Zero K] [Inv K] [Ring S]

structure Laws (O : Ops K S) (Unit : K → Prop) : Prop where
  proj_eq (u I) :
    O.proj u I = O.tay u 0 I.snd - O.tay u 0 I.fst
  proj_span (u) : O.proj u u.span = 1
  proj_flip (u I) : O.proj u.flip (u.flipI I) = O.proj u I
  tay_zero (u d) : O.tay u 0 d = O.proj u (u.head d)
  tay_absorb (u c) {d e} (h : d ≤ e) :
    O.tay u c d * O.tay u c e = O.tay u c d
  /-- Range of a rewrite is *exactly* the given interval (rewrite fixes that range). -/
  proj_repl {u c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ Unit c) :
    O.proj u I * O.repl u c I = O.repl u c I
  repl_proj {u c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ Unit c) :
    O.repl u c I * O.proj u I = O.proj u I
  /-- Its kernel depends only on the length. -/
  repl_tay {u c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ Unit c) :
    O.repl u c I * O.tay u c I.length = O.repl u c I
  tay_repl {u c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ Unit c) :
    O.tay u c I.length * O.repl u c I = O.tay u c I.length
  repl_flip {u c I} (h : I ≤ u.span) (hc : Unit c) :
    O.repl u.flip c⁻¹ (u.flipI I) = O.repl u c I
  tay_absorb' (u c) {d e} (h : d ≤ e) :
    O.tay u c e * O.tay u c d = O.tay u c d
  repl_comm {u v} (h : u.marker ≠ v.marker) (c c' I J) :
    Commute (O.repl u c I) (O.repl v c' J)

end Ops

/-- Data for a table on a marker. `order` is the *normalized* order (exponent divided
by the scale). The depths at 0 and infinity cutting out `band` are implicit. -/
@[ext]
structure Palette (K : Type*) (ι : Type*) where
  band : NonemptyInterval ℝ
  center : ι → K
  order : ι → ℝ

variable {ι : Type*}

/-- Validity for global use. Locally one additionally needs integrality,
distinctness modulo the maximal ideal, and invertibility if band is not initial. -/
structure Palette.Valid [Zero K] [Fintype ι] (P : Palette K ι) (u : Ori) : Prop where
  le_span : P.band ≤ u.span
  inj : Function.Injective P.center
  head_or_nonzero (i) : P.band.fst = 0 ∨ P.center i ≠ 0
  nonneg (i) : 0 ≤ P.order i
  total : ∑ i, P.order i = P.band.length

def Palette.tay (P : Palette K ι) (O : Ops K S) (u : Ori) (i : ι) : S :=
  O.tay u (P.center i) (P.order i)

def Palette.proj (P : Palette K ι) (O : Ops K S) (u : Ori) : S :=
  O.proj u P.band

/-- Hermite projection identities, e.g. in any left module `M` over `S`,
for `x : ι → M`, `y = ∑ i, e i • x i` is characterized by living in frequencies
`P.band` and matching all the jets (`y` matches `x i` at center `i`). -/
structure Palette.Interpolates [Fintype ι] [Ring S] (P : Palette K ι)
    (O : Ops K S) (u : Ori) (e : ι → S) : Prop where
  proj_mul (i) : O.proj u P.band * e i = e i
  tay_mul (i) : P.tay O u i * e i = P.tay O u i
  tay_mul_ne {i j} (h : i ≠ j) : P.tay O u i * e j = 0
  mul_tay (i) : e i * P.tay O u i = e i
  sum_mul_proj : (∑ i, e i) * O.proj u P.band = O.proj u P.band

namespace Ops.Laws

variable [Zero K] [Inv K] [Ring S] {Unit : K → Prop} {O : Ops K S}
variable (H : O.Laws Unit) (u : Ori)
include H

theorem proj_zero {I : NonemptyInterval ℝ} (h : I.length = 0) : O.proj u I = 0 := by
  rw [H.proj_eq, sub_eq_zero.mp h, sub_self]

theorem proj_add {I J} (h : I.snd = J.fst) :
    O.proj u I + O.proj u J = O.proj u (I ⊔ J) := by
  have h₁ : I.fst ≤ J.fst := h ▸ I.fst_le_snd
  have h₂ : I.snd ≤ J.snd := h ▸ J.fst_le_snd
  rw [H.proj_eq, H.proj_eq u J, H.proj_eq, NonemptyInterval.fst_sup, NonemptyInterval.snd_sup,
    inf_eq_left.mpr h₁, sup_eq_right.mpr h₂, h, add_comm, sub_add_sub_cancel]

theorem tay_mul (c : K) (d e) :
    O.tay u c d * O.tay u c e = O.tay u c (min d e) := by
  rcases le_total d e with h|h
  · rw [H.tay_absorb _ _ h, min_eq_left h]
  · rw [H.tay_absorb' _ _ h, min_eq_right h]

theorem tay_comm (c : K) (d e) : Commute (O.tay u c d) (O.tay u c e) := by
  unfold Commute SemiconjBy
  rw [H.tay_mul, H.tay_mul, min_comm]

theorem proj_comm (I J) : Commute (O.proj u I) (O.proj u J) := by
  rw [H.proj_eq, H.proj_eq]
  apply Commute.sub_left <;> apply Commute.sub_right <;> apply H.tay_comm

theorem proj_mul_inter {I J A : NonemptyInterval ℝ}
    (h₁ : A.fst = max I.fst J.fst) (h₂ : A.snd = min I.snd J.snd) :
    O.proj u I * O.proj u J = O.proj u A := by
  have h : max I.fst J.fst ≤ min I.snd J.snd := by
    rw [← h₁, ← h₂]; exact A.fst_le_snd
  have h₃ := le_trans (le_max_right I.fst J.fst) (h.trans (min_le_left ..))
  have h₄ := le_trans (le_max_left I.fst J.fst) (h.trans (min_le_right ..))
  rw [H.proj_eq, H.proj_eq, H.proj_eq, sub_mul, mul_sub, mul_sub, H.tay_mul, H.tay_mul,
    H.tay_mul, H.tay_mul, min_eq_right h₃, min_eq_left h₄, h₁, h₂]
  rcases le_total I.fst J.fst with a|a
  · rw [min_eq_left a, max_eq_right a, sub_self, sub_zero]
  · rw [min_eq_right a, max_eq_left a, sub_sub_sub_cancel_right]

theorem proj_absorb {I J} (h : I ≤ J) :
    O.proj u J * O.proj u I = O.proj u I :=
  H.proj_mul_inter _ (max_eq_right h.1).symm (min_eq_right h.2).symm

theorem proj_absorb' {I J} (h : I ≤ J) :
    O.proj u I * O.proj u J = O.proj u I := by
  rw [(H.proj_comm _ _ _).eq, H.proj_absorb _ h]

theorem proj_mul_zero {I J : NonemptyInterval ℝ} (h : I.snd ≤ J.fst) :
    O.proj u I * O.proj u J = 0 := by
  have h' := I.fst_le_snd.trans h
  rw [H.proj_eq, H.proj_eq, sub_mul, mul_sub, mul_sub, H.tay_absorb _ _ (h.trans J.fst_le_snd),
    H.tay_absorb _ _ h, H.tay_absorb _ _ (h'.trans J.fst_le_snd), H.tay_absorb _ _ h',
    sub_self, sub_self, sub_self]

theorem proj_mul_zero' {I J : NonemptyInterval ℝ} (h : J.snd ≤ I.fst) :
    O.proj u I * O.proj u J = 0 := by
  rw [(H.proj_comm _ _ _).eq, H.proj_mul_zero _ h]

theorem proj_tay (c d) : O.proj u (u.head d) * O.tay u c d = O.tay u c d :=
  H.proj_repl (u.head_le d) (.inl rfl)

theorem tay_proj (c d) : O.tay u c d * O.proj u (u.head d) = O.proj u (u.head d) :=
  H.repl_proj (u.head_le d) (.inl rfl)

theorem repl_absorb {c I J} (hI : I ≤ u.span) (hJ : J ≤ u.span)
    (hI' : I.fst = 0 ∨ Unit c) (hJ' : J.fst = 0 ∨ Unit c) (h : I.length ≤ J.length) :
    O.repl u c I * O.repl u c J = O.repl u c I := by
  rw [← H.repl_tay hI hI']
  nth_rw 1 [← H.tay_absorb u c h]
  rw [mul_assoc, mul_assoc, H.tay_repl hJ hJ', H.tay_absorb u c h]

theorem tay_tay_flip {c} (hc : Unit c) (d) :
    O.tay u c d * O.tay u.flip c⁻¹ d = O.tay u c d := by
  let I := u.flipI (u.head d)
  have h : I ≤ u.span := (u.flipI_le _).mpr (u.head_le _)
  have e := H.repl_flip h hc
  have e' : u.flipI I = u.flip.head d := u.flipI_flipI _
  rw [e'] at e
  unfold Ops.tay
  rw [e]
  exact H.repl_absorb _ (u.head_le d) h (.inr hc) (.inr hc) (by rw [show I.length = _ from u.length_flipI _])

variable {u} {v : Ori}

theorem proj_repl_comm (h : u.marker ≠ v.marker) (c I J) :
    Commute (O.proj u I) (O.repl v c J) := by
  rw [H.proj_eq]
  apply Commute.sub_left <;> exact H.repl_comm h ..

theorem proj_proj_comm (h : u.marker ≠ v.marker) (I J) :
    Commute (O.proj u I) (O.proj v J) := by
  rw [H.proj_eq v]
  apply Commute.sub_right <;> exact H.proj_repl_comm h ..

theorem map [Ring T] (f : S →+* T) : (O.map f).Laws Unit where
  proj_eq u I := by simpa using! congrArg f (H.proj_eq u I)
  proj_span u := by simpa using! congrArg f (H.proj_span u)
  proj_flip u I := by simpa using! congrArg f (H.proj_flip u I)
  tay_zero u d := by simpa using! congrArg f (H.tay_zero u d)
  tay_absorb u c {d e} h := by simpa using! congrArg f (H.tay_absorb u c h)
  proj_repl h h' := by simpa using! congrArg f (H.proj_repl h h')
  repl_proj h h' := by simpa using! congrArg f (H.repl_proj h h')
  repl_tay h h' := by simpa using! congrArg f (H.repl_tay h h')
  tay_repl h h' := by simpa using! congrArg f (H.tay_repl h h')
  repl_flip h hc := by simpa using! congrArg f (H.repl_flip h hc)
  tay_absorb' u c {d e} h := by simpa using! congrArg f (H.tay_absorb' u c h)
  repl_comm h c c' I J := by simpa using! congrArg f (H.repl_comm h c c' I J).eq

end Ops.Laws

theorem Palette.Interpolates.map [Fintype ι] [Ring S] [Ring T] {P : Palette K ι} {O : Ops K S}
    {u} {e} (H : P.Interpolates O u e) (f : S →+* T) :
    P.Interpolates (O.map f) u (fun i => f (e i)) where
  proj_mul i := by simpa using! congrArg f (H.proj_mul i)
  tay_mul i := by simpa using! congrArg f (H.tay_mul i)
  tay_mul_ne h := by simpa using! congrArg f (H.tay_mul_ne h)
  mul_tay i := by simpa using! congrArg f (H.mul_tay i)
  sum_mul_proj := by simpa using! congrArg f (H.sum_mul_proj)

namespace Palette.Interpolates

variable [Fintype ι] [Ring S] {P : Palette K ι} {O : Ops K S}
variable {u} {e} (H : P.Interpolates O u e)
include H

theorem reconstruct (x : S) (hx : O.proj u P.band * x = x) :
    ∑ i, e i * (P.tay O u i * x) = x := by
  conv_lhs => arg 2; ext i; rw [← mul_assoc, H.mul_tay]
  rw [← Finset.sum_mul]
  nth_rw 1 [← hx, ← mul_assoc, H.sum_mul_proj, hx]

theorem ext {x y : S} (hx : O.proj u P.band * x = x) (hy : O.proj u P.band * y = y)
    (h : ∀ i, P.tay O u i * x = P.tay O u i * y) : x = y := by
  rw [← H.reconstruct x hx, ← H.reconstruct y hy]
  exact Finset.sum_congr rfl (fun i _ => by rw [h])

theorem commute {f : S} (hp : Commute f (O.proj u P.band)) (ht : ∀ i, Commute f (P.tay O u i))
    (i : ι) : Commute f (e i) := by
  refine H.ext ?_ ?_ fun j => ?_
  · rw [← mul_assoc, ← hp.eq, mul_assoc, H.proj_mul]
  · rw [← mul_assoc, H.proj_mul]
  · rw [← mul_assoc, ← mul_assoc, ← (ht j).eq, mul_assoc]
    by_cases h : j = i
    · subst j; rw [H.tay_mul, (ht i).eq]
    · rw [H.tay_mul_ne h, mul_zero, zero_mul]

end Palette.Interpolates

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
