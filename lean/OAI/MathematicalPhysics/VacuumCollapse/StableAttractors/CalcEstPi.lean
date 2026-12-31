module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-! # Power estimates for products, coordinates and vectors

Optional import for `est`, including low-priority lambda and evaluation
patterns for Pi types (finite standard index). -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Est

variable {E F : ℋ (Type*)} {ι : Type*} [Fintype ι] {n : ℕ}

namespace Gauge.Dom

variable {G : Gauge} {a b : ℋ ℝ}

section
variable [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], SeminormedAddCommGroup F]

@[est 10] theorem coord {f : ℋ (ι → E)} (h : G.Dom f a) (i : ℋ ι) : G.Dom (f i) a :=
  h.mono_left (Ev.all (norm_le_pi_norm _ _))

@[est] theorem fst {p : ℋ (E × F)} (h : G.Dom p a) : G.Dom p.1 a :=
  h.mono_left (Ev.all (le_max_left ..))

@[est] theorem snd {p : ℋ (E × F)} (h : G.Dom p a) : G.Dom p.2 a :=
  h.mono_left (Ev.all (le_max_right ..))

@[est] theorem prodMk_max {x : ℋ E} {y : ℋ F} (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (x, y) (|a| ⊔ |b|) :=
  of_norm ((hx.mono_sup_left _).norm.max (hy.mono_sup_right _).norm)

/-- Pi estimate with possibly varying codomain. For the fixed-type
variant see also `Gauge.Dom.pi` (SymAlgebra). -/
theorem tuple {f : ℋ (ι → E)} (h : ∀ i, G.Dom (f i) a) : G.Dom f a := by
  apply (sum Finset.univ (fun i _ => (h i).norm)).mono_left
  evt []
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Finset.single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_abs_self _)

@[est 20] theorem mkPi {f : ι → ℋ E} (h : ∀ i, G.Dom (f i) a) :
    G.Dom (fun i => f i) a :=
  tuple h

theorem vecCons {x : ℋ E} {y : ℋ (Fin n → E)} (hx : G.Dom x a) (hy : G.Dom y a) :
    G.Dom (Matrix.vecCons x y) a := by
  refine tuple fun i => ?_
  induction i using Fin.cases with
  | zero => simpa using hx
  | succ j => simpa using hy.coord j

@[est] theorem vecCons_max {x : ℋ E} {y : ℋ (Fin n → E)} (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (Matrix.vecCons x y) (|a| ⊔ |b|) :=
  (hx.mono_sup_left _).vecCons (hy.mono_sup_right _)

@[est 1010] theorem singleton {x : ℋ E} (hx : G.Dom x a) : G.Dom ![x] a :=
  hx.vecCons (tuple (fun i => Fin.elim0 i))

end

@[est] theorem dot [∀ [Cur], NonUnitalSeminormedRing E] {x y : ℋ (ι → E)}
    (hx : G.Dom x a) (hy : G.Dom y b) : G.Dom (x ⬝ᵥ y) (a * b) :=
  sum _ (fun i _ => (hx.coord i).mul (hy.coord i))

@[est] theorem tail {x : ℋ (X (n + 1))} (h : G.Dom x a) : G.Dom (X.tail x) a :=
  tuple (fun i => h.coord i.succ)

theorem cons {t : ℋ ℝ} {x : ℋ (X n)} (ht : G.Dom t a) (hx : G.Dom x a) :
    G.Dom (X.cons t x) a :=
  ht.vecCons hx

@[est] theorem cons_max {t : ℋ ℝ} {x : ℋ (X n)} (ht : G.Dom t a) (hx : G.Dom x b) :
    G.Dom (X.cons t x) (|a| ⊔ |b|) :=
  (ht.mono_sup_left _).cons (hx.mono_sup_right _)

theorem of_len {x : ℋ (ι → ℝ)} (h : G.Dom (len x) a) : G.Dom x a :=
  h.mono_left (Ev.all ((norm_le_len _).trans (le_abs_self _)))

@[est] theorem len {x : ℋ (ι → ℝ)} (h : G.Dom x a) : G.Dom (len x) a := by
  apply (h.norm.const_mul √(Fintype.card ι)).mono_left
  evt []
  rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)]
  exact (len_le _).trans (le_abs_self _)

end Gauge.Dom

namespace Scale

variable {K : Scale} {a b : ℝ}

namespace Bd

section
variable [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], SeminormedAddCommGroup F]

@[est 10] theorem coord {f : ℋ (ι → E)} (h : K.Bd a f) (i : ℋ ι) : K.Bd a (f i) :=
  of_dom (h.dom.coord i)

@[est] theorem fst {p : ℋ (E × F)} (h : K.Bd a p) : K.Bd a p.1 := of_dom h.dom.fst
@[est] theorem snd {p : ℋ (E × F)} (h : K.Bd a p) : K.Bd a p.2 := of_dom h.dom.snd

theorem prodMk {x : ℋ E} {y : ℋ F} (hx : K.Bd a x) (hy : K.Bd a y) : K.Bd a (x, y) :=
  fun b hb => (hx b hb).and (hy b hb) |>.mono (fun e => max_le e.1 e.2)

@[est] theorem prodMk_max {x : ℋ E} {y : ℋ F} (hx : K.Bd a x) (hy : K.Bd b y) :
    K.Bd (max a b) (x, y) :=
  (hx.mono (le_max_left ..)).prodMk (hy.mono (le_max_right ..))

theorem pi {f : ℋ (ι → E)} (h : ∀ i, K.Bd a (f i)) : K.Bd a f :=
  of_dom (.tuple (fun i => (h i).dom))

@[est 20] theorem mkPi {f : ι → ℋ E} (h : ∀ i, K.Bd a (f i)) :
    K.Bd a (fun i => f i) :=
  pi h

theorem vecCons {x : ℋ E} {y : ℋ (Fin n → E)} (hx : K.Bd a x) (hy : K.Bd a y) :
    K.Bd a (Matrix.vecCons x y) :=
  of_dom (hx.dom.vecCons hy.dom)

@[est] theorem vecCons_max {x : ℋ E} {y : ℋ (Fin n → E)} (hx : K.Bd a x) (hy : K.Bd b y) :
    K.Bd (max a b) (Matrix.vecCons x y) :=
  (hx.mono (le_max_left ..)).vecCons (hy.mono (le_max_right ..))

@[est 1010] theorem singleton {x : ℋ E} (hx : K.Bd a x) : K.Bd a ![x] :=
  of_dom hx.dom.singleton

end

@[est] theorem dot [∀ [Cur], NonUnitalSeminormedRing E] {x y : ℋ (ι → E)}
    (hx : K.Bd a x) (hy : K.Bd b y) : K.Bd (a + b) (x ⬝ᵥ y) :=
  of_dom ((hx.dom.dot hy.dom).congr_right (Ev.all (Real.rpow_add K.pos ..).symm))

@[est] theorem tail {x : ℋ (X (n + 1))} (h : K.Bd a x) : K.Bd a (X.tail x) :=
  of_dom h.dom.tail

theorem cons {t : ℋ ℝ} {x : ℋ (X n)} (ht : K.Bd a t) (hx : K.Bd a x) :
    K.Bd a (X.cons t x) :=
  of_dom (ht.dom.cons hx.dom)

@[est] theorem cons_max {t : ℋ ℝ} {x : ℋ (X n)} (ht : K.Bd a t) (hx : K.Bd b x) :
    K.Bd (max a b) (X.cons t x) :=
  ht.vecCons_max hx

theorem of_len {x : ℋ (ι → ℝ)} (h : K.Bd a (len x)) : K.Bd a x :=
  of_dom h.dom.of_len

@[est] theorem len {x : ℋ (ι → ℝ)} (h : K.Bd a x) : K.Bd a (len x) :=
  of_dom h.dom.len

end Bd

theorem Lo.of_len {x : ℋ (ι → ℝ)} (h : K.Lo a (len x)) : K.Lo a x :=
  Lo.of_dom (h.dom.trans Gauge.Dom.self_norm.len.norm)

@[est] theorem Lo.len {x : ℋ (ι → ℝ)} (h : K.Lo a x) : K.Lo a (len x) :=
  h.mono_left (Ev.all ((norm_le_len _).trans (le_abs_self _)))

theorem Mag.of_len {x : ℋ (ι → ℝ)} (h : K.Mag a (len x)) : K.Mag a x :=
  ⟨h.bd.of_len, h.lo.of_len⟩

theorem Mag.len {x : ℋ (ι → ℝ)} (h : K.Mag a x) : K.Mag a (len x) :=
  ⟨h.bd.len, h.lo.len⟩

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
