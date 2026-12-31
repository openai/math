module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBoxDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Circular families on a common noise space

The real noise labels are `Ω`. For a family of complex fields `f a`, we use
the real fields with coefficients `2 Re(f a)`. A quarter-turn permutation
of labels witnesses circular covariance; disjoint label subsets witness
independence of the different launches.

This organizes V.D2 (allocation) and V.D3 (pair contributions).
We also construct white launch tags (co-isometries onto a prescribed finite
box). We can reserve an arbitrary label subset of sufficient cardinality
and stay inside that subset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section
noncomputable section

open Micro
open scoped ComplexConjugate

variable {Ω I J E F : Type}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

@[expose] section

structure Dye (Ω : Type) where
  /-- Labels used. -/
  labels : Set Ω
  /-- Quarter-turn. -/
  rot : Equiv.Perm Ω

instance : Inhabited (Dye Ω) := ⟨⟨∅, 1⟩⟩

/-- A family uses the given dye. -/
structure Hue (d : Dye Ω) (x : Ω → E) : Prop where
  off (a) : a ∉ d.labels → x a = 0
  turn (a) : x (d.rot a) = Complex.I • x a

def HueOp (d : Dye Ω) (T : Op Ω I) : Prop :=
  Hue d (T <| unit ·)

/-- White launch tags. -/
structure Tag (d : Dye Ω) (s : Set I) (T : Op Ω I) : Prop where
  hue : HueOp d T
  out : OutSupp s T
  white : T ∘ₗ adj T = projOp s

end

namespace Hue
variable {d d' : Dye Ω} {x y : Ω → E}

theorem zero : Hue d (0 : Ω → E) := ⟨fun _ _ => rfl, fun _ => (smul_zero _).symm⟩

theorem add (hx : Hue d x) (hy : Hue d y) : Hue d (x + y) where
  off _ ha := by rw [Pi.add_apply, hx.off _ ha, hy.off _ ha, add_zero]
  turn _ := by rw [Pi.add_apply, Pi.add_apply, hx.turn, hy.turn, smul_add]

theorem neg (hx : Hue d x) : Hue d (-x) where
  off _ ha := by rw [Pi.neg_apply, hx.off _ ha, neg_zero]
  turn _ := by rw [Pi.neg_apply, Pi.neg_apply, hx.turn, smul_neg]

theorem sub (hx : Hue d x) (hy : Hue d y) : Hue d (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem map (hx : Hue d x) (L : E →ₗ[ℂ] F) : Hue d (fun a => L (x a)) where
  off _ ha := by rw [hx.off _ ha, map_zero]
  turn _ := by rw [hx.turn, map_smul]

theorem smul (hx : Hue d x) (c : ℂ) : Hue d (c • x) :=
  hx.map (c • LinearMap.id)

theorem sum {s : Finset I} {f : I → Ω → E} (h : ∀ i ∈ s, Hue d (f i)) :
    Hue d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Hue.add) Hue.zero h

theorem disjoint (hx : Hue d x) {z : Ω → F} (hz : Hue d' z)
    (hd : Disjoint d.labels d'.labels) (a) :
    x a = 0 ∨ z a = 0 := by
  by_cases h : a ∈ d.labels
  · exact Or.inr (hz.off _ <| Set.disjoint_left.mp hd h)
  · exact Or.inl (hx.off _ h)

variable {f : Ω → I → E}

theorem eval (hf : Hue d f) (i) : Hue d (fun a => f a i) :=
  hf.map (LinearMap.proj i)

theorem pi (hf : ∀ i, Hue d (fun a => f a i)) : Hue d f where
  off _ ha := funext fun i => (hf i).off _ ha
  turn _ := funext fun i => (hf i).turn _

-- Circular covariance

variable [Fintype Ω] {p q : Ω → ℂ}

theorem sum_mul (hp : Hue d p) (hq : Hue d q) :
    ∑ a, p a * q a = 0 := by
  apply neg_eq_self.mp
  calc
    -(∑ a, p a * q a) = ∑ a, -(p a * q a) := by rw [Finset.sum_neg_distrib]
    _ = ∑ a, p (d.rot a) * q (d.rot a) := Finset.sum_congr rfl fun a _ => by
      rw [hp.turn, hq.turn, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm Complex.I,
        Complex.I_mul_I, neg_one_mul]
    _ = _ := Equiv.sum_comp d.rot (fun a => p a * q a)

theorem sum_real (hp : Hue d p) (hq : Hue d q) :
    ∑ a, (2 * (p a).re) * (2 * (q a).re) = 2 * (∑ a, p a * conj (q a)).re := by
  calc
    _ = ∑ a, (2 * (p a * conj (q a)).re + 2 * (p a * q a).re) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, hp.sum_mul hq,
        Complex.zero_re, mul_zero, add_zero]

end Hue

namespace HueOp

variable {d d' : Dye Ω} {T U : Op Ω I}

theorem cols (h : HueOp d T) : Hue d (T <| unit ·) := h

theorem zero : HueOp d (0 : Op Ω I) := Hue.zero

theorem add (hT : HueOp d T) (hU : HueOp d U) : HueOp d (T + U) :=
  hT.cols.add hU.cols

theorem neg (hT : HueOp d T) : HueOp d (-T) := hT.cols.neg

theorem sub (hT : HueOp d T) (hU : HueOp d U) : HueOp d (T - U) :=
  hT.cols.sub hU.cols

theorem smul (hT : HueOp d T) (c : ℂ) : HueOp d (c • T) := hT.cols.smul c

theorem comp (hT : HueOp d T) (L : Op I J) : HueOp d (L ∘ₗ T) :=
  hT.cols.map L

theorem row (hT : HueOp d T) (i) : Hue d (mat T i) :=
  hT.cols.eval i

theorem of_row (h : ∀ i, Hue d (mat T i)) : HueOp d T :=
  Hue.pi h

theorem functional {A : Type} {S : A → Op Ω I} (hS : ∀ t, HueOp d (S t))
    (L : Arr A →ₗ[ℂ] ℂ) : HueOp d (opFunctional L S) := by
  have h : Hue d (fun a t => S t (unit a)) := Hue.pi fun t => hS t
  exact h.map (arrFunctional L)

end HueOp

/-! ## Weighted tags

A common finite stencil on each output coordinate in the target
set. White as soon as each stencil has weight vector of norm one
and they have disjoint labels. For the quarter-turn we require an
action on stencil positions.

The quarter-turn stencil proper uses four equal-length channels.
The more general version allows varying the weights continuously.
-/

namespace Stencil

variable {K : Type} {s : Set I}

open Classical in
/-- Apply a common stencil to disjoint blocks of labels indexed by the
target set. -/
def paint [Fintype K] (w : K → ℂ) (e : (s × K) ↪ Ω) : Op Ω I :=
  LinearMap.pi fun i =>
    if h : i ∈ s then ∑ k, w k • LinearMap.proj (e (⟨i,h⟩,k)) else 0

/-- Corresponding labels and rotations. -/
def dye (r : Equiv.Perm K) (e : (s × K) ↪ Ω) : Dye Ω :=
  let rot : Equiv.Perm (s × K) := Equiv.prodCongr (Equiv.refl s) r
  ⟨Set.range e, rot.viaEmbedding e⟩

theorem labels (r : Equiv.Perm K) (e : (s × K) ↪ Ω) :
    (dye r e).labels = Set.range e := by unfold dye; simp

variable [Fintype K] (w : K → ℂ) (e : (s × K) ↪ Ω)

theorem paint_apply (x) (i : s) :
    paint w e x i = ∑ k, w k * x (e (i,k)) := by
  simp [paint, i.property, LinearMap.sum_apply]

theorem paint_notMem (x) {i} (h : i ∉ s) :
    paint w e x i = 0 := by
  simp [paint, h]

private theorem col (i : s) (k) :
    paint w e (unit (e (i,k))) = w k • unit (i : I) := by
  classical
  funext j
  by_cases h : j ∈ s
  · lift j to s using h
    by_cases h : (j : I) = i <;> simp [paint_apply, unit_apply, Prod.mk.injEq, Subtype.ext_iff, h]
  · rw [paint_notMem _ _ _ h, Pi.smul_apply, unit_of_ne, smul_zero]
    rintro rfl
    exact h i.property

private theorem off (a) (h : a ∉ Set.range e) : paint w e (unit a) = 0 := by
  funext i
  by_cases hi : i ∈ s
  · lift i to s using hi
    rw [paint_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [unit_of_ne, mul_zero]
    exact fun hk => h ⟨_, hk⟩
  · exact paint_notMem _ _ _ hi

theorem tag (r : Equiv.Perm K) (hr : ∀ k, w (r k) = Complex.I * w k)
    (hw : ∑ k, w k * conj (w k) = 1) :
    Tag (dye r e) s (paint w e) := by
  refine ⟨⟨off w e, ?_⟩, ?_, ?_⟩
  · intro a
    let rot : Equiv.Perm (s × K) := Equiv.prodCongr (Equiv.refl s) r
    change paint w e (unit (rot.viaEmbedding e a)) = Complex.I • paint w e (unit a)
    by_cases h : a ∈ Set.range e
    · obtain ⟨⟨i,k⟩,rfl⟩ := h
      rw [Equiv.Perm.viaEmbedding_apply, show rot (i,k) = (i,r k) from rfl,
        col, col, smul_smul, hr]
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h, off _ _ _ h, smul_zero]
  · exact LinearMap.ext fun x => projOp_eq _ (fun _ => paint_notMem _ _ _)
  · refine LinearMap.ext fun x => funext fun i => ?_
    rw [LinearMap.comp_apply]
    by_cases hi : i ∈ s
    · rw [projOp_mem _ hi]
      lift i to s using hi
      simp only [paint_apply, adj_apply, col, pair_smul_left, pair_unit_left,
        ← mul_assoc, ← Finset.sum_mul, hw, one_mul]
    · rw [projOp_notMem _ hi, paint_notMem _ _ _ hi]

def quarter (k : Fin 4) : ℂ := Complex.I ^ k.val / 2

theorem next (k : Fin 4) : quarter (k+1) = Complex.I * quarter k := by
  fin_cases k <;> norm_num [quarter, pow_succ] <;>
    rw [← mul_div_assoc] <;> simp [neg_div]

theorem white : ∑ k, quarter k * conj (quarter k) = 1 := by
  have q (k : Fin 4) : quarter k * conj (quarter k) = 1/4 := by
    unfold quarter
    rw [map_div₀, map_pow, div_mul_div_comm, ← mul_pow, map_ofNat]
    simp
    norm_num
  simp_rw [q]
  norm_num

end Stencil

open Stencil in
/-- Allocate a mutually independent family of white tags in a specified
label pool. -/
theorem exists_tags (J : Type) [Finite J] {s : Set I} {pool : Set Ω}
    (hs : s.Finite) (ht : pool.Finite)
    (h : Nat.card J * s.ncard * 4 ≤ pool.ncard) :
    ∃ (d : J → Dye Ω) (T : J → Op Ω I),
      (∀ j, Tag (d j) s (T j)) ∧
      (∀ j, (d j).labels ⊆ pool) ∧
      Pairwise (fun j k => Disjoint (d j).labels (d k).labels) := by

  classical
  let := Fintype.ofFinite J
  let := hs.fintype
  let := ht.fintype
  obtain ⟨e⟩ : Nonempty ((J × s × Fin 4) ↪ pool) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    simpa only [← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ← mul_assoc] using h
  let f (j) : (s × Fin 4) ↪ Ω :=
    ⟨fun p => (e (j,p)).val, fun _ _ hp => congrArg Prod.snd (e.injective (Subtype.ext hp))⟩
  refine ⟨_, _, fun j => tag quarter (f j) (Equiv.addRight 1) next white,
    fun j => ?_, fun j k hjk => ?_⟩
  · rw [labels]
    rintro _ ⟨p,rfl⟩
    exact (e (j,p)).property
  · simp only [labels, Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    exact hjk <| congrArg Prod.fst <| e.injective <| Subtype.ext hq.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
