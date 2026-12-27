module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# High fibers

Vanishing below a given degree of rational relative cohomology
is local on the target. No space hypotheses. Use relative
Mayer–Vietoris plus gluing Betti classes in directed covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Topology Topology Function

namespace BSD.Plate

namespace DG

variable {A B C D : DG} {n : ℤ}

lemma Bicart.ge_NW {p : A.Hom B} {q : A.Hom C} {i : B.Hom D} {j : C.Hom D}
    (s : Bicart p q i j) (b : B.H.GE n) (c : C.H.GE n) (d : D.H.GE (n-1)) :
    A.H.GE n :=
  GE.of_exact s.les.left d (by simpa using b.prod c)

/-- LES criterion: relative vanishing below n iff absolute map
injective below n and surjective below n-1. -/
lemma LES.ge_iff {f : A.Hom B} {g : B.Hom C} {h : C.Hom A 1} (s : LES f g h) :
    A.GE n ↔ (∀ k < n, Injective (g.slice k)) ∧ (∀ k < n-1, Surjective (g.slice k)) := by
  refine ⟨fun h => ⟨fun k hk => ?_,fun k hk => ?_⟩,?_⟩
  · exact injective_sliceMap_of_exact s.middle (k := k) (h (by omega)) _ _
  · exact surjective_sliceMap_of_exact s.right (k := k) (h (by omega)) _ _
  · rintro ⟨inj,sur⟩ k hk x dx
    have e : f x = 0 := by
      exact congrArg Subtype.val ((injective_iff_map_eq_zero _).mp (inj k hk)
        ⟨_,f.deg₀ dx⟩ (Subtype.ext (s.middle.apply_apply_eq_zero x)))
    obtain ⟨y,dy,rfl⟩ := h.lift_deg dx ((s.left x).mp e)
    obtain ⟨z,hz⟩ := sur (k-1) (by omega) ⟨y,dy⟩
    rw [← (show g z = y from congrArg Subtype.val hz)]
    exact s.right.apply_apply_eq_zero _

lemma Hom.fiber_ge_iff (f : A.Hom B) :
    f.Fiber.H.GE n ↔ (∀ k < n, Injective (f.H.slice k)) ∧ (∀ k < n-1, Surjective (f.H.slice k)) :=
  f.fiber_les.ge_iff

end DG

namespace Sing

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : X → Y} {g : Y → Z} {n : ℤ}

/-- Relative rational Betti vanishes below n. -/
def High (hf : Continuous f) (n : ℤ) : Prop := (RelBetti hf ℚ).GE n

namespace High

variable {hf : Continuous f}

lemma base (hf : Continuous f) : High hf 0 := RelBetti_GE ..

lemma mono (h : High hf n) {m : ℤ} (e : m ≤ n) : High hf m :=
  DG.GE.mono h e

lemma iff_slice :
    High hf n ↔ (∀ k < n, Injective ((bPull hf ℚ).slice k)) ∧
      (∀ k < n-1, Surjective ((bPull hf ℚ).slice k)) :=
  (rel_les hf ℚ).ge_iff

lemma inj (h : High hf n) {k} (hk : k < n) {x y : Betti Y ℚ}
    (dx : (Betti Y ℚ).Deg k x) (dy : (Betti Y ℚ).Deg k y)
    (e : bPull hf ℚ x = bPull hf ℚ y) : x = y :=
  congrArg Subtype.val ((iff_slice.mp h).1 k hk (a₁ := ⟨x,dx⟩) (a₂ := ⟨y,dy⟩) (Subtype.ext e))

lemma sur (h : High hf n) {k} (hk : k < n-1) {x : Betti X ℚ} (dx : (Betti X ℚ).Deg k x) :
    ∃ y, (Betti Y ℚ).Deg k y ∧ bPull hf ℚ y = x := by
  obtain ⟨y,e⟩ := (iff_slice.mp h).2 k hk ⟨x,dx⟩
  exact ⟨y,y.prop,congrArg Subtype.val e⟩

lemma all_iff : (∀ n, High hf n) ↔ (pull hf ℚ).QI := by
  change _ ↔ Bijective (bPull hf ℚ)
  rw [(bPull ..).bijective_iff_slice]
  exact ⟨fun h i => ⟨(iff_slice.mp (h (i+1))).1 _ (by omega),
      (iff_slice.mp (h (i+2))).2 _ (by omega)⟩,
    fun h _ => iff_slice.mpr ⟨fun i _ => (h i).1,fun i _ => (h i).2⟩⟩

lemma of_qi (h : (pull hf ℚ).QI) : High hf n := all_iff.mpr h n

lemma homeo (e : X ≃ₜ Y) : High e.continuous n :=
  of_qi (pull_qi_homeomorph e _)

lemma congr {f' : X → Y} (h : High hf n) (hf' : Continuous f')
    (e : ∀ x, f x = f' x) : High hf' n := by cases funext e; exact h

lemma comp {hg : Continuous g} (h : High hg n) (k : High hf n) : High (hg.comp hf) n :=
  DG.GE.of_exact₀ (triple_les hf hg (hg.comp hf) (fun _ => rfl) ℚ).middle h k

lemma union {u v : Set Y} (ou : IsOpen u) (ov : IsOpen v)
    (hu : High (hf.restrictPreimage (s := u)) n)
    (hv : High (hf.restrictPreimage (s := v)) n)
    (huv : High (hf.restrictPreimage (s := u ∩ v)) (n-1)) :
    High (hf.restrictPreimage (s := u ∪ v)) n :=
  ((MV.union ou ov).rel (MV.union (ou.preimage hf) (ov.preimage hf))
    hf.restrictPreimage hf.restrictPreimage hf.restrictPreimage hf.restrictPreimage
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ℚ).ge_NW hu hv huv

lemma directed {ι : Type} [Nonempty ι] (U : ι → Set Y)
    (dir : Directed (· ⊆ ·) U) (op : ∀ i, IsOpen (U i)) (cov : ⋃ i, U i = univ)
    (h : ∀ i, High (hf.restrictPreimage (s := U i)) n) : High hf n := by
  let V i := f ⁻¹' U i
  let p (i) := bPull (hf.restrictPreimage (s := U i)) ℚ
  have l : AddLimits ℚ := AddLimits.of_field ℚ
  have sq (i) (y) : p i (bRes (U i) ℚ y) = bRes (V i) ℚ (bPull hf ℚ y) :=
    bPull_square hf.restrictPreimage hf continuous_subtype_val continuous_subtype_val
      (fun _ => rfl) ℚ y
  rw [iff_slice]
  constructor
  · intro k hk x y e
    apply Subtype.ext
    apply l.bRes_ext U dir op cov
    intro i
    apply (h i).inj hk ((bRes _ _).deg₀ x.prop) ((bRes _ _).deg₀ y.prop)
    exact (sq _ _).trans ((congrArg _ (congrArg Subtype.val e)).trans (sq _ _).symm)
  · intro k hk x
    choose y dy hy using fun i => (h i).sur hk ((bRes (V i) ℚ).deg₀ x.prop)
    obtain ⟨z,dz,hz⟩ := l.exists_bRes U dir op cov y dy (by
      intro i j hij
      apply (h i).inj (k := k) (by omega) ((bPull ..).deg₀ (dy j)) (dy i)
      rw [bPull_square hf.restrictPreimage (hf.restrictPreimage (s := U j))
        (continuous_inclusion (preimage_mono hij)) (continuous_inclusion hij) (fun _ => rfl), hy, hy]
      exact bPull_bPull _ _ _)
    refine ⟨⟨z,dz⟩, Subtype.ext ?_⟩
    change bPull hf ℚ z = x
    apply l.bRes_ext V _ (fun i => (op i).preimage hf) _
    · intro i
      rw [← sq, hz]
      exact hy _
    · intro i j
      obtain ⟨k,h,k'⟩ := dir i j
      exact ⟨k,preimage_mono h,preimage_mono k'⟩
    · rw [show ⋃ i, V i = f ⁻¹' ⋃ i, U i from (preimage_iUnion ..).symm, cov, preimage_univ]

lemma empty [IsEmpty Y] (hf : Continuous f) : High hf n := by
  have : IsEmpty X := ⟨fun x => isEmptyElim (f x)⟩
  apply of_qi
  exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩

/-- Relative vanishing is local on the target. -/
lemma of_local
    (h : ∀ y, ∃ u ∈ 𝓝 y, ∀ v ⊆ u, IsOpen v → High (hf.restrictPreimage (s := v)) n) :
    High hf n := by
  let P (u : Set Y) := ∀ v ⊆ u, IsOpen v → High (hf.restrictPreimage (s := v)) n
  let I := {u : Set Y // IsOpen u ∧ P u}
  have : Nonempty I := by
    refine ⟨∅, isOpen_empty, ?_⟩
    intro v hv _
    obtain rfl : v = ∅ := subset_empty_iff.mp hv
    exact .empty _
  refine directed (fun i : I => i.val) ?_ (fun i => i.prop.1) ?_
    (fun i => i.prop.2 _ subset_rfl i.prop.1)
  · rintro ⟨u,ou,hu⟩ ⟨v,ov,hv⟩
    refine ⟨⟨_,ou.union ov,?_⟩,subset_union_left,subset_union_right⟩
    intro w hw ow
    rw [show w = (w ∩ u) ∪ (w ∩ v) by rw [← inter_union_distrib_left, inter_eq_left.mpr hw]]
    exact union (hf := hf) (ow.inter ou) (ow.inter ov)
      (hu _ inter_subset_right (ow.inter ou))
      (hv _ inter_subset_right (ow.inter ov))
      ((hu _ (inter_subset_left.trans inter_subset_right)
        ((ow.inter ou).inter (ow.inter ov))).mono (by omega))
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨u,huy,hu⟩ := h y
    exact mem_iUnion.mpr ⟨⟨_,isOpen_interior,fun v e => hu v (e.trans interior_subset)⟩,
      mem_interior_iff_mem_nhds.mpr huy⟩

/-- MV on source over fixed target. -/
lemma opens {u v : Set X} (ou : IsOpen u) (ov : IsOpen v) (cov : u ∪ v = univ)
    (hu : High (hf.comp (f := (Subtype.val : ↥u → X)) continuous_subtype_val) n)
    (hv : High (hf.comp (f := (Subtype.val : ↥v → X)) continuous_subtype_val) n)
    (huv : High (hf.comp (f := (Subtype.val : ↥(u ∩ v) → X)) continuous_subtype_val) (n-1)) :
    High hf n :=
  have b : MV (id : Y → Y) id id id := .of_cover .id .id .id .id (fun _ => rfl) (by simp) (by simp)
  (b.rel (MV.opens ou ov cov) (hf.comp continuous_subtype_val) (hf.comp continuous_subtype_val)
    (hf.comp continuous_subtype_val) hf
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ℚ).ge_NW hu hv huv

end High

/-- Product projection has high vanishing over all spaces. -/
def Deep (X : Type) [TopologicalSpace X] (n : ℤ) : Prop :=
  ∀ Z : Type, ∀ [TopologicalSpace Z], High (f := Prod.fst (α := Z) (β := X)) continuous_fst n

namespace Deep

lemma base (X : Type) [TopologicalSpace X] : Deep X 0 :=
  fun _ _ => .base _

lemma contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℤ) : Deep X n :=
  fun _ _ => .of_qi (pull_qi_fst ..)

lemma of_product (h : Deep X n) (e : Y ≃ₜ Z × X) (hg : Continuous g)
    (he : ∀ y, (e y).1 = g y) : High hg n :=
  ((h Z).comp (.homeo e)).congr _ he

lemma homeo (e : X ≃ₜ Y) (h : Deep Y n) : Deep X n :=
  fun Z _ => h.of_product (.prodCongr (.refl Z) e) _ (fun _ => rfl)

lemma prod (h : Deep X n) (k : Deep Y n) : Deep (X × Y) n :=
  fun Z _ =>
    (((h Z).comp (k (Z × X))).comp (.homeo (Homeomorph.prodAssoc Z X Y).symm)).congr _ (fun _ => rfl)

lemma cover {u v : Set X} (ou : IsOpen u) (ov : IsOpen v) (cov : u ∪ v = univ)
    (hu : Deep u n) (hv : Deep v n) (huv : Deep ↥(u ∩ v) (n-1)) : Deep X n := by
  intro Z _
  let e (s : Set X) : ((Prod.snd : Z × X → X) ⁻¹' s) ≃ₜ Z × s :=
    { toFun x := (x.val.1,⟨x.val.2,x.prop⟩)
      invFun x := ⟨(x.1,x.2),x.2.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  apply High.opens (ou.preimage continuous_snd) (ov.preimage continuous_snd)
    (by rw [← preimage_union, cov, preimage_univ])
  · exact hu.of_product (e _) _ (fun _ => rfl)
  · exact hv.of_product (e _) _ (fun _ => rfl)
  · exact huv.of_product (e _) _ (fun _ => rfl)

end Deep

lemma High.bundle (h : IsBundle f) (fib : ∀ y, Deep (f ⁻¹' {y}) n) : High h.continuous n := by
  apply of_local
  intro y
  obtain ⟨s,hs,p⟩ := h.locally y
  refine ⟨s,hs,fun v hv _ => ?_⟩
  cases isEmpty_or_nonempty (↥v) with
  | inl => exact .empty _
  | inr ne =>
    obtain ⟨a⟩ := ne
    obtain ⟨e,w,_⟩ := (p.mono h.continuous hv).exists_trivialization a
    exact (Deep.homeo ((TopPB.restrictPreimage h.continuous v).fiber a) (fib a)).of_product e _ w

lemma pull_qi_contractible_bundle (h : IsBundle f) (hc : ∀ y, ContractibleSpace (f ⁻¹' {y})) :
    (pull h.continuous ℚ).QI :=
  High.all_iff.mp (fun _ => .bundle h (fun _ => .contractible _ _))

namespace Deep

lemma union {u v : Set X} (ou : IsOpen u) (ov : IsOpen v)
    (hu : Deep u n) (hv : Deep v n) (huv : Deep ↥(u ∩ v) (n-1)) : Deep ↥(u ∪ v) n := by
  let e {s : Set X} (h : s ⊆ u ∪ v) :
      (fun x : ↥(u ∪ v) => x.val) ⁻¹' s ≃ₜ s :=
    { toFun x := ⟨x.val.val,x.prop⟩
      invFun x := ⟨⟨x,h x.prop⟩,x.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact cover (ou.preimage continuous_subtype_val) (ov.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => x.prop)
    (homeo (e subset_union_left) hu)
    (homeo (e subset_union_right) hv)
    (homeo (e (inter_subset_left.trans subset_union_left)) huv)

/-- Suspension calculation: punctured W × ℝ covered by complements
of the two opposite rays, contractible with intersection retracting to
punctured W. -/
private lemma step {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : Deep {x : W // x ≠ 0} (n-1)) : Deep {x : W × ℝ // x ≠ 0} n := by
  let u (c : ℝ) : Set (W × ℝ) := {x | x.1 ≠ 0 ∨ 0 < x.2 * c}
  have op c : IsOpen (u c) :=
    (isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_lt continuous_const (continuous_snd.mul continuous_const))
  have hu c (hc : c ≠ 0) : Deep (u c) n := by
    have hcc : 0 < c*c := mul_self_pos.mpr hc
    have sc : StarConvex ℝ (0,c) (u c) := by
      intro x hx a b ha hb e
      change a • 0 + b • x.1 ≠ 0 ∨ 0 < (a*c + b*x.2)*c
      rw [smul_zero, zero_add, add_mul, mul_assoc, mul_assoc]
      rcases hb.eq_or_lt with he|hb'
      · right
        subst he
        simpa [show a = 1 by simpa using e]
      · rcases hx with hx|hx
        · left
          exact smul_ne_zero hb'.ne' hx
        · right
          exact add_pos_of_nonneg_of_pos (mul_nonneg ha hcc.le) (mul_pos hb' hx)
    have : ContractibleSpace (u c) := sc.contractibleSpace ⟨(0,c),.inr hcc⟩
    exact contractible _ _
  have un : {x : W × ℝ | x ≠ 0} = u 1 ∪ u (-1) := by
    ext x
    by_cases h : x.1 = 0
    · simp [Prod.ext_iff,h,u, or_comm]
    · simp [Prod.ext_iff,h,u]
  change Deep ↥({x : W × ℝ | x ≠ 0}) n
  rw [un]
  refine union (op _) (op _) (hu _ one_ne_zero) (hu _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [show u 1 ∩ u (-1) = {x | x.1 ≠ 0} by
    ext x
    by_cases h : x.1 = 0
    · simp [u,h]; intro; linarith
    · simp [u,h]]
  exact homeo (Y := {x : W // x ≠ 0} × ℝ) {
    toFun x := (⟨x.val.1,x.prop⟩,x.val.2)
    invFun y := ⟨(y.1,y.2), y.1.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
  } (h.prod (contractible ℝ _))

open Module

lemma punctured (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    Deep {x : W // x ≠ 0} (finrank ℝ W) := by
  generalize e : finrank ℝ W = d
  induction d generalizing W with
  | zero => exact base _
  | succ d ih =>
    let F := Fin d → ℝ
    let f : W ≃L[ℝ] F × ℝ := .ofFinrankEq (by simp [e,finrank_prod,F])
    refine homeo (f.toHomeomorph.subtype (q := (· ≠ 0)) (fun x => ?_)) (step ?_)
    · change (x ≠ 0 ↔ f x ≠ 0)
      simp
    · simpa using ih F (by simp [F])

lemma punct (k : ℕ) : Deep {x : Fin k → ℂ // x ≠ 0} (2*k) := by
  simpa [finrank_pi_fintype, mul_comm] using punctured (Fin k → ℂ)

end Deep
end Sing
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
