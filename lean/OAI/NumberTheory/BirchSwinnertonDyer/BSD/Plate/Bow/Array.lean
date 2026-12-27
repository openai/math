module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair

/-!
# Relative arrays

For a bow based at b in a metrizable space B and a bundle X→B,
identify cohomology of X relative to the fiber F with arrays of classes on F,
indexed by edges. Compatible with pullback of bundles over B, coefficient
changes, and cupping on the right by total classes.

Proof: X over U∪V. Replace F by X_U (same cohomology), excise to obtain
classes on X_V relative to X_A, A = U∩V. Each such class is uniquely a
boundary of a class on X_A restricting to zero over the core piece:
indeed over the core, restriction from X_V is bijective. Read its coordinates
over edge pieces where restriction from X_V is also bijective; finally
restrict the latter to F.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bow
open Sing Function Set TopologicalSpace

noncomputable section

variable {B X F : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F]
  {b : B} {p : X → B} {j : F → X}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

/-- Splitting: a relative class and its boundary-lift's core value. -/
private lemma boundary_pair {f : F → X} (hf : Continuous f)
    {K : Type} [AddCommGroup K] (r : Betti F M →+ K)
    (h : Bijective (r ∘ bPull hf M)) :
    Bijective (((bRelIn hf M).toAddMonoidHom).prod r) := by
  have e := rel_les hf M
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x,rfl⟩ := (e.right a).mp (congrArg Prod.fst ha)
    have : x = 0 := h.injective ((congrArg Prod.snd ha).trans (by simp))
    rw [this,map_zero]
  · rintro ⟨y,k⟩
    have : bRelOut hf M y = 0 :=
      h.injective (by simp [e.middle.apply_apply_eq_zero y])
    obtain ⟨a,rfl⟩ := (e.left y).mp this
    obtain ⟨x,hx⟩ := h.surjective (k - r a)
    refine ⟨a + bPull hf M x, Prod.ext ?_ ?_⟩
    · change bRelIn hf M _ = _
      rw [map_add,e.right.apply_apply_eq_zero,add_zero]
    · change r _ = _
      rw [map_add,show r (bPull hf M x) = _ from hx, add_sub_cancel]


variable (D : Bow b)

private abbrev A := D.U ∩ D.V

section
variable (p)

omit [TopologicalSpace X] in
private lemma wa (i) : p ⁻¹' D.W i ⊆ p ⁻¹' D.A := preimage_mono (D.subset i)

omit [TopologicalSpace X] in
private lemma wv (i) : p ⁻¹' D.W i ⊆ p ⁻¹' D.V :=
  preimage_mono ((D.subset i).trans inter_subset_right)

private lemma iu : Continuous (Subtype.val (p := (· ∈ p ⁻¹' D.U))) :=
  continuous_subtype_val

private lemma av : Continuous (inclusion (show p ⁻¹' D.A ⊆ p ⁻¹' D.V from
    preimage_mono inter_subset_right)) :=
  continuous_inclusion _

private abbrev exc (M : Type) [AddCommGroup M] :=
  bRelPull (D.av p) (D.iu p)
    (continuous_inclusion (show p ⁻¹' D.A ⊆ p ⁻¹' D.U from preimage_mono inter_subset_left))
    continuous_subtype_val (fun _ ↦ rfl) M

end

variable (h : IsFiber p b j)

private abbrev down (M : Type) [AddCommGroup M] :=
  bRelPull h.continuous (D.iu p) (h.continuous_sub D.mem.1) continuous_id (fun _ ↦ rfl) M

private def Reads (x : RelBetti h.continuous M) (z : D.Edge → Betti F M) : Prop :=
  ∃ y a, ∃ (v : D.Edge → Betti (p ⁻¹' D.V) M),
    D.down h M y = x ∧ D.exc p M y = bRelIn _ M a ∧
    bInc (D.wa p D.core) M a = 0 ∧
    ∀ i : D.Edge, bInc (D.wa p i) M a = bInc (D.wv p i) M (v i) ∧
      bPull (h.continuous_sub D.mem.2) M (v i) = z i


variable (hp : IsBundle p)

section
include hp

private lemma exc_bij : Bijective (D.exc p M) :=
  (MV.opens (D.openU.preimage hp.continuous) (D.openV.preimage hp.continuous)
    (by rw [← preimage_union, D.cover, preimage_univ])).flip.excision M

private lemma wa_bij : Bijective (fun a i ↦ bInc (D.wa p i) M a) :=
  bInc_bijective_disjoint (fun i ↦ (D.openW i).preimage hp.continuous)
    (fun _ _ e ↦ (D.disjoint e).preimage p)
    (by rw [← preimage_iUnion,D.iUnion]) _ M

variable [MetrizableSpace B]

private lemma down_bij : Bijective (D.down h M) :=
  relPull_qi _ _ _ _ _ M (h.bijective_sub _ hp M) (by rw [pull_id]; exact DG.Hom.qi_id _)

private lemma wv_bij (i) : Bijective (bInc (D.wv p i) M) :=
  hp.bijective_bInc ((D.subset i).trans inter_subset_right) M

private lemma bd_bij : Bijective (fun a ↦ (bRelIn (D.av p) M a, bInc (D.wa p D.core) M a)) :=
  boundary_pair _ (bInc _ M).toAddMonoidHom (by
    rw [show _ ∘ _ = (bInc (D.wv p D.core) M : _ → _) by
      funext x; exact bInc_bInc ..]
    exact D.wv_bij hp _)


private lemma reads_total (x : RelBetti h.continuous M) :
    ∃ z, D.Reads h x z := by
  obtain ⟨y,rfl⟩ := (D.down_bij h hp).surjective x
  obtain ⟨a,ha⟩ := (D.bd_bij hp).surjective (D.exc p M y,0)
  choose v hv using fun i : D.Edge ↦
    (D.wv_bij hp i).surjective (bInc (D.wa p i) M a)
  exact ⟨_, y,a,v,rfl,congrArg Prod.fst ha.symm, congrArg Prod.snd ha, fun i ↦ ⟨(hv i).symm,rfl⟩⟩

private lemma reads_on (z : D.Edge → Betti F M) :
    ∃ x, D.Reads h x z := by
  classical
  choose v hv using fun i ↦ (h.bijective_sub D.mem.2 hp M).surjective (z i)
  obtain ⟨a,ha⟩ := (D.wa_bij hp).surjective
    (fun i ↦ if e : i ≠ D.core then bInc (D.wv p i) M (v ⟨i,e⟩) else 0)
  obtain ⟨y,hy⟩ := (D.exc_bij hp).surjective (bRelIn _ M a)
  refine ⟨_, y,a,v,rfl,hy,?_,fun i ↦ ⟨?_,hv i⟩⟩
  · simpa using congrFun ha D.core
  · simpa only [_root_.dite_eq_left i.property] using congrFun ha i.val


private lemma reads_eq {x x' : RelBetti h.continuous M} {z z'}
    (r : D.Reads h x z) (r' : D.Reads h x' z') :
    x = x' ↔ z = z' := by
  obtain ⟨y,a,v,rfl,ey,ea,ev⟩ := r
  obtain ⟨y',a',v',rfl,ey',ea',ev'⟩ := r'
  constructor
  · intro e
    obtain rfl := (D.down_bij h hp).injective e
    obtain rfl : a = a' := (D.bd_bij hp).injective
      (Prod.ext (ey.symm.trans ey') (ea.trans ea'.symm))
    funext i
    have vi := (D.wv_bij hp i.val).injective ((ev i).1.symm.trans (ev' i).1)
    rw [← (ev i).2,← (ev' i).2,vi]
  · rintro rfl
    obtain rfl : v = v' := funext fun i ↦
      (h.bijective_sub _ hp M).injective ((ev i).2.trans (ev' i).2.symm)
    obtain rfl : a = a' := (D.wa_bij hp).injective (by
      funext i
      by_cases e : i = D.core
      · subst i; rw [ea,ea']
      · exact (ev ⟨i,e⟩).1.trans (ev' ⟨i,e⟩).1.symm)
    obtain rfl := (D.exc_bij hp).injective (ey.trans ey'.symm)
    rfl

end


private lemma reads_add {x x' : RelBetti h.continuous M} {z z'}
    (r : D.Reads h x z) (r' : D.Reads h x' z') :
    D.Reads h (x+x') (z+z') := by
  obtain ⟨y,a,v,rfl,ey,ea,ev⟩ := r
  obtain ⟨y',a',v',rfl,ey',ea',ev'⟩ := r'
  refine ⟨y+y',a+a',fun i ↦ v i + v' i, map_add ..,?_,?_,fun i ↦ ⟨?_,?_⟩⟩
  · rw [map_add,map_add,ey,ey']
  · rw [map_add,ea,ea',add_zero]
  · rw [map_add,map_add,(ev i).1,(ev' i).1]
  · rw [map_add,(ev i).2,(ev' i).2]; rfl

private lemma reads_part {x : RelBetti h.continuous M} {z}
    (r : D.Reads h x z) (k) :
    D.Reads h ((RelBetti _ M).part (k - -1) x) (fun i ↦ (Betti _ M).part k (z i)) := by
  obtain ⟨y,a,v,rfl,ey,ea,ev⟩ := r
  refine ⟨_,(Betti _ M).part k a,fun i ↦ (Betti _ M).part k (v i),
    (DG.Hom.part_apply₀ ..).symm,?_,?_,fun i ↦ ⟨?_,?_⟩⟩
  · rw [← DG.Hom.part_apply₀,ey,DG.Hom.part_apply,sub_neg_eq_add,add_sub_cancel_right]
  · rw [← DG.Hom.part_apply₀,ea,map_zero]
  · rw [← DG.Hom.part_apply₀,← DG.Hom.part_apply₀,(ev i).1]
  · rw [← DG.Hom.part_apply₀,(ev i).2]


private lemma reads_coeff {x : RelBetti h.continuous M} {z}
    (r : D.Reads h x z) (u : M →+ N) :
    D.Reads h (bRelCoeff _ u x) (fun i ↦ bCoeff _ u (z i)) := by
  obtain ⟨y,a,v,rfl,ey,ea,ev⟩ := r
  refine ⟨bRelCoeff _ u y,bCoeff _ u a,fun i ↦ bCoeff _ u (v i),
    bRelPull_bRelCoeff ..,?_,?_,fun i ↦ ⟨?_,?_⟩⟩
  · rw [exc,bRelPull_bRelCoeff,ey,bRelCoeff_bRelIn]
  · rw [bPull_bCoeff,ea,map_zero]
  · rw [bPull_bCoeff,bPull_bCoeff,(ev i).1]
  · rw [bPull_bCoeff,(ev i).2]

private lemma reads_cup {x : RelBetti h.continuous M} {z}
    (r : D.Reads h x z) (u : M →+ N →+ L) (w : Betti X N) :
    D.Reads h (bRelCupWith _ u x w) (fun i ↦ bCupWith _ u (z i) (bPull h.continuous N w)) := by
  obtain ⟨y,a,v,rfl,ey,ea,ev⟩ := r
  refine ⟨bRelCupWith _ u y w,bCupWith _ u a (bRes _ N w),
    fun i ↦ bCupWith _ u (v i) (bRes _ N w),?_,?_,?_,fun i ↦ ⟨?_,?_⟩⟩
  · rw [down,bRelPull_bRelCupWith,bPull_id]; rfl
  · rw [exc,bRelPull_bRelCupWith,ey,bRelCupWith_bRelIn,bPull_bPull]
  · rw [bPull_bCupWith,ea]; simp
  · rw [bPull_bCupWith,bPull_bCupWith,(ev i).1,bInc_bRes,bInc_bRes]
  · rw [bPull_bCupWith,(ev i).2,bPull_bPull]


variable {X' F' : Type} [TopologicalSpace X'] [TopologicalSpace F']
  {p' : X' → B} {j' : F' → X'} (h' : IsFiber p' b j')
  {f : X → X'} {g : F → F'}

private lemma reads_pull (hf : Continuous f) (hg : Continuous g)
    (sq : ∀ u, f (j u) = j' (g u)) (hw : ∀ u, p' (f u) = p u)
    {x : RelBetti h'.continuous M} {z} (r : D.Reads h' x z) :
    D.Reads h (bRelPull _ _ hg hf sq M x) (fun i ↦ bPull hg M (z i)) := by
  let fs (s : Set B) (u : p ⁻¹' s) : p' ⁻¹' s :=
    ⟨f u, show p' (f u) ∈ s from (hw u).symm ▸ u.property⟩
  have cs (s) : Continuous (fs s) := by unfold fs; fun_prop
  have inc {s t : Set B} (k : p ⁻¹' s ⊆ p ⁻¹' t) (k' : p' ⁻¹' s ⊆ p' ⁻¹' t) (a) :
      bInc k M (bPull (cs t) M a) = bPull (cs s) M (bInc k' M a) := by
    rw [bPull_bPull,bPull_bPull]
  obtain ⟨y,a,v,rfl,ey,ea,ev⟩ := r
  refine ⟨bRelPull _ _ (cs D.U) hf (fun _ ↦ rfl) M y,bPull (cs _) M a,
    fun i ↦ bPull (cs _) M (v i),?_,?_,?_,fun i ↦ ⟨?_,?_⟩⟩

  · rw [bRelPull_bRelPull,bRelPull_bRelPull]
    exact DFunLike.congr_fun (bRelPull_congr _ _ _ _ _ _ _ _ _
      (fun u ↦ Subtype.ext (sq u)) (fun _ ↦ rfl)) y
  · rw [← bRelPull_bRelIn (D.av p) (D.av p') (cs D.A) (cs D.V)
        (fun _ ↦ rfl),← ey,bRelPull_bRelPull,bRelPull_bRelPull]
  · rw [inc _ (D.wa p' D.core),ea,map_zero]
  · dsimp only
    rw [inc _ (D.wa p' i),inc (D.wv p i) (D.wv p' i),(ev i).1]
  · dsimp only
    rw [← (ev i).2]
    exact bPull_square _ _ _ _ (fun u ↦ Subtype.ext (sq u)) _ _


variable [MetrizableSpace B]

private def coords (x : RelBetti h.continuous M) : D.Edge → Betti F M :=
  (D.reads_total h hp x).choose

private lemma coords_eq (x : RelBetti h.continuous M) (z) :
    D.coords h hp x = z ↔ D.Reads h x z := by
  have r : D.Reads h x (D.coords h hp x) := (D.reads_total h hp x).choose_spec
  exact ⟨fun e ↦ e ▸ r, fun w ↦ (D.reads_eq h hp r w).mp rfl⟩

private lemma coords_reads (x : RelBetti h.continuous M) : D.Reads h x (D.coords h hp x) :=
  (D.coords_eq ..).mp rfl

/-- Relative array coordinate along an edge. -/
public def array (M : Type) [AddCommGroup M] (i : D.Edge) :
    (RelBetti h.continuous M).Hom (Betti F M) (-1) where
  toFun x := D.coords h hp x i
  map_add' x y := congrFun ((D.coords_eq ..).mpr
    (D.reads_add h (D.coords_reads h hp x) (D.coords_reads h hp y))) i
  map_zero' := by
    have : D.Reads h (M := M) 0 0 :=
      ⟨0,0,0,map_zero _, (map_zero _).trans (map_zero _).symm, map_zero _,
        fun _ ↦ ⟨(map_zero _).trans (map_zero _).symm,map_zero _⟩⟩
    exact congrFun ((D.coords_eq h hp _ _).mpr this) i
  map_deg := .of_part fun k x ↦ congrFun ((D.coords_eq h hp _ _).mpr
    (D.reads_part h (D.coords_reads h hp x) k)).symm i
  d_map := by
    intro
    rw [DG.d_H, DG.d_H, map_zero]
    simp


public section

lemma array_bijective (M : Type) [AddCommGroup M] :
    Bijective (fun x i ↦ D.array h hp M i x) := by
  constructor
  · intro x y
    exact (D.reads_eq h hp (D.coords_reads h hp x) (D.coords_reads h hp y)).mpr
  · intro z
    obtain ⟨x,r⟩ := D.reads_on h hp z
    exact ⟨x,(D.coords_eq h hp _ _).mpr r⟩

lemma array_bRelCoeff (u : M →+ N) (i) (x : RelBetti h.continuous M) :
    D.array h hp N i (bRelCoeff _ u x) = bCoeff _ u (D.array h hp M i x) :=
  congrFun ((D.coords_eq h hp _ _).mpr (D.reads_coeff h (D.coords_reads h hp x) u)) i

lemma array_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] (i) :
    (D.array h hp M i).Linear R := by
  intro r x
  rw [← bRelCoeff_scale,array_bRelCoeff,bCoeff_scale]
  rfl


lemma array_bRelCupWith (u : M →+ N →+ L) (x : RelBetti h.continuous M)
    (w : Betti X N) (i) :
    D.array h hp L i (bRelCupWith _ u x w) =
      bCupWith _ u (D.array h hp M i x) (bPull h.continuous N w) :=
  congrFun ((D.coords_eq h hp _ _).mpr (D.reads_cup h (D.coords_reads h hp x) u w)) i

lemma array_bRelCup {R : Type} [CommRing R] (x : RelBetti h.continuous R)
    (w : Betti X R) (i) :
    D.array h hp R i (bRelCup _ R x w) =
      bCup _ R (D.array h hp R i x) (bPull h.continuous R w) :=
  D.array_bRelCupWith h hp _ x w i

lemma array_bRelPull (hp' : IsBundle p')
    (hg : Continuous g) (hf : Continuous f)
    (sq : ∀ u, f (j u) = j' (g u)) (hw : ∀ u, p' (f u) = p u)
    (x : RelBetti h'.continuous M) (i) :
    D.array h hp M i (bRelPull _ _ hg hf sq M x) =
      bPull hg M (D.array h' hp' M i x) :=
  congrFun ((D.coords_eq h hp _ _).mpr
    (D.reads_pull h h' hf hg sq hw (D.coords_reads h' hp' x))) i

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bow
