module

public import OAI.NumberTheory.Langlands.BZ.Geo.GeoBase
public import OAI.NumberTheory.Langlands.BZ.MackeyFinite
public import OAI.NumberTheory.Langlands.BZ.GridTheory
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.GLPairs
import OAI.NumberTheory.Langlands.SmRep.InductionTensor
import OAI.NumberTheory.Langlands.SmRep.InductionExact
import OAI.NumberTheory.Langlands.SmRep.PullMore
import OAI.NumberTheory.Langlands.SmRep.Twist
import OAI.NumberTheory.Langlands.SmRep.TensorBasic
import OAI.NumberTheory.Langlands.SmRep.JordanHolder

/-!
# The box functor on a grid

Inputs are representations on each row (of the pair Levi). Flip, inflate, and
induce along columns. On outer product inputs it factors, so we know its effect
at the level of constituents. The geometric lemma will say this functor gives
the layer of Jacquet-after-induction for this grid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Geo

open SmRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b c d : ℕ} (g : Blocks.Grid a b c d)

lemma cind_inflate {n : ℕ} (e : a + b = n) (τ : SmRep (M K a b)) :
    ((inflate e τ).cind (inc e)).IsIso (ind a b e τ) :=
  ((inflate e τ).cindIsoInd (isCocompact_parabolic e)).isIso

@[instance_reducible]
def biInfl (α : SmRep (M K g.A g.B)) (β : SmRep (M K g.C g.D)) : SmRep (R K g) :=
  ((α.outer β).pull ((ab g).prod (cd g))).twist (delta g)

def bi (α : SmRep (M K g.A g.B)) (β : SmRep (M K g.C g.D)) : SmRep (M K c d) :=
  (biInfl g α β).cind (incl g)

lemma exact_bi_right (β : SmRep (M K g.C g.D)) :
    ExactOp (fun α ↦ bi g α β) :=
  (exactOp_cind (closed_incl g)).comp ((exactOp_twist (delta g)).comp
    ((exactOp_pull ((ab g).prod (cd g))).comp (exactOp_outer_right _ β)))

lemma exact_bi_left (α : SmRep (M K g.A g.B)) : ExactOp (bi g α) :=
  (exactOp_cind (closed_incl g)).comp ((exactOp_twist (delta g)).comp
    ((exactOp_pull ((ab g).prod (cd g))).comp (exactOp_outer_left _ α)))

open TensorProduct in
private lemma tensor_cross {X Y Z W : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z] [Module ℂ W]
    (i : X →ₗ[ℂ] X) (j : Y →ₗ[ℂ] Y) (k : Z →ₗ[ℂ] Z) (l : W →ₗ[ℂ] W)
    (s t : ℂ) (v : X ⊗[ℂ] Y ⊗[ℂ] (Z ⊗[ℂ] W)) :
    tensorTensorTensorComm ℂ X Y Z W
      ((s*t) • map (map i j) (map k l) v) =
      map (s • map i k) (t • map j l) (tensorTensorTensorComm ℂ X Y Z W v) := by
  rw [map_smul_left, map_smul_right, smul_smul, LinearMap.smul_apply, map_smul]
  exact congrArg ((s*t) • ·) (LinearMap.congr_fun (tensorTensorTensorComm_comp_map _ i j k l) v)

section
variable (x : SmRep (MGL g.A K)) (y : SmRep (MGL g.B K))
  (z : SmRep (MGL g.C K)) (w : SmRep (MGL g.D K))

lemma biInfl_outer :
    (biInfl g (x.outer y) (z.outer w)).IsIso
      ((inflate g.ac (x.outer z)).outer (inflate g.bd (y.outer w))) :=
  ⟨⟨TensorProduct.tensorTensorTensorComm ℂ x y z w, fun r v ↦
    tensor_cross (x.ρ (ab g r).1) (y.ρ (ab g r).2)
      (z.ρ (cd g r).1) (w.ρ (cd g r).2)
      (deltaHalf (proj g.ac r.1)) (deltaHalf (proj g.bd r.2)) v⟩⟩

lemma bi_outer :
    (bi g (x.outer y) (z.outer w)).IsIso ((prodAt g.ac x z).outer (prodAt g.bd y w)) :=
  ((biInfl_outer g x y z w).cind (incl g)).trans
    ((cindOuter _ _ (inc g.ac) (inc g.bd)).isIso.trans
      ((cind_inflate g.ac _).outer (cind_inflate g.bd _)))

end

section
private lemma cross_prod {u v n : ℕ} {x : SmRep.Irr (MGL u K)} {y : SmRep.Irr (MGL v K)}
    (h : u + v = n) :
    constituents (prodAt h x.out y.out) = BZ.Irr.cross ⟨u,x⟩ ⟨v,y⟩ := by
  subst n
  rfl

variable [PairTheory K]
  {α : SmRep (M K g.A g.B)} {β : SmRep (M K g.C g.D)}
  (hc : FiniteProducts K c) (hd : FiniteProducts K d)
include hc hd

lemma pairs_bi_irred (ha : α.Irred) (hb : β.Irred) :
    (bi g α β).FiniteLength ∧ pairs (bi g α β) =
      ((pairOf α).1.cross (pairOf β).1) ×ˢ ((pairOf α).2.cross (pairOf β).2) := by
  let x := (splitPair α).1
  let y := (splitPair α).2
  let z := (splitPair β).1
  let w := (splitPair β).2
  have ea : α.IsIso (x.out.outer y.out) := isIso_pairOf ha
  have eb : β.IsIso (z.out.outer w.out) := isIso_pairOf hb
  have e := ((exact_bi_right g β).iso ea).trans (((exact_bi_left g _).iso eb).trans
    (bi_outer g x.out y.out z.out w.out))
  have hl := hc g.ac x.irred z.irred
  have hr := hd g.bd y.irred w.irred
  refine ⟨e.finiteLength_iff.mpr (finiteLength_outer hl hr), ?_⟩
  rw [pairs_congr e, pairs_outer hl hr, cross_prod, cross_prod]
  rfl

lemma pairs_bi (ha : α.FiniteLength) (hb : β.FiniteLength) :
    (bi g α β).FiniteLength ∧ pairs (bi g α β) = box (pairs α) (pairs β) := by
  have hf := ExactOp.finiteLength₂ (F := bi g) (exact_bi_right g) (exact_bi_left g)
    (fun _ _ hx hy ↦ (pairs_bi_irred g hc hd hx hy).1) ha hb
  refine ⟨hf, ?_⟩
  unfold pairs box
  rw [ExactOp.factors₂ (F := bi g) (exact_bi_right g) (exact_bi_left g) ha hb hf]
  simp_rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr ?_
  intro x _
  refine Multiset.bind_congr ?_
  intro y _
  exact (pairs_bi_irred g hc hd x.irred y.irred).2

end

variable (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (h : c + d = a + b)

def rowInfl := inflate (row a b) (π.outer τ)

def goalLayer : SmRep (M K c d) :=
  bi g (jacquet _ _ g.ab π) (jacquet _ _ g.cd τ)

/-- Remaining part of the geometric lemma: a single Mackey layer gives `goalLayer`. -/
def LayerClaim : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H)
    (r : H →ₜ* P K (row a b)) (s : H →ₜ* P K h),
    MackeySquare (inc (row a b)) (inc h) (w g h) r s ∧
    (J h (((rowInfl π τ).pull r).cind s)).IsIso (goalLayer g π τ)

omit [LocalFld K] [IsUltrametricDist K] in
lemma cell_eq :
    g.cell (row a b) h K = doubleCoset (inc (row a b)) (w g h) (inc h) := by
  ext x
  rw [Blocks.Grid.mem_cell]
  exact ⟨fun ⟨y,hy,z,hz,e⟩ ↦ ⟨⟨y,hy⟩,⟨z,hz⟩,e⟩,
    fun ⟨y,z,e⟩ ↦ ⟨y,y.2,z,z.2,e⟩⟩

variable {π τ}

lemma pairs_sum [PairTheory K]
    (hπ : FiniteCuts π) (hτ : FiniteCuts τ)
    (hc : FiniteProducts K c) (hd : FiniteProducts K d)
    (hlayer : ∀ g, LayerClaim g π τ h) :
    (jacquet c d h (prod π τ)).FiniteLength ∧
      pairs (jacquet c d h (prod π τ)) = ∑ g : Blocks.Grid a b c d,
        box (pairs (jacquet g.A g.B g.ab π)) (pairs (jacquet g.C g.D g.cd τ)) := by
  have hb (g : Blocks.Grid a b c d) := pairs_bi g hc hd (hπ _ _ g.ab) (hτ _ _ g.cd)
  have hf : (jacquet c d h (prod π τ)).HasFactors
      (∑ g : Blocks.Grid a b c d, (goalLayer g π τ).factors) := by
    rw [← J_pull]
    have e : ((rowInfl π τ).cind (inc (row a b))).IsIso (prod π τ) :=
      cind_inflate (row a b) (π.outer τ)
    refine HasFactors.of_isIso ?_ ((exactOp_J h).iso (e.pull _))
    apply mackey_sum (w := fun g ↦ w g h) _ _ (exactOp_J h)
    · intro g
      obtain ⟨H,_,_,r,s,sq,e'⟩ := hlayer g
      exact ⟨H,_,_,r,s,sq,(hb g).1.hasFactors.of_isIso e'.symm⟩
    · intro x
      simp_rw [← cell_eq]
      exact (Blocks.Grid.existsUnique_mem_cell _ _ x).exists
    · intro i l hm
      refine Blocks.Grid.unique_of_mem_cell (h := row a b) (h' := h)
        (x := w (K := K) l h) ?_ ?_
      · rw [cell_eq]
        exact mem_doubleCoset_self ..
      · rwa [cell_eq]
  refine ⟨hf.finiteLength, ?_⟩
  rw [pairs, hf.factors]
  let F : Multiset (SmRep.Irr (M K c d)) →+ Multiset (BZ.Irr K × BZ.Irr K) :=
    { toFun := Multiset.map (fun x ↦ pairOf x.out)
      map_zero' := rfl
      map_add' := by simp }
  change F _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun g _ ↦ (hb g).2)

end OAI.NumberTheory.Langlands.BZ.Geo
