module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelBc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShaImpl

/-!
# Restriction of scalars and Selmer groups

Slicing commutes with (finite index) coinduction, so Shapiro applies.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

private lemma prod_slice {I A B : Type} [Finite I] [AddCommGroup A] [AddCommGroup B]
    (D : Slice) (f : I → A →+ B) (h : Bijective fun x i => f i x) :
    Bijective fun x i => D.map (f i) x := by
  classical
  let := Fintype.ofFinite I
  constructor
  · intro x y e
    exact Subtype.ext (h.injective (funext fun i =>
      (show f i x = f i y from by have := congrArg Subtype.val (congrFun e i); exact this)))
  · intro y
    let z := fun i => (y i).val
    have hz : z ∈ D.cut (I → B) := by
      have e : z = ∑ i, Pi.single i (z i) := by
        ext j
        simp [Pi.single_apply]
      rw [e]
      exact AddSubgroup.sum_mem _ fun i _ => D.maps (AddMonoidHom.single (fun _ => B) i) (y i).property
    let g := AddEquiv.ofBijective (AddMonoidHom.pi f) h
    exact ⟨⟨g.symm z,D.maps g.symm.toAddMonoidHom hz⟩,
      funext fun i => Subtype.ext (congrFun (g.apply_symm_apply z) i)⟩

open CRep
open scoped RepNotation

private lemma sliced_shapiro {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G]
    (φ : H →ₜ* G) (hφ : Topology.IsOpenEmbedding φ)
    [Finite (G ⧸ φ.toMonoidHom.range)]
    {M : CRep ℤ G} {N P : CRep ℤ H} [DiscreteTopology M] [DiscreteTopology N]
    (u : M.res φ ⟶ P) (v : P ⟶ N)
    (p : G → M →ₗ[ℤ] N) (h : IsCoindFamily φ.toMonoidHom M.ρ N.ρ p)
    (hp : ∀ x, p 1 x = v (u x)) (D : Slice) :
    Bijective ((D.repMap v).H1.comp
      (mapH1 (M := D.rep M) φ (D.repMap u))) := by
  let q (g) : D.rep M →ₗ[ℤ] D.rep N :=
    (D.map (p g).toAddMonoidHom).toIntLinearMap
  have hq : IsCoindFamily φ.toMonoidHom (D.rep M).ρ (D.rep N).ρ q := by
    exact
      { left a g x := Subtype.ext (h.left a g x)
        right g g' x := Subtype.ext (h.right g g' x)
        bijective := prod_slice D (fun i : G ⧸ φ.toMonoidHom.range =>
          (p i.out⁻¹).toAddMonoidHom) h.bijective }
  let C := (D.rep N).coind φ hφ
  have : DiscreteTopology C := discrete_coind _ hφ _
  let e : (D.rep M).ρ ≃ᵣ C.ρ := hq.equiv
  let iso : D.rep M ≅ C :=
    { hom := ⟨e.toLinearMap, fun g => DFunLike.congr_fun (e.isIntertwining' g),
        continuous_of_discreteTopology⟩
      inv := ⟨e.symm.toLinearMap, fun g => DFunLike.congr_fun (e.symm.isIntertwining' g),
        continuous_of_discreteTopology⟩
      hom_inv_id := hom_ext e.left_inv
      inv_hom_id := hom_ext e.right_inv }
  exact evalShapiro φ hφ iso (D.repMap u) (D.repMap v)
    (hom_ext fun x => Subtype.ext (hp x))

namespace GS

@[expose] public section

variable (K : Type) [Field K] [NumberField K] [Places K]
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (G : GS L) [G.FiniteType] (D : Slice)

def evalSlice :
    (D.rep (G.res K).galPts).H1 →+ (D.rep G.galPts).H1 :=
  ((D.repMap (G.resEval K).onGalPts).H1.toAddMonoidHom).comp
    ((G.res K).bcSlice D (algebraMap K L))

omit [Places K] [Places L] in
lemma evalSlice_apply (x) : G.evalSlice K D x =
    (D.repMap (G.resEval K).onGalPts).H1 ((G.res K).bcSlice D (algebraMap K L) x) := rfl

omit [Places K] [Places L] in
lemma evalSlice_bijective : Bijective (G.evalSlice K D) := by
  let i := GalAbs.lift K L
  have : Finite (GalAbs K ⧸ (GalAbs.restrict i).toMonoidHom.range) :=
    Finite.of_equiv _ (GalAbs.cosetEquiv i).symm
  let p (g) : (G.res K).galPts →ₗ[ℤ] G.galPts := G.coindCoord i g
  have he : ⇑(G.evalSlice K D) = fun x =>
      (D.repMap (G.resEval K).onGalPts).H1
        (mapH1 _ ((G.res K).liftSlice D (.ofAlgHom i)) x) := by
    funext x
    rw [evalSlice_apply,(G.res K).bcSlice_apply D (.ofAlgHom i)]
  rw [he]
  exact sliced_shapiro _ (GalAbs.restrict_isOpenEmbedding i)
    ((G.res K).galPtsRes i) (G.resEval K).onGalPts
    p (G.coindCoord_family i) (fun _ => rfl) D

lemma evalSlice_mem_iff (x) :
    G.evalSlice K D x ∈ G.selSlice D ↔ x ∈ (G.res K).selSlice D := by
  rw [mem_selSlice,mem_selSlice,evalSlice_apply,D.incl_H1_repMap,incl_bcSlice,
    (G.res K).galBcH1_algebraMap (GalAbs.lift K L)]
  exact (G.mem_resSha_iff (GalAbs.lift K L) _).symm

/-- Evaluation gives an isomorphism on Selmer groups for any coefficient slice. -/
def selEval : (G.res K).SelSlice D ≃+ G.SelSlice D where
  toEquiv := (Equiv.ofBijective _ (G.evalSlice_bijective K D)).subtypeEquiv
    (fun x => (G.evalSlice_mem_iff K D x).symm)
  map_add' x y := Subtype.ext (map_add (G.evalSlice K D) x.val y.val)

lemma val_selEval (x) : (G.selEval K D x).val = G.evalSlice K D x.val := rfl

lemma selEval_apply (x) : G.selEval K D x =
    (G.resEval K).onSel D ((G.res K).selBc D (algebraMap K L) x) := rfl

lemma selEval_natural {H : GS L} [H.FiniteType] (u : G ⟶ H) (x) :
    H.selEval K D ((resMap K u).onSel D x) = u.onSel D (G.selEval K D x) := by
  rw [selEval_apply,selEval_apply,selBc_natural,
    ← AddMonoidHom.comp_apply, ← onSel_comp, resMap_resEval,onSel_comp]
  rfl

lemma selEval_raise {D D' : Slice} (h : D ≤ D') (x) :
    G.selEval K D' ((G.res K).selRaise h x) = G.selRaise h (G.selEval K D x) := by
  rw [selEval_apply,selEval_apply,selBc_raise,onSel_selRaise]

section
variable [G.IsSmooth] [G.GeomConnected] [(G.res K).IsSmooth] [(G.res K).GeomConnected]
  (n : ℕ) [NeZero n]

lemma selEval_selKummer (x : (G.res K).pts K) :
    G.selEval K (.lev n) ((G.res K).selKummer n x) = G.selKummer n (G.resPts K x) := by
  rw [selEval_apply,selBc_selKummer,onSel_selKummer]
  rfl

lemma selEval_kPri {p : Nat.Primes} (h : Slice.lev n ≤ .pri p) (x : (G.res K).pts K) :
    G.selEval K (.pri p) ((G.res K).kPri h x) = G.kPri h (G.resPts K x) := by
  rw [kPri_eq,kPri_eq,selEval_raise,selEval_selKummer]

end

lemma resSha_apply_bc (x : (G.res K).Sha) :
    G.resSha K x = (G.resEval K).onSha ((G.res K).shaBc (algebraMap K L) x) := by
  apply Subtype.ext
  rw [resSha_apply,NatHom.val_onSha,val_shaBc,
    (G.res K).galBcH1_algebraMap (GalAbs.lift K L)]

lemma selObs_selEval (x) :
    G.selObsSlice D (G.selEval K D x) = G.resSha K ((G.res K).selObsSlice D x) := by
  rw [selEval_apply,selObs_onSel,selObs_selBc,resSha_apply_bc]

end

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
