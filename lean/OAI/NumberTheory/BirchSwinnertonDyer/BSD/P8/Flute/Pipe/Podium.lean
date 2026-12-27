module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Curtain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Tempo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.API
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveLaws

/-!
# A universal point over the modular function field

Make the curve X/ℚ of our rational functions, and use
its Abel map to get a point of the Jacobian. By generation
this is `Bright`. The modular and Galois invariances are
automatic. And any point on any abelian variety with the
same invariances comes from this point by applying a
homomorphism and adding a constant.

Obtain also a `Window` for X after base change to ℂ.

-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct


attribute [local instance] Sch.integral_curve

variable {N : ℕ}

def Universal {A : AV ℚ} (N : ℕ) (x : A.pt (via F)) : Prop :=
  ∀ {B : AV ℚ} (y : B.pt (via F)), Ready N y → ∃ t : A.Hom B, Same y (t.app _ x)

private lemma towerQ {k A : Type} [Field k] [Field A] [Algebra k A] [Algebra (RatFunc k) A]
    [Subsingleton (k →+* A)] : IsScalarTower k (RatFunc k) A :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim ..)
private theorem base (N : ℕ) [NeZero N] :
    ∃ (X : Sch ℚ) (_ : X.IsCurve) (_ : X.pts ℚ), Nonempty (X.ff ≃ₐ[ℚ] curtain N) := by
  obtain ⟨q⟩ := curtain_q (N:=N)
  exact @curve_of_field ℚ _ _ (curtain N) _ _ _ towerQ _
    { q with
      commutes' := fun r =>
        DFunLike.congr_fun (Subsingleton.elim (q.comp (algebraMap ℚ _)) (algebraMap ℚ _)) r }

variable {X : Sch ℚ} [X.IsCurve] (e : X.ff ≃ₐ[ℚ] curtain N)

private def i : X.ff →+* F := (curtain N).val.toRingHom.comp e.toRingEquiv.toRingHom

private def k : X.ff →+* (F.levelField N) :=
  (i e).codRestrict (F.levelField N) fun r => (curtain_rat (e r)).level

private def spot : X.pt (via F) := X.map (i e) (Subsingleton.elim ..) X.eta

private def inner : X.pt (via (F.levelField N)) := X.map (k e) (Subsingleton.elim ..) X.eta


private lemma fixed (g : F →+* F) (h : ∀ f : curtain N, g f = f) :
    X.map g (Subsingleton.elim ..) (spot e) = spot e := by
  have : g.comp (i e) = i e := RingHom.ext fun f => h (e f)
  rw [spot, Sch.map_map]
  congr 1

variable {A : AV ℚ}

private theorem spot_ready (j : X ⟶ A.space) :
    Ready (A:=A) N (j.app _ (spot e)) := by
  have key (g : F →+* F) (h : ∀ f : curtain N, g f = f) :
      A.space.map g (Subsingleton.elim ..) (j.app _ (spot e)) = j.app _ (spot e) := by
    rw [←j.naturality,fixed e g h]
  exact ⟨fun γ hγ => key _ fun f => (curtain_rat f).slash γ hγ,
    fun σ => key _ fun f => (curtain_rat f).gal σ⟩

-- A ready point descends, hence comes from a morphism.
private theorem acts (y : A.pt (via F)) (hy : Ready N y) :
    ∃ f : X ⟶ A.space, f.app _ (spot e) = y := by
  obtain ⟨c,hc⟩ := A.space.exists_affChart_contains y
  obtain ⟨t,ht,rfl⟩ := c.exists_lift hc
  have fix (g : F →+* F)
      (hg : A.space.map g (Subsingleton.elim ..) (A.space.map t ht c.pt)
        = A.space.map t ht c.pt) :
      g.comp t = t := by
    rw [Sch.map_map] at hg
    exact c.map_inj hg
  have rat (s : c.S) : Rational N (t s) := by
    constructor
    · intro γ hγ
      exact DFunLike.congr_fun (fix _ (hy.slash γ hγ)) s
    · intro σ
      exact DFunLike.congr_fun (fix _ (hy.gal σ)) s
  let b := t.codRestrict (curtain N) rat
  let u := e.symm.toRingEquiv.toRingHom.comp b
  obtain ⟨f,hf⟩ := stretch X A.space (A.space.map u (Subsingleton.elim ..) c.pt)
  refine ⟨f, ?_⟩
  have h : (i e).comp u = t := by
    refine RingHom.ext fun s => ?_
    change (e (e.symm (b s))).val = _
    rw [e.apply_symm_apply]
    rfl
  change f.app _ X.eta = _ at hf
  rw [spot, f.naturality, hf, Sch.map_map]
  congr 1

theorem Ready.compare [NeZero N] {y : A.pt (via F)} (hy : Ready N y) {g h : F →+* F}
    (eq : ∀ f, Rational N f → g f = h f) :
    remap g y = remap h y := by
  obtain ⟨Z,hZ,_,⟨e'⟩⟩ := base N
  obtain ⟨f,rfl⟩ := acts e' y hy
  change A.space.map g _ _ = A.space.map h _ _
  rw [←f.naturality,←f.naturality,spot,Sch.map_map,Sch.map_map]
  congr 2
  exact RingHom.ext fun r => eq _ (curtain_rat (e' r))
omit [X.IsCurve] in
private def shift (f : X ⟶ A.space) (c : A.pts ℚ) : X ⟶ A.space where
  app a x := (show A.pt a from f.app _ x) - A.map a rfl c
  naturality := by
    intro S T _ _ a b i h x
    rw [f.naturality]
    change (A.map i h _) - _ = A.map i h _
    subst b
    erw [map_sub,A.toGS.map_map]
    rfl

private theorem universal (j : X ⟶ A.space) (o : X.pts ℚ)
    (univ : ∀ (B : AV ℚ) (f : X ⟶ B.space), f.app (.id ℚ) o = (0 : B.pts ℚ) →
      ∃! h : A.Hom B, j ≫ h.space = f) :
    Universal (A:=A) N (j.app _ (spot e)) := by
  intro B y hy
  obtain ⟨f,rfl⟩ := acts e y hy
  let c : B.pts ℚ := f.app _ o
  have ho : (shift f c).app (.id ℚ) o = (0 : B.pts ℚ) := by
    change c - _ = 0
    erw [B.toGS.map_id,sub_self]
  obtain ⟨t, ht⟩ := (univ B _ ho).exists
  refine ⟨t,B.map (via ℂ) rfl c, ?_⟩
  have h' : (j ≫ t.space).app _ (spot e) = (shift f c).app _ (spot e) := by rw [ht]
  change t.app _ (j.app _ _) = (show B.pt _ from f.app _ _) - _ at h'
  rw [h']
  simp only [konst, remap]
  erw [B.toGS.map_map]
  exact (sub_add_cancel _ _).symm

private lemma nonconstant : ∃ f, i e f ∉ Set.range (algebraMap ℂ F) := by
  let r := algebraMap (RatFunc ℚ) (curtain N) RatFunc.X
  obtain ⟨f,hf⟩ := e.surjective r
  use f
  have hj : i e f = F.j := by
    change (e f).val = _
    rw [hf]
    exact F.baseQ_X
  rw [hj]
  rintro ⟨c,hc⟩
  exact F.transcendental_j (hc ▸ isAlgebraic_algebraMap c)

include e in
private lemma window : Nonempty (Window N (X.bc (algebraMap ℚ ℂ)).ff) := by
  let Y := X.bc (algebraMap ℚ ℂ)
  obtain ⟨b,hb,h⟩ := raised X (algebraMap ℚ ℂ) (i e) (Subsingleton.elim ..) (nonconstant e)
  refine ⟨b,?_,?_⟩
  · intro f γ hγ
    let g := (F.slash (Auto.GQ.int γ)).toAlgHom
    have eq : g.comp b = b := by
      apply Y.eta_inj'
      change Y.mapPts b Y.eta = spot e at hb
      rw [← Sch.mapPts_mapPts, hb]
      exact fixed e _ fun r => (curtain_rat r).slash γ hγ
    exact DFunLike.congr_fun eq f
  · intro r
    obtain ⟨s,rfl⟩ := e.surjective r
    exact h s

theorem level_props (N : ℕ) [NeZero N] :
    Algebra.EssFiniteType ℂ (F.levelField N) ∧ Algebra.trdeg ℂ (F.levelField N) = 1 :=
  field_props (k:=ℂ) (F.over N)

section

variable [NeZero N] {L : Type} [Field L] [Algebra ℂ L]

private def lamp (j : X ⟶ A.space) : A.pt (via (F.levelField N)) := j.app _ (inner e)

private lemma seen [IsAlgClosed L] (x : X.pt (via L)) (j : X ⟶ A.space) :
    let z : A.pt (via L) := j.app _ x
    (∃ b : F.levelField N →ₐ[ℂ] L, remap b.toRingHom (lamp e j) = z) ∨
    ∃ c, konst L c = z := by
  let Y := X.bc (algebraMap ℚ ℂ)
  have nc : ∃ f, k e f ∉ Set.range (algebraMap ℂ (F.levelField N)) := by
    obtain ⟨f,hf⟩ := nonconstant e
    use f
    rintro ⟨c,hc⟩
    exact hf ⟨c,congrArg Subtype.val hc⟩
  obtain ⟨b,hb,-⟩ := raised X (algebraMap ℚ ℂ) _ (Subsingleton.elim ..) nc
  change Y.mapPts b Y.eta = inner e at hb
  rcases all_seen Y b (level_props N).2 x with ⟨u,hu⟩ | ⟨o,ho⟩
  · rw [hb] at hu
    subst x
    left
    exact ⟨u,(j.naturality u.toRingHom (Subsingleton.elim ..) (inner e)).symm⟩
  · subst x
    right
    exact ⟨j.app _ o,(j.naturality _ (Subsingleton.elim ..) o).symm⟩

private lemma bright_sum {M : Type} [CommRing M] [Algebra ℂ M]
    {ι : Type} [Fintype ι] (z : ι → A.pt (via L)) (x : A.pt (via M))
    (h : ∀ i, (∃ b : M →ₐ[ℂ] L, remap b.toRingHom x = z i) ∨ ∃ c, konst L c = z i) :
    ∃ (n : ℕ) (b : Fin n → M →ₐ[ℂ] L), Same (∑ i, z i) (∑ j, remap (b j).toRingHom x) := by
  classical
  let p (i) := ∃ b : M →ₐ[ℂ] L, remap b.toRingHom x = z i
  choose b hb using fun i : Subtype p => i.property
  choose c hc using fun i : {i // ¬ p i} => (h i).resolve_left i.property
  let g := (Fintype.equivFin (Subtype p)).symm
  refine ⟨_,fun j => b (g j), ∑ i, c i, ?_⟩
  rw [map_sum]
  simp only [hb,hc]
  rw [g.sum_comp (fun i => z i.val)]
  exact (Fintype.sum_subtype_add_sum_subtype p z).symm

end

private lemma widen_lamp (j : X ⟶ A.space) : widen (lamp e j) = j.app _ (spot e) := by
  calc
    _ = j.app _ (X.map (F.levelField N).val.toRingHom (Subsingleton.elim ..) (inner e)) :=
      (j.naturality ..).symm
    _ = _ := by rw [inner, Sch.map_map]; rfl

theorem podium (N : ℕ) [NeZero N] :
    ∃ (A : AV ℚ) (x : A.pt (via (F.levelField N))),
      Bright x ∧ Ready N (widen x) ∧ Universal N (widen x) ∧
      ∃ (Y : Sch ℂ) (_ : Y.IsCurve), Nonempty (Window N Y.ff) ∧ A.dim = Y.genus := by
  obtain ⟨X,hX,o,⟨e⟩⟩ := base N
  obtain ⟨A,j,-,hd,univ,gen⟩ := exists_jac X o
  refine ⟨A,lamp e j,?_,?_,?_,X.bc (algebraMap ℚ ℂ),inferInstance,window e,?_⟩
  · intro L _ _ _ y
    obtain ⟨p,rfl⟩ := gen L (via L) y
    exact bright_sum _ _ (fun i => seen e (p i) j)
  · rw [widen_lamp]; exact spot_ready e j
  · rw [widen_lamp]; exact universal e j o univ
  · rw [Sch.genus_bc,hd]

/-! ### Finite-extension variant -/

open IntermediateField


variable {R L P : Type} [Field R] [Field L] [Field P]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra ℂ P]

private lemma collect [Algebra.EssFiniteType ℂ R]
    [Algebra L P] [IsScalarTower ℂ L P] [Algebra.IsAlgebraic L P]
    {ι : Type} [Finite ι] (g : ι → R →ₐ[ℂ] P) :
    ∃ M : IntermediateField L P, FiniteDimensional L M ∧ ∀ i r, g i r ∈ M := by
  obtain ⟨S,hS,h⟩ := fg_def.mp (fg_top_iff.mpr (inferInstance : (Algebra.EssFiniteType ℂ R)))
  let T := ⋃ i, g i '' S
  have : Finite T := (Set.finite_iUnion (fun i => hS.image (g i))).to_subtype
  refine ⟨adjoin L T,finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),?_⟩
  intro i r
  have h' : ⊤ ≤ comap (g i) ((adjoin L T).restrictScalars ℂ) := by
    rw [←h,adjoin_le_iff]
    exact fun s hs => subset_adjoin L T (Set.mem_iUnion.mpr ⟨i,s,hs,rfl⟩)
  exact h' (show r ∈ (⊤ : IntermediateField ℂ R) from trivial)


private lemma bright_fills [Algebra.EssFiniteType ℂ R]
    {x : A.pt (via R)} (hx : Bright x) : Fills x := by
  intro K _ _ y
  let P := AlgebraicClosure K
  obtain ⟨n,g,c,hc⟩ := hx P (remap (algebraMap K P) y)
  obtain ⟨M,hM,h⟩ := collect (L:=K) g
  let j (u) : R →ₐ[ℂ] M :=
    (g u).codRestrict (M.restrictScalars ℂ).toSubalgebra (h u)
  let t := M.val.restrictScalars ℂ
  refine ⟨M,inferInstance,inferInstance,IsScalarTower.toAlgHom ℂ K M,
    RingHom.finite_algebraMap.mpr hM,n,j,c,?_⟩
  have : Function.Injective (remap (A:=A.toGS) t.toRingHom) :=
    GS.map_injective_sep _ t.injective _
  apply this
  rw [remap_remap, map_add, remap_konst, map_sum]
  simp only [remap_remap]
  exact hc

lemma fills [NeZero N] {x : A.pt (via (F.levelField N))} (hx : Bright x) : Fills x := by
  have := (level_props N).1
  exact bright_fills hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
