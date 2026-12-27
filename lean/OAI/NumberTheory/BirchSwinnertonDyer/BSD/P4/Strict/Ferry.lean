module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Sortie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural
public import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.OverH
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Category Preadditive Common

section

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (φ : C ⥤ D) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]

variable {U V J : CochainComplex C ℤ} {A B E : CochainComplex D ℤ}
  {i : U ⟶ V} {p : V ⟶ J} {i' : A ⟶ B} {p' : B ⟶ E}
  (ses : IsSES i p) (ses' : IsSES i' p')
  (a : (φ.mapHomologicalComplex _).obj U ⟶ A)
  (b : (φ.mapHomologicalComplex _).obj V ⟶ B)
  (c : (φ.mapHomologicalComplex _).obj J ⟶ E)
  (hi : (φ.mapHomologicalComplex _).map i ≫ b = a ≫ i')
  (hp : (φ.mapHomologicalComplex _).map p ≫ c = b ≫ p')
include ses ses' b hi hp

private lemma overH_δ (k m : ℤ) (e : k+1=m) :
    φ.map (ses.δ' k m e) ≫ overH φ a m =
      overH φ c k ≫ ses'.δ' k m e := by
  rw [overH, overH, ← assoc, ses.map_δ' φ, assoc, assoc,
    (ses.mapComplex φ).δ'_natural ses' a b c hi.symm hp.symm]

private lemma ferry {R : C} {T : D}
    (j : R ⟶ J.X 0) (hj : j ≫ J.d 0 1 = 0)
    (y : R ⟶ V.X 0) (hy : y ≫ p.f 0 = j)
    (z : R ⟶ U.X 1) (hz : z ≫ i.f 1 = y ≫ V.d 0 1)
    (r : T ⟶ φ.obj R) (N : ℕ) (t : T ⟶ A.X 0) :
    A.IsRep (𝟭 _) 1
      (N • (r ≫ φ.map z ≫ a.f 1) + t ≫ A.d 0 1)
      (N • (r ≫ φ.map (U.clsHom 1 z (ses.cycleHom_of_lift 0 1 y z hz)) ≫ overH φ a 1)) := by
  rw [← ses.clsHom_δ' 0 1 rfl j hj y hy z hz, φ.map_comp, assoc,
    overH_δ φ ses ses' a b c hi hp, map_clsHom_overH_assoc]
  -- Downstairs connecting class of the cycle from the unit.
  -- Use the corrected lift, not the uncorrected one.
  rw [← nsmul_comp, ← nsmul_comp, ← assoc _ _ (ses'.δ' ..), comp_clsHom]
  let lift := (N • r) ≫ φ.map y ≫ b.f 0
  let edge := (N • r) ≫ φ.map z ≫ a.f 1
  have hl : (lift + t ≫ i'.f 0) ≫ p'.f 0 = (N • r) ≫ φ.map j ≫ c.f 0 := by
    have hp0 : φ.map (p.f 0) ≫ c.f 0 = b.f 0 ≫ p'.f 0 :=
      congrArg (fun m => m.f 0) hp
    unfold lift
    rw [add_comp, assoc t, (ses'.f 0).zero, comp_zero, add_zero,
      assoc, assoc, ← hp0, ← φ.map_comp_assoc, hy]
  have he : (edge + t ≫ A.d 0 1) ≫ i'.f 1 =
      (lift + t ≫ i'.f 0) ≫ B.d 0 1 := by
    have hi1 : φ.map (i.f 1) ≫ b.f 1 = a.f 1 ≫ i'.f 1 :=
      congrArg (fun m => m.f 1) hi
    unfold lift edge
    rw [add_comp, add_comp, assoc t, assoc t, i'.comm]
    rw [assoc, assoc, ← hi1, ← φ.map_comp_assoc, hz,
      assoc _ _ (B.d 0 1), assoc _ _ (B.d 0 1), b.comm, φ.map_comp_assoc]
    rfl
  rw [ses'.clsHom_δ' _ _ _ _ _ _ hl _ he]
  exact isRep_clsHom ..

end

open Reverb

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} (s : Springlet X)

local notation "R" => ℤ_[p]
local notation "one" => MatRep.triv ℤ_[p] (GalAbs ℚ_[p]) Unit

namespace Ferry

abbrev inc : LRep.of X.toCRep ⟶ LRep.of s.E.toCRep := ⟨s.inj.hom⟩
abbrev pr : LRep.of s.E.toCRep ⟶ LRep.of (one).toCRep := ⟨s.proj.hom⟩


/-- The ambient extension lift. -/
def raised : s.E.toCRep.Amb (ratPlace p).loc 0 :=
  ⟨⟨fun x => s.ta (x 0), s.continuous_ta.comp (continuous_apply 0)⟩, fun x h => s.ta_mul (x 0) h⟩

lemma differential :
    (s.inj.hom.ambient (ratPlace p).loc).f 1 s.aural =
      (s.E.toCRep.ambient (ratPlace p).loc).d 0 1 (raised s) := by
  erw [CRep.ambient_d]
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change s.inj.hom (s.aural.1 x) = Simplex.δ (raised s).1 x
  rw [s.aural_ta]
  simp [Simplex.δ, Fin.sum_univ_two, raised, sub_eq_add_neg]

variable (p) in
def flag : (one).toCRep.Amb (ratPlace p).loc 0 :=
  ⟨⟨fun _ _ => 1, continuous_const⟩, fun _ _ => by
    dsimp only [ContinuousMap.coe_mk]
    rw [MatRep.toCRep_ρ_apply, MatRep.triv_act, Matrix.one_mulVec]⟩

lemma flag_cycle :
    ((one).toCRep.ambient (ratPlace p).loc).d 0 1 (flag p) = 0 := by
  erw [CRep.ambient_d]
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change Simplex.δ (flag p).1 x = 0
  simp [Simplex.δ, Fin.sum_univ_two, flag]

lemma image_one :
    (s.proj.hom.ambient (ratPlace p).loc).f 0 (raised s) = flag p := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change s.proj.hom ((raised s).1 x) = fun _ => 1
  rw [s.proj_apply]
  funext k
  cases k
  exact s.ta_last _

private lemma vector_match {U V : ModuleCat.{0} R} {x : U} {y : V}
    {f : U ⟶ V} (e : f x = y) :
    vector x ≫ f = vector y := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f (vector x (1 : R)) = vector y (1 : R)
  rw [vector_one, e, vector_one]

lemma corrected {D : Type*} [Category* D] [Abelian D]
    (φ : ModuleCat.{0} R ⥤ D) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    {U : CochainComplex D ℤ}
    {a : (φ.mapHomologicalComplex _).obj (X.toCRep.ambient (ratPlace p).loc) ⟶ U}
    (srt : Sortie φ (ratPlace p).loc (LRep.of X.toCRep) U a)
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (l : (X.toCRep.ambient (ratPlace p).loc) ⟶ K)
    (z : K.X 1) (hz : K.d 1 2 z = 0) (e : l.f 1 s.aural = z)
    (m : φ.obj (K.homology 1) ⟶ U.homology 1)
    (sq : φ.map (homologyMap l 1) ≫ m = overH φ a 1)
    {T : D} (r : T ⟶ φ.obj (ModuleCat.of R R)) (N : ℕ) (t : T ⟶ U.X 0) :
    U.IsRep (𝟭 _) 1
      (N • (r ≫ φ.map (vector s.aural) ≫ a.f 1) + t ≫ U.d 0 1)
      (N • (r ≫ φ.map (vector (K.cls 1 z hz)) ≫ m)) := by
  have seq := s.ses.ambient_of_slice (ratPlace p).loc _ Springlet.sigma_mul
  have lift : vector s.aural ≫ (s.inj.hom.ambient (ratPlace p).loc).f 1 =
      vector (raised s) ≫ (s.E.toCRep.ambient (ratPlace p).loc).d 0 1 :=
    (vector_match (differential s)).trans (vector_match rfl).symm
  have cycle := seq.cycleHom_of_lift 0 1 _ _ lift
  have through : (X.toCRep.ambient (ratPlace p).loc).clsHom 1 (vector s.aural) cycle ≫
      homologyMap l 1 = vector (K.cls 1 z hz) := by
    rw [← clsHom_vector, clsHom_homologyMap]
    exact clsHom_congr _ _ (vector_match e)
  have right : IsSES (srt.e.hom ≫ srt.F.map (inc s)) (srt.F.map (pr s)) :=
    (srt.ses (f := inc s) (g := pr s) s.ses).of_iso srt.e.symm (.refl _) (.refl _) (by simp) (by simp)
  rw [← through, φ.map_comp_assoc, sq]
  exact ferry φ seq right a (srt.ev (LRep.of s.E.toCRep)) (srt.ev (LRep.of (one).toCRep))
    ((srt.natural (inc s)).trans (by rw [← srt.comm, assoc])) (srt.natural (pr s))
    (vector (flag p)) (vector_cycle flag_cycle)
    (vector (raised s)) (vector_match (image_one s)) _ lift _ _ _

end Ferry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
