module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DivisionReading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddLift

/-!
# The first-order division map

We build it from multiplication of lifts, before proving it agrees with
the Lie chart projection through period comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Hodge Filter Topology
open scoped TensorProduct

variable {p : Nat.Primes}

namespace GS

variable (K : Base p) (Y : GS K) [Y.IsSemiAV] (l : Module.Dual K Y.Lie)

def qTateInt : Y.Tp p →ₗ[ℤ_[p]] Jet p 2 where
  toFun v := (Y.jetReading K l).division p (Y.tpCp K v)
  map_add' x y := by
    rw [map_add, (Y.jetReading K l).division_add p (Y.jet_hasLifts K l)]
  map_smul' a x := by
    rw [map_smul, (Y.jetReading K l).division_smul p (Y.jet_hasLifts K l)]
    exact algebraMap_smul ℚ_[p] a _

def qTate : Y.Vp p →ₗ[ℚ_[p]] Jet p 2 :=
  (Y.qTateInt K l).liftBaseChange ℚ_[p]

lemma qTate_one (v : Y.Tp p) :
    Y.qTate K l ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v) =
      (Y.jetReading K l).division p (Y.tpCp K v) := by
  rw [qTate,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

lemma qTate_error {ι : Type} (v : ι → Y.Tp p) (j : ι → ℕ) (u : ι → Y.pts (Jet p 2))
    (hu : u ∈ Y.bddFamiliesOver _ _)
    (he : ∀ i, Y.thetaPt K (u i) = Y.tpCp K (v i) (j i)) :
    ∃ C : ℝ, ∀ i,
      ‖Y.qTate K l ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v i) + Y.jetDelta K l (p.val ^ j i • u i)‖ ≤
        C * ‖(p.val : ℚ_[p])‖ ^ j i := by
  simp only [qTate_one]
  exact (Y.jetReading K l).division_error p (Y.jet_hasLifts K l)
    (fun i => Y.tpCp K (v i)) j hu he

lemma theta_qTate (v : Y.Vp p) : Jet.θ (Y.qTate K l v) = 0 := by
  induction v using _root_.TensorProduct.inductionOn with
  | add => simp_all
  | tmul a v =>
    obtain ⟨u,hu,he⟩ := (Y.jetReading K l).exists_lift p (Y.jet_hasLifts K l) (Y.tpCp K v)
    have h := (Y.jetReading K l).tendsto_division p (Y.jet_hasLifts K l) _ hu he
    have hh := (Jet.continuous_θ p).continuousAt.tendsto.comp h
    rw [show a = a • (1 : ℚ_[p]) from by simp,
      ← TensorProduct.smul_tmul',map_smul,qTate_one]
    change (Jet.θ.restrictScalars ℚ_[p]) _ = _
    rw [map_smul]
    exact (congrArg (a • ·) (tendsto_nhds_unique hh
      (tendsto_const_nhds.congr (fun _ => (Y.theta_jetDelta K l _).symm)))).trans (smul_zero _)

end GS

namespace Hodge.Base

variable (K : Base p)

def actJet (g : GalAbs K) : Jet p 2 →ₐ[K] Jet p 2 :=
  { MulSemiringAction.toRingHom _ _ (K.iota g) with
    commutes' := fun x => by
      change K.iota g • algebraMap _ _ x = _
      rw [IsScalarTower.algebraMap_apply K (BDRPlus p) (Jet p 2), ← Jet.algebraMap_smul]
      congr 1
      apply BDRPlus.inj p
      rw [BDRPlus.algebraMap_smul, ← IsScalarTower.algebraMap_apply,K.smul_algebraMap] }

end Hodge.Base

namespace GS

variable (K : Base p) (Y : GS K)

lemma thetaPt_galois (g : GalAbs K) (x : Y.pts (Jet p 2)) :
    Y.thetaPt K (Y.mapPts (K.actJet g) x) = Y.mapPts (K.actCp g) (Y.thetaPt K x) := by
  rw [thetaPt,mapPts_mapPts,mapPts_mapPts]
  exact Y.map_congr (RingHom.ext (Jet.θ_smul _)) x

variable [Y.IsSemiAV] (l : Module.Dual K Y.Lie)

lemma jetDelta_galois (g : GalAbs K) (x) (hx : Y.thetaPt K x = 0) :
    Y.jetDelta K l (Y.mapPts (K.actJet g) x) = K.iota g • Y.jetDelta K l x := by
  have ht : Jet.tangentIdeal p ≤ (Jet.tangentIdeal p).comap (K.actJet g) := by
    intro z hz
    change Jet.θ z = 0 at hz
    change Jet.θ (K.iota g • z) = 0
    rw [Jet.θ_smul,hz,smul_zero]
  rw [jetDelta_eq K Y l hx,jetDelta_eq K Y l (by rw [thetaPt_galois,hx,map_zero])]
  have := congrArg Subtype.val (Y.sqLogCoord_map (Jet.tangentIdeal_sq p)
    (K.actJet g) ht (Jet.tangentIdeal_sq p) l ⟨x,Y.mem_tangentIdeal K _ hx⟩)
  exact this

omit [Y.IsSemiAV] in
lemma bdd_jet_galois (g : GalAbs K) (x : ℕ → Y.pts (Jet p 2))
    (hx : x ∈ Y.bddFamiliesOver _ _) :
    Y.mapPts (K.actJet g) ∘ x ∈ Y.bddFamiliesOver _ _ := by
  refine Y.map_mem_bddFamilies _ ?_ (K.actJet g).comp_algebraMap hx
  intro c
  refine ⟨c,fun z hz => ?_⟩
  change ‖K.iota g • z‖ ≤ c
  rwa [← dist_zero_right, ← smul_zero (K.iota g), (isometry_smul (Jet p 2) (K.iota g)).dist_eq z 0,dist_zero_right]

lemma qTate_galois (g : GalAbs K) (v : Y.Vp p) :
    Y.qTate K l ((Y.VpRep p).ρ g v) = K.iota g • Y.qTate K l v := by
  induction v using _root_.TensorProduct.inductionOn with
  | add => simp_all [smul_add]
  | tmul a v =>
    rw [show a = a • (1 : ℚ_[p]) from by simp, ← TensorProduct.smul_tmul',
      map_smul,map_smul,map_smul,smul_comm (K.iota g) a]
    apply congrArg (a • ·)
    change Y.qTate K l ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.TpRep p).ρ g v) = _
    rw [qTate_one,qTate_one]
    rw [show Y.tpCp K _ = Tate.map (Y.mapPts (K.actCp g)) (Y.tpCp K v)
      from Tate.ext (Y.tpCp_galois K g v)]
    exact (Y.jetReading K l).division_naturality p (Y.jet_hasLifts K l)
      (Y.jetReading K l) (Y.mapPts (K.actJet g)) _ (K.iota g • ·)
      (continuous_const_smul _) (Y.thetaPt_galois K g)
      (Y.jetDelta_galois K l g) (Y.bdd_jet_galois K g) (Y.jet_hasLifts K l) _

end GS

namespace Hodge

/-- Agreement between a BDR-value and a jet. Also says BDR-value is regular. -/
def MatchesJet {n : ℕ} (x : BDR p) (y : Jet p n) : Prop :=
  ∃ z : BDRPlus p, algebraMap _ _ z = x ∧ algebraMap _ _ z = y

namespace MatchesJet
variable {n : ℕ} {x x' : BDR p} {y y' : Jet p n}

lemma unique (h : MatchesJet x y) (h' : MatchesJet x y') : y = y' := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨z',e,rfl⟩ := h'
  rw [BDRPlus.inj p e]

lemma algebraMap (z : BDRPlus p) :
    MatchesJet (algebraMap _ _ z) (algebraMap _ (Jet p n) z) :=
  ⟨z,rfl,rfl⟩

lemma zero : MatchesJet (0 : BDR p) (0 : Jet p n) :=
  ⟨0,map_zero _,map_zero _⟩

lemma add (h : MatchesJet x y) (h' : MatchesJet x' y') :
    MatchesJet (x+x') (y+y') := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨z',rfl,rfl⟩ := h'
  exact ⟨z+z',map_add .., map_add ..⟩

lemma sub (h : MatchesJet x y) (h' : MatchesJet x' y') :
    MatchesJet (x-x') (y-y') := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨z',rfl,rfl⟩ := h'
  exact ⟨z-z',map_sub ..,map_sub ..⟩

lemma mul (h : MatchesJet x y) (h' : MatchesJet x' y') :
    MatchesJet (x*x') (y*y') := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨z',rfl,rfl⟩ := h'
  exact ⟨z*z',map_mul ..,map_mul ..⟩

lemma galois (h : MatchesJet x y) (g : Gp p) :
    MatchesJet (g • x) (g • y) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨g • z, BDRPlus.algebraMap_smul .., Jet.algebraMap_smul ..⟩

end MatchesJet

/-- Test equality of period functionals on de Rham invariants. -/
lemma IsDR.eq_pure_of_eq_dr {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
    (h : IsDR K V) (q q' : Periods p V →ₗ[BDR p] BDR p)
    (e : ∀ d : DR K V, q d.val = q' d.val)
    (v : V) : q (Periods.pure p V v) = q' (Periods.pure p V v) := by
  refine Submodule.span_induction (p := fun x _ => q x = q' x)
    ?_ ?_ ?_ ?_ (h.spans v)
  · rintro _ ⟨x,hx,b,-,rfl⟩
    rw [map_smul,map_smul, show q x = _ from e ⟨x,hx⟩]
  · simp
  · intros; simp_all only [map_add]
  · intro r x _ hx
    rw [← algebraMap_smul (BDR p),map_smul,map_smul,hx]

end Hodge

namespace GS

variable (K : Base p) (Y : GS K) [Y.IsSemiAV]

/-- A candidate logarithm chart satisfies the division formula when
projection through period comparison agrees to first order
with the multiplication limit, in every Lie coordinate. -/
def HasDivision (L : Tangent K (Y.VpRep p) →ₗ[K] Y.Lie) : Prop :=
  ∀ l : Module.Dual K Y.Lie, ∃ q : Periods p (Y.VpRep p) →ₗ[BDR p] BDR p,
    (∀ d : DR K (Y.VpRep p), q d.val = algebraMap _ _ (l (L (Tangent.mk K _ d)))) ∧
    ∀ v, MatchesJet (q (Periods.pure p _ v)) (Y.qTate K l v)

variable {K Y} in
lemma HasDivision.matches {L} (hd : Y.HasDivision K L) (hY : IsDR K (Y.VpRep p))
    (l : Module.Dual K Y.Lie) (q : Periods p (Y.VpRep p) →ₗ[BDR p] BDR p)
    (he : ∀ d : DR K (Y.VpRep p), q d.val = algebraMap _ _ (l (L (Tangent.mk K _ d)))) (v) :
    MatchesJet (q (Periods.pure p _ v)) (Y.qTate K l v) := by
  obtain ⟨q',he',hh⟩ := hd l
  rw [hY.eq_pure_of_eq_dr q q' (by intro; rw [he,he'])]
  exact hh v

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
