module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale

/-!
# Selecting a chain of tracks by tangent interpolation
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Camera I} {W : Site}

open BSD.P2

variable {G : GS ℚ}



open Sch

namespace Chain



variable {d : ℕ}

lemma smooth_of_iso {X Y : Sch Ω} (u : X ⟶ Y)
    [Smooth Y.scheme.hom]
    (h : ∀ {A : Type} [CommRing A] (a : Ω →+* A), Function.Bijective (u.app a)) :
    Smooth X.scheme.hom := by
  have := (isIso_scheme_iff u).mpr ((isIso_iff_app u).mpr h)
  rw [← Over.w u.scheme]; infer_instance

lemma smooth_pi (V : Fin d → Sch Ω) (h : ∀ j, Smooth (V j).scheme.hom) :
    Smooth (Sch.pi V).scheme.hom := by
  induction d with
  | zero =>
    have : Smooth (GS.trivial Ω).space.scheme.hom :=
      inferInstanceAs (Smooth (GS.trivial Ω).scheme.hom)
    let u : Sch.pi V ⟶ (GS.trivial Ω).space :=
      { app := fun _ _ => (), naturality := fun _ _ _ => rfl }
    apply smooth_of_iso u
    exact fun _ => ⟨fun _ _ _ => funext (fun j => Fin.elim0 j),fun _ => ⟨fun j => Fin.elim0 j,rfl⟩⟩
  | succ d ih =>
    let X := V 0
    let Y := Sch.pi (fun j : Fin d => V j.succ)
    have : Smooth Y.scheme.hom := ih _ (fun _ => h _)
    have : Smooth (X.prodFst Y).scheme.left :=
      MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod _ _).flip inferInstance
    have : Smooth (X.prod Y).scheme.hom := by
      rw [← Over.w (X.prodFst Y).scheme]; infer_instance
    let u : Sch.pi V ⟶ X.prod Y :=
      prodLift (piπ _ _) (piLift (fun _ => piπ _ _))
    exact smooth_of_iso u fun a => (Fin.consEquiv (fun j => (V j).pt a)).symm.bijective


lemma dim_pi (V : Fin d → Sch Ω)
    [∀ j, SmoothOfRelativeDimension 1 (V j).scheme.hom] (z : (Sch.pi V).pts Ω) :
    Module.finrank Ω ((Sch.pi V).Tangent z) = d := by
  have h j := SmoothOfRelativeDimension.smooth 1 (V j).scheme.hom
  have h' j := (V j).tangent_finite_local (z j)
  let p : (Sch.pi V).Tangent z →ₗ[Ω] ∀ j, (V j).Tangent (z j) :=
    LinearMap.pi fun j => (piπ V j).tangent z
  have hp : Function.Bijective p := by
    constructor
    · exact fun _ _ e => Subtype.ext (funext fun j => congrArg Subtype.val (congrFun e j))
    · intro v
      exact ⟨⟨fun j => (v j).val,funext (fun j => (v j).property)⟩,rfl⟩
  rw [(LinearEquiv.ofBijective p hp).finrank_eq,Module.finrank_pi_fintype]
  exact (Finset.sum_congr rfl (fun j _ => (V j).finrank_tangent 1 _)).trans (by simp)

lemma tangent_bijective {X Y : Sch Ω} (u : X ⟶ Y)
    {x : X.pts Ω} {y : Y.pts Ω} (e : u.onPts Ω x = y)
    (h : Function.Bijective (u.tangentTo e)) :
    Function.Bijective (u.tangent x) := by subst y; exact h

attribute [local instance] Track.pt_space smooth_U

abbrev Target (G : GS ℚ) := (ΩG G).space
abbrev T (G : GS ℚ) := (Target G).Tangent (0 : (Target G).pts Ω)


lemma line [G.IsSplitSemiAV] (v : T G) :
    ∃ W, ∃ t : Track G W, ∃ z : W.U.pts Ω,
      t.f.onPts Ω z = 0 ∧ ∃ p : W.U.Tangent z, t.f.app _ p.val = v.val := by
  obtain ⟨W,t,p,hp,hz,_⟩ := Track.exists_track
    (G := G) ⟨v.val,v.property⟩ 0
  exact ⟨W,t,_,hz,⟨p,rfl⟩,hp⟩

variable {V : Fin d → Site} (t : ∀ j, Track G (V j))
abbrev Space (V : Fin d → Site) := Sch.pi fun j => (V j).U

def sum : Space V ⟶ Target G where
  app _ x := ∑ j, (t j).f.app _ (x j)
  naturality i h x := by
    change (∑ j, (t j).f.app _ _) = (ΩG G).map _ _ (∑ j, (t j).f.app _ _)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => (t j).f.naturality i h (x j))

variable (z : (Space V).pts Ω) (hz : ∀ j, (t j).f.onPts Ω (z j) = 0)

include hz

lemma sum_zero : (sum t).onPts Ω z = 0 :=
  Finset.sum_eq_zero (s := Finset.univ) fun j _ => hz j


lemma tangent_range (v : T G) (j : Fin d) (p : (V j).U.Tangent (z j))
    (hp : (t j).f.app _ p.val = v.val) :
    v ∈ LinearMap.range ((sum t).tangentTo (sum_zero t z hz)) := by
  let y : ∀ i, (V i).U.Tangent (z i) := Pi.single j p
  let x : (Space V).Tangent z :=
    ⟨fun i => (y i).val,funext (fun i => (y i).property)⟩
  refine ⟨x,Subtype.ext ?_⟩
  change (∑ i, (t i).f.app _ (y i).val) = v.val
  unfold y
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]; exact hp
  · intro i _ hi
    have e := congrArg Subtype.val (((t i).f.tangentTo (hz i)).map_zero)
    rw [Pi.single_eq_of_ne hi]
    exact e.trans (map_zero ((ΩG G).map _ _))
  · exact fun h => (h (Finset.mem_univ _)).elim


omit hz
variable [G.IsSplitSemiAV]

lemma smooth_target : Smooth (Target G).scheme.hom :=
  inferInstanceAs (Smooth (ΩG G).scheme.hom)

lemma smooth_space : Smooth (Space V).scheme.hom :=
  smooth_pi _ fun _ => SmoothOfRelativeDimension.smooth 1 _

attribute [local instance] smooth_target smooth_space

lemma exists_tracks (B : Module.Basis (Fin d) Ω (T G)) :
    ∃ (V : Fin d → Site) (t : ∀ j, Track G (V j)) (z : (Space V).pts Ω),
      (∀ j, (t j).f.onPts Ω (z j) = 0) ∧
      ∃ O : (Space V).OpenSub, O.contains z ∧ Etale (O.ι ≫ sum t).scheme.left := by
  choose V t z hz hp using fun j => line (B j)
  refine ⟨V,t,z,hz,((sum t).bijective_tangent_iff z).mp ?_⟩
  have := (Space V).tangent_finite_local z
  have := (Target G).tangent_finite_local (0 : (Target G).pts Ω)
  apply tangent_bijective _ (sum_zero t z hz)
  have hs : Function.Surjective ((sum t).tangentTo (sum_zero t z hz)) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    obtain ⟨p,h⟩ := hp j
    exact tangent_range t z hz (B j) j p h
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((dim_pi _ z).trans (by simpa using (Module.finrank_eq_card_basis B).symm))).mpr hs,hs⟩


/-- Tracks at zero. -/
def Tracks (S : Camera I) (y : I → G.pts Ω) :=
  S.scene.scalar.Tracks (Target G) 0 y

variable {y : I → G.pts Ω}

omit [G.IsSplitSemiAV] in
lemma Tracks.neg (h : Tracks S y) : Tracks S (fun i => -y i) := by
  let u : Target G ⟶ Target G :=
    { app := fun _ x => -x, naturality := fun i w x => (map_neg ((ΩG G).map i w) x).symm }
  unfold Tracks
  rw [← neg_zero (G := (Target G).pts Ω)]
  exact Control.Tracks.map h u

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]
    [CompleteSpace K] [IsAlgClosed K]

lemma chain (P : Patch G) (f : Lens K S) (h : Tracks S y) :
    ∃ (L : GLimits) (δ : Fin L.d → I → G.pts Ω),
      (∀ j, Tracks S (δ j)) ∧
      ∀ (H : ℝ) (Q : ℕ+ → G.pts K → Prop), P.Law (algebraMap ℚ K) Q →
        ∀ᶠ i in S.base, ∃ A : GChain G L (y i), ∀ j,
          A.δ j = δ j i ∧ f.Focus Q L.c H i (A.leg j) := by
  have := (Target G).tangent_finite_local (0 : (Target G).pts Ω)
  obtain ⟨V,t,z,hz,O,ho,het⟩ := exists_tracks (Module.finBasis Ω (T G))
  have h' := h.neg
  unfold Tracks at h'
  rw [← sum_zero t z hz] at h'
  obtain ⟨x,hx,e⟩ := S.scene.scalar_hasLift.etale (O.ι ≫ sum t) (x := ⟨z,ho⟩) h'

  have tx (j) : S.scene.scalar.Tracks (V j).U (z j) (fun i => (x i).1 j) :=
    hx.map (O.ι ≫ piπ _ j)
  let δ (j) (i) : G.pts Ω := -((t j).f.onPts Ω ((x i).1 j))
  choose M b k using fun j => f.leg P (t j) (hz j) (tx j) (δ := δ j) (fun _ => rfl)
  obtain ⟨c,hc⟩ := (Set.finite_range b).bddAbove
  refine ⟨⟨_,M,fun _ => Track.weight G,max c 1,by positivity⟩,δ,?_,?_⟩
  · have k (j) : Tracks S (G := G) (fun i => (t j).f.onPts Ω ((x i).1 j)) := by
      unfold Tracks
      rw (occs := .pos [1]) [← hz j]
      exact (tx j).map (t j).f
    exact fun j => (k j).neg
  · intro H Q hQ
    filter_upwards [e,eventually_all.mpr fun j => k j H Q hQ] with i hi hl
    choose L hM hD foc using hl
    have total : ∑ j, δ j i = y i := by
      apply neg_injective
      simp only [← Finset.sum_neg_distrib,δ,neg_neg]
      exact hi
    exact ⟨⟨_, L,total,hM,hD⟩,fun j => ⟨rfl,(foc j).mono
      ((hc (Set.mem_range_self j)).trans (le_max_left ..))⟩⟩

end Chain
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
