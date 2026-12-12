module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Action
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Puncture
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Interpolation
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Thin
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Curve

/-!
# Algebraicity of the scaling action

Curve lemma for each orbit. Then interpolation on the sparse roots-of-unity
samples (rational-step thin relations).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

omit [DomainLaws] in
lemma sparse_thin {A B : PointedDomain} {K : A.Level} {L : B.Level}
    (hk : A.IntegralNeat K) (hl : B.IntegralNeat L) (s : System) :
    Sparse (fun a b => ∃ x y, A.proj s K x = a ∧ B.proj s L y = b ∧ Thin (A.h x) (B.h y) 0) := by
  obtain ⟨C,count,h,cover⟩ := Needs.relations s hk hl 0
  refine ⟨C,count,Subtype.val,fun i => ⟨(h _ i.property).1.zk,
    fun x => dimZ_eq_zero.mp (Nat.eq_zero_of_le_zero ((h _ i.property).2.1 x))⟩,?_⟩
  rintro _ _ ⟨x,y,rfl,rfl,ht⟩
  obtain ⟨Z,hZ,m⟩ := cover x y ht
  exact ⟨⟨Z,hZ⟩,m⟩

lemma orbit_morph (x) : Morph (fun t : Puncture => T.scale t x) := by
  obtain ⟨C,count,h,cover⟩ := Needs.relations s T.crispJ T.crispJ 1
  have : Countable C := count
  refine morph_of_curve (fun t => T.scale t x)
    (fun t ht => (T.scale_hol (x,t) ht).comp (regAt_const.prodMk regAt_id))
    (T.finite_scale x) (fun i : C => Prod.mk x ⁻¹' i.val)
    (fun i => ⟨(h _ i.property).1.preimage ((Morph.const x).prodMk .id),
      (h _ i.property).2.1 x⟩) ?_
  intro t ht
  obtain ⟨a,rfl⟩ := T.π_surj x
  obtain ⟨Z,hZ,m⟩ := cover _ _ (S.thin_step T.k (blog t) a)
  refine ⟨⟨Z,hZ⟩,?_⟩
  rw [← wind_blog ht,T.scale_wind]
  exact m

/-- Rational translations on ℂˣ. -/
def ratWind (q : ℚ) : Puncture := ⟨wind q, wind_ne _⟩

omit [Needs] [DomainLaws] in
lemma ratWind_dense : zcl (range ratWind) = univ := by
  apply zcl_puncture
  intro hf
  apply wind_infinite
  exact (hf.image Subtype.val).subset (by rintro _ ⟨q,rfl⟩; exact ⟨_,mem_range_self q,rfl⟩)

def track (x : T.X) (t : Puncture) := (t, T.scale t x)

lemma track_sparse : Sparse (fun x p => p ∈ T.track x '' range ratWind) := by
  refine (Sparse.any (fun q => (Sparse.graph (Morph.const (ratWind q))).prod
    (sparse_thin T.crispJ T.crispJ s))).mono ?_
  rintro x _ ⟨_,⟨q,rfl⟩,rfl⟩
  obtain ⟨a,rfl⟩ := T.π_surj x
  exact ⟨q,rfl,a,_,rfl,(T.scale_wind q a).symm,S.thin_step_rat _ q _⟩

lemma scale_morph : Morph (fun p : T.X × Puncture => T.scale p.2 p.1) := by
  refine morph_interpolate (S := fun x => T.track x '' range ratWind) T.track_sparse
    (smooth_prod (DomainLaws.smooth T.crispJ s) smooth_puncture) morph_snd morph_fst
    (fun p => (T.scale_hol (p.1,p.2) p.2.property).comp
      (f := fun p : T.X × Puncture => (p.1,p.2.val))
      (regAt_fst.prodMk (regAt_subtype_val.comp regAt_snd))) ?_
  rintro ⟨x,t⟩
  have cl : ClosedImm (T.track x) := (T.orbit_morph x).closedImm_graph
  change UniqueAbove (zcl (T.track x '' range ratWind)) t _
  rw [← cl.image_zcl,ratWind_dense,image_univ]
  refine ⟨⟨t,rfl⟩,?_⟩
  rintro y ⟨u,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
