module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam.Hom.Directional
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Relay
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.RZAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam.DK
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.AtPrime
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec

/-!
# Proof of the Riemann–Zariski criterion
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open CategoryTheory Riemann

variable {R Ω : Type} [CommRing R] [Field Ω] (x : R →+* Ω)
  {A B : Coeff (spec R)}

def arrow (f : A.Hom B) : (watch x A).Hom (watch x B) where
  app D := f.app (place x D)
  comm h := f.natural _ (sub h)

def Fade (A : Coeff (spec R)) :=
  ∀ (D : Patch x.range), FG x.range D.val →
    ∀ (V : ValuationSubring Ω), D.val ≤ V.toSubring →
      ∀ (i : ℕ) (z : (A.val (place x D)).H i),
      ∃ E : Patch x.range, E.val ≤ V.toSubring ∧ FG x.range E.val ∧
        ∃ h : D ≤ E, (A.r (place x D) (sub h)).H i z = 0

lemma of_fade {f : A.Hom B} (g : Fade x f.fiber) : (arrow x f).ValQI where
  inj D a V b i y hy := by
    obtain ⟨z,rfl⟩ := ((f.app (place x D)).exact_out i y).mp hy
    obtain ⟨E,m,q,h,e⟩ := g D a V b i z
    exact ⟨E,m,q,h,
      ((f.outFiber.H i).natural _ (sub h) z).trans ((congrArg _ e).trans (map_zero _))⟩
  surj D a V b i y := by
    obtain ⟨E,m,q,h,e⟩ := g D a V b (i+1) ((f.app (place x D)).loop i y)
    exact ⟨E,m,q,h,((f.app (place x E)).exact_loop i _).mp
      (((f.loop i).natural _ (sub h) y).symm.trans e)⟩

lemma unit [Concrete] (B : Coeff (spec R)) :
    (arrow x (B.unit zariski)).ValQI := by
  apply of_fade
  intro D g V m i z
  let p := PrimeSpectrum.comap (Subring.inclusion m) (IsLocalRing.closedPoint V)
  obtain ⟨s,hs,h⟩ := fiber_zero
    ((B.pull (place x D)).local_unit zariski) i z p
  obtain ⟨u,e⟩ := (IsLocalRing.notMem_maximalIdeal (R := V)).mp
    (show Subring.inclusion m s ∉ IsLocalRing.maximalIdeal V from hs)
  let t := (u⁻¹ : Vˣ).val
  have a := g.adjoin (Set.finite_singleton (t : Ω))
  let E : Patch x.range := ⟨_,a.base⟩
  have d : D ≤ E := adj_base
  have r : IsUnit (Subring.inclusion (show D.val ≤ E.val from d) s) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨t.val,adj_gens rfl⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun z : V ↦ z.val) (show Subring.inclusion m s * t = 1 from
      e ▸ u.mul_inv)
  exact ⟨E,adj_le m (Set.singleton_subset_iff.mpr t.property),a,d,
    h (CommAlgCat.ofHom (Subring.inclusion (show D.val ≤ E.val from d)).toIntAlgHom) r⟩

section
variable [Algebra R Ω]

def alg (D : Patch (algebraMap R Ω).range) : Subalgebra R Ω where
  __ := D.val
  algebraMap_mem' r := D.property ⟨r,rfl⟩

def pin (D : Subalgebra R Ω) : Patch (algebraMap R Ω).range :=
  ⟨D.toSubring,by rintro _ ⟨r,rfl⟩; exact D.algebraMap_mem r⟩

lemma fg_iff (D : Subalgebra R Ω) :
    FG (algebraMap R Ω).range D.toSubring ↔ D.FG := by
  rw [Subalgebra.fg_def]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  have e : adj (algebraMap R Ω).range s = (Algebra.adjoin R s).toSubring :=
    le_antisymm
      (adj_le (pin (Algebra.adjoin R s)).property Algebra.subset_adjoin)
      (show Algebra.adjoin R s ≤ alg ⟨_,adj_base⟩ from Algebra.adjoin_le adj_gens)
  rw [e,Subalgebra.toSubring_injective.eq_iff]

end

lemma fade [CharZero Ω] [IsAlgClosed Ω] (v : ValKill B) :
    Fade x B := by
  let := x.toAlgebra
  intro D g V m i z
  obtain ⟨E,h,j,c,k⟩ := v (alg D) ((fg_iff _).mp g) V (fun _ h ↦ m h) i z
  exact ⟨pin E, fun _ ↦ c _, (fg_iff E).mpr j,h,k⟩

lemma arrow_sprout (f : A.Hom B) :
    (sprout x B).comp f.atX = (arrow x f).lim.total.comp (sprout x A) := by
  ext i z
  exact (congrArg ((watch x B).dk.f i)
    (f.natural (𝟙 _) (place x (root x.range)) i z)).trans
      ((arrow x f).lim_dk ..).symm

lemma rigid_sprout (h : Rigid A) : (sprout x A).QI :=
  (Beam.of_constant (A := watch x A) (X := A.Ob)
    { app := fun D ↦ A.ρ (place x D)
      comm := fun d ↦ A.r_ρ _ (sub d) }
    (fun _ ↦ h _)).comp (h _)

lemma rigid_stalk (h : Rigid A) : (A.η properSite (sp x)).QI := by
  intro i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z e
    obtain ⟨Y,g,k⟩ := ((A.colim properSite (sp x)).H i).kill
      (i := Site.Nhd.self _ _) z e
    apply (h Y.u i).1
    have ge : g.map = Y.u := g.over
    have eq : A.ρ Y.u = A.res g.map g.over := A.res_congr ge.symm (e := rfl)
    rw [map_zero,eq]; exact k
  · intro z
    obtain ⟨Y,y,rfl⟩ := ((A.colim properSite (sp x)).H i).rep z
    obtain ⟨a,rfl⟩ := (h Y.u i).2 y
    exact ⟨a,(germ_base ..).symm⟩

def Reached : Prop := ∀ {R Ω : Type} [CommRing R] [Field Ω] (x : R →+* Ω), Reach x

lemma local_bridge (r : Reached) (f : A.Hom B) (h : Rigid A)
    (d : B.Descent zariski)
    (q : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (x : R →+* Ω),
      ((sprout x B).comp f.atX).QI) :
    f.Local properSite := by
  rintro ⟨⟨K,hK⟩,y⟩
  obtain ⟨x,rfl⟩ := spec.sp_surjective (S := K) y
  apply (rigid_stalk x h).of_comp'
  have e : (f.stalk properSite (sp x)).comp (A.η properSite (sp x)) =
      (B.η properSite (sp x)).comp f.atX := by
    ext; exact f.stalk_germ (.self ..) _ _
  change ((f.stalk properSite (sp x)).comp _).QI
  rw [e]
  exact relay _ (r x) d _ (q x)

lemma assoc {A B C D : Cx} (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma sprout_comp {C : Cx} (f : A.Hom B) (g : C.Hom A.Ob)
    (l : (arrow x f).lim.total.QI)
    (q : ((sprout x A).comp g).QI) :
    ((sprout x B).comp (f.atX.comp g)).QI := by
  rw [← assoc,arrow_sprout,assoc]
  exact l.comp q

theorem rz [Concrete] (r : Reached) : RZAPI := by
  intro R _ A B f h v
  let u := B.unit zariski
  refine local_bridge r (u.comp f) h (B.descent_derived zariski) ?_
  intro Ω _ _ _ x
  refine sprout_comp x u f.atX (unit x B).total ?_
  rw [arrow_sprout]
  exact (of_fade (f := f) x (fade x v)).total.comp (rigid_sprout x h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

