module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Above
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Puncture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Analytic punctures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) {L : SNC R}

section
variable (r : R →+* ℂ) {x : K.X.space.pt r}

/-- Ambient complex structure. -/
abbrev dome := K.X.space.scene r
/-- Interior complex structure. -/
abbrev air := K.U.space.scene r

/-- Interior inclusion. -/
abbrev rise : CMap (K.U.space.pt r) (K.X.space.pt r) :=
  ⟨_, K.j.hom.continuous_app r⟩

theorem rise_open : IsOpenEmbedding (K.rise r) :=
  K.j.hom.isOpenEmbedding_app r

theorem rise_hol : (K.air r).Hol (K.dome r) (K.rise r) :=
  K.j.hom.hol_app r

theorem rise_smooth : (K.air r).Smooth (K.dome r) (K.rise r) :=
  (K.rise_hol r).smooth

theorem rise_localIso (y) :
    ∃ g, (K.air r).LocalIso (K.dome r) (K.rise r) g y :=
  K.j.hom.localIso_app y

theorem rise_range (x : K.X.space.pt r) :
    x ∈ range (K.rise r) ↔ ⟨r,x⟩ ∈ K.D.Inner :=
  K.good.mem_range_map (.hol r) x

theorem rise_mem (y) : ⟨r,K.rise r y⟩ ∈ K.D.Inner :=
  (K.rise_range r _).mp ⟨_, rfl⟩

theorem rise_dense : DenseRange (K.rise r) := by
  intro x
  rw [mem_closure_iff_frequently]
  have h := K.D.frequently_inner ⟨r,x⟩
  exact (frequently_map.mp h).mono fun _ => (K.rise_range r _).mpr

abbrev skyline (x) := (K.rise r).up x

abbrev sky (y : K.U.space.pt r) : K.X.space.All := ⟨r,K.rise r y⟩

theorem punct_iff {P : K.X.space.All → Prop} :
    (∀ᶠ w in K.D.punct (.hol r) x, P w) ↔
    ∀ᶠ y in K.skyline r x, P (K.sky r y) := by
  rw [K.D.eventually_punct]
  change (∀ᶠ z in 𝓝 x, (⟨r,z⟩ ∈ K.D.Inner) → P ⟨r,z⟩) ↔ _
  constructor
  · intro h
    exact ((K.rise r).tendsto_up x |>.eventually h).mono fun y hy => hy (K.rise_mem r _)
  · rintro ⟨S,m,v⟩
    filter_upwards [m] with z hz i
    obtain ⟨y,rfl⟩ := (K.rise_range r _).mpr i
    exact v (a:=y) hz

theorem sky_punct (x) :
    Tendsto (K.sky r) (K.skyline r x) (K.D.punct (.hol r) x) :=
  tendsto_iff_forall_eventually_mem.mpr fun _ hs => (K.punct_iff r).mp hs

theorem sky_tendsto (x) :
    Tendsto (K.sky r) (K.skyline r x) (𝓝 ⟨r,x⟩) :=
  (K.sky_punct r x).mono_right (K.D.punct_le _ _)

theorem sky_nz {f} (h : K.D.Clears f ⟨r,x⟩) :
    ∀ᶠ y in K.skyline r x, f (K.sky r y) ≠ 0 :=
  (K.sky_punct r x).eventually h.nz

theorem rise_D (y) :
    Function.Bijective ((K.air r).D (K.dome r) (K.rise r) y) :=
  (K.rise_localIso r y).choose_spec.toLocalIso.bijective

theorem sky_hol {f} (h : Sch.AlgAt f ⟨r,x⟩) :
    ∀ᶠ y in K.skyline r x, (K.air r).HolAt (Salon ℂ) (fun y => f (K.sky r y)) y :=
  ((K.rise r).tendsto_up x |>.eventually (K.X.holAt_of_algAt r h).eventually).mono
    fun y hy => (K.rise_hol r y).trans hy

abbrev Above := (K.air r).Above (K.rise r)
abbrev Twins := (K.air r).Twins (K.rise r)
abbrev float := (K.air r).pull (K.dome r) (K.rise r)

section
variable {a b : (K.dome r).Form}

theorem above_float (h : (K.dome r).Good a x) :
    K.Above r (K.float r a) x :=
  h.above (.of_forall (K.rise_smooth r))

theorem d_float (h : (K.dome r).Good a x) :
    K.Twins r x ((K.air r).d (K.float r a)) (K.float r ((K.dome r).d a)) :=
  h.d_above (.of_forall (K.rise_smooth r))

theorem twins_float_iff (ha : (K.dome r).Good a x) (hb : (K.dome r).Good b x) :
    K.Twins r x (K.float r a) (K.float r b) ↔ (K.dome r).Agree x a b :=
  ⟨ha.agree_of_twins hb (K.rise_dense r) (.of_forall fun y => (K.rise_D r y).surjective),
   fun h => h.twins⟩

end

end

namespace Hom

variable {K} (u : K ⟶ L) (r : R →+* ℂ)

/-- Outer continuous map. -/
abbrev roof : CMap (K.X.space.pt r) (L.X.space.pt r) := ⟨_, u.outer.hom.continuous_app r⟩
/-- Interior continuous map. -/
abbrev gust : CMap (K.U.space.pt r) (L.U.space.pt r) := ⟨_, u.inner.hom.continuous_app r⟩

theorem roof_hol : (K.dome r).Hol (L.dome r) (u.roof r) := u.outer.hom.hol_app r
theorem gust_hol : (K.air r).Hol (L.air r) (u.gust r) := u.inner.hom.hol_app r
theorem roof_smooth : (K.dome r).Smooth (L.dome r) (u.roof r) := (u.roof_hol r).smooth
theorem gust_smooth : (K.air r).Smooth (L.air r) (u.gust r) := (u.gust_hol r).smooth

theorem winds (y) : L.rise r (u.gust r y) = u.roof r (K.rise r y) :=
  congrArg (fun v => v.hom.app r y) u.comm.symm

theorem sky (y) : L.sky r (u.gust r y) = u.outer.hom.allApp (K.sky r y) :=
  congrArg (Sch.All.mk r) (u.winds r y)

theorem tendsto (x) :
    Tendsto (u.gust r) (K.skyline r x) (L.skyline r (u.roof r x)) :=
  CMap.tendsto_square (u.winds r) (u.roof r).continuous.continuousAt

abbrev outerPull := (K.dome r).pull (L.dome r) (u.roof r)
abbrev innerPull := (K.air r).pull (L.air r) (u.gust r)

theorem float_pull (a) :
    K.float r (u.outerPull r a) = u.innerPull r (L.float r a) := by
  unfold float outerPull innerPull
  rw [(K.rise_smooth r).pull_pull (u.roof_smooth r),
      (u.gust_smooth r).pull_pull (L.rise_smooth r), funext (u.winds r)]

theorem above {x a} (h : L.Above r a (u.roof r x)) :
    K.Above r (u.innerPull r a) x :=
  h.pull (u.tendsto r x) (.of_forall (u.gust_smooth r))

theorem twins {x a b} (h : L.Twins r (u.roof r x) a b) :
    K.Twins r x (u.innerPull r a) (u.innerPull r b) :=
  h.pull (u.tendsto r x)

end Hom

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
