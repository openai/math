module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion

/-!
# Basic analytic properties of pure quotients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG

namespace PureDomain

variable (s : PureDomain)

lemma holIsoAt (g : s.G) (x : s.D) :
    HolIsoAt (fun y => g • y) x :=
  ⟨s.hol _ _, _, s.hol g⁻¹ _, .of_forall (inv_smul_smul g),
    .of_forall (smul_inv_smul g)⟩

lemma continuous_smul (g : s.G) : Continuous (fun x : s.D => g • x) :=
  continuous_iff_continuousAt.mpr fun _ => (s.hol _ _).continuousAt

lemma dense_orbit (x : s.D) :
    DenseRange (fun g : s.H => g.val • x) := by
  intro y
  obtain ⟨g,hg,rfl⟩ := s.trans x y
  exact (show MapsTo (fun g : s.G => g • x) (s.H : Set s.G) (range _) from
    fun g h => ⟨⟨g,h⟩,rfl⟩).closure (s.cont x) (s.dense hg)

lemma dense_cm : Dense s.cm := by
  obtain ⟨x,hx⟩ := s.cm_ne
  exact (s.dense_orbit x).mono <| range_subset_iff.mpr fun g => s.cm_stable _ g.property hx

end PureDomain

variable {s : PureDomain}

namespace PeriodQuotient
variable (V : PeriodQuotient s)

lemma holIsoAt (x) : HolIsoAt V.p x :=
  .of_map_nhds ⟨V.hol x, V.inverse x⟩ (V.cover.isOpenMap.nhds_le _)

lemma continuous : Continuous V.p := V.cover.continuous

end PeriodQuotient

scoped instance (V : PeriodQuotient s) : ConnectedSpace V.X := V.surj.connectedSpace V.continuous

namespace PeriodQuotient
variable (V : PeriodQuotient s)

lemma p_smul {g} (hg : g ∈ V.Γ) (x) : V.p (g • x) = V.p x :=
  ((V.fiber _ _).mpr ⟨_,hg,rfl⟩).symm

lemma smul_inj {g h} (hg : g ∈ V.Γ) (hh : h ∈ V.Γ) {x : s.D}
    (eq : g • x = h • x) : g = h :=
  (inv_mul_eq_one.mp (V.free _ (V.Γ.mul_mem (V.Γ.inv_mem hh) hg) x
    (by rw [mul_smul, eq, inv_smul_smul]))).symm

lemma dense_cm : Dense (V.p '' s.cm) :=
  V.surj.denseRange.dense_image V.continuous s.dense_cm

namespace Arrow

variable {U V : PeriodQuotient s} {g : s.G} (a : U.Arrow V g)

lemma holIsoAt (x) : HolIsoAt a.map x := by
  obtain ⟨d,rfl⟩ := U.surj x
  exact (U.holIsoAt d).comp_iff.mp
    (((V.holIsoAt _).comp (s.holIsoAt g d)).congr (.of_forall fun _ => (a.eqn _).symm))

lemma surj : Function.Surjective a.map := by
  intro y
  obtain ⟨d,rfl⟩ := V.surj y
  exact ⟨_, (a.eqn (g⁻¹ • d)).trans (congrArg _ (smul_inv_smul ..))⟩

end Arrow
end PeriodQuotient
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
