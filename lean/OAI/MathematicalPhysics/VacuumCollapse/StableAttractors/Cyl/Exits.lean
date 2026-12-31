module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitchBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal

-- internal

/-!
# Using through rays

A ray launched in the inner chart below radius .5, and reaching the rim,
has its full history from interior past infinity through exterior future
infinity. It is a ray in each chart and respects the overlap. Through-flow
is smooth to the endpoints and its derivative (between fixed slices) is
symplectic. All lemmas here may assume `Good 3`.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits

set_option autoImplicit false

open Set Filter Topology Ray

variable {g : Pair} {u t R u' t' : ℝ} {z : Phase 3} {s : Side}

/-- Enough to reach the rim as a segment (time order assumption redundant). -/
lemma of_seg (hg : Good 3 g) (hz : len z.1 < 0.5) (_ht : u ≤ t)
    (h : Segment (g .inner) u t z (tube 1)) (hr : len (flow (g .inner) 0 u t z).1 = 1) :
    Exits g u z ∧ endTime g u z = t := /-impl-/ by
  have r : RimCross g u z 1 t := ⟨hg, one_mem.1, hz, h, hr⟩
  exact ⟨r.ride.exits, r.time_eq⟩

variable (he : Exits g u z) (hg : Good 3 g)
include he hg

lemma inner_iff :
    Segment (g .inner) u t z (tube 1) ↔ t ≤ endTime g u z := /-impl-/
  (Ride.mk he hg).inner

lemma outer (ht : birth g u z ≤ t) :
    Segment (g .outer) (birth g u z) t (newborn g u z) (tube 1) := /-impl-/
  (Ride.mk he hg).outer ht

lemma rimTime_mem (hR : R ∈ Icc 0.5 1) : rimTime g R u z ∈ Ioc u (endTime g u z) := /-impl-/ by
  have c := (Ride.mk he hg).crosses hR
  exact ⟨c.lt, (Ride.mk he hg).inner.mp c.seg⟩

lemma len_lt_iff (hR : R ∈ Icc 0.5 1) (ht : t ≤ endTime g u z) :
    len (through g .inner u t z).1 < R ↔ t < rimTime g R u z := /-impl-/
  ((Ride.mk he hg).crosses hR).lt_iff ((Ride.mk he hg).inner.mpr ht)

lemma len_eq_iff (hR : R ∈ Icc 0.5 1) (ht : t ≤ endTime g u z) :
    len (through g .inner u t z).1 = R ↔ t = rimTime g R u z := /-impl-/
  ((Ride.mk he hg).crosses hR).eq_iff ((Ride.mk he hg).inner.mpr ht)

lemma birth_iff (ht : birth g u z ≤ t) :
    len (through g .outer u t z).1 = 1 ↔ t = birth g u z := /-impl-/ by
  rcases ht.lt_or_eq with h|rfl
  · exact iff_of_false ((Ride.mk he hg).inside_len (s := .outer) h).ne h.ne'
  · rw [through, flow_self, (Ride.mk he hg).newborn_len]
    simp

lemma eventually : ∀ᶠ p in 𝓝 (u, z), Exits g p.1 p.2 := /-impl-/
  (Ride.mk he hg).near.mono fun _ h => h.exits

lemma reg_rim (hR : R ∈ Icc 0.5 1) :
    CAt 2 (fun p => rimTime g R p.1 p.2) (u, z) := /-impl-/
  (Ride.mk he hg).rim_reg hg hR

lemma reg_birth : CAt 2 (fun p => birth g p.1 p.2) (u, z) := /-impl-/
  (Ride.mk he hg).birth_reg hg

lemma reg_newborn : CAt 2 (fun p => newborn g p.1 p.2) (u, z) := /-impl-/
  (Ride.mk he hg).newborn_reg hg

section
variable (ht : Window g s u t z)
include ht

lemma good : Ray.Good (g s) 0 t (through g s u t z) := /-impl-/
  (Ride.mk he hg).ray_good ht

lemma freq_pos : 0 < freq (through g s u t z) := /-impl-/
  Ray.freq_pos.mpr (he.good hg ht).snd_ne

lemma mem : event t (through g s u t z) ∈ tube 1 := /-impl-/
  (Ride.mk he hg).len_win ht

lemma reg : CAt 2 (fun p => through g s p.1 p.2.1 p.2.2) (u, t, z) := /-impl-/
  (Ride.mk he hg).reg2 ht

lemma reg_of {k : ℕ∞} (hk : Good (k+1) g) :
    CAt k (fun p => through g s p.1 p.2.1 p.2.2) (u, t, z) := /-impl-/
  (Ride.mk he hg).reg ht hk

lemma hasDerivAt :
    HasDerivAt (fun v => through g s u v z) (rhs (g s) 0 t (through g s u t z)) t := /-impl-/
  ((Ride.mk he hg).active ht).deriv

lemma change (ht' : Window g s u t' z) :
    Segment (g s) t t' (through g s u t z) (tube 1) := /-impl-/
  (Ride.mk he hg).path ht ht'

lemma flow_change (ht' : Window g s u t' z) :
    flow (g s) 0 t t' (through g s u t z) = through g s u t' z := /-impl-/
  (Ride.mk he hg).path_end ht ht'

lemma change_eventually (ht' : Window g s u t' z) :
    ∀ᶠ p in 𝓝 (u, t, t', z),
      flow (g s) 0 p.2.1 p.2.2.1 (through g s p.1 p.2.1 p.2.2.2) =
        through g s p.1 p.2.2.1 p.2.2.2 := /-impl-/ by
  let p := (u, t, t', z)
  have a : ContinuousAt (fun x => (x.1, x.2.1, x.2.2.2)) p := by fun_prop
  have b : ContinuousAt (fun x => (x.1, x.2.2)) p := by fun_prop
  have r := Ride.mk he hg
  filter_upwards [a.eventually (r.active ht).near, b.eventually (r.active ht').near]
    with q d d' using d.change d'

lemma cross_through (ho : event t (through g s u t z) ∈ over) :
    let w := through g s u t z
    let t' := cross s (event t w) 0
    Window g s.other u t' z ∧ through g s.other u t' z = crossPhase g s t w := /-impl-/
  (Ride.mk he hg).cross_rule ht ho

lemma through_dil {c : ℝ} (hc : 0 < c) :
    through g s u t (dil c z) = dil c (through g s u t z) := /-impl-/
  (Ride.mk he hg).through_dil hc ht

lemma taut_through (v : Phase 3) :
    taut (through g s u t z) (fderiv ℝ (through g s u t) z v) = taut z v := /-impl-/
  ((Ride.mk he hg).can ht).taut v

lemma omega_through (v w : Phase 3) :
    omega (fderiv ℝ (through g s u t) z v) (fderiv ℝ (through g s u t) z w) = omega v w := /-impl-/
  ((Ride.mk he hg).can ht).omega v w

lemma bijective : Function.Bijective (fderiv ℝ (through g s u t) z) := /-impl-/
  ⟨((Ride.mk he hg).can ht).inj, ((Ride.mk he hg).can ht).surj⟩

lemma radial :
    fderiv ℝ (through g s u t) z (0, z.2) = (0, (through g s u t z).2) := /-impl-/
  ((Ride.mk he hg).can ht).euler_eq

lemma fderiv_all (du dt : ℝ) (v : Phase 3) :
    fderiv ℝ (fun p => through g s p.1 p.2.1 p.2.2) (u, t, z) (du, dt, v) =
      dt • rhs (g s) 0 t (through g s u t z) +
      fderiv ℝ (through g s u t) z (v - du • rhs (g .inner) 0 u z) := /-impl-/
  ((Ride.mk he hg).active ht).variation du dt v

end

lemma to_dil {c : ℝ} (hc : 0 < c) : Exits g u (dil c z) := /-impl-/
  ((Ride.mk he hg).dilate hc).exits

lemma window_dil {c : ℝ} (hc : 0 < c) :
    Window g s u t (dil c z) ↔ Window g s u t z := /-impl-/
  (Ride.mk he hg).window_dil hc

section
variable (hu' : u' ≤ endTime g u z)
  (hz : len (flow (g .inner) 0 u u' z).1 < 0.5)
include hu' hz

-- begin internal

private lemma again : Restart g u u' z :=
  ⟨⟨he, hg⟩, (he.inner_iff hg).mpr hu', hz⟩

-- end internal

lemma restart : Exits g u' (flow (g .inner) 0 u u' z) := /-impl-/
  (he.again hg hu' hz).restarted.exits

lemma window_restart :
    Window g s u' t (flow (g .inner) 0 u u' z) ↔ Window g s u t z := /-impl-/
  (he.again hg hu' hz).window

lemma through_restart (ht : Window g s u t z) :
    through g s u' t (flow (g .inner) 0 u u' z) = through g s u t z := /-impl-/
  (he.again hg hu' hz).through_restart ((Ride.mk he hg).active ht)

lemma restart_eventually (ht : Window g s u t z) :
    ∀ᶠ p in 𝓝 (u, u', t, z),
      through g s p.2.1 p.2.2.1 (flow (g .inner) 0 p.1 p.2.1 p.2.2.2) =
        through g s p.1 p.2.2.1 p.2.2.2 := /-impl-/ by
  let p := (u, u', t, z)
  have a : ContinuousAt (fun x => (x.1, x.2.1, x.2.2.2)) p := by fun_prop
  have b : ContinuousAt (fun x => (x.1, x.2.2)) p := by fun_prop
  have h := he.again hg hu' hz
  filter_upwards [a.eventually h.near, b.eventually (h.ride.active ht).near]
    with q h d using h.through_restart d

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
