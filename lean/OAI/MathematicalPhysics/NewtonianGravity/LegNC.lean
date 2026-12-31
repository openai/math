module

public import OAI.MathematicalPhysics.NewtonianGravity.Scalar
public import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open NC
open scoped FastNormed FastBox FastCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}
  {k e t : E → ℝ} {d : ℕ}

/-! ### Winding advances -/

@[nc] lemma Y.nc_atCount {κ : Type} [Fintype κ]
    {m : E → Mass (Option κ)} {w : E → ℝ} {z : E → Y κ d}
    (hm : NCAt m x) (hk : NCAt k x) (he : NCAt e x)
    (hw : NCAt w x) (hz : NCAt z x)
    (hp : (m x).Pos) (hk' : 0 < k x) (he' : e x < Y.kinetic (m x) (z x)) :
    NCAt (fun a => Y.atCount (m a) (k a) (e a) (w a) (z a)) x :=
  nc_free hm
    (hw.mul (Kepler.ncAt_period hk (he.sub (nc_kinetic hm hz hp))
      hk'.ne' (sub_neg.mpr he'))) hz hp

namespace One.Leg

variable {p : ℕ} (l : Leg p) {m : E → Mass (SplitIx p)} {y : E → Y (Fin p) d}

@[nc] lemma nc_recoil (hm : NCAt m x) (hp : (m x).Pos) :
    NCAt (fun a => l.recoil (m a)) x :=
  ((hm.apply _).add (hm.apply _)).div (hm.apply _) (hp _).ne'

@[nc 1100] lemma nc_endV (ht : NCAt t x) (hy : NCAt y x) (hs : 0 < t x) :
    NCAt (fun a => l.endV (t a) (y a)) x := by
  simp only [endV_apply]
  nc [hs.ne']

@[nc 1100] lemma nc_diffVel (hm : NCAt m x) (hy : NCAt y x) (hp : (m x).Pos) :
    NCAt (fun a => l.diffVel (m a) (y a)) x :=
  Y.nc_delta l.dst l.src (Y.nc_vel (Y.nc_joined _ hm) hy (Y.joined_pos hp _))

section
variable (hm : NCAt m x) (ht : NCAt t x) (hy : NCAt y x) (hp : (m x).Pos) (hs : 0 < t x)
include hm ht hy hp hs

@[nc 1100] lemma nc_splitV : NCAt (fun a => l.splitV (m a) (t a) (y a)) x := by
  simp only [splitV_apply]
  nc

@[nc 1100] lemma nc_depart : NCAt (fun a => l.depart (m a) (t a) (y a)) x := by
  simp only [depart_apply]
  nc

@[nc 1100] lemma nc_arrive : NCAt (fun a => l.arrive (m a) (t a) (y a)) x := by
  simp only [arrive_apply]
  nc

@[nc 1100] lemma nc_transfer : NCAt (fun a => l.transfer (m a) (t a) (y a)) x := by
  simp only [transfer_apply]
  nc

@[nc 1100] lemma nc_step {g : E → Gain} (hg : NCAt g x) (hg' : (g x).Pos) :
    NCAt (fun a => l.step (m a) (g a) (t a) (y a)) x := by
  simp only [step_apply]
  nc [hg'.1.ne', hg'.2.ne']

@[nc] lemma nc_flightK : NCAt (fun a => l.flightK (m a) (t a) (y a)) x := by
  unfold flightK
  nc

@[nc] lemma nc_twist (he : NCAt e x) :
    NCAt (fun a => l.twist (m a) (e a) (t a) (y a)) x := by
  unfold twist
  nc

end

@[nc] lemma nc_winding (hm : NCAt m x) (hk : NCAt k x) (he : NCAt e x)
    (ht : NCAt t x) (hy : NCAt y x)
    (hp : (m x).Pos) (hk' : 0 < k x) (hs : 0 < t x)
    (he' : e x < l.flightK (m x) (t x) (y x)) :
    NCAt (fun a => l.winding (m a) (k a) (e a) (t a) (y a)) x := by
  unfold winding
  exact ht.div (Kepler.ncAt_period hk (he.sub (l.nc_flightK hm ht hy hp hs))
    hk'.ne' (sub_neg.mpr he')) (Kepler.period_pos hk' (sub_neg.mpr he')).ne'

end One.Leg

/-! ### Scalar transfer -/

namespace SiteRow
variable {κ : Type} [Fintype κ]

@[nc 1100] lemma nc_oneDim {r : E → SiteRow κ} (hr : NCAt r x) :
    NCAt (fun a => oneDim (r a)) x :=
  NCAt.pi fun _ => hr
end SiteRow

namespace One.Leg
open SiteRow

variable {p : ℕ} (l : Leg p) {m : E → Mass (SplitIx p)} {r : E → SiteRow (Fin p)}
  (hm : NCAt m x) (ht : NCAt t x) (hr : NCAt r x) (hp : (m x).Pos) (hs : 0 < t x)
include hm ht hr hp hs

@[nc 1100] lemma nc_S : NCAt (fun a => l.S (m a) (t a) (r a)) x := by
  simpa only [transfer_oneDim, oneDim_apply] using
    (l.nc_transfer hm ht (nc_oneDim hr) hp hs).apply 0

@[nc 1100] lemma nc_stepS {g : E → Gain} (hg : NCAt g x) (hg' : (g x).Pos) :
    NCAt (fun a => l.stepS (m a) (g a) (t a) (r a)) x := by
  simpa only [step_oneDim, oneDim_apply] using
    (l.nc_step hm ht (nc_oneDim hr) hp hs hg hg').apply 0

end One.Leg
end OAI.MathematicalPhysics.NewtonianGravity
