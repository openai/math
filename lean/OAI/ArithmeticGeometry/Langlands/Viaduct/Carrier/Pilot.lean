module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Brine
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Ledger
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Camera

/-!
# A ledger for the experiment
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable (c : Camera) (I : Band)

lemma near_band (n : ℕ) {p} (hp : p ∈ I.win n) :
    logPrime p ∈ Set.Icc (n + I.lo : ℝ) (n + I.lo + I.length) := by
  obtain ⟨a,b⟩ := I.sub ((I.mem_win).mp hp)
  unfold Band.length
  exact ⟨by linarith, by linarith⟩

lemma far_band : Tendsto (fun n : ℕ => n + I.lo) c.U.f atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left c.center)

lemma span_lim : Tendsto (fun j => (c.band j).length) c.V.f (𝓝 0) := by
  simpa [Band.length] using c.hi.sub c.lo

variable [BandKit]

def hop (k : ℕ) : Trip where
  u := c.U
  ci := ⟨id, tendsto_id'.mpr c.center⟩
  w n := ⟨I.win n, dur k, dur_pos k⟩
  m := aperture k * I.length
  pos := mul_pos (aperture_pos k) I.length_pos
  mass := by
    simpa only [Window.mass, dur, Band.mass, Finset.mul_sum] using
      ((BandKit.tendsto_mass I).mono_left c.center).const_mul (aperture k)
  same := ⟨_, fun _ => rfl⟩
  fresh s := by
    have z (p) : ∀ᶠ n in c.U.f, p ∉ I.win n := by
      filter_upwards [(far_band c I).eventually (eventually_gt_atTop (logPrime p))]
        with n h using fun hp => h.not_ge (near_band I n hp).1
    simpa [Finset.disjoint_left] using (eventually_all_finset s).mpr (fun p _ => z p)

def pilot : Ledger c.U where
  W := c.W
  V := c.V
  tr k j := hop c (c.band j) k
  seam _ _ := rfl
  small k := by simpa using! (span_lim c).const_mul (aperture k)
  tiny k j := tiny _ (aperture_pos k) (far_band c (c.band j)) fun n _ hp =>
    ⟨(near_band _ n hp).1, rfl⟩

lemma pilot_short : (pilot c).Short (1/50) := by
  apply Eventually.of_forall
  intro k
  refine ((span_lim c).eventually (gt_mem_nhds (show (0:ℝ) < 1/50 by norm_num))).mono ?_
  intro j hj
  exact ⟨{
    b := aperture k
    len := (c.band j).length
    bp := aperture_pos k
    lp := (c.band j).length_pos
    short := hj
    cost := rfl
    left := _
    far := far_band c (c.band j)
    band := fun n _ hp => near_band _ n hp
    dur := fun _ _ _ => rfl
  }⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
