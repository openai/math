module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadoutReading
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Screen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Unrolled

/-!
# Spooling the cylinder

Read the packet solutions as a Cloth film array on the infinite
horizontal plane, and switch from local to wide vertical coordinate.
Translate momentum and launch from the packet equations via polar
kinematics (area as height, radial acceleration including centrifugal
term).
-/

open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.PacketReadout
open Analysis.AsymptoticField InteriorSeam Book Set
open PhysicalExtension (breeze)
open scoped FastPack

variable [Scale]

/-! ## Wide and local locations -/

/-- Local spot including the virtual parameter. -/
def pane (x : 𝓡 × Spot) : Lane.Site := ((x.2.1.1, x.1), x.2.2)

def startup (x : Lane.Site) : Lane.Site := ((Time.start, x.1.2), x.2)

lemma startup_mem {x : Lane.Site} (hx : x ∈ Lane.domain) : startup x ∈ Lane.domain :=
  ⟨⟨Time.start_mem, hx.1.2⟩, hx.2⟩

lemma pane_mem : MapsTo pane (yBand.dom ×ˢ watch.strip qBand.dom) Lane.domain :=
  fun _ hx => ⟨⟨time_dom hx.2.1.1, hx.1⟩, hx.2.2⟩

abbrev band (a : StripGridPoint) := watch.strip (ribbon a)

variable {a : StripGridPoint} {s : Spot}

/-- Site from the wide spot at a fixed pin. -/
def site (a : StripGridPoint) (s : Spot) := pane (a.y, localize a s)

lemma open_band (a : StripGridPoint) : IsOpen (band a) := watch.open_strip (open_ribbon a)

lemma site_mem (h : s ∈ band a) : site a s ∈ Lane.domain :=
  pane_mem ⟨a.y_mem, localize_mem h⟩

lemma reg_site (a : StripGridPoint) : RegularOn (site a) univ :=
  .prod (.prod (regular_localize a).fst.fst (.const a.y)) (regular_localize a).snd

lemma cd_site (a : StripGridPoint) (s d : Spot) :
    HasRegularDerivAlongAt s d (site a) ((d.1.1, 0), stretch (pitch a.strip)⁻¹ d.2) := by
  have h := ((regular_localize a).regAt (x := s) Filter.univ_mem).cdat d
  rw [dirDerivWithin_localize] at h
  exact .prod (.prod h.fst.fst (.const a.y)) h.snd

/-- Packet sample at the site. -/
def view (a : StripGridPoint) (g : Qpkt) (s : Spot) := Lane.read g (site a s)

lemma reg_view (a : StripGridPoint) (g : Qpkt) : RegularOn (view a g) (band a) :=
  (Lane.reg_read g).comp ((reg_site a).mono (subset_univ _)) (fun _ => site_mem)

lemma dirDerivWithin_view (h : s ∈ band a) (d) (g : Qpkt) :
    HasRegularDerivAlongAt s d (view a g)
      (dirDerivWithin univ ((d.1.1, 0), stretch (pitch a.strip)⁻¹ d.2) (Lane.read g) (site a s)) :=
  (((Lane.reg_read _).regAt (Lane.open_domain.mem_nhds (site_mem h))).cdat _).comp
    (cd_site _ _ _)

lemma stretch_z (k : 𝓡) : stretch k (asymptoticUnitVec 0) = asymptoticUnitVec 0 := by
  apply ext3 <;> simp [stretch, asymptoticUnitVec]

lemma stretch_a (k : 𝓡) : stretch k (asymptoticUnitVec 1) = asymptoticUnitVec 1 := by
  apply ext3 <;> simp [stretch, asymptoticUnitVec]

lemma axis_q (k : 𝓡) :
    ((0, 0), stretch k (asymptoticUnitVec 2)) = k • axis 2 := by
  unfold axis
  refine Prod.ext (by simp) ?_
  apply ext3 <;> simp [stretch, asymptoticUnitVec]

lemma dirDerivWithin_z (h : s ∈ band a) (g : Qpkt) :
    dirDerivWithin univ (axis 0) (view a g) s = view a (Packet.dz g) s := by
  rw [(dirDerivWithin_view h _ _).eqn, axis, stretch_z]
  exact Lane.dirDerivWithin_z_read _ (site_mem h)

lemma dirDerivWithin_a (h : s ∈ band a) (g : Qpkt) :
    dirDerivWithin univ (axis 1) (view a g) s = view a (Packet.da g) s := by
  rw [(dirDerivWithin_view h _ _).eqn, axis, stretch_a]
  exact Lane.dirDerivWithin_a_read _ (site_mem h)

lemma dirDerivWithin_q (h : s ∈ band a) (g : Qpkt) :
    dirDerivWithin univ (axis 2) (view a g) s = (pitch a.strip)⁻¹ * view a (dq g) s := by
  rw [(dirDerivWithin_view h _ _).eqn]
  change dirDerivWithin univ ((0, 0), stretch _ (asymptoticUnitVec 2)) _ _ = _
  rw [axis_q, dirDerivWithin_smul_dir, smul_eq_mul]
  exact congrArg (_ * ·) (Lane.dirDerivWithin_q_read _ (site_mem h))

lemma freeze_view (h : s ∈ band a) (g : Qpkt) (i) :
    HasRegularDerivAlongAt s (axis i) (fun x => view a g (watch.initial x))
      (dirDerivWithin univ (axis i) (view a g) (watch.initial s)) := by
  have h0 := ((reg_view _ g).regAt ((open_band _).mem_nhds (watch.initial_mem h))).cdat
    (axis i)
  exact h0.comp
    (.prod (.prod (.const _) HasRegularDerivAlongAt.id.fst.snd) HasRegularDerivAlongAt.id.snd)

/-! ## Making the spool -/

private lemma map_pane (x : 𝓡 × Spot) : PositiveOrderJetBound Lane.box pane x Lane.box := by
  have j := CJetOffset.id_box x (Real.exp_nonneg (-1e27))
  exact ((j.snd.fst.fst.prod_same j.fst).prod_same j.snd.snd).toMap

private lemma map_startup (x : Lane.Site) : PositiveOrderJetBound Lane.box startup x Lane.box := by
  have j := CJetOffset.id_box x (Real.exp_nonneg (-1e27))
  exact (((CJetOffset.const Time.start).mono (Real.exp_nonneg _) |>.prod_same j.fst.snd).prod_same
    j.snd).toMap

variable [Book]

/-- Film array, storing velocity in wide levels, with potential frozen at launch. -/
def spool : Spool Values :=
  fun b i x =>
    let s := pane x
    let l := lane b i
    (stretch (pitch i) (l.velocity s),
     (Lane.read l.m s, Lane.read (height b i) s),
     (Lane.read (p b i) s, Lane.read (phi b i) (startup s)))

/-- Regularity before restricting virtual parameter to pins. -/
lemma regular : spool.Regular watch := by
  have hs : RegularOn startup Lane.domain := by unfold startup; fun_prop
  intro b i
  exact (((lane b i).reg_velocity.clm (stretchL (pitch i))).prod <|
    ((Lane.reg_read _).prod (Lane.reg_read _)).prod <|
      (Lane.reg_read _).prod ((Lane.reg_read _).comp hs (fun _ => startup_mem))).comp
      (by unfold pane; fun_prop) pane_mem

/-- The strip film on one pin, in wide coordinates. -/
abbrev strip (a : StripGridPoint) : Film := spool.strip a
abbrev track (a : StripGridPoint) := lane a.block a.strip

lemma speed (a : StripGridPoint) :
    (strip a).v = fun s => stretch (pitch a.strip) ((track a).velocity (site a s)) := rfl

lemma film_height (a : StripGridPoint) :
    (strip a).height = view a (height a.block a.strip) := rfl

lemma film_pressure (a : StripGridPoint) :
    (strip a).pressure = view a (p a.block a.strip) := rfl

lemma film_init (a : StripGridPoint) :
    (strip a).init = fun s => view a (phi a.block a.strip) (watch.initial s) := rfl

variable [Vacuum] [BookLaw]

lemma ok (a : StripGridPoint) : StripOK a.strip (track a) (height a.block a.strip)
    (radial a.block a.strip) (p a.block a.strip) (phi a.block a.strip) (impulse a.block a.strip) :=
  BookLaw.strip _ _

lemma caps : spool.Caps watch meter := by
  apply Spool.caps_of_local (b := Real.exp (-1e27))
  · change Real.exp 1 * Real.exp (-1 - meter) ≤ _
    rw [← Real.exp_add, ← add_sub_assoc, add_neg_cancel, zero_sub]
  · rw [eta, norm_cpowN, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    norm_num [Ex.eta, meter]
  intro b i x hx
  have h := BookLaw.strip b i
  have hs := pane_mem hx
  have hv := (lane b i).jet_velocity hs h.norm_u h.norm_v h.norm_w
  refine ((((hv.clm (stretchL (pitch i))).prod <|
    ((Lane.jet_read _ hs).prod (Lane.jet_read _ hs)).prod <|
      (Lane.jet_read _ hs).prod
        ((Lane.jet_read _ (startup_mem hs)).comp (map_startup _))).comp
      (map_pane x)).mono ?_)
  apply le_trans _ (show Real.exp limit ≤ Real.exp meter from
    Real.exp_le_exp.mpr (by norm_num [limit, meter]))
  exact max_le
    (mul_le_of_le_one_left (Real.exp_nonneg _) ((stretchL _).opNorm_le_bound zero_le_one
      (norm_stretch_le _ le_rfl ((norm_pitch _).trans_le norm_eta_le_one))))
    (max_le (max_le h.norm_m h.norm_Y) (max_le h.norm_p h.norm_phi))

lemma ferries : spool.Ferries watch (Real.exp 1e32 ^ 4) := by
  intro a l _
  have e : (fun t x => spool.laneVelocity a ((t, l), x)) =
      fun t x => (track a).velocity ((t, a.y), x) :=
    funext fun t => funext fun x => by
      change stretch (pitch _)⁻¹ (stretch _ _) = _
      rw [← stretch_mul, inv_mul_cancel₀ (pitch_ne_zero _), stretch_one]
      rfl
  rw [e]
  exact ((ok a).ferries a.y_mem).mono time_dom le_rfl

/-! ## The strip film -/

/-- Stretch of the velocity's third component cancels the coordinate stretch:
material derivatives are unchanged. -/
lemma material (h : s ∈ band a) (g : Qpkt) :
    HasRegularDerivAlongAt s ((1, 0), (strip a).v s) (view a g) (view a ((track a).D g) s) := by
  refine ⟨(dirDerivWithin_view h 0 _).reg, ?_⟩
  rw [(dirDerivWithin_view h _ _).eqn, speed, ← stretch_mul,
    inv_mul_cancel₀ (pitch_ne_zero _), stretch_one]
  exact Lane.dirDerivWithin_material_read (ok a).real g (site_mem h)

lemma continuity (h : s ∈ band a) : ContinuityAt (strip a) s := by
  let l := track a
  have hs := site_mem h
  have d := l.reg_velocity.regAt (Lane.open_domain.mem_nhds hs)
  let k := pitch a.strip
  -- Divergence unaffected, so we also retain continuity in wide coordinates.
  have diag i :
      dirDerivWithin univ (axis i) (strip a).v s i =
        dirDerivWithin univ (axis i) l.velocity (site a s) i := by
    rw [speed, show stretch _ = ⇑(stretchL k) from rfl,
      (((d.cdat _).comp (cd_site a s (axis i))).clm (stretchL k)).eqn, stretchL_apply]
    change stretch k (dirDerivWithin univ ((0, 0), stretch k⁻¹ (asymptoticUnitVec i)) _ _) i = _
    cases i using cases_fin_three
    · rw [stretch_z]; rfl
    · rw [stretch_a]; rfl
    · rw [axis_q, dirDerivWithin_smul_dir]
      exact mul_inv_cancel_left₀ (pitch_ne_zero _) _
  unfold ContinuityAt
  simp_rw [diag]
  rw [show (strip a).D (strip a).m s =
      dirDerivWithin univ ((1, 0), l.velocity (site a s)) (Lane.read l.m) (site a s) from
        (material h _).eqn.trans (Lane.dirDerivWithin_material_read (ok a).real l.m hs).symm]
  exact (ok a).read_continuity hs

lemma mass_pos (h : s ∈ band a) : 0 < (strip a).m s :=
  ((ok a).mass (site_mem h)).1

lemma mass_lower (h : s ∈ band a) : Real.exp (-meter) ≤ ‖(strip a).m s‖ :=
  le_trans (Real.exp_le_exp.mpr (by norm_num [meter, limit])) ((ok a).mass (site_mem h)).2

lemma flat (h : s ∈ band a) (hr : rim a s) : (strip a).v s 2 = 0 :=
  mul_eq_zero_of_right _ ((ok a).flat (site_mem h) hr)

lemma narrow (a : StripGridPoint) (s : Spot) : (strip a).height s ∈ Icc (1/4) 2 := by
  have h : |2 * (strip a).height s - 1| < 1/2 :=
    col_abs_lt (by norm_num) (by rw [col_half_norm]; exact (ok a).narrow _)
  obtain ⟨l, r⟩ := abs_lt.mp h
  exact height_mem l.le (r.le.trans (by norm_num))

lemma height_q (h : s ∈ band a) : dirDerivWithin univ (axis 2)
    (strip a).height s = (strip a).m s := by
  rw [film_height, dirDerivWithin_q h, view, (ok a).read_q]
  exact inv_mul_cancel_left₀ (pitch_ne_zero _) _

omit [Vacuum] [BookLaw] in
lemma periodic (a : StripGridPoint) (s : Spot) {n} (hn : n ∈ cInt) :
    strip a (s.1, s.2 + turn n) = strip a s := by
  have e (x : Spot) (g : Qpkt) : view a g (x.1, x.2 + turn n) = view a g x :=
    Lane.read_wave g
      (by simp [Lane.base, site, pane, localize, setQ])
      (turn_wave _ hn)
  refine Prod.ext ?_ (Prod.ext (Prod.ext (e s _) (e s _))
    (Prod.ext (e s _) (e (watch.initial s) _)))
  exact congrArg (stretch (pitch a.strip)) (show
    (track a).velocity (site a (s.1, s.2 + turn n)) = (track a).velocity (site a s)
    from funext fun i => e s _)

/-! ### Geometry and dynamics -/

omit [Book] [Vacuum] [BookLaw] in
lemma cyl_regular : cyl.Regular where
  region := isOpen_Ioi.preimage continuous_snd
  point := Asymptotic.RegOn.polar ((RegularOn.id.fst.snd).apply 0)
    ((RegularOn.id.fst.snd).apply 1) RegularOn.id.snd
    (fun _ hx => hx)
  rate := .const _
  positive := fun _ _ => zero_lt_one

lemma height_pos (a : StripGridPoint) (s : Spot) : 0 < (strip a).height s :=
  lt_of_lt_of_le (by norm_num) (narrow a s).1

lemma area_at (a : StripGridPoint) (s : Spot) : area ((strip a).place cyl s) = (strip a).height s :=
  area_polar _ _ (height_pos a s).le

omit [Vacuum] [BookLaw] in
lemma reg_height (h : s ∈ band a) : RegularAt (strip a).height s :=
  (dirDerivWithin_view h 0 _).reg

lemma surface (h : s ∈ band a) : SurfaceAt (strip a) cyl s where
  mem := height_pos a s
  height := (height_q h).trans (one_mul _).symm
  det := by
    let g := fun x => (strip a).height (s.1, x)
    have d : HasRegularDerivAlongAt s.2 (asymptoticUnitVec 2) g ((strip a).m s) :=
      (show HasRegularDerivAlongAt s (axis 2) (strip a).height _ from ⟨reg_height h, height_q h⟩).comp
        ((HasRegularDerivAlongAt.const s.1).prod HasRegularDerivAlongAt.id)
    exact (det_graph d.reg (height_pos a s)).trans (congrArg Neg.neg d.eqn)

lemma nz (a : StripGridPoint) (s : Spot) : 2 * (strip a).height s ≠ 0 :=
  mul_ne_zero two_ne_zero (height_pos a s).ne'

lemma dpos (h : s ∈ band a) (d : Spot) :
    HasRegularDerivAlongAt s d ((strip a).place cyl)
      (polarVec ((strip a).place cyl s) (d.2 0) (d.2 1)
        (dirDerivWithin univ d (strip a).height s / (2 * (strip a).height s))) :=
  Asymptotic.CDAt.polar (HasRegularDerivAlongAt.id.snd.apply _)
    (HasRegularDerivAlongAt.id.snd.apply _)
    ((reg_height h).cdat _) (height_pos a s)

/-- Pairing with position differentials. -/
lemma dpos_dot (h : s ∈ band a) (X A W : 𝓡) (i) :
    dotProduct (polarVec ((strip a).place cyl s) X A W)
      (dirDerivWithin univ (axis i) ((strip a).place cyl) s) =
      X * asymptoticUnitVec i 0 + A * (2 * (strip a).height s * asymptoticUnitVec i 1) +
      W * dirDerivWithin univ (axis i) (strip a).height s := by
  rw [(dpos h _).eqn, polarVec_dot, polarVec_two, dArea_polarVec, angular_polarVec,
    area_at, mul_div_cancel₀ _ (nz _ _)]
  rfl

local notation "Axe" => Lane.u (track a)
local notation "Rot" => Lane.v (track a)
local notation "Grow" => radial a.block a.strip
local notation "adv" => Lane.D (track a)
local notation "see" g:max => view a g s

/-- Physical velocity. -/
lemma push (h : s ∈ band a) : (strip a).D ((strip a).place cyl) s =
    polarVec ((strip a).place cyl s) (see Axe) (see Rot) (see Grow) := by
  have f : (strip a).D (strip a).height s = 2 * (strip a).height s * see Grow :=
    (material h _).eqn.trans (ok a).read_flow
  unfold Film.D at *
  rw [(dpos h _).eqn, f, mul_div_cancel_left₀ _ (nz _ _)]
  rfl

/-- Physical acceleration. Angular component includes the two cross terms;
the radial component is the reading of `acc` (in units of radius). -/
lemma kick (h : s ∈ band a) : (strip a).D ((strip a).D ((strip a).place cyl)) s =
    polarVec ((strip a).place cyl s) (see (adv Axe))
      (see (adv Rot) + see Grow * see Rot + see Rot * see Grow)
      (see (acc (track a) Grow)) := by
  have e : HasRegularDerivAlongAt s ((1, 0), (strip a).v s) ((strip a).place cyl)
      (polarVec ((strip a).place cyl s) (see Axe) (see Rot) (see Grow)) :=
    ⟨(dpos h 0).reg, push h⟩
  have d := Asymptotic.CDAt.polarVec e (material h Axe) (material h Rot) (material h Grow)
  rw [polarVec_chain] at d
  have f : see (acc (track a) Grow) = see (adv Grow) + see Grow * see Grow - see Rot * see Rot :=
    (ok a).read_acc
  rw [f]
  exact (dirDerivWithin_congr_near
    (Filter.eventually_of_mem ((open_band _).mem_nhds h) (fun _ hx => push hx))
    _).trans d.eqn

/-- Momentum at all trusted points, by pairing acceleration
with position differentials. -/
lemma motion (h : s ∈ band a) (ht : Lane.base (site a s) ∈ trusted) :
    MotionAt (strip a) cyl s 0 := by
  intro i
  change dotProduct ((strip a).D ((strip a).D ((strip a).place cyl)) s - 0)
    (dirDerivWithin univ (axis i) ((strip a).place cyl) s) + _ = 0
  rw [sub_zero, kick h, dpos_dot h, film_height, film_pressure]
  cases i using cases_fin_three
  · simp [dirDerivWithin_z h, asymptoticUnitVec]
    exact (ok a).read_axial (site_mem h) ht
  · simp [dirDerivWithin_a h, asymptoticUnitVec]
    exact (ok a).read_angular (site_mem h) ht
  · simp [asymptoticUnitVec, dirDerivWithin_q h]
    rw [mul_left_comm, ← mul_add]
    exact mul_eq_zero_of_right _ ((ok a).read_radial (site_mem h) ht)

/-! ### Launch data -/

/-- Axial shear: frozen impulse plus background. -/
def bias (a : StripGridPoint) (s : Spot) :=
  view a (impulse a.block a.strip) (watch.initial s) + U

omit [Vacuum] [BookLaw] in
lemma reg_bias (a : StripGridPoint) : RegularOn (bias a) (band a) :=
  ((reg_view a _).comp (.prod (.prod (.const watch.start) RegularOn.id.fst.snd) RegularOn.id.snd)
    (fun _ h => watch.initial_mem h)).add (.const _)

lemma dirDerivWithin_bias (h : s ∈ band a) : dirDerivWithin univ (axis 1) (bias a) s = 0 := by
  rw [show bias a = fun x => view a (impulse a.block a.strip) (watch.initial x) + U from rfl,
    ((freeze_view h _ _).add (.const U)).eqn, add_zero, dirDerivWithin_a (watch.initial_mem h),
    (ok a).da_impulse]
  exact Lane.read_zero _

lemma launch (h : s ∈ band a) (ht : Lane.base (site a (watch.initial s)) ∈ initial)
    (b : Spot → 𝓡) (hb : b s = bias a s) :
    LaunchAt watch (strip a) cyl 1 b s := by
  have i := watch.initial_mem h
  constructor <;> rw [Film.momentum, push i, dpos_dot i, film_height, film_init,
    (freeze_view h _ _).eqn]
  · simp [asymptoticUnitVec, dirDerivWithin_z i, hb]
    exact (ok a).read_z (site_mem i) ht
  · simp [asymptoticUnitVec, dirDerivWithin_a i]
    exact (ok a).read_a (site_mem i) ht
  · simp [asymptoticUnitVec, dirDerivWithin_q i]
    rw [mul_left_comm (view a Grow _)]
    exact congrArg (_ * ·) ((ok a).read_vert (site_mem i) ht)

/-- Where the impulse vanishes, launch data have a simpler form.
Subtracting off the background accounts for `U` in the axial shear. -/
lemma launch_of_bias (h : s ∈ band a) (ht : s.1.1 = watch.start)
    (h0 : Lane.base (site a s) ∈ trusted)
    (himp : see (impulse a.block a.strip) = 0) : Launch (strip a) s := by
  have e : watch.initial s = s := Prod.ext (Prod.ext ht.symm rfl) rfl
  have hb : U = bias a s := by rw [bias, e, himp, zero_add]
  obtain ⟨x, y, z⟩ := launch h (by rw [e]; exact ⟨h0, ht⟩) (fun _ => U) hb
  rw [e] at x y z
  intro i
  have d : dotProduct breeze (dirDerivWithin univ (axis i)
    ((strip a).place cyl) s) = U * asymptoticUnitVec i 0 := by
    rw [(dpos h _).eqn, breeze, smul_dotProduct, asymptoticUnitVec_dotProduct, polarVec_two]
    rfl
  rw [sub_dotProduct, d]
  change _ = (strip a).momentum cyl i s - _
  cases i using cases_fin_three
  · simp [asymptoticUnitVec, x]
  · simp [asymptoticUnitVec, y]
  · simp [asymptoticUnitVec, z]

end HarmonicTransfer.PacketReadout

end

end OAI.MathematicalPhysics.NavierStokes
