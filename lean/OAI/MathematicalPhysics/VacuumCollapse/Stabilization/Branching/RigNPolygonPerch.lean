module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonJavelin
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Perches at polygon posts

Choose frames at corners using the axis incidence (the one with no
competitor on its side if there's an extra incidence). Adjust roll as
in our single-tooth construction. This gives the bends, including the
double bends, and phase and conditioning tests. We apply this to fill
the chamber drum. We also finish the tests at the booth, including
those of the frame, model rays, clearance, and conditioning at
steps and gates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Shop
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open _root_.Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped _root_.Matrix Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def tailMat (A : Mat 3 3) : V 3 →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => sp (A *ᵥ y)
      map_add' := by intros; simp only [Matrix.mulVec_add, sp_add]
      map_smul' := by intros; simp only [Matrix.mulVec_smul, sp_smul, RingHom.id_apply] }

lemma tail_apply (A y) : tailMat A y = sp (A *ᵥ y) := rfl

lemma tail_cont : Continuous tailMat := by
  let f : Mat 3 3 →ₗ[ℝ] (V 3 →L[ℝ] V 2) :=
    ⟨⟨tailMat, fun A B => by
        ext y; simp [tail_apply, sp_add, Matrix.add_mulVec]⟩, fun c A => by
        ext y; simp [tail_apply, sp_smul, Matrix.smul_mulVec]⟩
  exact f.continuous_of_finiteDimensional

lemma rack_tail (v : Vertex) y :
    tailMat v.axialMat y = sp (sp (v.into (tx 0 y))) := by
  rw [tail_apply, v.axialMat_mulVec, Rig.axial, sp_tx]

def tipWav (v : Vertex) (n : V 3) := v.L⁻¹ • sp (v.k n)

lemma profile_tip (v : Vertex) (n y : V 3) :
    tipWav v n ⬝ᵥ y = Profile.U n (v.into (tx 0 y)) := by
  rw [Profile.U, v.into_phase, dot_tx, mul_zero, zero_add, tipWav, smul_dotProduct]; rfl

lemma tip_from_pitch {G T} {v : Vertex} (h : Seat (fun _ => G) v)
    (c : v.L • v.E.col 0 = T) {p : V 3} (hp : p ≠ 0) :
    (wav G p ⬝ᵥ T)⁻¹ • p = tipWav v (v.view G p) := by
  have hc : wav G p ⬝ᵥ T = v.L * v.freq G p := by
    rw [←c, dotProduct_smul, dotProduct_comm]; rfl
  rw [hc, mul_inv, ←smul_smul, tipWav]
  congr 1
  exact (inv_smul_eq_iff₀ (h.freq_pos hp).ne').mpr (h.sp_k_view hp).symm

lemma styles_lower {A : Mat 3 3} (h : A.det ≠ 0)
    {U : Hy (V 3)} {T : Hy (V 3 →L[ℝ] V 2)}
    (hu : U ↝ₛ A 0) (ht : T ↝ₛ tailMat A) (y : Hy (V 3)) :
    ‖y‖ ≲ ‖(U ⬝ᵥ y, T y)‖ := by
  rcases ev_or.mp (.of_forall (em (y = 0))) with e | e
  · vgrow [e]
  have ne : Ev (‖y‖ ≠ 0) := e.mono norm_ne_zero_iff.mpr
  have sz : ‖‖y‖⁻¹ • y‖ ≐ 1 := by vgrow [ne]
  obtain ⟨z, hz, nz⟩ := near_app sz
  have c : Continuous (fun p : (V 3 →L[ℝ] V 2) × V 3 => p.1 p.2) := by fun_prop
  have hz' : ‖y‖⁻¹ • (U ⬝ᵥ y, T y) ↝ₛ (A 0 ⬝ᵥ z, tailMat A z) := by
    simpa only [dotProduct_smul, map_smul] using!
      (Filter.Tendsto.dotProduct hu hz).prodMk_nhds ((ht.prodMk hz).map c.continuousAt)
  have w : (A 0 ⬝ᵥ z, tailMat A z) ≠ 0 := by
    intro e
    apply nz
    apply mulVec_injective_iff_det_ne.mpr h
    have a : (A *ᵥ z) 0 = 0 := congrArg Prod.fst e
    have b : sp (A *ᵥ z) = 0 := congrArg Prod.snd e
    rw [Matrix.mulVec_zero, ←tx_sp (A *ᵥ z), a, b]
    simp
  vgrow [ne, hz'.shS w]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.Near.shDir {v : V 3} {p : Hy (V 3)} (h : p ↝ₛ v) (hv : v ≠ 0) :
    dir p ↝ₛ dir v := h.map (contDiffAt_dir (k := 0) hv).continuousAt

lemma rad_eye (x : V 3) : |x 2| ≤ rad x := (norm_le_pi_norm x 2).trans (norm_le_rad _)

/-- Low momentum as well as low course. -/
lemma latitude {G T v} (h : Plumb G) (r : IsRound G T 0.0001)
    (hv : v ≠ 0) (low : |dir v 2| ≤ 0.6)
    {g : Hy (Mat 4 4)} {p w : Hy (V 3)} (hg : g ↝ₛ G)
    (hp : ‖p‖ ≐ 1) (hw : w ↝ₛ v) (ht : Ev (Throws g p w)) :
    Ev (|dir p 2| ≤ 0.7) ∧ ∃ a : ℝ, Bichar.vel g p ↝ₛ a • v := by
  obtain ⟨q, t, n⟩ := near_app hp
  have z := (hg.prodMk t).map (cd_vel (n := 1) h.sliced n).continuousAt
  have e : dir v = dir (Bichar.vel G q) := by
    refine Near.unique ((hw.shDir hv).congr ?_) (z.shDir (h.vel_ne n))
    filter_upwards [ht] with _ s
    obtain ⟨_, p, e⟩ := s.along
    rw [e, dir_smul p]
  constructor
  · have w : |dir q 2| < 0.7 := by
      rw [e] at low
      have g := (rad_eye _).trans_lt (r.vel n)
      rw [Pi.add_apply] at g
      rw [abs_lt] at g ⊢
      constructor <;> linarith only [g, abs_le.mp low]
    exact (Tendsto.eventually (Tendsto.abs ((t.shDir n).apply 2)) (gt_mem_nhds w)).mono fun _ h => h.le
  · refine ⟨rad (Bichar.vel G q) * (rad v)⁻¹, ?_⟩
    rw [←smul_smul, ←dir, e, rad_smul_dir]
    exact z

/-! ## The frames -/

variable [Stock]

section
variable [UIdx]

def pilot (t : Tick) := axial (s.place t)

open Classical in
/-- Untranslated frame -/
def rack (t : Tick) (x : Param) : Vertex :=
  if s.Corner t then roost (plate t x) (baton t x) (parity t.i) ((pilot t).vane x)
  else default

def perch (t : Tick) (x : Param) : Vertex :=
  { rack t x with x := center t x }

open Classical in
def rail (t : Tick) (x : Param) :=
  if s.Corner t then tailMat (rack t x).axialMat
  else (pre x).T (socketKey t).a

open Classical in
def Nib.sky (n : Nib) (x : Param) :=
  if s.Corner n.tip then (rack n.tip x).view (plate n.tip x) (n.p x)
  else axis

lemma pilot_echo t d : pilot (s.shift d t) = (pilot t).shift d := by simp [pilot, axial_shift]

variable {t : Tick} {n : Nib}

lemma rack_corner (h : s.Corner t) x :
    rack t x = roost (plate t x) (baton t x) (parity t.i) ((pilot t).vane x) :=
  ite_eq_left h

lemma rail_corner (h : s.Corner t) x :
    rail t x = tailMat (rack t x).axialMat := ite_eq_left h

lemma sky_corner (h : s.Corner n.tip) x :
    n.sky x = (rack n.tip x).view (plate n.tip x) (n.p x) := ite_eq_left h

lemma rail_gate (p : Plug) x :
    rail p.gatePost x = (pre x).T p.a := by
  have h := p.no_cable
  rw [p.inlet_tip] at h
  simp only [rail, ite_eq_right h, gate_key]

namespace SetUp

variable (g : SetUp)
include g

lemma pilot_sits (h : s.Corner t) : Sits (s.place t) (pilot t) :=
  g.axial_sits (g.place_spot h)

lemma rack_place (a : s.Post t) x : rack (s.place t) x = rack t x := by
  rcases a.cases with h|⟨_, _, _, rfl⟩
  · rw [rack_corner h, rack_corner (g.place_spot h).corner]
    simp [pilot, plate, baton, g.center_place h.post]
  · rw [g.place_gate]

lemma perch_place (a : s.Post t) x : perch (s.place t) x = perch t x := by
  unfold perch; rw [g.rack_place a, g.center_place a]

lemma rail_place (a : s.Post t) x : rail (s.place t) x = rail t x := by
  rcases a.cases with h|⟨_, _, _, rfl⟩
  · rw [rail_corner h, rail_corner (g.place_spot h).corner, g.rack_place h.post]
  · rw [g.place_gate]

lemma sky (h : s.Corner t) (j : Sits (s.place t) n) x :
    n.sky x = (rack t x).view (plate t x) (n.p x) := by
  rw [sky_corner j.corner]; unfold plate
  have e : s.place n.tip = s.place t := j.star
  rw [←g.rack_place j.corner.post, ←g.center_place j.corner.post, e, g.rack_place h.post, g.center_place h.post]

end SetUp

namespace Chime

open Classical
variable [SiteCore] [Deal] {x} (c : Chime x)
include c

lemma rack_echo (a : s.Post t) d : rack (s.shift d t) x = rack t x := by
  unfold rack
  simp only [s.corner_shift]
  split
  · rename_i h
    rw [c.plate_echo a, c.baton_echo a, pilot_echo, c.vane_echo (c.pilot_sits h).leg]
    simp only [parity, c.shift_even]
  · rfl

lemma perch_echo (a : s.Post t) d :
    perch (s.shift d t) x = { perch t x with x := post (d * s.P) (center t x) } := by
  unfold perch; rw [c.rack_echo a, c.center_echo a]

lemma rail_echo (a : s.Post t) d : rail (s.shift d t) x = rail t x := by
  rcases a.cases with h|⟨u, _, k, rfl⟩
  · rw [rail_corner h, rail_corner ((s.corner_shift ..).mpr h), c.rack_echo h.post]
  · change rail (s.shift d (Plug.mk u k).gatePost) x = rail (Plug.mk u k).gatePost x
    rw [←Plug.gatePost_shift, rail_gate, rail_gate]; rfl

lemma sky_echo (h : s.Leg n.leg) d : (n.shift d).sky x = n.sky x := by
  simp only [Nib.sky, nib_tip_shift, s.corner_shift, c.rack_echo (peg_tip h), c.plate_echo (peg_tip h), c.p_echo h]

end Chime
end

variable {t : Hy Tick} {n : Hy Nib} {x : Hy Param}

/-- Shadow data at a corner -/
structure Look (x : Hy Param) (t : Hy Tick) (u : ℝ) (v : V 3) (σ : ℝ) : Prop where
  dial : SetDial x
  mark : Mark t
  here : Here (center t x) u
  heading : head t ↝ₛ v
  wide : Wide v
  low : |dir v 2| ≤ 0.6
  roll : parity t.i ↝ₛ σ
  sign : |σ|=1

def nest (u : ℝ) (v : V 3) (σ : ℝ) :=
  roost (hub u) (erect (hub u)) σ v

variable [SiteCore] [Deal]

lemma nest_unit u v σ : (nest u v σ).L = 1 := by
  change Real.sqrt (-bil _ _ _) = 1
  rw [(plumb u).erect_unit, neg_neg, Real.sqrt_one]

lemma nest_col u v σ : (nest u v σ).E.col 0 = erect (hub u) := by
  rw [←one_smul ℝ ((nest u v σ).E.col 0), ←nest_unit u v σ]
  exact (hub_scoped u).col

lemma Mark.look [ChangeAPI] (h : Mark t) (hx : SetDial x) :
    ∃ u v σ, Look x t u v σ := by
  obtain ⟨v, p, w, l⟩ := h.heading
  obtain ⟨u, q⟩ := (hx.central h).here
  obtain ⟨σ, r, s⟩ := parity_lim t.i
  exact ⟨u, v, σ, hx, h, q, p, w, l, r, s⟩

lemma Mark.pilot_on (h : Mark t) : On (s.place t) (pilot t) :=
  h.star.axial

namespace Look

variable {u v σ} (l : Look x t u v σ)
include l

lemma broods : Seat (fun _ => hub u) (nest u v σ) :=
  (hub_scoped u).good l.wide l.sign

def k : Bend s.b (plate t x) (baton t x) (head t) :=
  l.here.bend l.dial.small l.heading l.wide (by drum []) (by drum [])

lemma scope : Ev (Scoped (plate t x) (baton t x)) := l.k.live
lemma plate_lim : plate t x ↝ₛ hub u := l.k.field
lemma baton_lim : baton t x ↝ₛ erect (hub u) := l.k.clock

lemma sky_at (j : On (s.place t) n) :
    Ev (n.sky x = (rack t x).view (plate t x) (n.p x)) := by
  filter_upwards [ready, l.mark.ev, j.ev] with _ g h j using g.sky h j x

omit [SiteCore] [Deal] in
lemma rack_eq : Ev (rack t x = roost (plate t x) (baton t x) (parity t.i) ((pilot t).vane x)) :=
  l.mark.ev.mono fun h => rack_corner h x

variable [ChangeAPI]

lemma plume (j : On (s.place t) n) {c : ℝ} (hc : n.skew ↝ₛ c) :
    l.k.Plume (n.p x) (n.vane x) c := by
  have h := j.throwing l.dial
  have e : Ev (center (s.place t) x = center t x) := by
    filter_upwards [l.mark.ev, ready] with _ a g using g.center_place a.post x
  have f : Feather (center t x) (n.vane x) (head t) n.skew :=
    h.feather.congr (e.mono fun a => ⟨a, rfl, head_place _, rfl⟩)
  refine ⟨h.size, ?_, f.get l.here l.heading hc⟩
  filter_upwards [e, h.throws] with _ e p
  rwa [plate, ←e]

lemma vane (j : On (s.place t) n) : n.vane x ↝ₛ v :=
  (l.plume j (skew_lim n).choose_spec).near

lemma throws (j : On (s.place t) n) : Ev (Throws (plate t x) (n.p x) (n.vane x)) :=
  (l.plume j (skew_lim n).choose_spec).throws

lemma wide_pilot : Ev (Wide ((pilot t).vane x)) := l.wide.ev (l.vane l.mark.pilot_on)

lemma seat : Ev (Seat (fun _ => plate t x) (rack t x)) := by
  filter_upwards [l.scope, l.wide_pilot, l.rack_eq] with _ s w e
  rw [e]; exact s.good w (abs_parity _)

lemma pilot_sky : Ev ((pilot t).sky x = axis) := by
  filter_upwards [l.sky_at l.mark.pilot_on, l.rack_eq, l.scope, l.wide_pilot, l.throws l.mark.pilot_on]
    with _ h e s w j
  rw [h, e]; exact s.points j w (abs_parity _)

lemma rack_lim : rack t x ↝ₛ nest u v σ :=
  Near.congr ((hub_scoped u).tendsto_roost l.plate_lim l.baton_lim l.roll
    (l.vane l.mark.pilot_on) l.wide) (l.rack_eq.mono Eq.symm)

lemma axial_lim : (perch t x).axialMat ↝ₛ (nest u v σ).axialMat :=
  (by have h := Vertex.tendsto_axialMat l.rack_lim l.broods.det_ne l.broods.pos.ne'; exact h)

lemma frame_lim : (perch t x).E ↝ₛ (nest u v σ).E := (by have h := Vertex.tendsto_E l.rack_lim; exact h)

lemma unit_lim : (perch t x).L ↝ₛ 1 := by
  rw [←nest_unit u v σ]; exact (by have h := Vertex.tendsto_L l.rack_lim; exact h)

lemma rail_lim : rail t x ↝ₛ tailMat (nest u v σ).axialMat :=
  (l.axial_lim.map tail_cont.continuousAt).congr
    (l.mark.ev.mono fun h => (rail_corner h x).symm)

lemma upright_error :
    ‖(perch t x).E.col 0 - upright (M (pin x)) (center t x)‖ ≺ 1 := by
  have h : Continuous (fun A : Mat 4 4 => A.col 0) :=
    continuous_pi (fun j => by change Continuous (fun A : Mat 4 4 => A j 0); fun_prop)
  have z := l.frame_lim.map h.continuousAt
  simp only [nest_col] at z
  apply near0.mp
  simp only [up_erect]
  simpa only [sub_self] using! z.sub (l.plate_lim.map (plumb u).ce)

lemma cont : Ev (ContinuousWithinAt (rack t) cube x) := by
  filter_upwards [l.dial.cont_plate l.mark.peg, l.dial.cont_baton l.mark.peg,
      l.mark.pilot_on.cont_vane l.dial, l.scope, l.wide_pilot, l.mark.ev] with _ p a h s w j
  rw [funext (rack_corner j)]
  exact s.tendsto_roost p a tendsto_const_nhds h w

lemma lat (j : On (s.place t) n) :
    Ev (|dir (n.p x) 2| ≤ 0.7) ∧ ∃ a : ℝ, Bichar.vel (plate t x) (n.p x) ↝ₛ a • v :=
  latitude (plumb _) (round _) l.wide.ne l.low l.plate_lim
    (j.sound.mass l.dial) (l.vane j) (l.throws j)

lemma eye : Ev (|dir (sp ((perch t x).k axis)) 2| ≤ 0.7) := by
  have p := l.mark.pilot_on
  filter_upwards [l.seat, l.pilot_sky, l.sky_at p, (l.lat p).1, l.throws p] with _ a e f g w
  change |dir (sp ((rack t x).k axis)) 2| ≤ _
  rw [←e, f, a.dir_sp_k_view w.nonzero]
  exact g

lemma turn {m : Hy Nib} (j : On (s.place t) n) (h : On (s.place t) m)
    {a b} (ha : n.skew ↝ₛ a) (hb : m.skew ↝ₛ b) :
    Sec s.b (n.sky x) (m.sky x) ((a - b) • σ • side) := by
  refine ((l.plume j ha).turn (l.plume h hb) (l.vane l.mark.pilot_on) l.roll l.sign).like ?_
  filter_upwards [l.sky_at j, l.sky_at h, l.rack_eq] with _ e f g
  rw [e, f, g]

lemma error (j : On (s.place t) n) : n.sky x ≋[s.b] axis :=
  ((l.turn j l.mark.pilot_on (skew_lim n).choose_spec
    (skew_lim _).choose_spec).close (by drum [])).trans (.of_eq l.pilot_sky)

lemma bend : ‖s.b⁻¹ • ((goes t).sky x - (comes t).sky x) - s.bend t‖ ≺ 1 := by
  obtain ⟨a, p⟩ := skew_lim (goes t)
  obtain ⟨b, q⟩ := skew_lim (comes t)
  have sec := (l.turn l.mark.goes l.mark.comes p q).near
  have hb : s.bend t ↝ₛ (a - b) • σ • side := by
    refine ((p.sub q).smul (l.roll.smul (Near.const side))).congr ?_
    filter_upwards [ready] with _ g
    rw [smul_smul, g.corner_skew, side, Score.bend]
    ext i
    by_cases e : i = 1 <;> simp [e]
  apply near0.mp
  simpa only [sub_self] using sec.sub hb

end Look

variable [ChangeAPI]

namespace Mark
open Stabilization

variable (j : Mark t) (hx : SetDial x)
include j hx

lemma rack_seat : Ev (Seat (fun _ => plate t x) (rack t x)) := by
  obtain ⟨_, _, _, l⟩ := j.look hx
  exact l.seat

lemma perch_seat : Ev (Seat (M (pin x)) (perch t x)) := by
  filter_upwards [j.rack_seat hx] with _ h using ⟨h.pos, h.pull, h.future, h.sliced⟩

lemma rack_col : Ev ((rack t x).L • (rack t x).E.col 0 = baton t x) := by
  obtain ⟨_, _, _, l⟩ := j.look hx
  filter_upwards [l.scope, l.rack_eq] with _ h e
  rw [e]; exact h.col

lemma perch_col : Ev ((perch t x).L • (perch t x).E.col 0 = baton t x) := j.rack_col hx

lemma rack_cts : Ev (ContinuousWithinAt (rack t) cube x) := by
  obtain ⟨_, _, _, l⟩ := j.look hx
  exact l.cont

lemma rail_cts : Ev (ContinuousWithinAt (rail t) cube x) := by
  filter_upwards [j.rack_cts hx, j.rack_seat hx, j.ev] with _ c a j
  rw [funext (rail_corner j)]
  exact (Vertex.tendsto_axialMat c a.det_ne a.pos.ne').shopMap tail_cont.continuousAt

end Mark

namespace Peg

variable (p : Peg t) (hx : SetDial x)
include p hx

omit p in
lemma rack_cts : Ev (ContinuousWithinAt (rack t) cube x) := by
  rcases ev_or.mp (.of_forall (em (s.Corner t))) with j|j
  · exact Mark.rack_cts j hx
  · filter_upwards [j] with _ j
    unfold rack; simp only [ite_eq_right j]; exact continuousWithinAt_const

lemma perch_cts : Ev (ContinuousWithinAt (perch t) cube x) := by
  filter_upwards [rack_cts (t := t) hx, hx.cont_center p] with _ a b
  have e := Vertex.tendsto_E a
  have r := Vertex.tendsto_L a
  exact Vertex.tendsto_mk b e r

lemma rail_cts : Ev (ContinuousWithinAt (rail t) cube x) := by
  rcases p.cases with j|⟨z, h, e⟩
  · exact j.rail_cts hx
  · filter_upwards [offers.family, e, h, hx.mem] with _ f e h hx
    rw [e, funext (rail_gate z)]
    exact f.T h x hx

lemma rail_size : ‖rail t x‖ ≲ 1 := by
  rcases p.cases with j|⟨z, h, e⟩
  · obtain ⟨_, _, _, l⟩ := j.look hx
    exact l.rail_lim.shB
  · refine (hx.style.T (a := z.a) h).congr ?_ (.of_forall rfl)
    filter_upwards [e] with _ e; rw [e, rail_gate]

end Peg

namespace Sound

variable (p : Sound n) (hx : SetDial x)
include p hx

lemma error (j : Mark n.tip) : ‖n.sky x - axis‖ ≲ s.b := by
  obtain ⟨_, _, _, l⟩ := j.look hx
  exact l.error (p.sits j)

lemma sky_cts : Ev (ContinuousWithinAt n.sky cube x) := by
  rcases ev_or.mp (.of_forall (em (s.Corner n.tip))) with j|j
  · have m : Mark n.tip := j
    filter_upwards [j, m.rack_cts hx, m.rack_seat hx, hx.cont_plate m.peg,
        (p.sturdy hx).cont_p, vector_ne (p.mass hx)] with _ j c a b w ne
    rw [funext (sky_corner j)]
    exact Vertex.tendsto_view c b w a ne
  · filter_upwards [j] with _ j
    unfold Nib.sky; simp only [ite_eq_right j]; exact continuousWithinAt_const

lemma sky_rad (j : Mark n.tip) : Ev (rad (n.sky x) = 1) := by
  filter_upwards [j.ev, j.rack_seat hx, vector_ne (p.mass hx)] with _ j a ne
  rw [sky_corner j]; exact a.rad_view ne

lemma tip_wav (j : Mark n.tip) : Ev (n.u x = tipWav (rack n.tip x) (n.sky x)) := by
  filter_upwards [j.ev, j.rack_col hx, j.rack_seat hx, vector_ne (p.mass hx)] with _ j c a ne
  rw [sky_corner j, Nib.u, Nib.f_corner j]
  exact tip_from_pitch a c ne

lemma pitch (j : Mark n.tip) :
    Ev (∀ y, n.u x ⬝ᵥ y = Profile.U (n.sky x) ((perch n.tip x).into (tx 0 y))) := by
  filter_upwards [p.tip_wav hx j] with _ h y
  rw [h, profile_tip]; rfl

lemma lower (y : Hy (V 3)) : ‖y‖ ≲ ‖(n.u x ⬝ᵥ y, rail n.tip x y)‖ := by
  rcases ev_or.mp (.of_forall (em (s.Corner n.tip))) with j|j
  · obtain ⟨u, v, σ, l⟩ := Mark.look j hx
    apply styles_lower l.broods.axialMat_det_ne _ l.rail_lim
    have hs : n.sky x ↝ₛ axis :=
      (l.error (p.sits l.mark)).symm.near (Near.const _) (by drum [])
    have hk : (rack n.tip x).k (n.sky x) ↝ₛ (nest u v σ).k axis :=
      Vertex.tendsto_k l.rack_lim hs l.broods.det_ne
    have r : (rack n.tip x).L ↝ₛ (nest u v σ).L := Vertex.tendsto_L l.rack_lim
    rw [Vertex.axialMat_row]
    exact Near.congr ((r.inv₀ l.broods.pos.ne').smul hk.shSp) ((p.tip_wav hx j).mono Eq.symm)
  · obtain ⟨z, h, e⟩ := p.gate j
    refine (hx.style.lower (a := z.a) h y).congr (.of_forall rfl) ?_
    filter_upwards [e] with _ e
    rw [e, z.inlet_tip, rail_gate, z.inlet_u]; rfl

lemma dir_eq : Ev (dir (n.u x) = dir (n.p x)) :=
  (p.freq hx).2.mono fun a => dir_smul (inv_pos.mpr a) _

lemma angle (j : Mark n.tip) : Ev (|dir (n.u x) 2| ≤ 0.7) := by
  obtain ⟨_, _, _, l⟩ := j.look hx
  filter_upwards [p.dir_eq hx, (l.lat (p.sits j)).1] with _ e a; rwa [e]

end Sound

/-! ## Filling the drum -/

meta section
open Lean Meta Elab Tactic

/-- Constructor tactic under `Ev` (records in Prop with nondependent fields). -/
scoped elab &"boat" : tactic => liftMetaTactic fun m => m.withContext do
  let t ← instantiateMVars (← m.getType)
  unless t.isAppOfArity ``Ev 1 do throwError "expected Ev"
  let (k, ty, args) ← withLocalDecl `u .instImplicit (mkConst ``UIdx) fun i => do
    let v ← whnf (mkApp t.appArg! i)
    let .const n ls := v.getAppFn | throwError "expected record"
    let info ← getConstInfoInduct n
    unless info.numIndices == 0 && info.ctors.length == 1 do throwError "expected record"
    let c := mkAppN (mkConst info.ctors.head! ls) v.getAppArgs
    let ty ← inferType c
    let mut a := ty
    let mut args := #[]
    while a.isForall do
      let p := a.bindingDomain!
      a := a.bindingBody!
      unless !a.hasLooseBVars && (←isProp p) do throwError "bad field"
      args := args.push (←mkLambdaFVars #[i] p, ←mkLambdaFVars #[i] a)
    return (←mkLambdaFVars #[i] c, ←mkLambdaFVars #[i] ty, args)
  let mut h := mkApp2 (mkConst ``Ev.of_forall) ty k
  let mut todo := #[]
  for (p, q) in args do
    let x ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Ev) p)
    h := mkApp4 (mkConst ``Ev.mp) p q x h
    todo := todo.push x.mvarId!
  unless (←isDefEq (←inferType h) t) do throwError "cannot fill"
  m.assign h
  return todo.toList

end

def layout [UIdx] (x : Param) : Drum where
  v t := perch t x
  T t := rail t x
  U t h := Nib.u ⟨t, h⟩ x
  n t h := Nib.sky ⟨t, h⟩ x
  gain t := gain t x

lemma layout_family : Ev (Drum.Family layout cube s) := by
  boat
  · ship (t h x hx); exact Peg.perch_cts h hx
  · ship (t h x hx); exact Peg.rail_cts h hx
  · ship (t h i x hx); exact Sound.cont_u h hx
  · ship (t h i x hx); exact Sound.sky_cts h hx
  · ship (t h x hx); exact Play.cont_gain h hx

namespace SetDial

variable (hx : SetDial x)
include hx

lemma layout_positions : Ev ((layout x).Positions s (M (pin x))) := by
  boat
  · filter_upwards [hx.measured] with _ h using fun p j => h.here p j
  · ship (t j); exact Mark.perch_seat j hx
  · ship (t k j p d); exact hx.sep j p d
  · ship (t j)
    obtain ⟨_, _, _, l⟩ := Mark.look j hx
    exact l.eye

lemma layout_valid : Ev ((layout x).Valid s) := by
  boat
  · exact ready.mono fun g => fun j => g.perch_place j x
  · exact ready.mono fun g => fun j => g.rail_place j x
  · exact hx.chime.mono fun c => fun j => c.perch_echo j
  · exact hx.chime.mono fun c => fun j => c.rail_echo j
  · filter_upwards [hx.chime] with _ c t h d
    funext i
    exact c.u_echo (n := ⟨t, i⟩) h d
  · filter_upwards [hx.chime] with _ c t h d
    funext i
    exact c.sky_echo (n := ⟨t, i⟩) h d
  · exact hx.chime.mono fun c => fun j => c.gain_echo j
  · exact hx.measured.mono fun m => fun j => m.zero j
  · ship (t j); exact Play.duration j hx
  · ship (t j); exact Play.gain_pos j hx
  · apply Ev.of_forall
    intro _ t j y
    exact (congrArg (fun f => f y) (rail_corner j x)).trans (rack_tail _ _)
  · exact hx.layout_positions.mono fun h => fun j => (h.seat j).axialMat_det_ne
  · ship (t i j h); exact Sound.sky_rad j hx h
  · ship (t i j h); exact Sound.pitch j hx h

lemma layout_style : Drum.Style (layout x) s band := by
  constructor
  · ship (t j); exact Play.gain_range j hx
  · exact fun j => Skip.gain_error j hx
  · exact fun j => (Skip.span_size j hx).2.trans (by drum [])
  · intro t j
    obtain ⟨_, _, _, l⟩ := Mark.look j hx
    have hu := l.unit_lim.sub (Near.const 1)
    rw [sub_self] at hu
    exact ⟨l.frame_lim.shB,
      (l.frame_lim.map continuous_id.matrix_det.continuousAt).shA l.broods.det_ne, hu.sh0,
      (l.axial_lim.map continuous_id.matrix_det.continuousAt).shA l.broods.axialMat_det_ne⟩
  · intro t j i
    have p : Sound ⟨t, i⟩ := j
    exact ⟨fun h => p.error hx h, p.tip.rail_size hx, (p.u_mass hx).1, p.lower hx⟩
  · intro t j
    obtain ⟨_, _, _, l⟩ := Mark.look j hx
    exact l.bend

lemma layout_parking : Ev ((layout x).Parking s slots) := parking _ (fun _ => hx.anchor_time)

lemma layout_setting : Drum.Setting (layout x) s (M (pin x)) := by
  constructor
  · exact fun j => (hx.inset j).stamp.val
  · exact fun j => (hx.inset j).color
  · intro t j
    obtain ⟨_, _, _, l⟩ := Mark.look j hx
    exact l.upright_error
  · intro t a d j e
    have h : Fits ⟨a, d⟩ := by
      filter_upwards [j, e] with _ g e
      unfold Score.Corner at g
      rw [e] at g
      exact s.c.arm_mem_cords.mp g.1
    exact ((hx.inset j).drift (hx.inset h.tip.mark) e).distB
  · exact fun j => (hx.inset j).trunk

lemma tip_inset (j : Skip t) (i : Hy Half) : Inset t (center (t.tip i) x) := by
  refine ⟨j.start, ?_⟩
  rcases half_cases i with e|e
  · refine Close.trans (.of_eq ?_) (hx.inset j.start).close
    filter_upwards [e] with _ e; rw [e]; rfl
  · refine Close.trans (.of_eq ?_) ((hx.inset j.finish).close.trans
      (j.tap.close.symm.mono (by drum [])))
    filter_upwards [e] with _ e; rw [e]; rfl

lemma layout_gap : Drum.GapT (layout x) s (M (pin x)) := by
  intro t k i m r j d e
  have p := (Skip.play j).sndPlus
  obtain ⟨_, _, _, l⟩ := (Skip.start j).look hx
  obtain ⟨_, a, ha⟩ := l.lat (p.sits l.mark)
  apply (hx.inset m).gap (hx.tip_inset j i) r d e l.heading (r := a)
  apply ha.congr
  filter_upwards [(p.freq hx).2] with _ v
  exact (vel_smul _ _ (inv_pos.mpr v)).symm

end SetDial

/-! ## The model rays -/

section
omit [SiteCore] [Deal] [ChangeAPI]
variable [UIdx]

def wick (x : Param) : Wick where
  src t := rescale ((plus t).f x)⁻¹ ((plus t).phase x)

/-- Some properties in ordinary terms -/
structure Straight (x : Param) (t : Tick) : Prop where
  fly : (plus t).Flies x
  pos : 0 < (plus t).f x
  end_pos : 0 < (aft t).f x
  start : dist ((plus t).phase x).1 (sp (center t x)) ≤ s.r / s.b^4000
  finish : dist ((aft t).phase x).1 (sp (center t.succ x)) ≤ s.r / s.b^4000

namespace Straight

variable {x : Param} {t : Tick} (h : Straight x t)
include h

lemma through : Through (M (pin x)) pit (time t x) ((wick x).src t) (time t.succ x) :=
  (through_rescale (inv_pos.mpr h.pos)).mpr h.fly.1

lemma state u : (wick x).state (layout x) (M (pin x)) t u =
    rescale ((plus t).f x)⁻¹ (route t x u) :=
  ray_rescale (inv_pos.mpr h.pos)

lemma proj u : (wick x).proj (layout x) (M (pin x)) t u = normed (route t x u) :=
  pRay_rescale (inv_pos.mpr h.pos)

lemma end_route : route t x (time t.succ x) = (aft t).phase x := h.fly.2

lemma dst : (wick x).dst (layout x) (M (pin x)) t =
    rescale ((plus t).f x)⁻¹ ((aft t).phase x) := by
  rw [←h.end_route]
  exact h.state _

lemma bill : (wick x).mismatch (layout x) s (M (pin x)) t = mismatch t x := by
  rw [Wick.mismatch, h.dst]; rfl

lemma start_err :
    dist ((wick x).src t) (sp (center t x), (plus t).u x) ≤ s.r / s.b^4000 := by
  rw [Prod.dist_eq]
  have e : ((wick x).src t).2 = (plus t).u x := rfl
  simp only [e, dist_self]
  exact max_le h.start (dist_nonneg.trans h.start)

lemma end_err :
    dist ((wick x).dst (layout x) (M (pin x)) t)
      (sp (center t.succ x), (gain t x)⁻¹ • (aft t).u x) ≤ s.r / s.b^4000 := by
  have e : (gain t x)⁻¹ • (aft t).u x = ((plus t).f x)⁻¹ • ((aft t).phase x).2 := by
    rw [Nib.u, smul_smul, gain, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ h.end_pos.ne', mul_one]
    rfl
  rw [h.dst, e, Prod.dist_eq]
  simp only [rescale_snd, dist_self]
  exact max_le h.finish (dist_nonneg.trans h.finish)

omit h in
lemma at_gate (p : Plug) (h : Straight x p.leg) :
    (wick x).proj (layout x) (M (pin x)) p.leg (time p.gatePost x) = normed (p.seat x) := by
  rw [h.proj, ←p.inlet_phase, ←p.inlet_tip]
  rcases p.faces with ⟨-, e, -⟩ | ⟨-, -, e⟩
  · rw [←e, plus_tip, route, ray_self]
  · rw [←e, aft_tip, h.end_route]

omit h in
lemma terminal_err (p : Plug) (g : SetUp) (v : p.Valid) (h : Straight x p.leg) :
    dist (sp (center p.tip x)) (p.back x).1 ≤ s.r / s.b^4000 := by
  rw [dist_comm, ←g.outlet_phase v, ←(show p.outlet.tip = p.tip from s.armLeg_other ..)]
  rcases p.faces with ⟨-, -, e⟩|⟨-, e, -⟩
  · rw [←e]; exact h.finish
  · rw [←e]; exact h.start

lemma hits : Hit (M (pin x)) Cyl.inside ((plus t).event x) ((plus t).u x) ((aft t).event x) :=
  (h.fly.hit.mono (pit_sub.trans arena_inside)).smul (inv_pos.mpr h.pos)

end Straight

lemma SetUp.opens (g : SetUp) (x : Param) (hs : ∀ t, s.Leg t → Straight x t) :
    (layout x).Opens (wick x) s writeTime (pre x) (M (pin x)) := by
  have w (p : Plug) (v : p.Valid) := hs p.leg (g.armLeg_leg v p.d)
  constructor
  · exact fun {a} _ d => gate_center ⟨a, d⟩ x
  · exact fun {a} _ d => rail_gate ⟨a, d⟩ x
  · exact fun {a} _ d => (Plug.mk a d).inlet_u x
  · exact fun {a} v d => (w ⟨a, d⟩ v).at_gate ⟨a, d⟩
  · exact fun {a} v d => g.terminal_time (p := ⟨a, d⟩) v x
  · exact fun {a} v d => (w ⟨a, d⟩ v).terminal_err ⟨a, d⟩ g v

end

lemma wick_family : Ev (Wick.Family wick cube s) := by
  boat
  ship (t j x hx)
  have p := Play.sndPlus j
  filter_upwards [p.cont hx, p.cont_u hx] with _ c a using c.fst.prodMk a

namespace Sound

variable (p : Sound n) (hx : SetDial x)
include p hx

lemma err : Ev (dist (n.phase x).1 (sp (center n.tip x)) ≤ s.r / s.b^4000) := by
  change Ev (dist (sp (n.event x)) _ ≤ _)
  drum [(p.close hx).spV.distB]

lemma local_end (j : Mark n.tip) : Central (n.event x) :=
  (hx.central j).close (p.close hx).symm (by drum [])

lemma p_lat (j : Mark n.tip) : Ev (|dir (n.p x) 2| ≤ 0.7) := by
  filter_upwards [p.angle hx j, p.dir_eq hx] with _ h e; rwa [←e]

end Sound

namespace Play

variable (p : Play t) (hx : SetDial x)
include p hx

lemma straight : Ev (Straight x t) := by
  boat
  · exact p.flies hx
  · exact (p.sndPlus.freq hx).2
  · exact (p.sndAft.freq hx).2
  · exact p.sndPlus.err hx
  · exact p.sndAft.err hx

omit p hx [SiteCore] [Deal] [ChangeAPI] in
lemma short_gate [UIdx] (g : SetUp) {t : Tick} (p : s.Leg t) (j : ¬ s.Corner t) (x : Param) :
    s.Corner t.succ ∧ span t x = s.e := by
  obtain ⟨z, v, e⟩ := gate_split (n := plus t) p (fun k => j k.start)
  change t = z.leg at e
  subst t
  have k := g.cable v
  rcases z.faces with ⟨a, -, e⟩|⟨-, e, -⟩
  · have h : z.gate.Emits := by
      apply Classical.byContradiction
      intro n
      have r := v.sign_fog n
      rw [a] at r; contradiction
    rw [←e] at k
    refine ⟨k, ?_⟩
    rw [g.plug_span v, z.logic_time h, Plug.sign, a]
    exact (one_mul _).trans (one_mul _)
  · rw [←e] at k; exact (j k).elim

lemma launch :
    Central ((plus t).event x) ∧ Ev (|dir ((plus t).u x) 2| ≤ 0.9) := by
  rcases ev_or.mp (.of_forall (em (s.Corner t))) with j|j
  · exact ⟨p.sndPlus.local_end hx j,
      (p.sndPlus.angle hx j).mono fun h => h.trans (by norm_num)⟩
  obtain ⟨k, e⟩ := ev_and.mp (((ready.and p.ev).and j).mono fun ⟨⟨g, h⟩, j⟩ => short_gate g h j x)
  have b : -(span t x) ≺ 1 := by drum [e]
  have v := p.sndAft.local_end hx k
  have cost : (aft t).phase x ≋[-span t x] (plus t).phase x := by
    have z : Ticket (pin x) ((aft t).event x) (-span t x) ((aft t).p x) :=
      ⟨hx.small, v, near_zero_iff.mpr b, p.sndAft.mass hx⟩
    refine z.fly_close.symm.trans (.of_eq ?_)
    filter_upwards [p.sndAft.flies hx] with _ h
    rw [fly, Nib.event_time, aft_tip, span, neg_sub, add_sub_cancel]
    exact h.2
  refine ⟨cost.fst.near v b, ?_⟩
  obtain ⟨w, r, n⟩ := near_app (p.sndAft.mass hx)
  have z : (plus t).p x ↝ₛ w := cost.snd.near r b
  have z' : dir ((plus t).u x) ↝ₛ dir w :=
    (z.shDir n).congr ((p.sndPlus.dir_eq hx).mono Eq.symm)
  have a := le_of_tendsto (Tendsto.abs ((r.shDir n).apply 2)) (p.sndAft.p_lat hx k)
  exact Tendsto.eventually (Tendsto.abs (z'.apply 2)) (ge_mem_nhds (a.trans_lt (by norm_num)))

end Play

namespace SetDial

variable (hx : SetDial x)
include hx

lemma straight : Ev (∀ t, s.Leg t → Straight x t) := by
  ship (k p); exact Play.straight p hx

lemma wick_valid : Ev ((wick x).Valid (layout x) s (M (pin x))) := by
  boat
  · filter_upwards [hx.chime] with _ c t p d
    simp only [wick, plus_shift, c.f_echo (n := plus t) p, c.phase_echo (n := plus t) p]
  · ship (t p); exact (Play.span_bound p hx).1
  · exact hx.straight.mono fun h => fun p => (h _ p).through
  · exact hx.straight.mono fun h => fun p => (h _ p).start_err
  · exact hx.straight.mono fun h => fun p => (h _ p).end_err
  · ship (t p u hu i j d e)
    filter_upwards [Play.clear p hx hu j d e, Play.straight p hx] with _ h f
    rw [f.state]; exact h

lemma wick_fits : Ev ((wick x).Fits (layout x) s (M (pin x)) (Festival.delay s x)) := by
  ship (t p)
  filter_upwards [Play.pays_shim p hx, Play.straight p hx] with _ h f
  rw [f.bill]; exact h

lemma wick_style : Wick.Style (wick x) (layout x) s (M (pin x)) := by
  constructor
  · exact fun p => (Play.span_bound p hx).2
  · intro t u p hu
    have w : ‖((plus t).f x)⁻¹ • (route t x u).2‖ ≐ 1 := by
      vdrum [Play.track p hx hu, (Play.sndPlus p).freq hx]
    have e : Ev (((wick x).state (layout x) (M (pin x)) t u).2 =
        ((plus t).f x)⁻¹ • (route t x u).2) := by
      filter_upwards [Play.straight p hx] with _ h; rw [h.state]; rfl
    vdrum [e, w]
  · intro t y p h
    have q : Play t := p
    have cost : lag ((plus t).event x) ((aft t).event x) ≲ 1 := by
      simp only [lag, Nib.event_time]
      exact (q.span_bound hx).2
    have tm : Ev ((plus t).event x 0 ≤ (aft t).event x 0) := by
      simp only [Nib.event_time]
      exact (q.duration hx).mono le_of_lt
    have cut : 0 ≤ Console.cut := by
      change 0 ≤ Forte.mid
      unfold Forte.mid Cyl.cutAll; positivity
    have l := lens_bound cut hx.small (q.launch hx).1 (q.sndPlus.u_mass hx).1 cost tm (q.launch hx).2
      ((q.straight hx).mono (·.hits)) h
    simp only [foot, lag, Nib.event_time] at l; exact l

theorem booth : Booth (layout x) (wick x) s writeTime (pre x) (M (pin x)) slots := by
  refine ⟨hx.wick_valid, hx.wick_style, hx.layout_parking,
    (ready.and hx.straight).mono (fun w => w.1.opens x w.2), hx.layout_positions, hx.layout_setting,
    hx.layout_gap, ?_⟩
  intro i j u v e p q ne le _ th a b
  filter_upwards [hx.single p q ne le th a b, hx.straight] with _ z k
  obtain ⟨t, j, r, s, g, p⟩ := z
  refine ⟨t, j, r, s, g, ?_⟩
  rw [(k t j.leg).proj]; exact p

end SetDial

end Rig.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
