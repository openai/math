module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Rendering wall labels and the trench readout

Even with very accurate data, solving exactly on the real side could
be problematic (we should e.g. allow input perturbations invisible
to all our estimates). Instead minimize residual to flat accuracy
in a box. We also test that the residual is below a threshold of
positive price.

Suppose an exact label exists in the zoom, in the interior range.
Then there is one in the interior of the box via periodicity.
Thus the returned raw label also reads an exact label (residual
reads zero). Conversely, if the test succeeds, residual reads
something small, so if we're in the range of interest, an exact
label exists by invertibility.

The tapering in the range variables lets this give a renderer on
the whole space. As well as reading off the label data we can read
off derivative data given width (as used for the trench); no raw
differentiability assumption is needed.

We also prepare the drift estimates as follows (requiring coarse
bounds on the value and first derivative of the readout). With
a change of course, first allow a small pose residual: the new
course is then through a nearby trench point, where the readout
is close to the old one by explicit algebra. To return from that
point, use a mean value estimate, possible thanks to the
liftability we get from rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address

open scoped KArith

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead

open Ultra ZoomCalc
open Pole ZoomCalc.Cart ZoomCalc.BigZ AxK
open Set

open Course (sheet)

/-! ## Raw label search and printer -/

namespace Search

def box (p : ℝ) (q : State ℝ) : Set (Param ℝ) :=
  {z | (z.1 1 ∈ Icc (0.07 * p) (1.13 * p) ∧ |z.2| ≤ 1.157) ∧ ‖z‖ ≤ |q.1| + 20}

def Good (τ p : ℝ) (c : Course ℝ) (q : State ℝ) (z : Param ℝ) : Prop :=
  z ∈ box p q ∧ ∀ w ∈ box p q, ‖c z - q‖ ≤ ‖c w - q‖ + expNegInvGlue |τ|

open Classical in
def pick (τ p : ℝ) (c : Course ℝ) (q : State ℝ) : Param ℝ :=
  if h : ∃ z, Good τ p c q z then h.choose else 0

def Hit (τ p : ℝ) (c : Course ℝ) (q : State ℝ) : Prop :=
  pick τ p c q ∈ box p q ∧ ‖c (pick τ p c q) - q‖ ≤ |τ|

end Search

def frameRaw (s : ℝ) (e : Bool) (x : Pt ℝ) : State ℝ :=
  (flip e x 0, (Ax.srad x)⁻¹ • sp (flip e x), (Ax.srad x - 3) / s)

open Classical in
def stateDial (τ p : ℝ) (c : Course ℝ) (q : State ℝ) : Seal ℝ :=
  if Search.Hit τ p c q then
    let z := Search.pick τ p c q
    formula p (z.1 1) z.2
  else 0

def rawDial (τ p s : ℝ) (e : Bool) (c : Course ℝ) (x : Pt ℝ) : Seal ℝ :=
  if 1 ≤ Ax.srad x then stateDial τ p c (frameRaw s e x) else 0

def rawFlare (τ p : ℝ) (w : Copy) (c : Course ℝ) (b : Pt ℝ) : Sparks ℝ :=
  let z := Search.pick τ p c (level p b)
  let d := Render.difZ τ c z
  feed p w (y b) (z.1 1) (d (0, 1)) (d (axis 0)) (d (axis 2))

def printer : Printer where
  «seal» := dial
  sealRaw := rawDial
  sparks := flare
  sparksRaw := rawFlare

namespace Search

theorem good {τ p : ℝ} {q : State ℝ} (nz : 0 < |τ|) (ne : (box p q).Nonempty)
    (c : Course ℝ) :
    Good τ p c q (pick τ p c q) := by
  let losses := (fun z => ‖c z - q‖) '' box p q
  have lo : BddBelow losses := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := losses) (ne.image _)
    (lt_add_of_pos_right _ (expNegInvGlue.pos_of_pos nz))
  have ex : ∃ z, Good τ p c q z :=
    ⟨z, hz, fun w hw => h.le.trans (by gcongr; exact csInf_le lo ⟨w, hw, rfl⟩)⟩
  rw [pick, dite_eq_left ex]
  exact ex.choose_spec

variable [Zoom]

variable {p : K} {q : State K} {z : Param K}
variable {P : Hy ℝ} {Q : Hy (State ℝ)} {Z : Hy (Param ℝ)}

theorem decode_box (hp : Reads p P) (hq : Reads q Q)
    (h : Ev (Z ∈ box P Q)) :
    ∃ z ∈ cut p, Reads z Z := by
  have b := hq.fst.abs.add (Reads.ofNat 20)
  have m : Moderate ‖Z‖ :=
    b.moderate.of_bound (.of_abs_le (h.mono fun hz => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hz.2.trans (le_abs_self _)))
  obtain ⟨z, rz⟩ : ∃ z : Param K, Reads z Z := exists_reading_iff.mpr m
  refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩, rz⟩
  · exact ((decimal_read ..).mul hp).le (rz.fst.apply 1) (h.mono fun hz => hz.1.1.1)
  · exact (rz.fst.apply 1).le ((decimal_read ..).mul hp) (h.mono fun hz => hz.1.1.2)
  · exact rz.snd.abs.le (decimal_read ..) (h.mono fun hz => hz.1.2)

def Strict (p : K) (z : Param K) : Prop :=
  z.1 1 ∈ Ioo (0.07 * p) (1.13 * p) ∧ |z.2| < 1.157

theorem Strict.cut (hz : Strict p z) : z ∈ cut p :=
  ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.le⟩

theorem encode_box (hp : Reads p P) (hq : Reads q Q) (rz : Reads z Z)
    (hz : Strict p z) (b : size z < |q.1| + 20) :
    Ev (Z ∈ box P Q) := by
  filter_upwards [
    ((decimal_read ..).mul hp).ev_lt (rz.fst.apply 1) hz.1.1,
    (rz.fst.apply 1).ev_lt ((decimal_read ..).mul hp) hz.1.2,
    rz.snd.abs.ev_lt (decimal_read ..) hz.2,
    rz.size.ev_lt (hq.fst.abs.add (.ofNat 20)) b
  ] with i a b c d
  exact ⟨⟨⟨a.le, b.le⟩, c.le⟩, d.le⟩

theorem strict_near (hp : Fine p) (hz : z ∈ core p)
    {w} (hw : High 0 (w - z)) : Strict p w := by
  obtain ⟨⟨a, b⟩, t⟩ := hz
  obtain ⟨da, dt⟩ := hp.tiny_label hw
  have d := da 1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · karith [hp.pos, a, abs_le.mp d]
  · karith [hp.pos, b, abs_le.mp d]
  · karith [dt, t, abs_abs_sub_abs_le_abs_sub w.2 z.2, le_abs_self (|w.2| - |z.2|)]

theorem strict (hp : Fine p) (hz : z ∈ core p) : Strict p z :=
  strict_near hp hz (by rw [sub_self]; exact High.zero)

theorem box_witness [GenericTheory] {s : K} {c : Course K} (h : Plumb p s c)
    (hp : Reads p P) (hq : Reads q Q)
    (hz : Strict p z) (hc : c z = q) :
    ∃ w ∈ sheet p, c w = q ∧ Ev (rep w ∈ box P Q) := by
  obtain ⟨w, d, l⟩ := wrap_exists z
  have hw : Strict p w := by
    unfold Strict
    rw [(deck d).1, (deck d).2]
    exact hz
  have hs := h.fine.cut_sheet hw.cut
  have cs := (h.periodic (h.fine.sheet_band (h.fine.cut_sheet hz.cut)) d).trans hc
  refine ⟨w, hs, cs, encode_box hp hq (.rep w) hw ?_⟩
  apply lt_of_le_of_lt (b := |q.1| + 10) _ (by karith)
  rw [size_prod, max_le_iff, size_k]
  have o := abs_nonneg q.1
  refine ⟨size_vector_le (by positivity) ?_, by karith [hw.2, o]⟩
  intro i
  fin_cases i
  · exact l.trans (pi_le_four.trans (by karith [o]))
  · change |w.1 1| ≤ _
    exact abs_le.mpr (by
      constructor <;> karith [o, hw.1.1, hw.1.2, h.fine.pos, h.fine.one])
  · have u := h.dated hs
    rw [cs] at u
    change |w.1 2| ≤ _
    exact abs_le.mpr (by
      constructor <;> karith [abs_le.mp u, abs_le.mp (le_refl |q.1|)])

variable {s : K} {c : Course K} {R : Hy (Course ℝ)} {τ : Hy ℝ}

/-- Conditions on renderer scale. -/
structure ScaleOK (ξ : K) (τ : Hy ℝ) : Prop where
  reads : Reads ξ τ
  pos : 0 < |ξ|
  high : High 0 |ξ|

variable {ξ : K}

theorem scaleOK {d} (hd : 0 < d) (hr : Reads ξ τ)
    (hp : ExactPrice d ξ) : ScaleOK ξ τ :=
  ⟨hr, abs_pos.mpr hp.ne_zero, (hp.price.high hd).abs⟩

variable [GenericTheory]

theorem found (h : Plumb p s c) (link : c.Link p R)
    (sc : ScaleOK ξ τ) (hp : Reads p P) (hq : Reads q Q)
    (hz : Strict p z) (hc : c z = q) :
    Ev (Hit τ P R Q) ∧
      ∃ w ∈ cut p, c w = q ∧ Reads w (pick τ P R Q) := by
  obtain ⟨u, hu, cu, e⟩ := box_witness h hp hq hz hc
  have g : Ev (Good τ P R Q (pick τ P R Q)) := by
    filter_upwards [sc.reads.abs.ev_pos sc.pos, e] with i pos eu
    exact good pos ⟨_, eu⟩ _
  have b := g.mono fun hz => hz.1
  obtain ⟨w, hw, rw⟩ := decode_box hp hq b
  have box_mem := h.fine.sheet_band (h.fine.cut_sheet hw)
  have r := ((link box_mem rw).sub hq).size
  have loss := ((link (h.fine.sheet_band hu) (.rep u)).sub hq).size
  have l := loss.add sc.reads.abs.flatGlue
  rw [cu, sub_self, size_zero, K.flatGlue_small sc.high, add_zero] at l
  have le := r.le l (by
    filter_upwards [g, e] with i gi eu
    exact gi.2 _ eu)
  have cw := sub_eq_zero.mp (size_eq_zero.mp (le_antisymm le (size_nonneg _)))
  refine ⟨?_, w, hw, cw, rw⟩
  filter_upwards [b, r.ev_lt sc.reads.abs (le.trans_lt sc.pos)] with i bw d
  exact ⟨bw, d.le⟩

theorem silent (h : Plumb p s c) (link : c.Link p R)
    (sc : ScaleOK ξ τ) (hp : Reads p P) (hq : Reads q Q)
    (unit : Spherical q) (miss : ¬ ∃ z, Strict p z ∧ c z = q)
    (hit : Ev (Hit τ P R Q)) :
    ∃ z, stamp p z = 0 ∧ Reads z (pick τ P R Q) := by
  obtain ⟨z, hz, rz⟩ := decode_box hp hq (hit.mono fun hi => hi.1)
  refine ⟨z, ?_, rz⟩
  have r := link (h.fine.sheet_band (h.fine.cut_sheet hz)) rz
  have l := (r.sub hq).size.le sc.reads.abs (hit.mono fun hi => hi.2)
  have close := high_size_bound sc.high l
  obtain ⟨w, _, cw, d⟩ := h.return hz le_rfl unit close.sub_symm
  by_contra ne
  exact miss ⟨w, strict_near h.fine (stamp_core h.fine ne) d, cw⟩

end Search

variable [Zoom] {p s : K} {c : Course K} {P S : Hy ℝ} {R : Hy (Course ℝ)}
variable {τ : Hy ℝ} {ξ : K} {e : Bool}

attribute [local zread] decimal_read rise_read sqrt_read flip_read low_read

/-! ## Address lookup -/

section State
open Search

theorem stamp_reads (hp : Reads p P) (np : p ≠ 0)
    {z : Param K} {Z : Hy (Param ℝ)} (rz : Reads z Z) :
    Reads (stamp p z) (formula P (Z.1 1) Z.2) := by
  unfold stamp formula
  dsimp only
  zread [hp, rz]
  exact np

variable {x : Pt K}

theorem dial_zero (h : Plumb p s c)
    (none : ¬ ∃ z, Strict p z ∧ c.place s e z = x) :
    dial p s e c x = 0 := by
  by_contra ne
  obtain ⟨z, hz, eq⟩ := dial_find h.fine ne
  exact none ⟨z, strict h.fine hz, eq⟩

variable [Theory] {X : Hy (Pt ℝ)}

theorem frame_reads (hs : Reads s S) (ns : s ≠ 0)
    (hx : Reads x X) (nx : srad x ≠ 0) :
    Reads (frame s e x) (frameRaw S e X) := by
  have f := flip_read e hx
  have r := model_srad trivial hx
  exact (f.apply 0).pair (((r.inv nx).smul f.ksp).pair ((r.sub (.ofNat 3)).div hs ns))

variable [GenericTheory]

theorem dial_state_reads (h : Plumb p s c) (link : c.Link p R)
    (sc : ScaleOK ξ τ) (hp : Reads p P)
    (nx : srad x ≠ 0)
    {Q : Hy (State ℝ)} (hq : Reads (frame s e x) Q) :
    Reads (dial p s e c x) (stateDial τ P R Q) := by
  classical
  by_cases ideal : ∃ z, Strict p z ∧ c z = frame s e x
  · obtain ⟨u, hu, cu⟩ := ideal
    obtain ⟨hit, z, hz, cz, rz⟩ := found h link sc hp hq hu cu
    have px : c.place s e z = x := by
      unfold Course.place
      rw [cz, frame_left h.sc.1.ne' nx]
    have l := dial_lookup h (h.fine.cut_sheet hz) e
    rw [px] at l
    rw [l]
    refine (stamp_reads hp h.fine.pos.ne' rz).congr ?_
    filter_upwards [hit] with i hi
    rw [stateDial, ite_eq_left hi]
  · rw [dial_zero h (by
      rintro ⟨z, hz, px⟩
      refine ideal ⟨z, hz, ?_⟩
      rw [← px]
      exact (h.frame_place (h.fine.cut_sheet hz.cut) e).symm)]
    by_cases hit : Ev (Hit τ P R Q)
    · obtain ⟨z, l, rz⟩ := silent h link sc hp hq (spherical_frame nx s e) ideal hit
      rw [← l]
      refine (stamp_reads hp h.fine.pos.ne' rz).congr ?_
      filter_upwards [hit] with i hi
      rw [stateDial, ite_eq_left hi]
    · refine Reads.zero.congr ?_
      filter_upwards [ev_not.mpr hit] with i hi
      rw [stateDial, ite_eq_right hi]

theorem dial_model (h : Plumb p s c) (link : c.Link p R)
    (sc : ScaleOK ξ τ) (hp : Reads p P) (hs : Reads s S) :
    Models (dial p s e c) (rawDial τ P S e R) := by
  intro x _ X hx
  have r := model_srad trivial hx
  by_cases g : Ev (1 ≤ Ax.srad X)
  · have nx := (lt_of_lt_of_le zero_lt_one (Reads.one.le r g)).ne'
    refine (dial_state_reads h link sc hp nx (frame_reads hs h.sc.1.ne' hx nx)).congr ?_
    filter_upwards [g] with i hi
    rw [rawDial, ite_eq_left hi]
  · have g' := ev_not.mpr g
    have small := r.le Reads.one (g'.mono fun hi => le_of_not_ge hi)
    have none : ¬ ∃ z, Strict p z ∧ c.place s e z = x := by
      rintro ⟨z, hz, px⟩
      have hr := (h.radius_place (h.fine.cut_sheet hz.cut) e).1
      rw [px] at hr
      karith [hr, small]
    rw [dial_zero h none]
    refine Reads.zero.congr ?_
    filter_upwards [g'] with i hi
    rw [rawDial, ite_eq_right hi]

end State

section Lookup

theorem link_slice {C : K → Course K}
    (l : LiftsOn (Function.uncurry C) {q | q.2 ∈ band p})
    {v : K} {V : Hy ℝ} (rv : Reads v V) :
    (C v).Link p (fun Z => l.model (V, Z)) := by
  intro z hz Z rz
  exact l.models hz (rv.pair rz)

variable [GenericTheory] [ArcTheory] [ElemTheory] [Theory]

theorem pose (h : Plumb p s c) {z} (hz : z ∈ sheet p) :
    Pose printer p s e c z where
  lens := lens h.sc (h.radius_place hz e) e
  frame_eq := h.frame_place hz _
  hol := h.hol_place hz _
  dif := h.dif_place hz _
  moving := h.moving hz _
  motion d := by
    obtain ⟨w, _, eq, l⟩ := h.motion hz d
    exact ⟨w, eq, l⟩
  lookup := dial_lookup h hz _
  signal := by
    show (dial p s e c _).1 ≠ 0 → (dial p s e c _).2 = _
    rw [dial_lookup h hz e]
    exact stamp_used
  full g := (dial_lookup h hz e).trans (stamp_full h.fine g (by rw [sub_self]; exact High.zero))
  dif_full g := dial_dif h g e

theorem span (h : Plumb p s c) (e : Bool) : Span printer p s e c where
  pose hz := pose h hz
  bound _ := dial_bound
  find g := dial_find h.fine g
  lifts :=
    (dial_model h h.lifts.models
      (Search.scaleOK zero_lt_one (.mon 1) (.mon 1)) (.rep p) (.rep s)).lifts
  hol := dial_hol h e
  width hT ha l hw := dial_width_fixed h hT ha l hw e
  link g hp hs hr he hd := dial_model h g (Search.scaleOK hd hr he) hp hs

theorem sweep {C : K → Course K} (h : ∀ v, Plumb p s (C v)) (e : Bool) :
    Sweep printer p s e C where
  decoder hz hT hw := decoder h hz hT hw e
  wet hz hT hw := dial_wet h hz hT hw e
  lifts l := by
    refine ⟨fun X => rawDial (stepR 1) (rep p) (rep s) e (fun z => l.model (X.1, z)) X.2, ?_⟩
    intro x _ X rx
    exact dial_model (h x.1) (link_slice l rx.fst)
      (Search.scaleOK zero_lt_one (.mon 1) (.mon 1)) (.rep p) (.rep s) trivial rx.snd
  width hT ha lo hw := dial_width h hT ha lo
    (fun v z hz => hw v z ((h v).fine.core_sheet hz)) e

end Lookup

/-! ## Trench readout -/

section Algebra

variable {b : Pt K} {B : Hy (Pt ℝ)}
variable {v : V2 K} {V : Hy (V2 ℝ)}

theorem axis_reads : Reads (axis : Fin 4 → Param K) axis := by
  unfold axis
  zread

@[local zread]
theorem y_reads (hb : Reads b B) : Reads (y b) (y B) := by
  unfold y
  zread [hb]

@[local zread]
theorem sec_reads (hp : Reads p P) (hv : Reads v V) :
    Reads (sec p v) (sec P V) := by
  unfold sec dotProduct
  zread [hp, hv]

theorem level_reads (hp : Reads p P) (hb : Reads b B) :
    Reads (level p b) (level P B) := by
  unfold level rp
  zread [hp, hb]
  exact (sec_pos ..).ne'

@[local zread]
theorem cofactor_reads {x u : Pt K} {X U : Hy (Pt ℝ)}
    (hb : Reads b B) (hx : Reads x X) (hu : Reads u U) :
    Reads (cofactor b x u) (cofactor B X U) := by
  unfold cofactor minor
  zread [hb, hx, hu]

theorem express_reads (fine : Fine p) (hp : Reads p P) (hv : Reads v V)
    {q : State K} {Q : Hy (State ℝ)} (hq : Reads q Q) :
    Reads (express p v q) (express P V Q) := by
  unfold express put
  zread [hp, hv, hq]
  · exact fine.height_pos.ne'
  · exact fine.pos.ne'

theorem feed_reads (fine : Fine p) (hp : Reads p P) (hv : Reads v V)
    {k : K} {K' : Hy ℝ} (hk : Reads k K')
    {d x t : State K} {D X T : Hy (State ℝ)}
    (hd : Reads d D) (hx : Reads x X) (ht : Reads t T)
    (pos : gloss.norm (aim p v d) ≠ 0)
    (w : Copy) :
    Reads (feed p w v k d x t) (feed P w V K' D X T) := by
  unfold feed normal across heading dotProduct
  dsimp only
  zread [hp, hk, express_reads fine hp hv hd,
    express_reads fine hp hv hx, express_reads fine hp hv ht]
  · exact fine.pos.ne'
  · exact pos

end Algebra

variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem flare_model (h : Deep p s c) (link : c.Link p R)
    {d : ℝ} (hd : 0 < d)
    (width : ∀ z ∈ sheet p, Hol c (disc d z))
    (rt : Reads ξ τ) (ex : ExactPrice d ξ)
    (hp : Reads p P) (w : Copy) :
    ModelsOn (flare p w c) (rawFlare τ P w R) yard := by
  intro b hb B rb
  obtain ⟨u, hu, cu⟩ := h.enter hb
  obtain ⟨-, z, hz, cz, rz⟩ := Search.found h.toPlumb link (Search.scaleOK hd rt ex)
    hp (level_reads hp rb) (Search.strict h.fine (h.fine.inset_core hu)) cu
  have hs := h.fine.cut_sheet hz
  have m : Meets p c b z := ⟨hs, cz⟩
  have loc : ModelsOn c R (disc d z) :=
    ModelsOn.mono link fun _ bg => h.fine.sheet_disc hs (bg.mono hd.le)
  rw [flare_meet h.toPlumb m]
  exact feed_reads h.fine hp (y_reads rb) (rz.fst.apply 1)
    (loc.render_difZ (width _ hs) rt ex hd le_rfl rz (Reads.zero.pair Reads.one))
    (loc.render_difZ (width _ hs) rt ex hd le_rfl rz (axis_reads.apply 0))
    (loc.render_difZ (width _ hs) rt ex hd le_rfl rz (axis_reads.apply 2))
    (len_exact (h.len hb m)).ne_zero w

theorem flare_lifts_joint {C : K → Course K}
    (h : ∀ v, Deep p s (C v))
    {T : ℝ} (width : ∀ v, ∀ z ∈ sheet p, Hol (C v) (disc T z))
    (l : LiftsOn (Function.uncurry C) {q | q.2 ∈ band p})
    (w : Copy) :
    LiftsOn (fun x : K × Pt K => flare p w (C x.1) x.2) {x | x.2 ∈ yard} := by
  let d := max 1 T
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨fun X => rawFlare (stepR d) (rep p) w (fun Z => l.model (X.1, Z)) X.2, ?_⟩
  intro x hx X rx
  exact flare_model (h x.1) (link_slice l rx.fst) hd
    (fun z hz => (width _ z hz).mono fun _ t => t.mono (le_max_right ..))
    (.mon d) (.mon d) (.rep p) w hx rx.snd

theorem flare_lifts (h : Deep p s c) (w : Copy) : LiftsOn (flare p w c) yard := by
  obtain ⟨T, t⟩ := h.toPlumb.temper
  let d := max 1 T
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  exact (flare_model h h.toPlumb.lifts.models hd
    (fun z hz => (t _ (h.fine.sheet_band hz)).mono fun _ k => k.mono (le_max_right ..))
    (.mon d) (.mon d) (.rep p) w).lifts

end
end

noncomputable section

open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ AxK Pole Set
open Course (sheet)

variable [Zoom]

/-- Coarse bounds we'll need only at poses. -/
public structure Durable (p s : K) (w : Copy) (c : Course K) : Prop extends Deep p s c where
  cols {b z} : b ∈ belt → Meets p c b z →
    size (c.speed z) ≤ 10 ∧
    size (difZ c z (axis 0)) ≤ 10 ∧
    size (difZ c z (axis 2)) ≤ 10
  small {b} : b ∈ belt → size (flare p w c b) ≤ p⁻¹
  dif {b} : b ∈ belt → ∀ v, size v ≤ 1 → size (difZ (flare p w c) b v) ≤ p⁻¹

/-! ## Two-point bounds for the explicit readout -/

structure Twin (r a b M : K) : Prop where
  rate : 0 ≤ r
  lhs : |a| ≤ M
  rhs : |b| ≤ M
  gap : |a - b| ≤ M * r

namespace Twin

variable {r a b c d M N : K}

theorem nn (h : Twin r a b M) : 0 ≤ M := (abs_nonneg a).trans h.lhs

theorem mono (h : Twin r a b M) (k : M ≤ N) : Twin r a b N :=
  ⟨h.rate, h.lhs.trans k, h.rhs.trans k, h.gap.trans (mul_le_mul_of_nonneg_right k h.rate)⟩

theorem const (hr : 0 ≤ r) (h : |a| ≤ M) : Twin r a a M :=
  ⟨hr, h, h, by simpa using mul_nonneg ((abs_nonneg a).trans h) hr⟩

theorem add (h : Twin r a b M) (k : Twin r c d N) : Twin r (a + c) (b + d) (M + N) := by
  refine ⟨h.rate,
    (abs_add_le ..).trans (add_le_add h.lhs k.lhs),
    (abs_add_le ..).trans (add_le_add h.rhs k.rhs), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add h.gap k.gap)

theorem neg (h : Twin r a b M) : Twin r (-a) (-b) M :=
  ⟨h.rate, by simpa using h.lhs, by simpa using h.rhs,
    by rw [neg_sub_neg, abs_sub_comm]; exact h.gap⟩

theorem sub (h : Twin r a b M) (k : Twin r c d N) : Twin r (a - c) (b - d) (M + N) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Twin r a b M) (k : Twin r c d N) :
    Twin r (a * c) (b * d) (2 * (M * N)) := by
  have t := le_add_of_nonneg_right (a := M * N) (mul_nonneg h.nn k.nn)
  rw [← two_mul] at t
  refine ⟨h.rate, ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.lhs k.lhs (abs_nonneg _) h.nn).trans t
  · rw [abs_mul]
    exact (mul_le_mul h.rhs k.rhs (abs_nonneg _) h.nn).trans t
  · rw [show a * c - b * d = (a - b) * c + b * (c - d) by karith]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul h.gap k.lhs (abs_nonneg _) (mul_nonneg h.nn h.rate))
      (mul_le_mul h.rhs k.gap (abs_nonneg _) h.nn)).trans (by karith)

theorem root (h : Twin r (a * a) (b * b) M)
    (la : a ∈ Icc 0.9 2) (lb : b ∈ Icc 0.9 2) (m : 2 ≤ M) :
    Twin r a b M := by
  refine ⟨h.rate, abs_le.mpr ⟨by karith [la.1, m], la.2.trans m⟩,
    abs_le.mpr ⟨by karith [lb.1, m], lb.2.trans m⟩, ?_⟩
  have s : 1 ≤ |a + b| := by karith [le_abs_self (a + b), la.1, lb.1]
  apply (le_mul_of_one_le_left (abs_nonneg _) s).trans
  rw [← abs_mul, show (a + b) * (a - b) = a * a - b * b by karith]
  exact h.gap

theorem recip (h : Twin r a b M)
    (la : 0.9 ≤ a) (lb : 0.9 ≤ b) (m : 2 ≤ M) :
    Twin r (a⁻¹) (b⁻¹) (2 * M) := by
  have pa : 0 < a := by karith [la]
  have pb : 0 < b := by karith [lb]
  refine ⟨h.rate, ?_, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr pa), inv_le_iff_one_le_mul₀ pa]
    karith [la * m, la, m]
  · rw [abs_of_pos (inv_pos.mpr pb), inv_le_iff_one_le_mul₀ pb]
    karith [lb * m, lb, m]
  · rw [inv_sub_inv pa.ne' pb.ne', abs_div, abs_of_pos (mul_pos pa pb),
      div_le_iff₀ (mul_pos pa pb), abs_sub_comm]
    have t : 0.5 ≤ a * b := by karith [la * lb, la, lb]
    karith [h.gap, (mul_nonneg h.nn h.rate) * t]

end Twin

def fee (p : K) := (p ^ 2)⁻¹

variable {p r : K}

theorem fee_ge (hp : Fine p) : 1 ≤ fee p :=
  (one_le_inv₀ (hp.pow_pos _)).mpr ((hp.tiny_pow (by decide)).trans hp.one)

theorem ip_fee (hp : Fine p) : |p⁻¹| ≤ fee p := by
  rw [abs_of_pos (inv_pos.mpr hp.pos)]
  exact inv_anti₀ (hp.pow_pos _) (hp.tiny_pow (by decide))

theorem ih_fee (hp : Fine p) : |(height p)⁻¹| ≤ fee p := by
  rw [abs_of_pos (inv_pos.mpr hp.height_pos)]
  exact inv_anti₀ (hp.pow_pos _) hp.sq_height

abbrev nearVec {n : ℕ} (r : K) (v v' : Fin n → K) (M : K) :=
  ∀ i, Twin r (v i) (v' i) M

theorem norm_twin {v v' : V2 K} {M : K}
    (h : nearVec r v v' M)
    (a : gloss.norm v ∈ Icc 0.9 2)
    (b : gloss.norm v' ∈ Icc 0.9 2)
    (m : 1 ≤ M) :
    Twin r (gloss.norm v) (gloss.norm v') (4 * M ^ 2) := by
  apply Twin.root _ a b (by karith [m, m * m])
  rw [← sq, norm_sq, ← sq, norm_sq]
  rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  exact (((h 0).mul (h 0)).add ((h 1).mul (h 1))).mono (by karith)

theorem minor_twin {t t' x x' u u' : Pt K} {M : K}
    (a : nearVec r t t' M) (b : nearVec r x x' M) (c : nearVec r u u' M)
    (i j k) :
    Twin r (minor i j k t x u) (minor i j k t' x' u') (24 * M ^ 3) :=
  have g (i j k) := (a i).mul (((b j).mul (c k)).sub ((b k).mul (c j)))
  (((g i j k).add (g j k i)).add (g k i j)).mono (by karith)

theorem cofactor_twin {t t' x x' u u' : Pt K} {M : K}
    (a : nearVec r t t' M) (b : nearVec r x x' M) (c : nearVec r u u' M) :
    nearVec r (cofactor t x u) (cofactor t' x' u') (24 * M ^ 3) := by
  intro i
  fin_cases i
  · exact minor_twin a b c 1 2 3
  · exact (minor_twin a b c 0 2 3).neg
  · exact minor_twin a b c 0 1 3
  · exact (minor_twin a b c 0 1 2).neg

section

variable [GenericTheory]

theorem near_in {n : ℕ} {x x' : Fin n → K} {M : K}
    (a : size x ≤ M) (b : size x' ≤ M) (d : size (x - x') ≤ r) (m : 1 ≤ M) :
    nearVec r x x' M :=
  have o := (size_nonneg _).trans d
  fun i => ⟨o, (abs_apply_le_size x i).trans a, (abs_apply_le_size x' i).trans b,
    ((abs_apply_le_size (x - x') i).trans d).trans (le_mul_of_one_le_left o m)⟩

variable {b b' : Pt K} (hp : Fine p)
variable (hb : b ∈ belt) (hb' : b' ∈ belt) (dy : size (y b - y b') ≤ r)

include hb hb' dy

theorem near_y_one : nearVec r (y b) (y b') 1 :=
  near_in (yard_y (belt_yard hb)) (yard_y (belt_yard hb')) dy le_rfl

include hp

theorem sec_twin :
    Twin r (sec p (y b)) (sec p (y b')) 17 := by
  have yi := near_y_one hb hb' dy
  have n := (yi 0).rate
  apply Twin.root _
    ⟨(show (0.9 : K) ≤ 1 by karith).trans (sec_ge ..), yard_sec hp (belt_yard hb)⟩
    ⟨(show (0.9 : K) ≤ 1 by karith).trans (sec_ge ..), yard_sec hp (belt_yard hb')⟩
    (by karith)
  rw [← sq, sec_sq, ← sq, sec_sq]
  rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  have py i := (Twin.const n ((abs_of_pos hp.pos).le.trans hp.one)).mul (yi i)
  exact ((Twin.const n (abs_one (α := K)).le).add
    (((py 0).mul (py 0)).add ((py 1).mul (py 1)))).mono (by karith)

structure Bound (r : K) (x x' : State K) : Prop where
  left : size x ≤ 10
  right : size x' ≤ 10
  error : size (x - x') ≤ r

theorem express_twin {x x'} (B : Bound r x x') :
    nearVec r (express p (y b) x) (express p (y b') x') (4000 * fee p) := by
  have yi := near_y_one hb hb' dy
  have n := (yi 0).rate
  obtain ⟨l, ri, e⟩ := B
  rw [size_prod, size_k, size_prod, size_k, max_le_iff, max_le_iff] at l ri e
  have t : Twin r x.1 x'.1 10 :=
    ⟨n, l.1, ri.1, e.1.trans (by karith [n])⟩
  have z : Twin r x.2.2 x'.2.2 10 :=
    ⟨n, l.2.2, ri.2.2, e.2.2.trans (by karith [n])⟩
  have a : nearVec r x.2.1 x'.2.1 10 :=
    near_in l.2.1 ri.2.1 e.2.1 (by karith)
  have m := (a 2).mul (Twin.const n ((abs_of_pos hp.pos).le.trans hp.one))
  have u := (sec_twin hp hb hb' dy).mul (Twin.const n (ip_fee hp))
  have g (i : Fin 3) (j : Fin 2) :=
    (u.mul ((a i).sub (m.mul (yi j)))).mono
      (N := 4000 * fee p) (by karith [fee_ge hp])
  unfold express
  simp only [div_eq_mul_inv]
  intro i
  fin_cases i
  · exact t.mono (by karith [fee_ge hp])
  · exact (z.mul (Twin.const n (ih_fee hp))).mono (by karith [fee_ge hp])
  · exact g 0 0
  · exact g 1 1

theorem normal_twin {V V' P P' T T'}
    (v : Bound r V V') (pa : Bound r P P') (t : Bound r T T') :
    nearVec r (normal p (y b) V P T) (normal p (y b') V' P' T')
      (24 * (4000 * fee p) ^ 3) := by
  refine cofactor_twin (express_twin hp hb hb' dy t) ?_ (express_twin hp hb hb' dy pa)
  intro i
  have a := express_twin hp hb hb' dy v i
  have f : |10000 * height p| ≤ 0.5 := by
    rw [abs_of_pos (mul_pos (by norm_num) hp.height_pos)]
    karith [hp.height_le, hp.small]
  exact ((Twin.const a.rate f).mul a).mono (by karith)

theorem aim_twin {V V'} (v : Bound r V V') :
    nearVec r (aim p (y b) V) (aim p (y b') V') (4000 * fee p) := by
  have k : |p| ≤ 0.5 := by rw [abs_of_pos hp.pos]; karith [hp.small]
  have u i :=
    let a := express_twin hp hb hb' dy v i
    ((Twin.const a.rate k).mul a).mono (N := 4000 * fee p) (by karith)
  intro i
  fin_cases i
  exact u 2
  exact u 3

theorem heading_twin {V V'} (v : Bound r V V')
    (a : gloss.norm (aim p (y b) V) ∈ Icc 0.9 1.1)
    (a' : gloss.norm (aim p (y b') V') ∈ Icc 0.9 1.1) :
    nearVec r (heading p (y b) V) (heading p (y b') V') (24 * (4000 * fee p) ^ 3) := by
  have u := aim_twin hp hb hb' dy v
  have l : (1.1 : K) ≤ 2 := by karith
  have m : 1 ≤ 4000 * fee p := by karith [fee_ge hp]
  have w := (norm_twin u ⟨a.1, a.2.trans l⟩ ⟨a'.1, a'.2.trans l⟩ m).recip
    a.1 a'.1 (by karith [m, m * m])
  exact fun i => (w.mul (u i)).mono
    (by karith [pow_nonneg ((zero_le_one.trans m)) 3])

end

section

variable [GenericTheory] [ArcTheory]
variable {s : K} {w : Copy} {c c' : Course K}
variable {b b' : Pt K} {z z' : Param K}

abbrev charge (p : K) := 24 * (4000 * fee p) ^ 3

omit [GenericTheory] [ArcTheory] in
theorem fee_charge (hp : Fine p) : fee p ≤ charge p := by
  have m := fee_ge hp
  unfold charge
  karith [m, m * m, m * m * m]

theorem pose_compare (h : Durable p s w c) (h' : Durable p s w c')
    (hb : b ∈ belt) (hb' : b' ∈ belt)
    (m : Meets p c b z) (m' : Meets p c' b' z')
    (dy : size (y b - y b') ≤ r)
    (da : |z.1 1 - z'.1 1| ≤ r)
    (dv : size (c.speed z - c'.speed z') ≤ r)
    (dt : size (difZ c z (axis 2) - difZ c' z' (axis 2)) ≤ r)
    (dp : size (difZ c z (axis 0) - difZ c' z' (axis 0)) ≤ r) :
    size (flare p w c b - flare p w c' b') ≤ charge p * r := by
  have k := h.cols hb m
  have k' := h'.cols hb' m'
  have v : Bound r _ _ := ⟨k.1, k'.1, dv⟩
  have f := normal_twin h.fine hb hb' dy v ⟨k.2.1, k'.2.1, dp⟩ ⟨k.2.2, k'.2.2, dt⟩
  have i := heading_twin h.fine hb hb' dy v
    (h.len (belt_yard hb) m) (h'.len (belt_yard hb') m')
  have o := (f 0).nn
  have n := mul_nonneg o (f 0).rate
  rw [flare_meet h.toPlumb m, flare_meet h'.toPlumb m',
    size_prod, size_k, size_prod, max_le_iff, max_le_iff]
  refine ⟨?_, size_vector_le n (fun j => (f j).gap), size_vector_le n (fun j => (i j).gap)⟩
  change |(z.1 1 - low p w) / p - (z'.1 1 - low p w) / p| ≤ _
  rw [← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv, mul_comm, abs_mul]
  exact mul_le_mul ((ip_fee h.fine).trans (fee_charge h.fine)) da (abs_nonneg _) o

end

-- Pack the losses from correcting a label, evaluating and comparing.

theorem suffix_bound (hp : Fine p) {δ : K} (nn : 0 ≤ δ) :
    charge p * (2 * fee p * δ) + charge p * (fee p * δ) ≤ δ / p ^ 30 := by
  rw [show _ + _ = 3 * charge p * fee p * δ by karith,
    le_div_iff₀ (hp.pow_pos _)]
  have eq : fee p ^ 4 * p ^ 8 = 1 := by
    rw [fee, inv_pow, ← pow_mul]
    exact inv_mul_cancel₀ (hp.pow_pos _).ne'
  have t : 3 * charge p * fee p * p ^ 30 ≤ 1 := by
    unfold charge
    karith [eq * (p ^ 22), hp.tiny_pow (n := 22) (by decide), hp.small]
  karith [t * nn]

/-! ## Drift -/

namespace Durable

variable [GenericTheory] [ArcTheory] [ElemTheory]
variable [IntegrationTheory] [TransferTheory] [FilterTheory]
variable {s : K} {e : Bool} {w : Copy} {c c' : Course K}
variable {b b' : Pt K} {z z' : Param K}

theorem lipschitz (h : Durable p s w c) (hb : b ∈ trench)
    (d : size (b' - b) ≤ 0.001) :
    size (flare p w c b' - flare p w c b) ≤ p⁻¹ * size (b' - b) := by
  have l := (ball_solid b 0.001).lip
    ((flare_lifts h.toDeep w).mono fun _ t => belt_yard (trench_near hb t))
    (fun _ t => flare_hol h.toDeep (trench_near hb t) w)
    (fun _ t => h.dif (trench_near hb t))
  have dc : size (b - b) ≤ 0.001 := by rw [sub_self, size_zero]; karith
  exact l _ d _ dc

theorem compare (h : Durable p s w c) (h' : Durable p s w c')
    (hb : b ∈ trench) (hb' : b' ∈ trench)
    (m : Meets p c b z) (hz' : z' ∈ sheet p)
    {δ : K} (hd : δ ≤ p ^ 30)
    (dy : size (y b - y b') ≤ δ)
    (da : |z.1 1 - z'.1 1| ≤ δ)
    (dq : size (c' z' - level p b') ≤ δ)
    (dv : size (c.speed z - c'.speed z') ≤ δ)
    (dt : size (difZ c z (axis 2) - difZ c' z' (axis 2)) ≤ δ)
    (dp : size (difZ c z (axis 0) - difZ c' z' (axis 0)) ≤ δ) :
    size (flare p w c b - flare p w c' b') ≤ δ / p ^ 30 := by
  have hp := h.fine
  have nd := (size_nonneg _).trans dq
  have dsmall : δ ≤ 0.1 :=
    hd.trans ((hp.tiny_pow (by decide)).trans (by karith [hp.small]))
  let k := dock p (c' z')
  obtain ⟨up, close⟩ := dock_motion hp (trench_yard hb') dsmall dq
  have near : size (k - b') ≤ 0.001 := by
    refine close.trans ?_
    rw [div_le_iff₀ (hp.pow_pos _)]
    have u : p ^ 28 ≤ 0.001 := (hp.tiny_pow (by decide)).trans (by karith [hp.small])
    karith [hd, u * hp.pow_pos 2]
  have ck : size (k - b') ≤ fee p * δ := close.trans_eq (div_eq_inv_mul ..)
  have mk : Meets p c' k z' :=
    ⟨hz', (level_dock hp.pos (h'.toPlumb.spherical (hp.sheet_band hz')) up).symm⟩
  have t := le_mul_of_one_le_left nd (fee_ge hp)
  have u : δ ≤ 2 * fee p * δ := by karith [t, nd]
  have yk : size (y b - y k) ≤ 2 * fee p * δ := by
    have l : size (y k - y b') ≤ size (k - b') := by
      rw [← y_sub]
      exact y_le _
    rw [← sub_sub_sub_cancel_right (y b) (y k) (y b')]
    exact (size_sub_le ..).trans (by karith [dy, t, l, ck])
  have v := pose_compare h h' (trench_belt hb) (trench_near hb' near) m mk yk
    (da.trans u) (dv.trans u) (dt.trans u) (dp.trans u)
  have fc := fee_charge hp
  rw [← sub_add_sub_cancel (flare p w c b) (flare p w c' k) (flare p w c' b')]
  exact (size_add_le ..).trans ((add_le_add v ((h'.lipschitz hb' near).trans
    (mul_le_mul ((le_abs_self _).trans ((ip_fee hp).trans fc)) ck (size_nonneg _)
      ((zero_le_one.trans (fee_ge hp)).trans fc)))).trans (suffix_bound hp nd))

abbrev costVec (c c' : Course K) (z : Param K) :=
  (c z - c' z, c.speed z - c'.speed z,
    difZ c z (axis 2) - difZ c' z (axis 2),
    difZ c z (axis 0) - difZ c' z (axis 0))

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem cost_le {δ : K} :
    size (costVec c c' z) ≤ δ ↔
      size (c z - c' z) ≤ δ ∧
      size (c.speed z - c'.speed z) ≤ δ ∧
      size (difZ c z (axis 2) - difZ c' z (axis 2)) ≤ δ ∧
      size (difZ c z (axis 0) - difZ c' z (axis 0)) ≤ δ := by
  let x := costVec c c' z
  rw [size_prod, max_le_iff, size_prod x.2, max_le_iff, size_prod x.2.2, max_le_iff]

theorem compare_vec (h : Durable p s w c) (h' : Durable p s w c')
    (hb : b ∈ trench) (m : Meets p c b z)
    {δ : K} (hd : δ ≤ p ^ 30) (d : size (costVec c c' z) ≤ δ) :
    size (flare p w c b - flare p w c' b) ≤ δ / p ^ 30 := by
  have dn := (size_nonneg _).trans d
  rw [cost_le] at d
  refine h.compare h' hb hb m m.1 hd ?_ ?_ ?_ d.2.1 d.2.2.1 d.2.2.2
  · simpa only [sub_self, size_zero] using dn
  · simpa using dn
  · rw [← m.2, size_sub_rev]
    exact d.1

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem size_axis (i : Fin 4) : size (axis (A := K) i) ≤ 1 := by
  rw [size_prod, max_le_iff, size_k]
  constructor
  · refine size_vector_le zero_le_one fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [axis]
  · fin_cases i <;> simp [axis]

theorem pose_high (h : Durable p s w c) (h' : Durable p s w c')
    (hb : b ∈ trench) (m : Meets p c b z)
    {T : ℝ} (t : 0 ≤ T) (a : High T (c z - c' z))
    (d : ∀ u, size u ≤ 1 → High T (difZ c z u - difZ c' z u)) :
    High T (flare p w c b - flare p w c' b) := by
  have g : High T (costVec c c' z) :=
    a.pair ((d _ (size_axis 3)).pair ((d _ (size_axis 2)).pair (d _ (size_axis 0))))
  exact h.fine.inverse_high g (h.compare_vec h' hb m
    (h.fine.high_size_le (g.mono t) 30) le_rfl)

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]
    [FilterTheory] in
theorem located (h : Durable p s w c) (hb : b ∈ trench) : ∃ z, Meets p c b z := by
  obtain ⟨z, hz, cz⟩ := h.enter (trench_yard hb)
  exact ⟨z, h.fine.inset_sheet hz, cz⟩

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem limited (h : Durable p s w c) (hb : b ∈ trench) :
    Price 0 (flare p w c b) :=
  h.fine.inverse_price (n := 1) (Price.one : Price 0 (1 : K)) (by
    simpa only [size_k, abs_one, pow_one, one_div] using h.small (trench_belt hb))

public theorem drift [Theory] (h : Durable p s w c) (h' : Durable p s w c') :
    Drift printer p s e w c c' where
  via hb hb' hz hz' m d y a q v :=
    h.compare h' hb hb' ⟨hz, (h.toPlumb.inlet_iff hz (trench_yard hb)).mp m⟩ hz' d y a q
      (v _ (size_axis 3)) (v _ (size_axis 2)) (v _ (size_axis 0))
  dist hb d k := by
    obtain ⟨z, m⟩ := h.located hb
    have hz := h.fine.sheet_band m.1
    exact h.compare_vec h' hb m d (cost_le.mpr ⟨k.pos _ hz, k.var _ _ hz (size_axis 3),
      k.var _ _ hz (size_axis 2), k.var _ _ hz (size_axis 0)⟩)
  close {b T} hb k := by
    change Price T (flare p w c b - flare p w c' b)
    rcases le_or_gt T 0 with t | t
    · exact ((h.limited hb).sub (h'.limited hb)).mono t
    obtain ⟨z, m⟩ := h.located hb
    have hz := h.fine.sheet_band m.1
    have d (i) := k.var _ _ hz (size_axis i)
    have g : Price T (costVec c c' z) :=
      (k.pos _ hz).pair ((d 3).pair ((d 2).pair (d 0)))
    exact h.fine.inverse_price g
      (h.compare_vec h' hb m (h.fine.high_size_le (g.high t) 30) le_rfl)

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]
    [FilterTheory] in
public theorem meets_inset (h : Deep p s c) (hb : b ∈ yard)
    (m : Meets p c b z) : z ∈ inset p := by
  obtain ⟨u, hu, cu⟩ := h.enter hb
  have d := h.sound.inj false (h.fine.inset_sheet hu) m.1 (by
    unfold Course.place
    rw [cu, m.2])
  unfold inset
  change z.1 1 ∈ _ ∧ |z.2| ≤ _
  rw [(deck d).1, (deck d).2]
  exact hu

public theorem active [Theory] {C : K → Course K}
    (h : ∀ v, Durable p s w (C v)) :
    Current printer p s e w C where
  lifts a l :=
    (flare_lifts_joint (fun v => (h v).toDeep) a l w).mono fun _ m => trench_yard m
  wet {b v z T} hb hz i t a := by
    have cz := ((h v).toPlumb.inlet_iff hz (trench_yard hb)).mp i
    have hi := meets_inset (h v).toDeep (trench_yard hb) ⟨hz, cz⟩
    exact wet_flare (fun v => (h v).toDeep) (trench_belt hb)
      ((h v).fine.inset_core hi) cz t a w
  motion {b v z T} hb hz i t {v' b'} db q g := by
    have cz := ((h v).toPlumb.inlet_iff hz (trench_yard hb)).mp i
    have a := ((h v).pose_high (h v') hb ⟨hz, cz⟩ t q.sub_symm
      (fun u du => (g u du).sub_symm)).sub_symm
    change High T (flare p w (C v') b' - flare p w (C v) b)
    have hp := (h v').fine
    rw [← sub_add_sub_cancel _ (flare p w (C v') b)]
    apply High.add _ a
    refine hp.inverse_high (n := 1) db ?_
    rw [pow_one, div_eq_inv_mul]
    apply (h v').lipschitz hb
    exact (hp.high_size_le (db.mono t) 1).trans (by karith [hp.small])

end Durable

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
