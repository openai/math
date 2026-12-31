module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# From fast raw data to phase and amplitude

Keep a leading TT term in the amplitude, modulated by
the incoming signal. This term changes with the slow profile; in
the gauge used here this matters even for the leading coefficient
of the aligned amplitude.
The remainder is supplied directly in the raw data.
We work in the fixed reference chart and compose with the inverse
chart change `Z` at the end.

* `Board.carrierFilm`: amplitude in reference coordinates
* `Board.reveal`: Eulerian output
* `Board.dCarrierFilm`, `Board.dReveal`: first variations
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Ray
open scoped ContDiff Real
open scoped SmoothBranching.FastInstances

set_option genInjectivity false
set_option genSizeOf false

open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace Board

variable {θ : Turf} (B : Board θ)

abbrev Signal := Fin B.count → Label × ℝ → V 2

/-- Address of a point in an incoming lane:
fleet index, period number and label. -/
def Address (x : Sp) (q : Fin B.count × ℤ × Label) : Prop :=
  B.fleet.Echo q.1 q.2.1 .back q.2.2 x

open Classical in
/-- Extend signal by TT transport, before lifting to all components.
Include a cutoff. -/
def chimeIn (P : B.Signal) (w : Pad) : V 2 :=
  if h : ∃ q, B.Address w.1 q then
    let q := h.choose
    B.lamp w.1 •
      (B.tag.r.msg (w.1 0 - q.2.1 * B.P) *ᵥ P q.1 (q.2.2, w.2))
  else 0

def leading (J : ℝ → Mat 10 2) : B.Signal →ₗ[ℝ] Carrier where
  toFun P w := J (w.1 0) *ᵥ B.chimeIn P w
  map_add' P Q := by
    funext w
    simp only [Pi.add_apply, chimeIn]
    split
    · simp only [Matrix.mulVec_add, smul_add]
    · simp
  map_smul' c P := by
    funext w
    simp only [RingHom.id_apply, Pi.smul_apply, chimeIn]
    split
    · simp only [Matrix.mulVec_smul]
      rw [smul_comm _ c]
    · simp

/-- Aligned amplitude. -/
def carrierFilm (l : Lilt θ) : AmpRaw B.count →ₗ[ℝ] Carrier :=
  (LinearMap.fst ..) + (B.leading (B.stem l).J).comp (LinearMap.snd ..)

theorem carrierFilm_apply (l : Lilt θ) (a : AmpRaw B.count) :
    B.carrierFilm l a = a.1 + B.leading (B.stem l).J a.2 := rfl

def dCarrierFilm (l dl : Lilt θ) (a da : AmpRaw B.count) : Carrier :=
  B.carrierFilm l da + B.leading ((B.stem l).dJ (B.dStem dl)) a.2

/-- Fast decoding in moving coordinates. `φ₀` is a fixed reference
phase (from the jacket). -/
def reveal (φ₀ : Scalar) (l : Lilt θ) (f : FlashRaw B.count) : Wave where
  amp := B.carrierFilm l f.2 ∘ Prod.map l.Z id
  φ := (φ₀ + f.1.1) ∘ l.Z

/-- Its Eulerian variation. -/
def dReveal (φ₀ : Scalar) (l dl : Lilt θ) (f df : FlashRaw B.count) : Wave where
  amp w :=
    let v := Prod.map l.Z id w
    B.dCarrierFilm l dl f.2 df.2 v -
      fderiv ℝ (B.reveal φ₀ l f).amp w (dl.ξA v)
  φ x :=
    df.1.1 (l.Z x) - fderiv ℝ (B.reveal φ₀ l f).φ x (dl.ξ (l.Z x))

/-! ## Cancel the chart change -/

variable {B} (φ₀ : Scalar) {l : Lilt θ} (dl : Lilt θ)

theorem Fitted.reveal_amp (h : B.Fitted l) (f) :
    (B.reveal φ₀ l f).amp ∘ l.YA = B.carrierFilm l f.2 := by
  funext w
  change B.carrierFilm l f.2 (l.Z (l.Y w.1), w.2) = _
  rw [h.left]

theorem Fitted.reveal_phase (h : B.Fitted l) (f) :
    (B.reveal φ₀ l f).φ ∘ l.Y = φ₀ + f.1.1 := by
  funext x
  exact congrArg (φ₀ + f.1.1) (h.left x)

theorem Fitted.dReveal_amp (h : B.Fitted l) (f df) :
    l.followA dl (B.reveal φ₀ l f).amp (B.dReveal φ₀ l dl f df).amp =
      B.dCarrierFilm l dl f.2 df.2 := by
  funext w
  have e : Prod.map l.Z id (l.YA w) = w := Prod.ext (h.left _) rfl
  simp only [Lilt.followA, along, dReveal, e, sub_add_cancel]

theorem Fitted.dReveal_phase (h : B.Fitted l) (f df) :
    l.follow dl (B.reveal φ₀ l f).φ (B.dReveal φ₀ l dl f df).φ = df.1.1 := by
  funext x
  simp only [Lilt.follow, along, dReveal, h.left _, sub_add_cancel]

/-! ## Simple evaluations -/

variable (B)

theorem leading_off {x} (hx : B.lamp x = 0) (t : ℝ) (J) (P) :
    B.leading J P (x, t) = 0 := by
  change J (x 0) *ᵥ B.chimeIn P (x, t) = 0
  unfold chimeIn
  split <;> simp [hx]

theorem carrierFilm_off {x} (hx : B.lamp x = 0) (t : ℝ) (l a) :
    B.carrierFilm l a (x, t) = a.1 (x, t) := by
  rw [carrierFilm_apply, Pi.add_apply, B.leading_off hx, add_zero]

theorem dCarrierFilm_off (l dl a da) {x} (hx : B.lamp x = 0) (t : ℝ) :
    B.dCarrierFilm l dl a da (x, t) = da.1 (x, t) := by
  rw [dCarrierFilm, Pi.add_apply, B.leading_off hx, B.carrierFilm_off hx, add_zero]

@[simp] theorem carrierFilm_muted (l) (v) :
    B.carrierFilm l (v,0) = v := by
  rw [carrierFilm_apply]
  exact (congrArg (v + ·) (map_zero _)).trans (add_zero v)

@[simp] theorem dCarrierFilm_muted (l dl v da) :
    B.dCarrierFilm l dl (v,0) da = B.carrierFilm l da := by
  simp only [dCarrierFilm, map_zero, add_zero]

@[simp] theorem dCarrierFilm_start (l dl da) :
    B.dCarrierFilm l dl 0 da = B.carrierFilm l da :=
  B.dCarrierFilm_muted ..

/-! ## Linearities -/

private theorem lin_time_zero {j : ℕ} :
    IsLinearMap ℝ (fun s : Frame.Slot j => s.pt 0) := by
  constructor
  · intro s t
    rw [Frame.Slot.pt, Frame.Slot.pt, Frame.Slot.pt, (Frame.Slot.lin_X _).map_add, ← tx_add,
      add_zero]
  · intro c s
    rw [Frame.Slot.pt, Frame.Slot.pt, (Frame.Slot.lin_X _).map_smul, ← tx_smul, mul_zero]

theorem dview_linear (l : Lilt θ) (t : ℝ) :
    IsLinearMap ℝ (fun dl => (B.stem l).dview (B.dStem dl) t) := by
  let x := (B.stem l).tip t
  let D := fderiv ℝ (B.stem l).u.uncurry x
  let v := fun dl => (B.dStem dl).u.uncurry x
  constructor
  · intro f g
    refine Prod.ext ((add_zero 0).symm) (Prod.ext rfl ?_)
    change v f + v g + D ((f.frame t + g.frame t).pt 0) =
      (v f + D ((f.frame t).pt 0)) + (v g + D ((g.frame t).pt 0))
    rw [lin_time_zero.map_add, map_add]
    exact add_add_add_comm ..
  · intro c f
    refine Prod.ext ((smul_zero c).symm) (Prod.ext rfl ?_)
    change c • v f + D ((c • f.frame t).pt 0) = c • (v f + D ((f.frame t).pt 0))
    rw [lin_time_zero.map_smul, map_smul, smul_add]

theorem dJ_linear (l : Lilt θ) (t : ℝ) :
    IsLinearMap ℝ (fun dl => (B.stem l).dJ (B.dStem dl) t) := by
  unfold Cusp.Input.dJ
  constructor
  · intro f g; rw [(B.dview_linear ..).map_add, map_add]
  · intro c f; rw [(B.dview_linear ..).map_smul, map_smul]

private theorem dleading_linear (l : Lilt θ) (P : B.Signal) :
    IsLinearMap ℝ (fun dl => B.leading ((B.stem l).dJ (B.dStem dl)) P) := by
  change IsLinearMap ℝ
    (fun dl w => (B.stem l).dJ (B.dStem dl) (w.1 0) *ᵥ B.chimeIn P w)
  constructor
  · intro f g
    funext w
    rw [(B.dJ_linear ..).map_add, Matrix.add_mulVec]
    rfl
  · intro c f
    funext w
    rw [(B.dJ_linear ..).map_smul, Matrix.smul_mulVec]
    rfl

@[simp] theorem dCarrierFilm_zero (l : Lilt θ) (a da) :
    B.dCarrierFilm l 0 a da = B.carrierFilm l da := by
  rw [dCarrierFilm, (B.dleading_linear ..).map_zero, add_zero]

theorem dCarrierFilm_linear (l : Lilt θ) (a) :
    IsLinearMap ℝ (fun v : Lilt θ × AmpRaw B.count => B.dCarrierFilm l v.1 a v.2) := by
  unfold dCarrierFilm
  constructor
  · intro f g
    rw [Prod.snd_add, Prod.fst_add, (B.dleading_linear ..).map_add, map_add]
    exact add_add_add_comm ..
  · intro c f
    rw [Prod.smul_fst, Prod.smul_snd, (B.dleading_linear ..).map_smul, map_smul, smul_add]

theorem dCarrierFilm_pair_linear (l dl : Lilt θ) :
    IsLinearMap ℝ (fun v : AmpRaw B.count × AmpRaw B.count =>
      B.dCarrierFilm l dl v.1 v.2) := by
  unfold dCarrierFilm
  constructor
  · intro f g
    rw [Prod.fst_add, Prod.snd_add, Prod.snd_add, map_add, map_add]
    exact add_add_add_comm ..
  · intro c f
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]

end Board

/-! ## Angular structure -/

variable {n k : ℕ}

structure AmpMirror (a b : AmpRaw n) : Prop where
  field (x t) : a.1 (x, t + π) = b.1 (x, t)
  signal (i l t) : a.2 i (l, t + π) = b.2 i (l, t)

structure AmpTuned (k : ℕ) (a : AmpRaw n) : Prop where
  field (x) : Trig k (fun t => a.1 (x, t))
  signal (i l) : Trig k (fun t => a.2 i (l, t))

theorem AmpMirror.stable :
    Screen.Stable (fun p : AmpRaw n × AmpRaw n => AmpMirror p.1 p.2) where
  zero := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add h j :=
    ⟨fun x t => congrArg₂ (· + ·) (h.field x t) (j.field x t),
     fun i l t => congrArg₂ (· + ·) (h.signal i l t) (j.signal i l t)⟩
  smul c _ h :=
    ⟨fun x t => congrArg (c • ·) (h.field x t),
     fun i l t => congrArg (c • ·) (h.signal i l t)⟩

theorem AmpTuned.stable : Screen.Stable (AmpTuned (n := n) k) where
  zero := ⟨fun _ => .zero, fun _ _ => .zero⟩
  add h j := ⟨fun x => (h.field x).add (j.field x),
    fun i l => (h.signal i l).add (j.signal i l)⟩
  smul c _ h := ⟨fun x => (h.field x).const_smul c, fun i l => (h.signal i l).const_smul c⟩

theorem AmpTuned.mono {a : AmpRaw n} (h : AmpTuned k a) {m : ℕ} (hm : k ≤ m) :
    AmpTuned m a :=
  ⟨fun x => (h.field x).mono hm, fun i l => (h.signal i l).mono hm⟩

namespace Board

variable {θ : Turf} {B : Board θ} {a b da db : AmpRaw B.count}

theorem leading_mirror (m : AmpMirror a b) (J) (x t) :
    B.leading J a.2 (x, t + π) = B.leading J b.2 (x, t) := by
  change J (x 0) *ᵥ _ = J (x 0) *ᵥ _
  simp only [chimeIn, m.signal]

theorem carrierFilm_mirror (m : AmpMirror a b) (l) (x t) :
    B.carrierFilm l a (x, t + π) = B.carrierFilm l b (x, t) :=
  congrArg₂ (· + ·) (m.field x t) (leading_mirror m _ x t)

theorem dCarrierFilm_mirror (m : AmpMirror a b) (dm : AmpMirror da db) (l dl) (x t) :
    B.dCarrierFilm l dl a da (x, t + π) = B.dCarrierFilm l dl b db (x, t) :=
  congrArg₂ (· + ·) (carrierFilm_mirror dm l x t) (leading_mirror m _ x t)

theorem leading_tuned (h : AmpTuned k a) (J) (x) :
    Trig k (fun t => B.leading J a.2 (x, t)) := by
  change Trig k (fun t => Matrix.mulVecLin (J (x 0)) (B.chimeIn a.2 (x,t)))
  refine Trig.map ?_ _
  by_cases e : ∃ q, B.Address x q
  · simp only [chimeIn, dite_eq_left e]
    exact ((h.signal ..).map (Matrix.mulVecLin _)).const_smul _
  · simp only [chimeIn, dite_eq_right e]; exact .zero

theorem carrierFilm_tuned (h : AmpTuned k a) (l) (x) :
    Trig k (fun t => B.carrierFilm l a (x, t)) :=
  (h.field x).add (leading_tuned h _ x)

theorem dCarrierFilm_tuned (h : AmpTuned k a) (dh : AmpTuned k da) (l dl) (x) :
    Trig k (fun t => B.dCarrierFilm l dl a da (x, t)) :=
  (carrierFilm_tuned dh l x).add (leading_tuned h _ x)

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
