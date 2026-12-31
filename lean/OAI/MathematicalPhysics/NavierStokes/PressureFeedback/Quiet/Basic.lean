module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PulseSuperposition
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.Matrix


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-!
## Geometry and legal motion in the passive room
-/

variable [Scale]

/-- Fixed parameters for the listener laws: size of shelter, budget
(workspace, error and time width) governing all the pulses the listener
can play. -/
structure Room where
  W : ℝ
  ε : ℝ
  T : ℝ
  R : 𝓡
  low : 1 ≤ R
  high : ‖R‖ ≤ 1

abbrev Room.safe (b : Room) : Set AsymptoticVector3 := shelter b.R

/-- Unit ball. -/
abbrev U : Set AsymptoticVector3 := {v | ‖v‖ ≤ 1}

/-- Set in the unit ball with a full unit collar. -/
structure Spot (s : Set AsymptoticVector3) : Prop where
  sub : s ⊆ U
  near ⦃x y⦄ : x ∈ s → ‖y - x‖ < 1 → y ∈ s

variable {x y : AsymptoticVector3} {s : Set AsymptoticVector3}

lemma Spot.ball (hs : Spot s) (hx : x ∈ s) : Metric.ball x 1 ⊆ s :=
  fun _ hy => hs.near hx (mem_ball_iff_norm.mp hy)

lemma Spot.isOpen (hs : Spot s) : IsOpen s :=
  Metric.isOpen_iff.mpr fun _ hx => ⟨1, zero_lt_one, hs.ball hx⟩

lemma spotUnit : Spot U where
  sub := .rfl
  near x y hx hy := by
    simpa using (norm_add_le_max ..).trans (max_le hy.le hx)

lemma Spot.region (hs : Spot s) : DiscRegion 𝓡 s U where
  nhds := spotUnit.isOpen.mem_nhds (norm_zero.trans_le zero_le_one)
  add_smul x _ hx hv _ hz := hs.near hx ((WDisc.line x hv).lt zero_lt_one hz)

lemma sheltered {R} (h : clen x ≤ R) : x ∈ shelter R := by
  change ‖max 0 (clen x - R)‖ < 1
  rw [max_eq_left (sub_nonpos.mpr h), norm_zero]
  exact zero_lt_one

namespace Room

variable (b : Room)

/-- Clamped radial excess. -/
def rim (x : AsymptoticVector3) : 𝓡 :=
  min b.R (max 0 (clen x - b.R))

lemma pos : 0 < b.R := zero_lt_one.trans_le b.low

lemma tiny {z : 𝓡} (hz : ‖z‖ < 1) : z < b.R := by
  refine lt_of_lt_of_le ?_ b.low
  exact not_le.mp fun h => hz.not_ge (norm_one.symm.trans_le (norm_mono zero_le_one h))

lemma safe_def : x ∈ b.safe ↔ ‖max 0 (clen x - b.R)‖ < 1 := Iff.rfl

lemma safe_of_le (h : clen x ≤ b.R) : x ∈ b.safe := sheltered h

lemma small (h : x ∈ b.safe) : clen x < 2 * b.R := by
  rw [two_mul, ← sub_lt_iff_lt_add]
  exact lt_of_le_of_lt (le_max_right ..) (b.tiny (b.safe_def.mp h))

lemma safe_iff : x ∈ b.safe ↔ ‖b.rim x‖ < 1 := by
  rw [safe_def, rim]
  rcases le_total (max 0 (clen x - b.R)) b.R with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    exact iff_of_false (fun hz => (b.tiny hz).not_ge h) (fun hz => (b.tiny hz).false)

lemma of_not_unit (hx : 1 < ‖x‖) : 4 * b.R < clen x := by
  by_contra! h
  apply hx.not_ge
  rw [← norm_clen]
  refine (norm_mono (clen_nonneg _) h).trans ?_
  rw [norm_mul, norm_ofNat_col, one_mul]; exact b.high

lemma spot : Spot b.safe where
  sub x hx := by
    change ‖x‖ ≤ 1
    rw [← norm_clen]
    refine (norm_mono (clen_nonneg _) (b.small hx).le).trans ?_
    rw [norm_mul, norm_ofNat_col, one_mul]; exact b.high
  near x y hx hy := by
    rw [safe_def] at hx ⊢
    let δ := max 0 (clen x - b.R)
    have h : max 0 (clen y - b.R) ≤ clen (y - x) + δ := by
      refine max_le (add_nonneg (clen_nonneg _) (le_max_left ..)) ?_
      refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
      rw [← add_sub_assoc]
      exact sub_le_sub (by simpa using clen_add_le (y - x) x) le_rfl
    exact (norm_mono (le_max_left ..) h).trans_lt ((norm_add_le_max ..).trans_lt
      (max_lt (by simpa using hy) hx))

lemma radial (hx : x ∈ b.safe) (hy : clen y ≤ clen x) : y ∈ b.safe := by
  rw [safe_def] at hx ⊢
  exact (norm_mono (le_max_left ..) (max_le_max le_rfl (sub_le_sub hy le_rfl))).trans_lt hx

end Room

/-- Unit-rate field. -/
structure Fine (s : Set AsymptoticVector3) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  spot : Spot s
  reg : RegularOn f s
  jet ⦃x : AsymptoticVector3⦄ : x ∈ s → JetBound U f x 1

variable {b : Room} {f g : AsymptoticVector3 → AsymptoticVector3}

namespace Fine

lemma ni (hf : Fine s f) : NearlyInternalOn f s := hf.reg.ni

lemma unit (hf : Fine s f) (hx : x ∈ s) : f x ∈ U := (hf.jet hx).norm

lemma line (hf : Fine s f) : DiscMap 𝓡 s U f 1 :=
  DiscMap.of_cjet hf.spot.region hf.reg (fun _ h => hf.jet h)

lemma of_line (hs : Spot s) (hn : NearlyInternalOn f s) (hl : DiscMap 𝓡 s U f 1) : Fine s f :=
  ⟨hs, hl.regOn hs.region hn, fun _ => hl.cjet hs.region hn⟩

lemma disc (hf : Fine s f) (hx : x ∈ s) {p} (hp : WDisc x 1 p) :
    WDisc (f x) 1 (fun z => f (p z)) :=
  hp.of_cjet zero_lt_one (hf.reg.mono (hf.spot.ball hx)) (fun _ hy =>
    (hf.jet (hf.spot.ball hx hy)).mono_set fun _ => mem_closedBall_zero_iff.mp)

lemma lip (hf : Fine s f) (hx : x ∈ s) (hy : ‖y - x‖ < 1) : ‖f y - f x‖ ≤ ‖y - x‖ := by
  simpa using WDisc.norm_sub_of_line (fun _ hv => hf.disc hx (.line x hv)) hy

lemma approx (hf : Fine s f) {z} (hz : z ∈ s) {d : ℝ} (hd : d < 1)
    (hx : ‖x - z‖ ≤ d) (hy : ‖y - z‖ ≤ d) :
    ‖f y - f x - dirDerivWithin univ (y - x) f z‖ ≤ d * ‖y - x‖ :=
  unit_approx (hf.reg.mono (hf.spot.ball hz)) (fun _ h => hf.jet (hf.spot.ball hz h))
    hd (mem_closedBall_iff_norm.mpr hx) (mem_closedBall_iff_norm.mpr hy)

lemma dirDerivWithin_le (hf : Fine s f) (hx : x ∈ s) (w) : ‖dirDerivWithin univ w f x‖ ≤ ‖w‖ := by
  simpa using ((hf.jet hx).unit_dirDerivWithin w).norm

lemma id (hs : Spot s) : Fine s id := ⟨hs, .id, fun _ hx => .id (hs.sub hx) fun _ h => h⟩

lemma post (hf : Fine s f) (hg : Fine U g) : Fine s (g ∘ f) :=
  ⟨hf.spot, hg.reg.comp hf.reg fun _ => hf.unit,
    fun _ hx => (hg.jet (hf.unit hx)).comp_ball (hf.jet hx)⟩

lemma sub (hf : Fine s f) (hg : Fine s g) : Fine s (fun x => f x - g x) :=
  ⟨hf.spot, hf.reg.sub hg.reg,
    fun _ hx => (hf.jet hx).sub_same (hg.jet hx)⟩

end Fine

/-- A fine field of zero divergence. -/
structure Windless (b : Room) (f : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends Fine b.safe f where
  trace ⦃x : AsymptoticVector3⦄ : x ∈ b.safe → (jacobianWithin univ f x).trace = 0

/-- A fine map of unit Jacobian. -/
structure Vol (s : Set AsymptoticVector3)
    (f : AsymptoticVector3 → AsymptoticVector3) : Prop extends Fine s f where
  det ⦃x : AsymptoticVector3⦄ : x ∈ s → (jacobianWithin univ f x).det = 1

lemma Vol.post (hf : Vol s f) (hg : Vol U g) : Vol s (g ∘ f) :=
  ⟨hf.toFine.post hg.toFine,
    fun _ hx => det_jacobianWithin_comp_one (hg.det (hf.unit hx)) (hf.det hx)⟩

/-- Motion in a sound pulse at one time. -/
structure Move (f g : AsymptoticVector3 → AsymptoticVector3) : Prop extends Vol U f where
  left : Function.LeftInverse g f
  right : Function.RightInverse g f
  niF : NearlyInternal f
  niB : NearlyInternal g
  back : Fine U g

lemma Move.symm (h : Move f g) : Move g f := by
  refine ⟨⟨h.back, fun x hx => ?_⟩, h.right, h.left, h.niB, h.niF, h.toFine⟩
  have eq : f ∘ g = id := funext h.right
  rw [← det_jacobianWithin_comp_left (h.det (h.back.unit hx)) (h.back.jet hx).reg.diff,
    eq, jacobianWithin_id, Matrix.det_one]

/-- Motion suitable as prefix in this room: unit rate, bounded
support and preserving a clamped radial coordinate (`Room.rim`).
This last, a closed condition, ensures that `Room.safe` is invariant. -/
structure Strong (b : Room) (f g : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends Move f g where
  compact : Supported (4 * b.R) f
  rim (x : AsymptoticVector3) : b.rim (f x) = b.rim x

namespace Strong

lemma symm (h : Strong b f g) : Strong b g f :=
  ⟨h.toMove.symm,
    fun x hx => (congrArg g (h.compact hx)).symm.trans (h.left x),
    fun x => (h.rim _).symm.trans (congrArg b.rim (h.right x))⟩

lemma sealed (h : Strong b f g) : Seal b.R f := by
  refine ⟨h.compact, fun x hx => b.safe_iff.mpr ?_⟩
  rw [h.rim]
  exact b.safe_iff.mp hx

lemma id : Strong b id id where
  toFine := .id spotUnit
  det _ _ := by rw [jacobianWithin_id, Matrix.det_one]
  left _ := rfl
  right _ := rfl
  niF := NearlyInternalOn.id
  niB := NearlyInternalOn.id
  back := .id spotUnit
  compact := fun _ _ => rfl
  rim _ := rfl

lemma post {f' g'} (h : Strong b f g) (h' : Strong b f' g') :
    Strong b (f' ∘ f) (g ∘ g') where
  toVol := h.toVol.post h'.toVol
  left := h'.left.comp h.left
  right := h'.right.comp h.right
  niF := h'.niF.after h.niF
  niB := h.niB.after h'.niB
  back := h'.back.post h.back
  compact := fun _ hx => (congrArg f' (h.compact hx)).trans (h'.compact hx)
  rim _ := (h'.rim _).trans (h.rim _)

private lemma maps (hf : Fine U f) : Play.MapsSpatial 1 f :=
  ⟨hf.reg, fun hx => (hf.jet hx).sub_same (.const_of (hf.unit hx))⟩

lemma play (h : Strong b f g) : Play.Prefix 1 f g :=
  ⟨zero_lt_one, le_rfl, h.left, h.right,
    fun hx => h.compact (b.of_not_unit hx), h.niF, h.niB,
    fun hx => h.det hx, maps h.toFine, maps h.back⟩

end Strong

lemma Supported.mono {R S} (h : Supported R f) (k : R ≤ S) :
    Supported S f :=
  fun _ hx => h (k.trans_lt hx)

lemma Supported.inside {R} (h : Supported R f) (inj : Function.Injective f)
    (hx : clen x ≤ R) : clen (f x) ≤ R := by
  by_contra! h'
  exact hx.not_gt ((inj (h h')) ▸ h')

lemma Supported.seal {R} (h : Supported R f) (inj : Function.Injective f)
    (hr : 0 < R) : Seal R f := by
  refine ⟨h.mono (by linarith), fun x hx => ?_⟩
  rcases lt_or_ge R (clen x) with k | k
  · rw [h k]
    exact hx
  · exact sheltered (h.inside inj k)

lemma Move.of_supported (h : Move f g) (hs : Supported b.R f) : Strong b f g := by
  refine ⟨h, (hs.seal h.left.injective b.pos).compact, ?_⟩
  intro x
  rcases lt_or_ge b.R (clen x) with hx | hx
  · exact congrArg _ (hs hx)
  have hy := hs.inside h.left.injective hx
  rw [Room.rim, Room.rim, max_eq_left (sub_nonpos.mpr hy), max_eq_left (sub_nonpos.mpr hx)]

/-! ### Single pulses -/

variable {W ε T : ℝ} {P : Play}

section

variable {R : 𝓡} {J : Set 𝓡} {Q : Play} {a d : 𝓡}

lemma Plays.start (h : Plays R J P Q a d) : a ∈ J := by
  simpa using h.cover (left_mem_Icc.mpr zero_le_one)

lemma Plays.finish (h : Plays R J P Q a d) : a + d ∈ J := by
  simpa using h.cover (right_mem_Icc.mpr zero_le_one)

lemma Plays.mono {J'} (h : Plays R J P Q a d) (s : J ⊆ J') : Plays R J' P Q a d :=
  { h with cover := h.cover.mono_right s }

end

namespace Sound

private lemma fine {τ : ℝ} {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : Play.Controlled T τ 1 F) (t) :
    Fine U (F t) :=
  ⟨spotUnit, (h.reg.after ((RegularOn.const t).prod .id)), fun _ hx =>
    (h.jet t hx).right fun _ hv => ⟨mem_closedBall_self h.pos.le,
      mem_closedBall_zero_iff.mpr hv⟩⟩

lemma move (hp : Quiet.Sound W ε T P) (t) : Move (P.f t) (P.b t) := by
  have a := hp.good.atAll t
  exact {
    toFine := fine hp.good.control_f _
    det := fun _ _ => a.det _
    left := a.left
    right := a.right
    niF := hp.good.control_f.ni.after ((NearlyInternalOn.const t).prod .id)
    niB := hp.good.control_b.ni.after ((NearlyInternalOn.const t).prod .id)
    back := fine hp.good.control_b _ }

end Sound

/-- Pulse the listener can evaluate. -/
structure Ready (b : Room) (P : Play) : Prop extends Quiet.Sound b.W b.ε b.T P where
  sealed : Seal b.R (P.f 1)

namespace Sound

lemma backward [Play.Laws] (hp : Quiet.Sound W ε T P) (hs : Strong b (P.f 1) (P.b 1)) :
    Quiet.Sound W ε T (Quiet.Sound.flip P) :=
  hp.backward_prefix hs.symm.play

lemma strongFlip [Play.Laws] (hp : Quiet.Sound W ε T P) (hs : Strong b (P.f 1) (P.b 1)) :
    Strong b ((Quiet.Sound.flip P).f 1) ((Quiet.Sound.flip P).b 1) :=
  ⟨Sound.move (Sound.backward hp hs) 1, by rw [hp.finishFlip]; exact hs.symm.compact,
    by rw [hp.finishFlip]; exact hs.symm.rim⟩

end Sound

end

section
/-!
## Rotation tokens

Rotations are named by internal tags. Thus a list of tags can become a list
of generator calls. A tag acts by its projected rotation in the sharp field.
-/

open scoped FastVector

structure Token where
  map : R3 ≃ₗᵢ[ℝ] R3
  det : map.toLinearMap.det = 1

def Token.id : Token := ⟨.refl ℝ R3, LinearMap.det_id⟩

def Token.thenDo (t u : Token) : Token :=
  ⟨t.map.trans u.map,
   (LinearMap.det_comp ..).trans (by rw [t.det, u.det, mul_one])⟩

def Token.inv (t : Token) : Token :=
  ⟨t.map.symm, by
    have h : t.map.symm.toLinearMap.comp t.map.toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ => t.map.symm_apply_apply _
    have e := LinearMap.det_comp t.map.symm.toLinearMap t.map.toLinearMap
    rw [h, LinearMap.det_id, t.det, mul_one] at e
    exact e.symm⟩

abbrev Tag := Hyper Token

namespace Tag

def inv (t : Tag) : Tag := ⌜(↧t).inv⌝
def thenDo (t u : Tag) : Tag := ⌜(↧t).thenDo (↧u)⌝

variable [Scale]

variable (t : Tag) {X : RepresentativeSequence R3} {x : AsymptoticVector3}

private lemma projects :
    ∃ f : AsymptoticVector3 →L[𝓡] AsymptoticVector3, ∀ {X : RepresentativeSequence R3} {x}, VRep X x →
      VRep (fun i => (t.seq i).map (X i)) (f x) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let u := e.toContinuousLinearMap
  let v := e.symm.toContinuousLinearMap
  let g i := (t.seq i).map.toContinuousLinearEquiv.toContinuousLinearMap
  have pg : PolyGrowth g :=
    (PolyGrowth.const (1 : ℝ)).mono (holds_of_all fun i =>
      (t.seq i).map.norm_toContinuousLinearMap.trans_le (norm_one.symm.le))
  have p₁ : PolyGrowth (fun i => (g i).comp v) :=
    pg.mul_bound (.const v) (holds_of_all fun i => (g i).opNorm_comp_le v)
  have p : PolyGrowth (fun i => u.comp ((g i).comp v)) :=
    (PolyGrowth.const u).mul_bound p₁ (holds_of_all fun _ => u.opNorm_comp_le _)
  obtain ⟨f, h⟩ := exists_CLM_repOn (X := AsymptoticVector3) (Y := AsymptoticVector3) p
  exact ⟨f, fun hx => h trivial hx⟩

/-- The sharp rotation. -/
@[no_expose] def pose : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := t.projects.choose

lemma rep (hx : VRep X x) :
    VRep (fun i => (t.seq i).map (X i)) (t.pose x) :=
  t.projects.choose_spec hx

lemma via {A} (he : Hyper.mk A = t) (hx : VRep X x) :
    VRep (fun i => (A i).map (X i)) (t.pose x) := by
  subst t
  have h := Hyper.seq_mk A
  exact (rep _ hx).congr (by internal i; rw [h])

lemma length (x) : clen (t.pose x) = clen x := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  have h := (t.rep hx).clen
  simp_rw [LinearIsometryEquiv.norm_map] at h
  exact h.eq hx.clen

lemma safe {b : Room} (hx : x ∈ b.safe) : t.pose x ∈ b.safe := b.radial hx (t.length x).le

lemma pose_thenDo (u : Tag) (x) : (t.thenDo u).pose x = u.pose (t.pose x) := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  have e : Hyper.mk (fun i => (t.seq i).thenDo (u.seq i)) = t.thenDo u := by
    transfer i; rfl
  exact (via _ e hx).eq (u.rep (t.rep hx))

lemma ni : NearlyInternal (fun p : Tag × AsymptoticVector3 => p.1.pose p.2) :=
  ⟨fun _ p => (p.1.map (WithLp.toLp _ p.2)).ofLp, fun p _ _ hp =>
    via _ hp.1 (X := fun i => WithLp.toLp _ (p i).2) hp.2⟩

omit [Scale] in
lemma inv_inv : t.inv.inv = t := by transfer i; rfl

omit [Scale] in
lemma inv_thenDo (u : Tag) : (t.thenDo u).inv = u.inv.thenDo t.inv := by transfer i; rfl

lemma left : Function.LeftInverse t.inv.pose t.pose := by
  intro x
  obtain ⟨X, hx⟩ := VRep.exists_rep x
  have e : Hyper.mk (fun i => (t.seq i).inv) = t.inv := by transfer i; rfl
  refine (via _ e (t.rep hx)).eq (hx.congr ?_)
  internal i
  exact ((t.seq i).map.symm_apply_apply _).symm

lemma right (x) : t.pose (t.inv.pose x) = x := by simpa only [inv_inv] using t.inv.left x

/-- Pullback of a field. -/
def pullback (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  t.inv.pose (f (t.pose x))

lemma pullback_thenDo (u : Tag) (f) :
    (t.thenDo u).pullback f = t.pullback (u.pullback f) := by
  funext x
  simp only [pullback, pose_thenDo, inv_thenDo]

end Tag

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
