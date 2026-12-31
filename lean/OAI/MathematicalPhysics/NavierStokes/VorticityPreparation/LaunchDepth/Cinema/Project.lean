module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CabinetEncore
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Lower.SharpGeometryFromWarpBounds
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.StationProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory

/-! # One reel of real deployment

Deploy a word of the winding schedule, beginning at a given date. Successive
legs use dressed pulses at the size and angle specified by each address. At
each time we can read off pose (after anchoring at the word's beginning) and
velocity by the explicit formula on some leg. Cheap addresses make the pose
cheap, regardless of the length of this word (`Reel.factor`).

`read_reel`: reel on each scale and a projection of the basic motion
⇒ projection of the entire reel, matching an interval of `Deck.replay`
at corresponding speed. No need to estimate accumulation over many
steps: read off which leg (respects schedule times by `represents_finish`),
use the explicit formula there. Anchors mean we're comparing cumulative
poses from a common shallower depth — before initial pose — not even
needing to project inverse maps.

See `ScreeningStep` for chaining reels and estimating the costs.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Cinema
open Analysis.AsymptoticField LayerGeneration Set

open scoped FastCol FastVector Asymptotic.Hyper

open LocalizedVorticity Lens

/-! ## Ordinary deployment -/

section

variable (T : VortexWinding.Twin) (r : ℝ)

def anchor (l : List Ang) : Motion :=
  (T.ambient l).dilate r

def scale (s : Excursion.Spot) := r * (T.L : ℝ) ^ s.depth

def axes (s : Excursion.Spot) : Axes := Coil.spinZ (T.tilt s.anc s.angle)

def pulse (G : Motion) (s : Excursion.Spot) :=
  Booth.dress G (axes T s) (scale T r s)

def film (s : Excursion.Spot) (a z u : ℝ) :=
  if s.down then u else a + z - u

def sign (s : Excursion.Spot) : ℝ := if s.down then 1 else -1

structure Cheap (b : TierBudgets) (o : Booth) (s : Excursion.Spot) : Prop where
  pos : 0 < scale T r s
  radius : scale T r s ≤ b.tierBudget 30000
  inv : (scale T r s)⁻¹ ≤ b.tierBudget 30000
  bound : (anchor T r s.anc).Bound o.P

abbrev event (b : TierBudgets) (o : Booth) := (o.budget (b.tierBudget 60000)).Event

/-- Formula at time u on the row corresponding to s: pose after initial anchor,
and Eulerian velocity. -/
structure Formula (G : Motion) (P u : ℝ) (f v : R3 → R3)
    (s : Excursion.Spot) (a z : ℝ) : Prop where
  mem : u ∈ Icc a z
  footprint : (anchor T r s.anc).Bound P
  price : (pulse T r G s a z).Bound P
  pose : f = pulse T r G s a z (film s a z u) ∘ anchor T r s.anc 1
  vel : v = sign s • (pulse T r G s a z).velocity (film s a z u)

@[simp] lemma anchor_nil : anchor T r [] = .refl := by
  rw [anchor, T.ambient_nil, Motion.refl_dilate]

variable {T r} {b : TierBudgets} {o : Booth} {G : Motion} {d : ℝ} {s : Excursion.Spot}

private lemma pulse_end (h : Permit b o d T G) (hr : 0 < scale T r s) {a z : ℝ}
    (hz : 0 < z - a) (x : R3) :
    pulse T r G s a z z (anchor T r s.anc 1 x) = anchor T r (s.anc ++ [s.angle]) 1 x := by
  obtain ⟨n, m⟩ := mul_ne_zero_iff.mp hr.ne'
  unfold anchor
  rw [T.ambient_snoc, Motion.dilate_trans _ _ n, VortexWinding.freeze_dilate _ _ n,
    Motion.dilate_dilate _ m n, Motion.trans_apply, Motion.freeze_apply,
    ← scale, Motion.dilate_apply _ hr.ne', Motion.conjOrtho_apply, pulse,
    Booth.dress_apply _ _ hr, div_self hz.ne', h.move.stop _ (by norm_num),
    h.endpoint, axes]

private lemma single (ho : o.Good) (h : Permit b o d T G)
    (hs : Cheap T r b o s) {a z : ℝ} (hd : 0 < d) (hz : d ≤ z - a) :
    ∃ M, event b o a z M ∧
      M z ∘ anchor T r s.src 1 = anchor T r s.dst 1 ∧
      ∀ u ∈ Icc a z,
        Formula T r G o.P u (M u ∘ anchor T r s.src 1) (M.velocity u) s a z := by
  let F := pulse T r G s a z
  obtain ⟨e, p⟩ : event b o a z F ∧ F.Bound o.P := h.dress _ hs.pos hs.radius hs.inv hz
  unfold Excursion.Spot.src Excursion.Spot.dst
  have hf := pulse_end h hs.pos (hd.trans_le hz)
  split
  next down =>
    refine ⟨F, e, funext hf, fun u m => ⟨m, hs.bound, p, ?_, ?_⟩⟩ <;> simp [F, film, sign, down]
  next up =>
    have hi (u) : F.back a z u ∘ anchor T r (s.anc ++ [s.angle]) 1 =
        F (a + z - u) ∘ anchor T r s.anc 1 := by
      funext x
      simp only [Function.comp_apply, Motion.back_apply, ← hf, F, Motion.symm_apply_apply]
    refine ⟨_, e.reverse (Booth.valid _ ho), ?_, fun u m => ⟨m, hs.bound, p, ?_, ?_⟩⟩
    · rw [hi, add_sub_cancel_right, e.start a le_rfl, Function.id_comp]
    · rw [film, ite_eq_right up, hi]
    · rw [Motion.velocity_back, film, sign, ite_eq_right up, ite_eq_right up, neg_one_smul]

def finish (w : Excursion.Word Excursion.Spot) (a β : ℝ) := a + β * (w.map Excursion.Evt.dur).sum

def stamp (w : Excursion.Word Excursion.Spot) (a β : ℝ) (j : ℕ) := finish (w.take j) a β

def address (w : Excursion.Word Excursion.Spot) (j : ℕ) := (w.getD j default).atom

private lemma finish_nil (a β) : finish [] a β = a := by simp [finish]

private lemma finish_cons (e w a β) :
    finish (e :: w) a β = finish w (a + β * e.dur) β := by
  simp [finish, mul_add, add_assoc]

private lemma stamp_zero (w a β) : stamp w a β 0 = a := by simp [stamp, finish_nil]

private lemma stamp_succ (e w a β j) :
    stamp (e :: w) a β (j + 1) = stamp w (a + β * e.dur) β j := by
  rw [stamp, List.take_succ_cons, finish_cons]; rfl

/-- One word deployed from l to l', starting at time a with time multiplier β.
A concatenation certified for the booth; readings per `Formula`. -/
structure Reel (T : VortexWinding.Twin) (r : ℝ) (G : Motion) (b : TierBudgets) (o : Booth)
    (w : Excursion.Word Excursion.Spot) (l l' : List Ang) (a β : ℝ) (M : Motion) : Prop where
  paid : event b o a (finish w a β) M
  endpoint : M (finish w a β) ∘ anchor T r l 1 = anchor T r l' 1
  row (u) (hu : u ∈ Icc a (finish w a β)) :
    ∃ j < w.length, Formula T r G o.P u (M u ∘ anchor T r l 1) (M.velocity u)
      (address w j) (stamp w a β j) (stamp w a β (j + 1))

variable {w : Excursion.Word Excursion.Spot} {l l' : List Ang} {a β : ℝ}

lemma reel (ho : o.Good) (h : Permit b o d T G)
    (trace : Excursion.Word.Trace l w l') (hw : 0 < w.length) (hd : 0 < d)
    (cheap : ∀ e ∈ w, Cheap T r b o e.atom ∧ d ≤ β * e.dur) (a) :
    ∃ M, Reel T r G b o w l l' a β M := by
  induction trace generalizing a with
  | nil => simp at hw
  | @cons e w l' tr ih =>
    obtain ⟨ce, de⟩ := cheap _ (.head _)
    obtain ⟨F, ef, sf, rf⟩ := single ho h ce hd (a := a)
      (z := a + β * e.dur) (by rwa [add_sub_cancel_left])
    by_cases n : 0 < w.length
    · obtain ⟨M, m⟩ := ih n (fun _ he => cheap _ (.tail _ he)) (a + β * e.dur)
      refine ⟨F.trans M, ?_, ?_, ?_⟩ <;> rw [finish_cons]
      · exact ef.seq m.paid
      · rw [ef.right M m.paid.order, Function.comp_assoc, sf, m.endpoint]
      intro u hu
      rcases le_total u (a + β * e.dur) with l | l
      · refine ⟨0, hw, ?_⟩
        rw [m.paid.left F l, m.paid.velocity_left F l, stamp_zero, stamp_succ, stamp_zero]
        exact rf _ ⟨hu.1, l⟩
      · obtain ⟨j, lj, jm⟩ := m.row u ⟨l, hu.2⟩
        refine ⟨j + 1, Nat.succ_lt_succ lj, ?_⟩
        rw [ef.right M l, ef.velocity_right M l, Function.comp_assoc, sf, stamp_succ, stamp_succ]
        exact jm
    · simp at n
      subst w
      rw [← tr.eq]
      refine ⟨F, ?_, ?_, ?_⟩ <;> rw [finish_cons, finish_nil]
      · exact ef
      · exact sf
      · intro u hu
        refine ⟨0, hw, ?_⟩
        rw [stamp_zero, stamp_succ, stamp_zero]
        exact rf _ hu

lemma Reel.factor {M} (m : Reel T r G b o w l l' a β M)
    {u} (hu : u ∈ Icc a (finish w a β)) :
    ∃ F : Motion, F.Bound (2 * o.P ^ 3) ∧ M u ∘ anchor T r l 1 = F 0 := by
  obtain ⟨j, -, f⟩ := m.row u hu
  rw [f.pose]
  exact ⟨_, (f.footprint.freeze 1).trans (f.price.freeze (film (address w j) _ _ u)), rfl⟩

end

open Asymptotic.Wind
variable [Scale]

/-! ## Projecting a single leg -/

section

/-- Geometry shot with base radius r. -/
structure Shot (D : Deck) (T : RepresentativeSequence VortexWinding.Twin)
    (r : RepresentativeSequence ℝ) (R : 𝓡) : Prop where
  taken : ∃ z, D.twin.Taken T z
  radius : Represents r R
  pos : 0 < R
  norm : ‖R‖ = 1

variable {D : Deck} {T : RepresentativeSequence VortexWinding.Twin}
  {r : RepresentativeSequence ℝ} {R : 𝓡}

lemma Shot.anchor_f {l l'} (h : Shot D T r R)
    (hl : Hyper.mk l' = l) (fit : D.s.fits (Hyper.length l))
    {y x} (hx : VRep y x) :
    VRep (fun i => anchor (T i) (r i) (l' i) 1 (y i)) (D.anchor R 0 l x) := by
  obtain ⟨_, t⟩ := h.taken
  simp only [Deck.anchor, rehearse, neg_zero, O2.rotate, O2.proper_zero, O2.one_act]
  apply ((t.ambient fit hl (hx.smul (h.radius.inv h.pos.ne'))).smul h.radius).congr
  filter_upwards [Represents.zero.lt h.radius h.pos] with i hi
  rw [anchor, Motion.dilate_apply _ hi.ne']

/-- What matches at one time. -/
structure Readout (f v : RepresentativeSequence (R3 → R3))
    (F : AsymptoticVector3 → AsymptoticVector3) (cmd : Col (VJet 2)) : Prop where
  pose {y x} : VRep y x → VRep (fun i => f i (y i)) (F x)
  velocity {y x} : VRep y x → ‖x‖ ≤ 1 →
    VRep (fun i => v i (y i)) (VJet.ceval cmd x)

private lemma read_dress [Play.Laws] [VJet.ColFunctions]
    {P G} (h : Matches P G) {ang θ} (hang : Represents ang (θ : 𝓡))
    (hr : Represents r R) (pr : 0 < R) (nr : ‖R‖ = 1)
    (a z u : RepresentativeSequence ℝ) {t d : 𝓡} (hd : Represents (fun i => z i - a i) d) (nd : d ≠ 0)
    (ht : Represents (fun i => (u i - a i) / (z i - a i)) t) :
    let F := fun i => Booth.dress (G i) (Coil.spinZ (ang i)) (r i) (a i) (z i)
    let Q := P.conj (.proper θ) R
    Readout (fun i => F i (u i)) (fun i => (F i).velocity (u i)) (Q.f t) (d⁻¹ • Q.cmd t) := by
  have n := pr.ne'
  have inv {y x} (hx : VRep y x) :
      VRep (fun i => (Coil.spinZ (ang i)).symm ((r i)⁻¹ • y i))
        (R⁻¹ • (O2.proper θ)⁻¹.act x) := by
    rw [← map_smul, ← O2.proper_neg]
    simp only [← Coil.spinZ_neg]
    exact Lower.spin hang.neg (hx.smul (hr.inv n))
  constructor
  · intro y x hx
    apply ((Lower.spin hang (h.f ht (inv hx))).smul hr).congr
    filter_upwards [Represents.zero.lt hr pr] with i hi
    rw [Booth.dress_apply _ _ hi]
  · intro y x hx nx
    simp only [VJet.ceval_smul, Play.conj, Play.ceval_renameCmd]
    have v := h.velocity ht (inv hx) (by simpa [norm_smul, nr])
    apply (((Lower.spin hang v).smul hr).smul (hd.inv nd)).congr
    filter_upwards [Represents.zero.lt hr pr] with i hi
    rw [Booth.velocity_dress _ _ hi, map_smul, smul_comm (r i), smul_smul,
      ← div_eq_inv_mul]

open Classical in
private def direction (s : Excursion.HSpot) : 𝓡 :=
  if s.down = .std true then 1 else -1

variable {s : Excursion.HSpot} {s' : RepresentativeSequence Excursion.Spot}

-- Effect of traversal direction on velocity sign and time parameter.
private lemma represents_film (hs : Hyper.mk s' = s)
    {a z u : RepresentativeSequence ℝ} {t : 𝓡}
      (ht : Represents (fun i => (u i - a i) / (z i - a i)) t)
    (ne : Ev i, z i - a i ≠ 0) :
    Represents (fun i => sign (s' i)) (direction s) ∧
      Represents (fun i => (film (s' i) (a i) (z i) (u i) - a i) / (z i - a i))
        (Excursion.Screen.time s t) := by
  unfold direction Excursion.Screen.time
  split
  next h =>
    have p : Ev i, (s' i).down = true := by transfer i [hs, h]; rwa [hs]
    constructor
    · apply Represents.one.congr; filter_upwards [p] with i hi; rw [sign, ite_eq_left hi]
    · apply ht.congr; filter_upwards [p] with i hi; rw [film, ite_eq_left hi]
  next h =>
    have p : Ev i, ¬ (s' i).down = true := by transfer i [hs, h]; rwa [hs]
    constructor
    · apply Represents.one.neg.congr; filter_upwards [p] with i hi; rw [sign, ite_eq_right hi]
    · apply (Represents.one.sub ht).congr
      filter_upwards [p, ne] with i hi ni
      rw [film, ite_eq_right hi, ← div_self ni, ← sub_div]
      congr 1; ring

private def rotated (D : Deck) (R) (s : Excursion.HSpot) :=
  D.pulse.conj (.proper (D.eta 0 s)) (D.size R s)

private lemma rotated_eq (D : Deck) (R s t) :
    (D.play R 0 s).f t = (rotated D R s).f (Excursion.Screen.time s t) ∘ D.anchor R 0 s.anc ∧
    (D.play R 0 s).cmd t = direction s • (rotated D R s).cmd (Excursion.Screen.time s t) := by
  simp only [Deck.play, Deck.edge, Excursion.Screen.time, direction]
  split
  · rw [one_smul]; exact ⟨rfl, rfl⟩
  · rw [show 1 - t = 1 + (-1) * t by ring]
    exact ⟨rfl, rfl⟩

private lemma Shot.read_row [Play.Laws] [VJet.ColFunctions]
    (h : Shot D T r R) {G} (m : Matches D.pulse G)
    (hs : Hyper.mk s' = s) (fit : D.s.fits s.depth)
    {a z u : RepresentativeSequence ℝ} {f v : RepresentativeSequence (R3 → R3)} {t d : 𝓡}
    (hd : Represents (fun i => z i - a i) d) (pd : 0 < d)
    (ht : Represents (fun i => (u i - a i) / (z i - a i)) t)
    {P : RepresentativeSequence ℝ}
    (row : Ev i, Formula (T i) (r i) (G i) (P i) (u i) (f i) (v i) (s' i) (a i) (z i)) :
    Readout f v ((D.play R 0 s).f t) (d⁻¹ • (D.play R 0 s).cmd t) := by
  have anc : Hyper.mk (fun i => (s' i).anc) = s.anc := by transfer i [hs]; rw [hs]
  obtain ⟨_, l⟩ := h.taken
  have fit' : D.s.fits s.anc.length := by
    rw [show s.anc.length = s.depth by transfer i; rfl]
    exact fit
  have ang : Represents (fun i => (T i).tilt (s' i).anc (s' i).angle) (D.eta 0 s) := by
    rw [Deck.eta, neg_zero, zero_add]
    exact l.tilt fit' anc (by transfer i [hs]; rw [hs])
  have sc : Represents (fun i => scale (T i) (r i) (s' i)) (D.size R s) :=
    h.radius.mul (l.size fit (by transfer i [hs]; rw [hs]))
  obtain ⟨sg, tu⟩ := represents_film hs ht (by
    filter_upwards [Represents.zero.lt hd pd] with i hi; exact hi.ne')
  have rd := read_dress m ang sc (mul_pos h.pos (D.s.size_pos fit))
    (by rw [Deck.size, norm_mul, h.norm, one_mul, D.s.norm_size fit])
    _ _ _ hd pd.ne' tu
  rw [(rotated_eq ..).1, (rotated_eq ..).2, smul_comm]
  constructor
  · intro y x hx
    apply (rd.pose (h.anchor_f anc fit' hx)).congr
    filter_upwards [row] with i ri
    rw [ri.pose]; rfl
  · intro y x hx nx
    rw [VJet.ceval_smul]
    apply ((rd.velocity hx nx).smul sg).congr
    filter_upwards [row] with i ri
    rw [ri.vel]; rfl

end

/-! ## Projecting the reel -/

variable {U : Excursion.Schedule Excursion.Spot} {tick : ℝ} {a β : RepresentativeSequence ℝ} {A B : 𝓡}

lemma represents_finish (h : U.timeH.Slow) {w} (hw : Hyper.mk w = U)
    (ha : Represents a A) (hb : Represents β B) :
    Represents (fun i => finish (w i) (a i) (β i)) (A + B * U.time) := by
  apply ha.add
  apply hb.mul
  subst U
  exact Hyper.projectsTo_mk.mp h.moderate.represents

private lemma represents_stamp (p : U.Performs tick) (ha : Represents a A) (hb : Represents β B)
    {j' j} (hj : Hyper.mk j' = j) :
    Represents (fun i => stamp (U.seq i) (a i) (β i) (j' i)) (A + B * U.runs.t j) := by
  rw [p.runs_t]
  unfold stamp
  exact represents_finish (p.slow_take _) (by transfer i [hj]; rw [hj]) ha hb

private lemma row_time (p : U.Performs tick) (ha : Represents a A) (hb : Represents β B) (pos : 0 < B)
    {u t} (ht : Represents u t) {j' j} (hj : Hyper.mk j' = j) (len : j < U.length) :
    let s := fun i => stamp (U.seq i) (a i) (β i) (j' i)
    let z := fun i => stamp (U.seq i) (a i) (β i) (j' i + 1)
    let τ := -A / B + B⁻¹ * t
    (Ev i, u i ∈ Icc (s i) (z i)) →
    0 < B * U.runs.dur j ∧
    Represents (fun i => z i - s i) (B * U.runs.dur j) ∧
    τ ∈ thicken tick (U.runs.row j) ∧
    Represents (fun i => (u i - s i) / (z i - s i)) (U.runs.phase j τ) := by
  dsimp only
  rw [show -A / B + B⁻¹ * t = (t - A) / B by ring]
  intro h
  have hs := represents_stamp p ha hb hj
  have hz := represents_stamp p ha hb
    (show Hyper.mk (fun i => j' i + 1) = j + 1 by transfer i [hj]; rw [hj])
  have d := mul_pos pos (U.runs.dur_pos (by rwa [p.runs_n] : j < U.runs.n))
  have eq : B * U.runs.dur j = (A + B * U.runs.t (j + 1)) - (A + B * U.runs.t j) := by
    rw [Timeline.dur, mul_sub, add_sub_add_left_eq_sub]
  have hd := eq.symm ▸ hz.sub hs
  refine ⟨d, hd, subset_thicken p.min (U.runs.seg_row ⟨?_, ?_⟩), ?_⟩
  · rw [le_div_iff₀' pos, le_sub_iff_add_le']
    exact hs.le ht (h.mono fun _ m => m.1)
  · rw [div_le_iff₀' pos, sub_le_iff_le_add']
    exact ht.le hz (h.mono fun _ m => m.2)
  · rw [Timeline.phase, div_sub' pos.ne', ← div_mul_eq_div_div, sub_sub]
    exact (ht.sub hs).div hd d.ne'

/-- Matching the anchored motion. No explicit match of the starting
addresses required: compare *current* formulas. -/
lemma read_reel [Play.Laws] [VJet.ColFunctions]
    {D T r R G} (shot : Shot D T r R) (m : Matches D.pulse G)
    {W ε H l k} (can : D.Can R U tick H l k)
    (rep : D.Replays W ε R U tick H l k)
    (ha : Represents a A) (hb : Represents β B) (pos : 0 < B)
    {b : RepresentativeSequence TierBudgets}
      {o : RepresentativeSequence Booth}
      {M : RepresentativeSequence Motion} {l' k' : RepresentativeSequence (List Ang)}
    (plays : Ev i,
      Reel (T i) (r i) (G i) (b i) (o i) (U.seq i) (l' i) (k' i) (a i) (β i) (M i))
    {u : RepresentativeSequence ℝ} {t}
      (hu : Ev i, u i ∈ Icc (a i) (finish (U.seq i) (a i) (β i))) (ht : Represents u t) :
    let P := (D.replay R 0 U).inTime (-A / B) B⁻¹
    Readout (fun i => M i (u i) ∘ anchor (T i) (r i) (l' i) 1)
      (fun i => (M i).velocity (u i)) (P.f t) (P.cmd t) := by
  intro P
  -- Project actual row indices. Thus also on the correct row of `Deck.replay`.
  obtain ⟨j, hj⟩ := (plays.and hu).mono (fun i h => h.1.row _ h.2)
    |> holds_exists.mp
  obtain ⟨len, row⟩ := holds_and.mp hj
  have n : Hyper.mk j < U.length := by transfer i [len]; exact len
  obtain ⟨d, hd, slot, phase⟩ := row_time can.performs ha hb pos ht rfl n
    (row.mono fun i h => h.mem)
  have cheap := can.depth n
  simp only [P, Play.inTime, rep.f _ n slot, rep.cmd _ n slot, smul_smul, ← mul_inv]
  exact shot.read_row m (by transfer i; rfl) (can.fits.mono cheap.le) hd d phase row

end VorticityPreparation.LaunchDepth.Cinema

end

end OAI.MathematicalPhysics.NavierStokes
