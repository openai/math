module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Rank
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Stages


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField SupplementaryPaths Ports Cadence Set Filter Topology Matrix
open scoped FastCol Matrix.Norms.Elementwise

set_option autoImplicit false
variable [Scale]

/-! ## Splicing a candidate short turn -/

variable {c : Comparison} {b k g : AsymptoticVector3} {F F' : 𝓡 → AsymptoticMatrix3}
variable {v v' : 𝓡 → AsymptoticVector3}

/-- Covering the short path by the first band and common suffix. -/
structure Seam (c : Comparison) (B : Set 𝓡) : Prop where
  cover : B ∪ c.S = c.U'
  launch : c.a' ∈ B
  open_long : IsOpen c.U
  open_short : IsOpen c.U'
  open_start : OpenRep B
  open_tail : OpenRep c.S
  ord_start : B.OrdConnected
  ord_tail : c.S.OrdConnected
  both : (B ∩ c.S).Nonempty

/-- Given agreement of the shear integrals on the overlap, splice a
candidate turn: use short on the band, long on the suffix. By
short-path uniqueness this gives agreement on the whole suffix. -/
lemma Seam.zip {B : Set 𝓡}
    (h : Seam c B) (val : Valid c F F')
    (l : Turn c.U c.a b F k g v) (s : Turn c.U' c.a' b F' k g v')
    (uniq : ∀ w, Turn c.U' c.a' b F' k g w → EqOn w v' c.U')
    (zip : ∀ t ∈ B ∩ c.S, intervalIntegral c.a t v = intervalIntegral c.a' t v') :
    EqOn v v' c.S ∧ (∀ t ∈ c.S, intervalIntegral c.a t v = intervalIntegral c.a' t v') := by
  classical
  let o := val.ok
  have rate : EqOn v v' (B ∩ c.S) := by
    intro t ht
    have a := o.sub ht.2
    have d := o.sub' ht.2
    have L := (hasDerivWithinAt_intervalIntegral o.ord l.reg.ni o.mem a).hasDerivAt
      (h.open_long.mem_nhds a)
    have S := (hasDerivWithinAt_intervalIntegral o.ord' s.reg.ni o.mem' d).hasDerivAt
      (h.open_short.mem_nhds d)
    apply L.unique
    apply S.congr_of_eventuallyEq
    exact mem_of_superset ((h.open_start.inter h.open_tail).isOpen.mem_nhds ht) zip
  let w := c.S.piecewise v v'
  have left : EqOn w v' B := by
    intro t ht
    exact ite_eq_right_iff.mpr fun ht' => rate ⟨ht, ht'⟩
  have right : EqOn w v c.S := c.S.piecewise_eqOn ..
  have sub : B ⊆ c.U' := h.cover ▸ subset_union_left
  have reg : RegularOn w c.U' := h.cover ▸ ((s.reg.mono sub).congr left).union
    ((l.reg.mono o.sub).congr right) h.open_start h.open_tail
  have c1 t (ht : t ∈ B) : intervalIntegral c.a' t w = intervalIntegral c.a' t v' :=
    intervalIntegral_congr (left.mono (h.ord_start.uIcc_subset h.launch ht))
  have c2 t (ht : t ∈ c.S) : intervalIntegral c.a' t w = intervalIntegral c.a t v := by
    obtain ⟨x, hx⟩ := h.both
    have back := h.ord_tail.uIcc_subset hx.2 ht
    rw [← reg.ni.intervalIntegral_adjacent o.ord' o.mem' (sub hx.1) (o.sub' ht), c1 x hx.1,
      ← zip x hx, intervalIntegral_congr (right.mono back)]
    exact l.reg.ni.intervalIntegral_adjacent o.ord o.mem (o.sub hx.2) (o.sub ht)
  have tw : Turn c.U' c.a' b F' k g w := by
    refine ⟨reg, ?_, ?_⟩
    · rw [← h.cover]
      rintro t (ht | ht)
      · rw [left ht]; exact s.tan _ (sub ht)
      · rw [right ht]; exact l.tan _ (o.sub ht)
    · rw [← h.cover]
      rintro t (ht | ht)
      · rw [left ht, c1 t ht]; exact s.test _ (sub ht)
      · rw [right ht, c2 t ht, ← val.eq ht]; exact l.test _ (o.sub ht)
  exact ⟨right.symm.trans ((uniq _ tw).mono o.sub'), fun t ht =>
    (c2 t ht).symm.trans (intervalIntegral_congr
      ((uniq _ tw).mono (o.ord'.uIcc_subset o.mem' (o.sub' ht))))⟩

abbrev step (a F k v) := Stroke.child ⟨F, k, v⟩ a

lemma PathOK.step {U : Set 𝓡} {a : 𝓡}
    (ok : PathOK U F) (u : UniqueDiffOn 𝓡 U) (ord : U.OrdConnected) (ha : a ∈ U)
    (l : Turn U a b F k g v) :
    PathOK U (step a F k v) :=
  let h : Stroke.Good ⟨F, k, v⟩ U := ⟨u, ord, ok.reg, ok.det, l.reg, l.tan⟩
  ⟨h.child_reg ha, fun _ => h.child_det ha⟩

lemma Valid.step (val : Valid c F F')
    (l : Turn c.U c.a b F k g v) (s : Turn c.U' c.a' b F' k g v')
    (eq : ∀ t ∈ c.S, intervalIntegral c.a t v = intervalIntegral c.a' t v') :
    Valid c (step c.a F k v) (step c.a' F' k v') := by
  have o := val.ok
  refine ⟨o, val.long.step o.unique o.ord o.mem l, val.short.step o.unique' o.ord' o.mem' s, ?_⟩
  exact fun t ht => congrArg₂ (fun M y => M * DB.shear y k) (val.eq ht) (eq t ht)

/-! ## Following one piece -/

/-- On a patch, compare to the fixed path F on every closed
interval from patch entry τ. -/
def Follows (J : Set 𝓡) (τ : 𝓡) (A : Sample) (F : 𝓡 → AsymptoticMatrix3) : Prop :=
  ∀ t ∈ J, Tracks (through (uIcc τ t)) (Function.uncurry A) (fun i => F i.2)

/-- Shear comparison (slip converges to the turn integral at t). -/
def Converges (k : AsymptoticVector3) (A B : Sample)
    (a : 𝓡) (v : 𝓡 → AsymptoticVector3) (t : 𝓡) : Prop :=
  Tendsto (fun n => Layer.slip k A B n t) atTop (𝓝 (intervalIntegral a t v))

section
variable {U J D : Set 𝓡} {a τ : 𝓡} {A B A' B' : Sample}

def LayerOn (U : Set 𝓡) (b k g : AsymptoticVector3) (A B : Sample) : Prop :=
  ∃ r : Season U, Layer r b k g A B

/-- Comparing on J ⊆ U ∩ D, from τ ∈ J. Sample on U; turn lives on D. -/
structure Link (U J : Set 𝓡) (τ : 𝓡) (D : Set 𝓡) (a : 𝓡) : Prop where
  domain : D.OrdConnected
  start : a ∈ D
  patch : J.OrdConnected
  base : τ ∈ J
  sub : J ⊆ U
  sub' : J ⊆ D

lemma LayerOn.init (l : LayerOn U b k g A B)
    (link : Link U J τ D a) (eq : ∀ n, EqOn (A n) F J) : Follows J τ A F := by
  obtain ⟨_, h⟩ := l
  intro t ht
  have sub := link.patch.uIcc_subset link.base ht
  exact (h.older.bounded.mono (through_mono (sub.trans link.sub))).congr_right
    ((through_mem _).mono fun _ hi => eq _ (sub hi))

lemma LayerOn.pass (l : LayerOn U b k g A B)
    (link : Link U J τ D a) (turn : Turn D a b F k g v)
    (tr : Follows J τ A F) (start : Converges k A B a v τ) :
    Follows J τ B (step a F k v) ∧ ∀ t ∈ J, Converges k A B a v t := by
  obtain ⟨_, h⟩ := l
  have main t (ht : t ∈ J) :=
    let sub := link.patch.uIcc_subset link.base ht
    h.compare turn (sub.trans link.sub) (sub.trans link.sub') (tr t ht) link.domain link.start start
  exact ⟨fun t ht => (main t ht).2, fun t ht => (main t ht).1⟩

lemma converge_self (h : ∀ n, A n a = B n a) : Converges k A B a v a := by
  simp [Converges, Layer.slip, h, Layer.pickup_self]

lemma Converges.transfer {t} (c : Converges k A B a v t)
    (e : ∀ n, A n t = A' n t) (e' : ∀ n, B n t = B' n t) :
    Converges k A' B' a v t :=
  Tendsto.congr (fun n => congrArg₂ (Layer.pickup k) (e n) (e' n)) c

end

/-! ## Timeline -/

variable [Params]

namespace PathPair
variable (q : PathPair) (i : ℕ)

/-- Euler band. -/
def band : Set 𝓡 := if i < q.shallow then (LaunchDepth.Track.pairBand q.track)
    i else (LaunchDepth.Track.shortBand q.track) i

/-- Part of band used in long path. -/
def strip := q.roll.patch q.deep i

/-- Entry time there. -/
def entry := if q.deep = i then q.track.start i else q.track.gate i

variable {q i}
lemma pair (hi : i < q.shallow) : q.band i = (LaunchDepth.Track.pairBand q.track) i := ite_eq_left hi
lemma short (q : PathPair) : q.band q.shallow =
    (LaunchDepth.Track.shortBand q.track) q.shallow := ite_eq_right (lt_irrefl _)

local notation "lastBand" => (q.band q.shallow)

private lemma touch (t : 𝓡) : ‖t - t‖ < Cadence.collar := by
  rw [sub_self, norm_zero]
  exact Real.exp_pos _

namespace Layout

variable {w ε : ℝ} (h : q.Layout w ε)
include h

lemma short_sub : lastBand ⊆ q.comparison.U' := by
  rw [q.short]
  exact (h.roll.short_piece le_rfl).trans h.roll.piece_screen

lemma seam : Seam q.comparison lastBand where
  cover := Subset.antisymm (union_subset h.short_sub h.ok.sub') (by
    rw [q.short]
    intro t ht
    obtain ⟨a, m⟩ : t ∈ Ports.hours ∩ (LaunchDepth.Track.path q.roll.c) q.roll.k := ht
    rw [h.roll.route.path h.roll.le] at m
    exact m.imp id fun s => ⟨a, s⟩)
  launch := by rw [q.short]; exact h.roll.start_short le_rfl
  open_long := q.long_open
  open_short := q.short_open
  open_start := by rw [q.short]; exact LaunchDepth.Track.open_shortBand q.track _
  open_tail := hours_openRep.inter (LaunchDepth.Track.open_suffixBand q.track _)
  ord_start := by rw [q.short]; exact LaunchDepth.Track.ord_shortBand q.track _
  ord_tail := hours_ord.inter (LaunchDepth.Track.ord_suffixBand q.track _)
  both := by
    refine ⟨q.track.gate q.shallow, ?_⟩
    have m : q.track.gate q.shallow ∈ lastBand := by
      rw [q.short]
      exact h.roll.collar_short le_rfl (touch _)
    exact ⟨m, (h.short_sub m).1, ((h.roll.route.gate_overlap _ _).mpr (touch _)).2⟩

lemma shortLink : Link lastBand lastBand q.comparison.a' q.comparison.U' q.comparison.a' :=
  ⟨h.ok.ord', h.ok.mem', h.seam.ord_start, h.seam.launch, subset_rfl, h.short_sub⟩

lemma longLink (di : q.deep ≤ i) (hi : i < q.shallow) :
    Link (q.band i) (q.strip i) (q.entry i) q.comparison.U q.comparison.a := by
  refine ⟨h.ok.ord, h.ok.mem, ?_, ?_, ?_, h.roll.patch_screen di hi.le⟩
  · rw [strip, Roll.patch, Roll.leg hi]
    split
    · exact LaunchDepth.Track.ord_pairBand q.track _
    · exact (LaunchDepth.Track.ord_pairBand q.track _).inter
        (LaunchDepth.Track.ord_suffixBand q.track _)
  · rw [entry, strip]; split
    · next e => rw [e, q.roll.self]; exact h.roll.start_piece hi.le
    · exact h.roll.collar_patch hi.le (touch _)
  · rw [pair hi]
    exact Roll.patch_piece.trans (Roll.leg hi).subset

lemma collar {t} (m : t ∈ lastBand ∩ q.comparison.S) :
    ‖t - q.track.gate q.shallow‖ < Cadence.collar := by
  have a : t ∈ (LaunchDepth.Track.shortBand q.roll.c) q.roll.k := q.short ▸ m.1
  rw [h.roll.route.short h.roll.le] at a
  exact (h.roll.route.gate_overlap _ _).mp ⟨a.2, m.2.2⟩

end Layout

end PathPair

/-! ## Record and synchronization across the strips -/

abbrev Slot := Fin 128
abbrev Node := Fin 129

structure Test (c : Comparison) where
  k : AsymptoticVector3
  g : AsymptoticVector3
  ok : Licensed c k g

/-- Prescribe k and g for each new stroke. -/
abbrev Program (q : PathPair) := Slot → Test q.comparison

variable {q : PathPair} {prog : Program q} {w ε : ℝ}

/-- Samples as above for each node (number of strokes), on each band.
`A j i n t` is the matrix at node j, band i, sequence index n and
time t. At band launch it's independent of j; across bands it
matches through the collar of the joining gate. -/
structure Record (prog : Program q) where
  spin : Node → AsymptoticVector3
  A : Node → ℕ → Sample
  advance (j : Slot) : spin j.succ = spin j.castSucc + (prog j).k ⨯₃ (prog j).g
  layer {i} : i ≤ q.shallow → ∀ j : Slot,
    LayerOn (q.band i) (spin j.castSucc) (prog j).k (prog j).g (A j.castSucc i) (A j.succ i)
  base {i} : i ≤ q.shallow → ∀ (j : Slot) n,
    A j.castSucc i n (q.track.start i) = A j.succ i n (q.track.start i)
  relay {i t} : i < q.shallow → ‖t - q.track.gate (i + 1)‖ < Cadence.collar →
    ∀ j n, A j i n t = A j (i + 1) n t

namespace Record
variable (r : Record prog)

local notation "B" => (q.band q.shallow)

/-- At node j the samples follow the two fixed paths. -/
structure Synced (j : Node) (b : AsymptoticVector3) (F F' : 𝓡 → AsymptoticMatrix3) : Prop where
  curl : r.spin j = b
  long {i} : q.deep ≤ i → i < q.shallow →
    Follows (q.strip i) (q.entry i) (r.A j i) F
  short : Follows B q.comparison.a' (r.A j q.shallow) F'

variable {r} (h : q.Layout w ε)
include h

/-- Propagate by one turn. On each long strip and on the short band
the slip converges to the respective integral; so the integrals
agree through the overlap of the suffix with the short band. -/
lemma pass {j : Slot} (s : r.Synced j.castSucc b F F')
    (hk : (prog j).k = k) (hg : (prog j).g = g)
    (l : Turn q.comparison.U q.comparison.a b F k g v)
    (l' : Turn q.comparison.U' q.comparison.a' b F' k g v') :
    r.Synced j.succ (b + k ⨯₃ g)
      (step q.comparison.a F k v) (step q.comparison.a' F' k v') ∧
      ∀ t ∈ B ∩ q.comparison.S, intervalIntegral q.comparison.a t v =
        intervalIntegral q.comparison.a' t v' := by
  have lift {i} (hi : i ≤ q.shallow) := r.layer hi j
  simp only [s.curl, hk, hg] at lift
  let cv i := Converges k (r.A j.castSucc i) (r.A j.succ i) q.comparison.a v
  have cross {i t} (hi : i < q.shallow) (ht : ‖t - q.track.gate (i + 1)‖ < Cadence.collar)
      (a : cv i t) : cv (i + 1) t :=
    a.transfer (r.relay hi ht _) (r.relay hi ht _)
  -- Start on the deepest band with slip 0. Then pass through
  -- successive strips, transferring comparison at the next gate.
  have launch {i} (di : q.deep ≤ i) (hi : i < q.shallow) : cv i (q.entry i) := by
    induction i, di using Nat.le_induction with
    | base =>
      rw [PathPair.entry, ite_eq_left rfl]
      exact converge_self (r.base hi.le j)
    | succ i di ih =>
      rw [PathPair.entry, ite_eq_right (Nat.lt_succ_of_le di).ne]
      have pi := Nat.lt_of_succ_lt hi
      have this := (lift pi.le).pass (h.longLink di pi) l (s.long di pi) (ih pi)
      exact cross pi (PathPair.touch _) (this.2 _ (h.roll.collar_left pi (PathPair.touch _)))
  have front {i} (di : q.deep ≤ i) (hi : i < q.shallow) :=
    (lift hi.le).pass (h.longLink di hi) l (s.long di hi) (launch di hi)
  have back := (lift le_rfl).pass h.shortLink l' s.short (converge_self (r.base le_rfl j))
  constructor
  · exact ⟨by rw [r.advance, s.curl, hk, hg], fun di hi => (front di hi).1, back.1⟩
  · intro t ht
    suffices a : cv q.shallow t from tendsto_nhds_unique a (back.2 t ht.1)
    let i := q.shallow - 1
    have di : q.deep ≤ i := Nat.le_sub_one_of_lt h.jumps
    have e : i + 1 = q.shallow := Nat.sub_add_cancel ((Nat.zero_le _).trans_lt h.jumps)
    have hi : i < q.shallow := e.le
    have hm : ‖t - q.track.gate (i + 1)‖ < Cadence.collar := by rw [e]; exact h.collar ht
    rw [← e]
    exact cross hi hm ((front di hi).2 t (h.roll.collar_left hi hm))

end Record

/-! ## Agreement -/

section
variable (recorder : ∀ p : Program q, Record p)

/-- We have a history (program prefix, length j = 128 − n);
for every program extending it, the record is synced there. -/
def Playing : Invariant := fun n b F F' =>
  Valid q.comparison F F' ∧
  ∃ (p : Program q) (j : Node), j.val + n = 128 ∧
    ∀ p', (∀ i : Slot, i.val < j.val → p' i = p i) → (recorder p').Synced j b F F'

lemma played_law (h : q.Layout w ε) : Law q.comparison (Playing recorder) := by
  refine ⟨fun m => m.1, ?_⟩
  rintro n b F F' k g v v' ⟨val, p, j0, eqn, sync⟩ ok l s uniq
  let j : Slot := ⟨j0.val, by omega⟩
  let t : Test q.comparison := ⟨k, g, ok⟩
  let new := Function.update p j t
  have agree (p' : Program q) (a : ∀ i : Slot, i.val < j.val + 1 → p' i = new i) :
      (recorder p').Synced j.succ (b + k ⨯₃ g)
        (step q.comparison.a F k v) (step q.comparison.a' F' k v') ∧
      ∀ t ∈ q.band q.shallow ∩ q.comparison.S, intervalIntegral q.comparison.a t v =
        intervalIntegral q.comparison.a' t v' := by
    have e : p' j = t := (a j (Nat.lt_succ_self _)).trans (Function.update_self ..)
    exact Record.pass h (j := j) (sync p' fun i hi =>
      (a i (Nat.lt_succ_of_lt hi)).trans (Function.update_of_ne (Fin.ne_of_lt hi) ..))
      (congrArg Test.k e) (congrArg Test.g e) l s
  -- One such record suffices for collar agreement, hence zip!
  obtain ⟨a, d⟩ := h.seam.zip val l s uniq (agree new (fun _ _ => rfl)).2
  exact ⟨a, d, val.step l s d, new, j.succ,
    show j0.val + 1 + n = 128 by omega,
    fun p' h => (agree p' h).1⟩

end

lemma Test.exists_test (h : q.Layout w ε) : Nonempty (Test q.comparison) := by
  let k : AsymptoticVector3 := ![1, 0, 0]
  refine ⟨k, 0, ⟨⟨fun e => one_ne_zero (congrFun e 0), ?_⟩, by simp, by simpa using h.ok.fee_pos.le⟩⟩
  change ‖(0 : 𝓡)‖ ≤ _ * _
  rw [norm_zero]
  exact mul_nonneg (pow_nonneg h.floor_pos.le 3) (norm_nonneg _)

/-- If every program has a record synced initially, we have agreement. -/
theorem recorded (h : q.Layout w ε) (val : Valid q.comparison F F')
    (realize : ∀ prog : Program q, ∃ r : Record prog, r.Synced 0 b F F') :
    Agreement q.comparison 128 b F F' := by
  choose recorder recd using realize
  obtain ⟨t⟩ := Test.exists_test h
  exact ⟨_, played_law recorder h, val, (fun _ => t), 0, rfl,
    fun p _ => recd p⟩

end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes
