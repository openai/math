module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session.SessionTour
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.Analytic

/-!
# Compiler

Connect all finite throughs, transfers and links once a sufficiently
accurate session is available. This is the step that installs the requested
motions, using `Wiring` for the placement of instructions and `BiasSpec` for
lift reproduction. For estimates and prediction on the resulting tours,
see `SessionTour`.
-/

/-!
## Wiring an installation

Use the synchronized compiler. Arbitrarily many requested instructions
and transfers then fit into three distinguished phases, even though all
renewal is via cyclic throughs and two links. This is the geometric and
nominal part of the compiler; here we don't yet have the root return.

* Compile after doubling the seat radius.
* Choose work W, then phase paths for all throughs (W to W),
  sends (W to sending seat) and receives (receiving seat to W).
  These paths have the requested or inverse-requested semantics as
  appropriate, including scalar lift, and through paths visit edges
  with identical multiplicities.
* Choose small buffers with the same properties and all necessary
  separation.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wiring
open Renewal Sync Set Metric Filter
open scoped Topology

variable {d : ℕ}

section

def src (δ : ℝ) (t : SyncBranch d) := cthickening δ t.dom

def dst (δ : ℝ) (t : SyncBranch d) := t.word.act '' src δ t

/-- Physical phase and path choices; no data depend on depth. -/
structure Wires (m : Machine d) where
  work : m.Phase
  thru : SyncBranch d → List m.Edge
  leg : Bool → SyncBranch d → List m.Edge

variable {m : Machine d}

def Wires.phase (w : Wires m) : Option Bool → m.Phase
  | none => w.work
  | some b => m.port b

structure Wires.Prepared (w : Wires m) (r : SyncReq d) (δ : ℝ) : Prop where
  inj : Function.Injective w.phase
  thru : ∀ t ∈ r.thru,
    Realizes w.work w.work (w.thru t) (src δ t) t.word
  send : ∀ t ∈ r.send,
    Realizes w.work (m.port false) (w.leg false t) (dst δ t) t.word.rev
  recv : ∀ t ∈ r.recv,
    Realizes (m.port true) w.work (w.leg true t) (src δ t) t.word
  perm : ∀ t ∈ r.thru, ∀ t' ∈ r.thru, (w.thru t).Perm (w.thru t')

end

variable {m : Machine d}

/-! ## Pads shrink to the nominal compacta -/

private structure Shrinks (K : Set (PC d)) (f : ℝ → Set (PC d)) : Prop where
  compact : IsCompact K
  small {U} : IsOpen U → K ⊆ U → ∀ᶠ δ in 𝓝 0, f δ ⊆ U

variable {K L : Set (PC d)} {f g : ℝ → Set (PC d)}

private theorem Shrinks.pad (h : Shrinks K f) :
    Shrinks K (fun δ => cthickening δ (f δ)) := by
  refine ⟨h.compact, fun hopen hsub => ?_⟩
  obtain ⟨r, rp, hr⟩ := h.compact.exists_cthickening_subset_open hopen hsub
  obtain ⟨a, ap, ha⟩ := h.compact.cthickening.exists_cthickening_subset_open hopen hr
  have kin := subset_interior_iff_mem_nhdsSet.mpr (cthickening_mem_nhdsSet K rp)
  filter_upwards [gt_mem_nhds ap, h.small isOpen_interior kin] with δ hδ hf
  exact (cthickening_subset_of_subset _ (hf.trans interior_subset)).trans
    ((cthickening_mono hδ.le _).trans ha)

private theorem Shrinks.disjoint (hf : Shrinks K f) (hg : Shrinks L g) (h : Disjoint K L) :
    ∀ᶠ δ in 𝓝 0, Disjoint (f δ) (g δ) := by
  obtain ⟨U,V,oU,oV,hU,hV,sep⟩ := normal_separation hf.compact.isClosed hg.compact.isClosed h
  filter_upwards [hf.small oU hU, hg.small oV hV] with δ
  exact sep.mono

variable {t : SyncBranch d}

private theorem shrinks_src (ht : t.Valid) :
    Shrinks t.dom (fun δ => src δ t) :=
  (show Shrinks t.dom (fun _ => t.dom) from
    ⟨ht.compact, fun _ h => Eventually.of_forall (fun _ => h)⟩).pad

private theorem shrinks_dst (ht : t.Valid) :
    Shrinks t.image (fun δ => dst δ t) := by
  refine ⟨ht.compact.image t.word.continuous_act, fun hopen hsub => ?_⟩
  filter_upwards [(shrinks_src ht).small (hopen.preimage t.word.continuous_act)
    (image_subset_iff.mp hsub)] with δ
  exact image_subset_iff.mpr

/-! ## Obtaining spacing -/

section
variable {l : Filter (Stage d)}
  (grow : Tendsto Stage.room l atTop) (vanish : Tendsto Stage.buffer l (𝓝 0))
  {s : Set (SyncBranch d)}

include grow vanish in
private theorem Shrinks.fits (h : Shrinks K f) :
    ∀ᶠ P in l, f P.buffer ⊆ P.disk := by
  obtain ⟨r, hr⟩ := h.compact.isBounded.subset_ball 0
  filter_upwards [vanish.eventually (h.small isOpen_ball hr),
    grow.eventually (eventually_ge_atTop r)] with P hf hg
  exact hf.trans ((ball_subset_ball hg).trans ball_subset_closedBall)

include grow vanish in
private theorem spaced (hs : SyncReq.Family s) :
    ∀ᶠ P in l, P.Spaced s := by
  have both : ∀ᶠ P in l, ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      Disjoint (P.inBox a) (P.inBox b) ∧ Disjoint (P.outBox a) (P.outBox b) := by
    refine (eventually_all_finite hs.finite).mpr fun a ha =>
      (eventually_all_finite hs.finite).mpr fun b hb =>
      eventually_all.mpr fun ne => ?_
    have h := hs.valid _ ha
    have g := hs.valid _ hb
    exact vanish.eventually <| Eventually.and
      ((shrinks_src h).pad.disjoint (shrinks_src g).pad (hs.dom ha hb ne))
      ((shrinks_dst h).pad.disjoint (shrinks_dst g).pad (hs.image ha hb ne))
  have ins : ∀ᶠ P in l, ∀ t ∈ s, P.inBox t ⊆ P.disk ∧ P.outBox t ⊆ P.disk :=
    (eventually_all_finite hs.finite).mpr fun t ht => Eventually.and
      ((shrinks_src (hs.valid _ ht)).pad.fits grow vanish)
      ((shrinks_dst (hs.valid _ ht)).pad.fits grow vanish)
  filter_upwards [both, ins] with P hp hi
  exact ⟨fun _ ha _ hb h => (hp _ ha _ hb h).1, fun _ ha _ hb h => (hp _ ha _ hb h).2, hi⟩

variable (rad : Tendsto Stage.radix l atTop) {r : SyncReq d}

include vanish rad in
private theorem bands (hs : SyncReq.Family s) (hb : ∀ t ∈ s, t.dom ⊆ r.band) :
    ∀ᶠ P in l, ∀ t ∈ s, ∀ z ∈ P.inBox t,
      ‖z‖ < r.radius ∧ 2*r.radius / P.M ^ 3 + P.buffer < ‖z.1‖ := by
  refine (eventually_all_finite hs.finite).mpr fun t ht => ?_
  have h := hs.valid _ ht
  obtain ⟨x, hx, min⟩ := h.compact.exists_isMinOn h.nonempty continuous_fst.norm.continuousOn
  obtain ⟨c, cp, cl⟩ := exists_between (norm_pos_iff.mpr (hb _ ht hx).2)
  let U : Set (PC d) := {z | ‖z‖ < r.radius} ∩ {z | c < ‖z.1‖}
  have openU : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const continuous_fst.norm)
  have sub : t.dom ⊆ U := fun z hz => ⟨(hb _ ht hz).1, cl.trans_le (min hz)⟩
  have m : Tendsto (fun P => P.M ^ 3) l atTop :=
    (tendsto_pow_atTop (by decide)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp rad)
  have drop := ((tendsto_const_nhds (x := 2*r.radius)).div_atTop m).add vanish
  filter_upwards [drop.eventually (gt_mem_nhds (by simpa using cp : 0 + 0 < c)),
    vanish.eventually ((shrinks_src h).pad.small openU sub)] with P hp fit z hz
  exact ⟨(fit hz).1, hp.trans (fit hz).2⟩

include grow vanish rad in
private theorem spacing (h : r.Valid) :
    ∀ᶠ P in l, P.req = r → P.Spacing := by
  have send : ∀ᶠ P in l, ∀ a ∈ r.send, ∀ b ∈ r.thru, Disjoint (P.outBox a) (P.inBox b) :=
    (eventually_all_finite h.send.finite).mpr fun a ha =>
      (eventually_all_finite h.thru.finite).mpr fun b hb => vanish.eventually <|
        (shrinks_dst (h.send.valid _ ha)).pad.disjoint (shrinks_src (h.thru.valid _ hb)).pad
          (h.send_sep _ ha _ hb)
  have recv : ∀ᶠ P in l, ∀ a ∈ r.recv, ∀ b ∈ r.thru, Disjoint (P.outBox a) (P.outBox b) :=
    (eventually_all_finite h.recv.finite).mpr fun a ha =>
      (eventually_all_finite h.thru.finite).mpr fun b hb => vanish.eventually <|
        (shrinks_dst (h.recv.valid _ ha)).pad.disjoint (shrinks_dst (h.thru.valid _ hb)).pad
          (h.recv_sep _ ha _ hb)
  filter_upwards [grow.eventually (eventually_ge_atTop (4*r.radius)), send, recv,
    spaced grow vanish h.thru, spaced grow vanish h.send, spaced grow vanish h.recv,
    bands vanish rad h.send h.send_band, bands vanish rad h.recv h.recv_band]
    with P room sd rv thru s r' bs br he
  subst r
  exact ⟨room, thru, (by rintro (_|_); exact s; exact r'), sd, rv,
    (by rintro (_|_); exact bs; exact br)⟩

end

variable {r : SyncReq d}

/-- First choose how much room, then how large a radix, then small buffers. -/
private theorem space (h : r.Valid) :
    ∃ B, ∀ᶠ k in atTop, ∀ᶠ δ in 𝓝 0,
      ∀ P : Stage d, P.req = r → B ≤ P.room → P.radix = k → P.buffer = δ → P.Spacing := by
  let proj (P : Stage d) := (P.room, P.radix, P.buffer)
  have look : Tendsto proj _ (atTop ×ˢ atTop ×ˢ 𝓝 0) := tendsto_comap
  obtain ⟨_, grow, _, rad, hn⟩ := eventually_prod_iff.mp (eventually_comap.mp
    (spacing look.fst look.snd.snd look.snd.fst h))
  obtain ⟨B, hB⟩ := eventually_atTop.1 grow
  refine ⟨B, ?_⟩
  filter_upwards [rad.curry] with k hk
  filter_upwards [hk] with δ hδ P req room
  rintro rfl rfl
  exact hn (hB _ room) hδ P rfl req

/-! ## Paths -/

private theorem Shrinks.realizes (h : Shrinks K f)
    {a b : m.Phase} {l w} (estimate : Sync.Estimate) (hm : m.Regular)
    (p : Realizes a b l K w) :
    ∀ᶠ δ in 𝓝 0, Realizes a b l (f δ) w := by
  obtain ⟨ε, ep, ok⟩ := p.thickening estimate hm h.compact
  have sub := subset_interior_iff_mem_nhdsSet.mpr (cthickening_mem_nhdsSet K ep)
  filter_upwards [h.small isOpen_interior sub] with δ hδ
  exact { p with strict := fun z hz => ok.strict z (interior_subset (hδ hz)) }

private theorem prepare (estimate : Sync.Estimate) (hr : r.Valid)
    (hm : m.Regular) {radius} (p : Routes m {r with radius}) :
    ∃ w : Wires m, ∀ᶠ δ in 𝓝 0, w.Prepared r δ := by
  classical
  let thru t := if h : t ∈ r.thru then p.thru ⟨t,h⟩ else []
  let sd t := if h : t ∈ r.send then p.send ⟨t,h⟩ else []
  let rv t := if h : t ∈ r.recv then p.recv ⟨t,h⟩ else []
  refine ⟨⟨p.W, thru, fun b => bif b then rv else sd⟩, ?_⟩
  have t : ∀ᶠ δ in 𝓝 0, ∀ z ∈ r.thru, Realizes p.W p.W (thru z) (src δ z) z.word := by
    refine (eventually_all_finite hr.thru.finite).mpr fun z hz => ?_
    simp only [thru, dite_eq_left hz]
    exact (shrinks_src (hr.thru.valid _ hz)).realizes estimate hm (p.thru_ok ⟨z,hz⟩)
  have s : ∀ᶠ δ in 𝓝 0, ∀ z ∈ r.send, Realizes p.W m.gate (sd z) (dst δ z) z.word.rev := by
    refine (eventually_all_finite hr.send.finite).mpr fun z hz => ?_
    simp only [sd, dite_eq_left hz]
    exact (shrinks_dst (hr.send.valid _ hz)).realizes estimate hm (p.send_ok ⟨z,hz⟩)
  have v : ∀ᶠ δ in 𝓝 0, ∀ z ∈ r.recv,
      Realizes (m.next m.gate) p.W (rv z) (src δ z) z.word := by
    refine (eventually_all_finite hr.recv.finite).mpr fun z hz => ?_
    simp only [rv, dite_eq_left hz]
    exact (shrinks_src (hr.recv.valid _ hz)).realizes estimate hm (p.recv_ok ⟨z,hz⟩)
  filter_upwards [t, s, v] with δ ht hs hv
  refine ⟨?_, ht, hs, hv, ?_⟩
  · rintro (_|(_|_)) (_|(_|_)) h
    · rfl
    · exact (p.send_ne h).elim
    · exact (p.recv_ne h).elim
    · exact (p.send_ne h.symm).elim
    · rfl
    · exact (p.gate_ne h).elim
    · exact (p.recv_ne h.symm).elim
    · exact (p.gate_ne h.symm).elim
    · rfl
  · intro z hz y hy
    change (thru z).Perm (thru y)
    simp only [thru, dite_eq_left hz, dite_eq_left hy]
    exact p.perm _ _

/-- Pre-compilation. Wires and buffer with all separation properties. -/
private theorem prepare_request (sync : Sync.Spec) (estimate : Sync.Estimate)
    (hd : 2 ≤ d) (hr : r.Valid) (room : ℝ) :
    ∃ q : Request d, q.Valid ∧ q.radius = 2*r.radius ∧
    ∀ᶠ k in atTop, ∀ m : Machine d, m.Enlarges q →
      room < m.radius ∧ ∃ (w : Wires m), ∃ δ > 0, w.Prepared r δ ∧
      ∀ P : Stage d, P.req = r → P.room = m.radius → P.radix = k → P.buffer = δ →
        P.Spacing := by
  obtain ⟨B, sp⟩ := space hr
  let r' := {r with radius := 2*r.radius}
  have lt : r.radius < r'.radius :=
    (lt_add_of_pos_right _ hr.pos).trans_eq (two_mul r.radius).symm
  have sub : r.band ⊆ r'.band := fun _ h => ⟨h.1.trans lt, h.2⟩
  have h : r'.Valid := {
    hr with
    pos := hr.pos.trans lt
    send_band := fun z hz => (hr.send_band z hz).trans sub
    recv_band := fun z hz => (hr.recv_band z hz).trans sub
  }
  obtain ⟨q, valid, radius, compile⟩ := sync d hd _ h (max room B)
  refine ⟨q, valid, radius, ?_⟩
  filter_upwards [sp] with k hk
  intro m hm
  obtain ⟨big, ⟨p⟩⟩ := compile _ hm
  obtain ⟨w, hw⟩ := prepare estimate hr hm.toRegular p
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, dp, prepared, spac⟩ :=
    (pos.and ((hw.and hk).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨rlt, blt⟩ := max_lt_iff.mp big
  exact ⟨rlt, w, δ, dp, prepared, fun P req sz => spac P req (blt.le.trans sz.ge)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wiring

/-! ## Realizing the wiring -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal Sync Wiring Set Filter
open scoped Topology

/-- Seeds may be chosen so biases are accessible. -/
private theorem seed_spec :
  ∀ {d} {m : Machine d} {D : Session m}, D.Valid → D.Fast →
    ∃ seed : m.Edge → PC d, (∀ e, seed e ∈ e.K) ∧
      (∀ l, DepthNC (D.bias seed l) D.patch) ∧
      (∀ l, DepthNC (-D.bias seed l) D.patch) := by
  intro d m D valid fast
  have he := valid.planned.enlarges.edge
  have (e : m.Edge) : ∃ z ∈ e.K, NC.NCConst z := by
    obtain ⟨z, hz, hz'⟩ := DyadPoint.dense.inter_open_nonempty
      (interior e.K) isOpen_interior (he e).nonempty
    exact ⟨z, interior_subset hz, DyadPoint.nc hz'⟩
  choose seed good hseed using this
  have access (l) : DepthNC (D.bias seed l) D.patch := by
    intro α C i p hi poly hp mem
    induction l with
    | nil => exact .zero
    | cons e l ih =>
      have hz : NC.RunsR .nc C (fun _ => seed e) := (hseed e).runsR
      have h := fast.trip e hi poly (.inl (hp.pair hz))
        (mem.mono fun _ h => ⟨h, good e⟩)
      have hK := Trip.RunsAt.K h
      simp only [Session.bias, List.map_cons, List.sum_cons]
      exact (hK.sub ((fast.S hi poly hp mem).mul (hz.word_K (he e).dyadic))).add ih
  refine ⟨seed, good, access, ?_⟩
  intro l α C i p hi poly hp mem
  exact (access l hi poly hp mem).neg

namespace Wiring

variable {d : ℕ} {m : Machine d}

private structure Kit (m : Machine d) where
  r : SyncReq d
  w : Wires m
  buffer : ℝ
  tol : ℝ

variable (k : Kit m)

open Classical in
/-- Representative through itinerary for the common bias. -/
private def Kit.rep : List m.Edge :=
  if h : k.r.thru.Nonempty then k.w.thru h.choose else []

private def Kit.stage (D : Session m) (seed : m.Edge → PC d) : Stage d where
  p := D.p
  patch := D.patch
  req := k.r
  radix := D.radix
  room := m.radius
  buffer := k.buffer
  tolerance := k.tol
  cut := D.cut
  S := D.S
  χ := D.χ
  chart c i := (D.anchor i (k.w.phase c)).push
  thruWord t i := (k.w.thru t).flatMap (D.word i)
  legWord b t i := (k.w.leg b t).flatMap (D.word i)
  linkWord b i := (D.s.linkPath b).flatMap (D.word i)
  bias := D.bias seed k.rep
  legBias b t :=
    let h := D.bias seed (k.w.leg b t)
    bif b then h else -h

/-- One session (with seeds) to use in a compilation. -/
private structure Run (δ : ℝ) (m : Machine d) where
  D : Session m
  valid : D.Valid
  small : D.Small δ
  predict : D.Predictive
  fast : D.Fast
  seed : m.Edge → PC d
  good (e) : seed e ∈ e.K
  access (l) : DepthNC (D.bias seed l) D.patch
  negatives (l) : DepthNC (-D.bias seed l) D.patch

variable {δ : ℝ}

private def Run.stage (run : Run δ m) : Stage d := k.stage run.D run.seed

private structure Working (P : Stage d) (N : ℕ) (t : SyncBranch d)
    (T : ℕ → Trip d) (rev : Bool) (h : ℕ → Param → ℝ) : Prop where
  works : P.Works N 200 t T rev h
  fast : P.FastBranch t T rev
  bound : P.BiasBound 200 h

private theorem finish_track (run : Run δ m) {a b l}
    (path : m.Trail a l b) (ne : l ≠ []) {rev s w h}
    (track : run.D.Tracks a l b rev s w h k.tol) :
    (run.stage k).Track run.D.N 200 s (fun i => run.D.tour i a l b) rev w h ∧
    Trip.FastOn (fun i => run.D.tour i a l b) rev (fun _ => run.D.patch ×ˢ s) := by
  obtain ⟨safe, fast⟩ := Session.cruise run.valid run.predict run.fast path ne track.tight
  exact ⟨⟨⟨safe, fun i => Or.inr (run.valid.tour_nonempty i a ne b)⟩,
    ⟨track.error, track.small⟩, track.scalar⟩, fast⟩

private theorem loosen {P : Stage d} {f} (h : P.BiasBound 2 f) : P.BiasBound 200 f := by
  refine AEst.mono h (Asymptotics.isBigO_of_le _ ?_)
  rintro ⟨i,p⟩
  change ‖(P.τ i ^ 2)⁻¹‖ ≤ ‖(P.τ i ^ 200)⁻¹‖
  have small : P.τ i ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  simp only [norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos (P.τ_pos i)]
  exact inv_anti₀ (pow_pos (P.τ_pos i) _)
    (pow_le_pow_of_le_one (P.τ_pos i).le small (by decide))

section
variable (bias : BiasSpec) (hm : m.Regular) (pt : 0 < k.tol)
include bias hm pt

private theorem forward {t : SyncBranch d} (ht : t.Valid) {a b : m.Phase} {l}
    (realize : Realizes a b l (src k.buffer t) t.word) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ run : Run δ m,
      Working (run.stage k) run.D.N t (fun i => run.D.tour i a l b)
        false (run.D.bias run.seed l) := by
  filter_upwards [bias hm realize ht.compact.cthickening pt] with δ h
  intro run
  obtain ⟨fwd, rev, bound⟩ := h run.valid run.small run.predict run.good
  obtain ⟨f, ff⟩ := finish_track k run realize.trail realize.nonempty fwd
  obtain ⟨g, fg⟩ := finish_track k run realize.trail realize.nonempty rev
  exact ⟨⟨f,g⟩, ⟨ff,fg⟩, loosen bound⟩

private theorem backward {t : SyncBranch d} (ht : t.Valid) {a b : m.Phase} {l}
    (realize : Realizes a b l (dst k.buffer t) t.word.rev) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ run : Run δ m,
      Working (run.stage k) run.D.N t (fun i => run.D.tour i a l b)
        true (-run.D.bias run.seed l) := by
  have compact : IsCompact (dst k.buffer t) :=
    ht.compact.cthickening.image t.word.continuous_act
  have im : t.word.rev.act '' dst k.buffer t = src k.buffer t := by
    rw [dst, image_image]
    simp
  filter_upwards [bias hm realize compact pt] with δ h
  intro run
  obtain ⟨fwd, rev, bound⟩ := h run.valid run.small run.predict run.good
  rw [im, Word.rev_rev] at rev
  have neg : run.D.bias run.seed l = - -run.D.bias run.seed l := (neg_neg _).symm
  rw [neg] at fwd
  obtain ⟨g, fg⟩ := finish_track k run realize.trail realize.nonempty fwd
  obtain ⟨f, ff⟩ := finish_track k run realize.trail realize.nonempty rev
  exact ⟨⟨f,g⟩, ⟨ff,fg⟩, loosen (AEst.neg bound)⟩

private structure Calls (P : Stage d) (N : ℕ) : Prop where
  common : P.BiasBound 200 P.bias
  thru : ∀ t ∈ P.req.thru, Working P N t (P.thru t) false P.bias
  leg (b) : ∀ t ∈ P.legs b, Working P N t (P.leg b t) (!b) (P.legBias b t)

private theorem finite (hr : k.r.Valid) (hw : k.w.Prepared k.r k.buffer) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ run : Run δ m, Calls (run.stage k) run.D.N := by
  have thru : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ k.r.thru, ∀ run : Run δ m,
      Working (run.stage k) run.D.N t ((run.stage k).thru t)
        false (run.D.bias run.seed (k.w.thru t)) :=
    (eventually_all_finite hr.thru.finite).mpr fun t ht =>
      forward k bias hm pt (hr.thru.valid _ ht) (hw.thru _ ht)
  have send : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ k.r.send, ∀ run : Run δ m,
      Working (run.stage k) run.D.N t ((run.stage k).leg false t)
        true ((run.stage k).legBias false t) :=
    (eventually_all_finite hr.send.finite).mpr fun t ht =>
      backward k bias hm pt (hr.send.valid _ ht) (hw.send _ ht)
  have recv : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ k.r.recv, ∀ run : Run δ m,
      Working (run.stage k) run.D.N t ((run.stage k).leg true t)
        false ((run.stage k).legBias true t) :=
    (eventually_all_finite hr.recv.finite).mpr fun t ht =>
      forward k bias hm pt (hr.recv.valid _ ht) (hw.recv _ ht)
  filter_upwards [thru, send, recv] with δ f g h
  intro run
  have same (t) (ht : t ∈ k.r.thru) : k.rep.Perm (k.w.thru t) := by
    have ne : k.r.thru.Nonempty := ⟨t,ht⟩
    rw [Kit.rep, dite_eq_left ne]
    exact hw.perm _ ne.choose_spec _ ht
  have through (t) (ht : t ∈ k.r.thru) :
      Working (run.stage k) run.D.N t ((run.stage k).thru t)
        false (run.D.bias run.seed k.rep) := by
    rw [run.D.bias_perm _ (same t ht)]
    exact f t ht run
  refine ⟨?_, through, ?_⟩
  · by_cases ne : k.r.thru.Nonempty
    · obtain ⟨t, ht⟩ := ne
      exact (through t ht).bound
    · change (run.stage k).BiasBound _ (run.D.bias run.seed k.rep)
      rw [Kit.rep, dite_eq_right ne]
      exact AEst.zero (.of_forall fun _ => zero_lt_one)
  · rintro (_|_) t ht
    · exact g _ ht run
    · exact h _ ht run

end

private theorem complete (run : Run δ m) (hr : k.r.Valid) (hw : k.w.Prepared k.r k.buffer)
    (htol : k.tol ∈ Ioc 0 k.buffer) (ratio : run.D.q.radius = 2*k.r.radius)
    (small : δ ≤ k.tol) (spaced : (run.stage k).Spacing)
    (calls : Calls (run.stage k) run.D.N) :
    (run.stage k).Valid run.D.N 200 ∧ (run.stage k).Fast ∧ (run.stage k).Sturdy := by
  let P := run.stage k
  have strip : P.strip = run.D.q.band run.D.M := by
    rw [Request.band, ratio]
    rfl
  have sturdy : P.Sturdy := by
    intro b
    rw [strip]
    exact run.predict.link b
  have vp := run.valid
  have hp := run.predict
  have f := run.fast
  have fast_link (b) : Trip.FastOn (P.link b) b (fun _ => P.patch ×ˢ P.strip) := by
    rw [strip]
    exact f.link b
  have fast : P.Fast :=
    ⟨f.S, f.χ, fun _ => f.chart _, fun _ => f.chart_K _, run.access _,
      (by
        rintro (_ | _) t _
        · exact run.negatives _
        · exact run.access _),
      fun t h => (calls.thru t h).fast, fun b t h => (calls.leg b t h).fast, fast_link⟩
  have scale : P.Scale run.D.N :=
    ⟨fun i p h => (vp.positive i p h).1, vp.limit, vp.bound, vp.inv, vp.rate⟩
  have charts : P.Charts :=
    ⟨fun c i x h => ⟨hp.reg i _ x h, hp.here i _ x h⟩,
      fun i p h _ _ ne => hp.disjoint i p h (hw.inj.ne ne),
      fun _ => hp.red _, fun _ => hp.scalar _⟩
  have path (b) : P.Path 200 (P.link b) b (fun _ => P.strip) :=
    ⟨(sturdy b).safe, fun i => Or.inr (vp.link_nonempty i b)⟩
  refine ⟨⟨hr, vp.radix, vp.root.compact, vp.root.center, vp.root.params, htol.1, htol.2,
    spaced, scale, charts, calls.common, fun b t h => (calls.leg b t h).bound,
    fun t h => (calls.thru t h).works, fun b t h => (calls.leg b t h).works, path, ?_⟩,
    fast, sturdy⟩
  intro b
  have actual : (fun i => ((P.link b i).map b).f) =
      fun i x => run.D.s.link (run.D.table i x.1) b x.2 := by
    funext i x
    rw [← vp.link_red i b x.1]
    rfl
  have model : P.linkModel = run.D.s.link nominal b := by
    have nz : run.D.M ≠ 0 := P.M_pos.ne'
    rw [vp.planned.link_nominal]
    funext z
    rw [linkModel_apply nz, inv_pow]
    rfl
  rw [strip, actual, model]
  refine ⟨(vp.link b).rate, fun i p hp x hx => ?_⟩
  exact (((run.small i p hp).link b x hx).of_le (by decide : 1 ≤ 2)).mono
    (mul_le_mul_of_nonneg_right small (pow_nonneg (P.τ_pos i).le _))

end Wiring

/-- Precompile the request into a renewal request. For large radix and any
renewal enlargement, in any sufficiently accurate session we obtain a valid
stage. The buffers (in particular the cutoff parameters for the column
construction) need not depend on tolerance or session choice. -/
public theorem compile (sync : Sync.Spec) (estimate : Sync.Estimate)
    (bias : BiasSpec) :
    ∀ {d}, 2 ≤ d → ∀ {r : SyncReq d}, r.Valid → ∀ room : ℝ,
      ∃ q : Request d, q.Valid ∧ q.radius = 2*r.radius ∧
      ∀ᶠ radix in atTop, ∀ m : Machine d, m.Enlarges q →
        ∃ buffer > 0, ∀ tol ∈ Set.Ioc 0 buffer, ∃ δ > 0,
        ∀ {D : Session m}, D.q = q → D.radix = radix →
          D.Valid → D.Small δ → D.Predictive → D.Fast →
          ∃ S : Stage d, S.req = r ∧ S.radix = radix ∧ room < S.room ∧
            S.buffer = buffer ∧ S.tolerance = tol ∧
            S.p = D.p ∧ S.cut = D.cut ∧
            (∀ b, (S.seat b 0).push.red = D.root (m.port b)) ∧
            S.Nested ∧ S.Valid D.N 200 ∧ S.Fast ∧ S.Sturdy := by
  intro d hd r hr room
  obtain ⟨q, qvalid, qr, h⟩ := prepare_request sync estimate hd hr room
  refine ⟨q, qvalid, qr, ?_⟩
  filter_upwards [h] with radix prepare
  intro m hm
  obtain ⟨big, w, buffer, bp, prepared, spacing⟩ := prepare m hm
  refine ⟨buffer, bp, ?_⟩
  intro tol ht
  let k : Kit m := ⟨r, w, buffer, tol⟩
  obtain ⟨δ, ready, dp, small⟩ :=
    ((Wiring.finite k bias hm.toRegular ht.1 hr prepared).and
      (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 tol from Ioo_mem_nhdsGT ht.1)).exists
  refine ⟨δ, dp, ?_⟩
  intro D Dq Dr valid close predict fast
  obtain ⟨seed, good, access, neg⟩ := seed_spec valid fast
  let run : Run δ m := ⟨D, valid, close, predict, fast, seed, good, access, neg⟩
  refine ⟨run.stage k, rfl, Dr, big, rfl, rfl, rfl, rfl, fun _ => rfl,
    valid.nested w.phase, ?_⟩
  exact complete k run hr prepared ht ((congrArg Request.radius Dq).trans qr)
    small.le (spacing _ rfl rfl Dr rfl) (ready run)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
