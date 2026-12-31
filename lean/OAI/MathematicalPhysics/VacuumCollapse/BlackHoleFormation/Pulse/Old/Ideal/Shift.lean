module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.IdealAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Independence of the ideal configurations from the AP time origin

A cut at AP advanced time v becomes one at v-d: compose the AP
objects with the translation `T d`. This doesn't alter the past or
late pieces of the slab except for their AP collars; in particular
the horizon address stays the same.

Here `wt`, `nt`, `ft`, `jt`, `pullt` give compatibility of the translation
with W, N, derivative, Jacobian, pullback respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Shift

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix

open Set Filter
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching

def T (d : ℝ) (p : V 4) := p + tx d 0

def part (d : ℝ) (s : Part) : Part := { s with χ := s.χ ∘ T d }

def slab (d : ℝ) (b : Slab) : Slab :=
  { b with v := b.v - d, past := part d b.past, late := part d b.late }

def fields (d : ℝ) (g : Fields) : Fields :=
  { g with a := g.a ∘ T d, R := g.R ∘ T d }

variable {k : ℕ∞ω} (d : ℝ) {p : V 4}

lemma wt : W (T d p) = W p := by simp [sp_add, T, W]

lemma nt : N (T d p) = N p := by simp [sp_add, T, N]

lemma inward_t : inward (T d p) = inward p := by rw [inward, nt]; rfl

lemma ap_t (v w n) : T d (ap (v - d) w n) = ap v w n := by simp [ap, T, ← tx_add]

lemma time_t : T d p 0 = p 0 + d := rfl

lemma cd_t : ContDiffAt ℝ k (T d) p := contDiffAt_id.add contDiffAt_const

lemma ct : Tendsto (T d) (𝓝 p) (𝓝 (T d p)) :=
  (cd_t (k := 0) d).continuousAt

lemma bij : Function.Bijective (T d) := (Equiv.addRight _).bijective

lemma ft {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V 4 → F) :
    fderiv ℝ (f ∘ T d) p = fderiv ℝ f (T d p) :=
  fderiv_comp_add_right _

lemma jt (f : V 4 → V 4) : jacmat (f ∘ T d) p = jacmat f (T d p) := by
  unfold jacmat pd
  rw [ft]

lemma pullt (f : V 4 → V 4) (g : V 4 → Mat 4 4) :
    Coord.pullback (f ∘ T d) g p = Coord.pullback f g (T d p) := by
  unfold Coord.pullback
  rw [jt]; rfl

variable {b : Slab}

lemma cut : p ∈ (slab d b).cut ↔ T d p ∈ b.cut := by
  rw [Cut.mem_cut, Cut.mem_cut, wt, nt, time_t, ← eq_sub_iff_add_eq]
  rfl

lemma lo : p ∈ (slab d b).lo ↔ T d p ∈ b.lo :=
  and_congr (cut d) (by rw [wt, nt]; rfl)

lemma hi : p ∈ (slab d b).hi ↔ T d p ∈ b.hi :=
  and_congr (cut d) (by rw [wt, nt]; rfl)

lemma ok {s : Part} {v} {K K' : Set (V 4)} (h : s.Ok k v K)
    (he : ∀ {x}, x ∈ K' ↔ T d x ∈ K) :
    (part d s).Ok k (v - d) K' where
  compact := h.compact
  label := h.label
  cut := h.cut.comp (by
    rw [show K' = T d ⁻¹' K from ext fun _ => he]
    exact (bij d).bijOn_preimage)
  calibration hp := ((ct d).eventually (h.calibration (he.mp hp))).mono fun q hq =>
    hq.trans (by rw [time_t]; abel)
  chart hp := by
    obtain ⟨c, j⟩ := h.chart (he.mp hp)
    exact ⟨c.comp _ (cd_t d), show ((jacmat (s.χ ∘ T d) _).det ≠ 0) from (jt d _) ▸ j⟩

variable {r : NP.Rig}

lemma early (h : b.Early k r) : (slab d b).Early k r where
  toOk := ok d h.toOk (lo d)
  vertex := h.vertex
  local_iff hp := h.local_iff hp
  disk hx := h.disk hx
  bottom_cut hp := by
    have e := h.bottom_cut ((lo d).mp hp)
    rw [wt, nt] at e; exact e
  scri_cut hp := ((ct d).eventually (h.scri_cut ((lo d).mp hp))).mono fun q hq => by
    rw [wt] at hq; exact hq

lemma later (h : b.Later k) : (slab d b).Later k where
  toOk := ok d h.toOk (hi d)
  local_iff hp := h.local_iff hp
  label_h := h.label_h
  bottom_cut hp := by
    have e := h.bottom_cut ((hi d).mp hp)
    rw [wt, nt] at e; exact e
  horizon_cut hp := by
    have e := h.horizon_cut ((hi d).mp hp)
    rw [wt, nt] at e; exact e
  inc_edge hp hz := by
    change 0 < fderiv ℝ ((b.h ∘ b.late.χ) ∘ T d) _ _
    rw [ft, ← inward_t d]
    exact h.inc_edge ((hi d).mp hp) hz

lemma shape {sec} (h : b.Shape k r sec) : (slab d b).Shape k r sec where
  cut := ⟨h.cut.bounds, h.cut.seam_cd, h.cut.edge_cd⟩
  past := early d h.past
  late := later d h.late
  bottom := h.bottom
  mark hx := h.mark hx
  seam hp hp' := (ct d).eventually (h.seam ((lo d).mp hp) ((hi d).mp hp'))

variable {ε : ℝ} {g : Fields}

lemma atlas (h : Match k ε b g) : Match k ε (slab d b) (fields d g) where
  future := ⟨fun hp => h.future.vacuum hp, fun hp => h.future.optical hp⟩
  early hp := ((ct d).eventually (h.early ((lo d).mp hp))).mono fun q ⟨u, v, z⟩ => by
    rw [wt, ← pullt] at z
    exact ⟨u.comp _ (cd_t d), v, z⟩
  later hp := ((ct d).eventually (h.later ((hi d).mp hp))).mono fun q z => by
    rw [wt, ← pullt] at z; exact z
  early_time hp := by
    have z := h.early_time ((lo d).mp hp)
    rw [inward_t, ← ft] at z; exact z
  later_time hp := by
    have z := h.later_time ((hi d).mp hp)
    rw [inward_t, ← ft] at z; exact z
  scri hp hz :=
    ((ct d).eventually (h.scri ((lo d).mp hp) ((wt d).trans hz))).mono fun _ ⟨u, v, z⟩ =>
      ⟨u.comp _ (cd_t d), v.comp _ (cd_t d), z.comp _ (cd_t d)⟩
  null hp := ((ct d).eventually (h.null ((cut d).mp hp))).mono fun q z => by
    rw [wt, inward_t] at z; exact z

variable {a : V 4 → Mat 4 4}

lemma valid (h : ValidAt k a (T d p)) : ValidAt k (a ∘ T d) p where
  lt := wt d ▸ h.lt
  metric := h.metric.comp_add_right
  cross ξ := inward_t d ▸ h.cross ξ
  ricci hz := by
    rw [show (fun z => (W z)⁻¹ ^ 2 • (a ∘ T d) z)
      = (fun z => (W z)⁻¹ ^ 2 • a z) ∘ T d from funext fun _ => by simp [wt]]
    exact (Coord.ricci_comp_add_right (g := fun z => (W z)⁻¹ ^ 2 • a z) (tx d 0) p).trans
      (h.ricci ((wt d).symm ▸ hz))

lemma schwarz (h : SchwarzAt ε a (T d p)) : SchwarzAt ε (a ∘ T d) p := by
  intro ξ η
  have e := h ξ η
  rw [wt, ← ft d W, ← ft d N, show W ∘ T d = W from funext fun _ => wt d,
    show N ∘ T d = N from funext fun _ => nt d] at e
  exact e

lemma lt_time {v : ℝ} (h : v - d < p 0) : v < T d p 0 :=
  sub_lt_iff_lt_add.mp h

lemma tail {t₀} (h : Tail ε t₀ b g) : Tail ε (t₀ - d) (slab d b) (fields d g) where
  margin := sub_lt_sub_right h.margin d
  scri ht hz := h.scri (lt_time d ht) ((wt d).trans hz)
  collar ht hz := ((ct d).eventually (h.collar (lt_time d ht) ((wt d).trans hz))).mono
    fun q ⟨u, j, r', pos, z, v, s⟩ => by
      rw [← jt] at j
      rw [wt, ← pullt] at z
      exact ⟨u.comp _ (cd_t d), j, r'.comp _ (cd_t d), pos, z, valid d v, schwarz d s⟩

lemma buf {m v D δ} (h : Buffered k m ε v a D δ) :
    Buffered k m ε (v - d) (a ∘ T d) D δ where
  large := h.large
  pos := h.pos
  roof := h.roof
  valid hn hw := by
    have e := h.valid hn hw
    rw [← ap_t d] at e
    exact ((ct d).eventually e).mono fun _ => valid d
  static hn hw := by
    have e := h.static hn hw
    rw [← ap_t d] at e
    exact ((ct d).eventually e).mono fun _ h => ⟨valid d h.1, schwarz d h.2⟩

lemma start {m D δ c mass} (h : Start k m ε b g D δ r c mass) :
    Start k m ε (slab d b) (fields d g) D δ r c mass where
  shape := shape d h.shape
  atlas := atlas d h.atlas
  joins := ⟨h.joins.launch, h.joins.fold, h.joins.outer⟩
  ref := h.ref
  buffered := buf d h.buffered
  edge := h.edge
  tail := h.tail.imp' (· - d) fun _ => tail d

lemma same_web : (slab d b).web (fields d g).G = b.web g.G := by
  have e : (fun n => (slab d b).late.χ (ap (slab d b).v ((slab d b).edge n) n)) =
      (fun n => b.late.χ (ap b.v (b.edge n) n)) :=
    funext fun _ => congrArg b.late.χ (ap_t d ..)
  unfold Slab.web
  rw [e]
  rfl

public theorem shift {m D δ c mass} (hs : Start k m ε b g D δ r c mass) (v : ℝ) :
    ∃ b' : Slab, ∃ g' : Fields, Start k m ε b' g' D δ r c mass ∧
      b'.v = v ∧
      g'.a = (fun p => g.a (p + tx (b.v - v) 0)) ∧
      b'.edge = b.edge ∧ b'.addr g'.G = b.addr g.G :=
  ⟨_, _, start (b.v - v) hs, sub_sub_cancel _ _, rfl, rfl, congrArg Web.addr (same_web _)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Shift
