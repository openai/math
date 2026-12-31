module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterOptics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism.FifthScatterPrintPolar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterAnchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.FifthScatterLaunchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-!
# Probed launch: principal integral

Glue launch to plane readout, following an outgoing ray to its virtual
birth seat and taking a polarized reading ("probe") there. `Hand.packet`
compares this reading to the ideal weighted scattering integral. The
cost saving depends on the helicity split sought, to give room on the
unwanted component even if we expect that component small.

See `Optics` for the interface, `Core` for going through actual receipt.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall

set_option autoImplicit false

open scoped BdRewrite Dominance EvRW Price
open Fifth ER
attribute [local instance] Truss.split
open scoped Matrix Accelerate
open Cast (cis)
open Complex (I)
open Prism (complexRows bd_C cast_C)

/-! ## Interface with launch -/

@[expose] public section

/-- Convert inputs to signed harmonics for the fundamental interaction. -/
def leaves (r : Far.Row) (u : Addr → Profile) (i : Addr) : Profile :=
  if r.tone 1 i < 0 then star (u i) else u i

variable [Epoch]

/-- At each width output label, tensor data at launch (with H/K normalization). -/
def initial [Cur] (b : Hall) (r : Far.Row) (e : LF) (u : Addr → Profile) (y : X 3) : Ten ℂ :=
  (H.val / K.val) • rowOp e b.g b.j r 1 (leaves r u) y

/-- A hand of data to fire a row, each leaf with unit-cost split information. -/
structure Hand (b : ℋ Hall) (k : ℋ Addr) (τ δ : ℝ) (e : ℋ LF)
    (u : ℋ (Addr → Profile)) : Prop extends Installed b k where
  input : ∀ i : ℋ Addr, Ev (i ∈ (b.row k).inputs) →
    Split (b.g.consumes i) δ 0 (u i) ∧ K.Rapid (τ - a) 0 (u i)
  beam : BeamLF τ e
  pos : 0 ≤ δ
  le : δ ≤ 0.95
  save : δ + 2*τ ≤ 0.959

variable {b : ℋ Hall} {k : ℋ Addr} {τ δ : ℝ} {e : ℋ LF}
variable {u : ℋ (Addr → Profile)}

private theorem Hand.ripe_aux (h : Hand b k τ δ e u) (i : ℋ Addr) (hi : Ev (i ∈ (b.row k).inputs)) :
    K.Rapid (τ - a) 0 (leaves (b.row k) u i) ∧
      K.Pays (δ + 0.01) ((b.g.consumes i).debris (leaves (b.row k) u i)) := by
  obtain ⟨hs, hr⟩ := h.input i hi
  have hd := hs.debris
  rw [zero_add] at hd
  by_cases ht : Ev ((b.row k).tone 1 i < 0)
  · have he : Ev (leaves (b.row k) u i = star (u i)) := ht.mono fun h => ite_eq_left h
    refine ⟨hr.star.congr (he.mono fun h => h.symm), hd.star.congr ?_⟩
    evt [he]
    rw [he, Socket.debris_star]
  · have he : Ev (u i = leaves (b.row k) u i) := (Ev.not_iff.mpr ht).mono fun h => (ite_eq_right h).symm
    refine ⟨hr.congr he, hd.congr ?_⟩
    evt [he]
    exact congrArg _ he

theorem Hand.ripe (h : Hand b k τ δ e u) : Ripe (b.row k) τ 0 (leaves (b.row k) u) :=
  fun i hi => (h.ripe_aux i hi).1

theorem Hand.launch [Rigged] (h : Hand b k τ δ e u) :
    Cast.Launch b.g b.j (b.row k) b.frame 1 τ e (leaves (b.row k) u) :=
  Cast.launch h.good _ h.toInstalled.has (fun _ => h.good.chart_match)
    Tone.one h.beam h.ripe

end

variable [Epoch]

/-! ## The pointwise integrand

Here the collision algebra uses all helicities at once. We use exact Lorenz
plane inputs supplied by the incoming polarization rule. Their readout
is exact (and knows the negative leg convention); they approximate the
actual plane inputs to high accuracy. The probe then implements the final
two relay weights on the plane output.
-/

section

/-- The last two propagation factors. -/
def gain [Cur] (b : Hall) (o : Addr) (w : X 4) (h : Hel) : ℂ :=
  b.factor o (b.labelAt o w) h * (b.back o (b.event o w)).weight h

variable [Cur] (b : Hall) (r : Far.Row)

def beat (w : X 4) : ℝ :=
  r.mismatch b.label b.g.chirp w

def diode (m : X 4 → ℝ) (ho : Hel) (hv : Fin r.n → Hel) (w : X 4) : ℂ :=
  cis (m w) * b.weight r w hv ho

/-- Integrand as ordered in `Prism.printAmp`. -/
def term (m : X 4 → ℝ) (u : Addr → Profile)
    (ho : Hel) (hv : Fin r.n → Hel) (w : X 4) : ℂ :=
  diode b r m ho hv w * cis (beat b r w) *
    (r.collision b.label).factor (b.g.reads u ∘ r.leaf) w hv

def ray (Y : X 3) : ℝ → X 4 := (b.label r.out).rayAt Y

def signal (m : X 4 → ℝ) (u : Addr → Profile) (ho : Hel) (w : X 4) : ℂ :=
  ∑ hv, term b r m u ho hv w

/-- Corrected plane input: Lorenz and exact readout. -/
def Reads (w : X 4) (u : Addr → Profile) (i : Addr) (v : Ten ℂ) : Prop :=
  Plane.Lorenz (b.label i) v ∧
  ∀ h, Plane.read (Plane.axes (b.label i)) v h =
    (b.into i (b.event r.out w)).weight h *
    b.g.reads (leaves r u) i (b.labelAt i w) h

omit [Epoch] [Cur] in
theorem weight_flip (r : Relay) (h : Hel) :
    r.weight h.flip = star (r.weight h) := by
  cases h <;> simp [Relay.weight, spin, Hel.flip, star_mul']

theorem reads_signed {w : X 4} {u : Addr → Profile} (i : Fin r.n) {v : Ten ℂ}
    (hw : r.WF b.g.ins b.g.outs) (he : Reads b r w u (r.leaf i) v) (h : Hel) :
    Plane.read (Plane.axes (b.label (r.leaf i))) v
        (if Far.sign i < 0 then h.flip else h) =
      Far.signAct i ((b.into (r.leaf i) (b.event r.out w)).weight h) *
      Far.signAct i (b.g.reads u (r.leaf i) (b.labelAt (r.leaf i) w) h) := by
  have hh : h.flip.flip = h := by cases h <;> rfl
  rw [he.2]
  simp only [Gate.reads, leaves, hw.tone_leaf, mul_one, Far.signAct]
  split
  · simp only [Socket.read_star, Amp.mirror, hh, weight_flip]
  · rfl

/-- Exact algebra: see this plane firing in the ideal integrand
(cf. `peek_source` for the actual one). -/
theorem signal_plane {u : Addr → Profile} (m : X 4 → ℝ) (ho : Hel) {w : X 4}
    (hw : r.WF b.g.ins b.g.outs) (hc : (r.collision b.label).Ok)
    (he : clip w = w)
    (v : Fin r.n → Ten ℂ) (hv : ∀ i, Reads b r w u (r.leaf i) (v i)) :
    signal b r m u ho w =
      cis (beat b r w + m w) * (gain b r.out w ho *
        (I / 2 * Plane.read (Plane.axes (r.collision b.label).out)
          (Plane.fire (r.collision b.label) v) ho)) := by
  rw [Plane.readout hc v (fun i => (hv i).1), Finset.mul_sum, Finset.mul_sum]
  unfold signal
  refine Finset.sum_congr rfl fun s _ => ?_
  have reads (i : Fin r.n) : Plane.read (Plane.axes ((r.collision b.label).leaf i)) _ _ = _ :=
    reads_signed b r i hw (hv i) (s i)
  simp only [reads, Finset.prod_mul_distrib, term, diode, weight, he, gain,
    Collision.factor, Function.comp_apply, cis_add]
  unfold labelAt
  simp only [Far.Row.collision]
  ac_rfl

/-- Actual inputs to plane collision at this event. -/
def supplied (u : Addr → Profile) (w : X 4) (j : Addr) : Ten ℂ :=
  let x := b.event r.out w
  pullSymℂ (b.frame.ortho x).inv ((b.into j x).send (leaves r u j (b.localAt j x)))

/-- Probe applied to a plane tensor at this event. -/
def peek (o : Addr) (w : X 4) (Q : Map) (ho : Hel) (F : Ten ℂ) : ℂ :=
  let x := b.event o w
  Q ((b.back o x).send (pullSymℂ (b.frame.ortho x) F)) ho

theorem peek_source (Q : Map) (ho : Hel) (e : LF) (u : Addr → Profile) (w : X 4)
    (hr : 0 < b.frame.rate r.out) :
    let x := b.event r.out w
    b.frame.rate r.out * Q (Cast.source b.cell r b.label b.frame 1 e (leaves r u) x) ho =
      I / 2 * cis (Cast.mismatch b.cell r x + Cast.shiftSum b.cell r e x) *
        peek b r.out w Q ho (Plane.fire (r.collision b.label) (supplied b r u w ∘ r.leaf)) := by
  intro x
  simp only [Cast.source, map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_one, mul_one, one_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
  unfold peek supplied
  simp only [Cast.nominalIn, center, back, into, Pad.short, relay_send, one_smul]
  rfl

end

/-! ### Pairing nominal with corrected

Throughout one pass through `peek_source` we allow an error cost relative
to the target helicity gap δ. Until probing, even keep cost zero and
δ+.01 accuracy.
-/

section
omit [Epoch]

/-- Actual state u paired up with corrected state v. -/
structure Paired (δ : ℝ) {E : Type} [NormedAddCommGroup E] (u v : ℋ E) : Prop where
  left : K.Bd 0 u
  diff : K.Bd (-δ - 0.01) (u-v)

namespace Paired
open scoped Est
variable {δ : ℝ}

theorem right {E : Type} [NormedAddCommGroup E] {u v : ℋ E}
    (h : Paired δ u v) (hn : 0 ≤ δ) : K.Bd 0 v := by
  dominance only [h.left, h.diff, hn]

variable {u v : ℋ (Ten ℂ)}

theorem pull {A B : ℋ (Mat 4)} (h : Paired δ u v) (hn : 0 ≤ δ) (he : δ ≤ 0.95)
    (ha : K.Bd 0 A) (hd : K.Bd (-0.99) (A - B)) :
    Paired δ (pullSymℂ A u) (pullSymℂ B v) where
  left := by
    refine .pi fun j => ?_
    induction j using Sym2.inductionOn with | _ i j =>
    simp only [pullSymℂ_pack, pack, Sym2.lift_mk, unpack, cast_C]
    est [bd_C ha, h.left]
    price
  diff := by
    have hd' : K.Bd (-0.99) (complexRows A - complexRows B) :=
      (bd_C hd).congr (.all (by intro; funext i j; simp [complexRows]))
    refine .pi fun j => ?_
    induction j using Sym2.inductionOn with | _ i j =>
    simp only [Pi.sub_apply, pullSymℂ_pack, pack, Sym2.lift_mk, unpack, cast_C]
    bdrew [← h.diff, ← hd'] only [bd_C ha, h.left, hn, he]
    simp only [sub_self]
    exact .zero

theorem send {r : ℋ Relay} (h : Paired δ u v) (hp : Relay.Passing r 0) :
    Paired δ (r.send u) (r.send v) where
  left := (hp.send h.left).mono (by price)
  diff := by simpa only [Relay.send, Matrix.mulVec_sub, add_zero] using hp.send h.diff

theorem fire {n : ℕ} {P : ℋ (Collision n)} {u v : ℋ (Fin n → Ten ℂ)}
    (h : Paired δ u v) (hn : 0 ≤ δ) (hp : Collision.Reg K P) :
    Paired δ (Plane.fire P u) (Plane.fire P v) :=
  ⟨Plane.fire_bd hp h.left, Plane.fire_sub_bd hp h.left (h.right hn) h.diff⟩

end Paired

end

/-- Pair a leaf state with the state remounted from its socket read on
the ideal label (mounting at the true label). -/
theorem mounted [SplitGood] {d δ : ℝ} (hd : δ + d ≤ 0.96) (he : δ ≤ 0.95)
    {s : ℋ Socket} {u : ℋ Profile} (hu : K.Rapid d 0 u)
    (hs : K.Pays (δ + 0.01) (s.debris u))
    {y t : ℋ (X 3)} (hy : K.Bd (-0.99) (y - t)) :
    Paired δ (u y) ((s.splitter y).mount (s.read u t)) := by
  refine ⟨(hu.pays y).mono (by price), ?_⟩
  have hb := (View.band_zero_all (le_max_left 0 d)).mp
    ((hu.read s).mono (le_max_right 0 d) le_rfl).band
  have hv := seg_bd (fun z _ => (hb z).drift.lower le_top) hy
  have hm := (SplitGood.mount s).bd.all_val y
  change K.Bd 0.000001 (s.splitter y).mount at hm
  have hv' : K.Bd (-δ - 0.02) (s.read u y - s.read u t) := by
    refine hv.mono ?_
    rcases max_choice 0 d with hd'|hd' <;> rw [hd'] <;> price
  bdrew [← hv'] only [hm]
  exact (hs y).mono (by price)

/-! ### Input replacement -/

variable {k : ℋ Addr}
variable {b : ℋ Hall} {τ δ : ℝ} {e : ℋ LF} {u : ℋ (Addr → Profile)}

section
variable [Rigged] [RailLaw] {w : ℋ (X 4)}

/-- Pair the actual plane input with a corrected input.

* Replace by remounted tensor at socket.
* Use corrected frame at event.
* Thus resulting Lorenz constraint and TT read are exact. -/
theorem Hand.incoming (h : Hand b k τ δ e u)
    (hw : K.Bd 0 w) (i : ℋ Addr) (hm : Ev (i ∈ (b.row k).inputs))
    (hi : Ev (i ∈ b.g.ins)) :
    ∃ v : ℋ (Ten ℂ), Paired δ (supplied b (b.row k) u w i) v ∧
      Ev (Reads b (b.row k) w u i v) := by
  let x : ℋ (X 4) := b.event (b.row k).out w
  let f : ℋ Profile := leaves (b.row k) u i
  let s : ℋ Socket := b.g.consumes i
  let r : ℋ Relay := b.into i x
  let y : ℋ (X 3) := b.localAt i x
  let z : ℋ Amp := s.read f (b.labelAt i w)
  let m : ℋ (Ten ℂ) := (s.splitter y).mount z

  have hp := portIn hi
  have ha := h.good.anchor h.toInstalled.out hw
  have hy : K.Bd (-0.99) (y - b.labelAt i w) := ha.label_error hp
  have hb : K.Bd 0 y := by dominance only [hy, h.good.labelAt_bd hp hw]

  obtain ⟨hu, hs⟩ := h.ripe_aux i hm
  have : Ladder := inferInstance
  have hpair : Paired δ (f y) m :=
    mounted (by price only [h.beam.cap.1, h.save]) h.le hu hs hy
  have hr : Relay.Passing r 0 := h.good.into hp ha.view
  obtain ⟨B, hB, enter⟩ := (h.good.adapted hp ha.view).enter
  refine ⟨_, (hpair.send hr).pull h.pos h.le (h.good.ortho_inv ha.view) hB, ?_⟩

  evt [h.good.feed hi _ hb, hr.polar, enter] with hf pol enter
  change (s.splitter y).read = r.src.read ∧ _ at hf
  have hm : r.src.read m = z := by
    rw [← hf.1]; exact (s.splitter y).read_mount z
  obtain ⟨hl, hj⟩ := pol m (hf.2 z)
  rw [hm] at hj
  obtain ⟨hl, he⟩ := enter _ hl
  exact ⟨hl, fun k => (congrFun he k).trans (hj k)⟩

/-! ### Output replacement -/

/-- On paired outputs with Lorenz second, the probe reading with true phases
matches a weighted ideal reading. φ is the source phase before flight,
ψ the ideal phase including flight. -/
theorem Probe.finish {o : ℋ Addr} {Y : ℋ (X 3)} {Q : ℋ Map} (q : Probe b o Y e Q)
    (h : Good b) (ho : Ev (o ∈ b.g.outs)) (hw : K.Bd 0 w)
    (hy : Ev (b.labelAt o w = Y)) (hn : 0 ≤ δ) (he : δ ≤ 0.95)
    {φ ψ : ℋ ℝ}
    (hphase : K.Bd (-0.98) (cis φ - cis (ψ - b.legPhase o (b.labelAt o w) e)))
    {u v : ℋ (Ten ℂ)} (hp : Paired δ u v) (hl : Ev (Plane.Lorenz (b.label o) v)) (j : Hel) :
    K.Bd (-δ - 0.0096)
      (I / 2 * cis φ * peek b o w Q j u -
        cis ψ * (gain b o w j * (I / 2 * Plane.read (Plane.axes (b.label o)) v j))) := by
  have ha := h.anchor ho hw
  let x : ℋ (X 4) := b.event o w
  let r : ℋ Relay := b.back o x
  let A : ℋ (Mat 4) := b.frame.ortho x
  have hr : Relay.Passing r 0 := h.back ha.port ha.view
  obtain ⟨B, hB, leave⟩ := (h.adapted ha.port ha.view).leave

  -- Corrected birth tensor V paired with the one U used by peek
  let U : ℋ (Ten ℂ) := r.send (pullSymℂ A u)
  let V : ℋ (Ten ℂ) := r.send (pullSymℂ B v)
  have hv : Paired δ U V := (hp.pull hn he (h.ortho ha.view) hB).send hr
  evrw [hy] at hphase
  let ℓ : ℋ ℝ := b.legPhase o Y e
  change K.Bd _ (cis φ - cis (ψ - ℓ)) at hphase
  have hd : K.Bd (-δ - 0.0096) (I / 2 * cis φ * Q U j - I / 2 * cis (ψ - ℓ) * Q V j) := by
    bdrew [← hphase, ← hv.diff] only [cis_mag φ, hv.left, hn, he, q.bound]
    simp only [sub_self]; exact .zero

  -- On V: exact TT action
  have heq : Ev (b.birth o Y = r.dst) := by
    evt [hy, ha.labels, h.born ho] with hy ha hb
    change _ = (b.pad o).seat (b.tube o) ((b.tube o).labels (b.event o w))
    rw [ha, hy, birth, hb.pad, hb.tube]
  refine hd.congr ?_
  evt [leave, hl, hr.polar, q.reads, heq, hy] with leave hl pol he heq hy
  obtain ⟨ls, hs⟩ := leave v hl
  change r.src.read _ = _ at hs
  obtain ⟨lt, ht⟩ := pol _ ls
  unfold Exact at he
  rw [heq] at he
  congr 1
  dsimp only [gain, V]
  rw [hy, he _ lt, ht, hs]
  rw [show cis ψ = cis (ψ - ℓ) * cis ℓ by rw [← cis_add, sub_add_cancel]]
  dsimp only [ℓ, r, x]
  ac_rfl

end

variable {Q : ℋ Map} {Y : ℋ (X 3)} {m : ℋ (X 4 → ℝ)}

local notation "R" => (b.row k)

/-- Pointwise comparison on the event aperture. -/
theorem Hand.source [Rigged] [RailLaw] (h : Hand b k τ δ e u)
    (hm : Phase b R e m) (hq : Probe b (R).out Y e Q)
    {w : ℋ (X 4)} (hw : K.Bd 0 w) (hy : Ev (b.labelAt (R).out w = Y))
    (ho : Hel) :
    K.Bd (-δ - 0.0096)
      (b.frame.rate (R).out *
        Q (Cast.source b.cell R b.label b.frame 1 e
          (leaves R u) (b.event (R).out w)) ho -
        signal b R m u ho w) := by
  -- Fix arity for firing. At these inputs, pass from actual supply
  -- to corrected inputs V; now we know the exact plane reads.
  obtain ⟨n, l, el, ic, leaf⟩ := h.toInstalled.slice
  let P : ℋ (Collision n) := ⟨b.label ∘ l, b.label (R).out⟩
  have mem (i : Fin n) : Ev (l i ∈ (R).inputs) := by
    evt [el]; rw [el]; exact Far.Row.leaf_mem ⟨n, l, (R).out⟩ i
  choose v hv using fun i => h.incoming hw _ (mem i) (leaf i)
  let V : ℋ (Fin n → Ten ℂ) := fun i => v i
  have hp : Paired δ (supplied b R u w ∘ l) V :=
    ⟨.pi fun i => (hv i).1.left, .pi fun i => (hv i).1.diff⟩
  have hl : Ev (∀ i, Reads b R w u (l i) (V i)) :=
    Filter.eventually_all.mpr fun i => (hv i).2
  have hf : Ev (Plane.Lorenz (b.label (R).out) (Plane.fire P V)) := by
    evt [ic.ok, hl] with ok hl
    exact Plane.lorenz ok V (fun i => (hl i).1)
  have out := h.toInstalled.out
  refine (hq.finish h.good out hw hy h.pos h.le (h.toInstalled.beat hm hw)
    (hp.fire h.pos ic) hf ho).congr ?_
  evt [el, h.toInstalled.wf, ic.ok, hl, clip_fixed hw,
    (h.good.rate (portOut out)).2] with el wf ok hl hw hr
  rw [peek_source _ _ _ _ _ _ _ hr]
  rw [el] at hl wf ⊢
  rw [signal_plane _ _ _ _ wf ok hw V hl]
  rfl

/-! ## Integrating -/

open MeasureTheory Fifth.Scatter

theorem sum_tails {g : ℋ Gate} {f : ℋ (HV (g.recipe.row k) → ℝ → ℂ)}
    (hg : RowValid g k) (h : ∀ i : ℋ (HV (g.recipe.row k)), K.Tails 0 (f i)) :
    K.Tails 0 (fun x => ∑ i, f i x) ∧
      Ev ((∑ i, ∫ x, f i x) = ∫ x, ∑ i, f i x) := by
  refine ⟨⟨?_, fun x => hv_sum hg (fun i => (h i).pays x), ?_⟩, ?_⟩
  · have hc : Ev (∀ i, Continuous (f i)) := Ev.forall_dep.mpr fun i => (h i).continuous
    evt [hc]
    exact continuous_finsetSum _ fun i _ => hc i
  · intro x hx n c
    simp only [Finset.smul_sum]
    exact hv_sum hg fun i => (h i).tail _ hx n c
  · have hi : Ev (∀ i, Integrable (f i)) := Ev.forall_dep.mpr fun i => (h i).integrable
    evt [hi]
    exact (integral_finsetSum _ (fun i _ => hi i)).symm

omit [Epoch] in
theorem congr_tails {f g : ℋ (ℝ → ℂ)} (h : K.Tails 0 f) (he : Ev (f = g)) : K.Tails 0 g where
  continuous := by evrw [← he]; exact h.continuous
  pays x := by evrw [← he]; exact h.pays x
  tail x := by intro hx n c; evrw [← he]; exact h.tail x hx n c

/-- Tails and the printAmp identification by slicing into scalar integrals. -/
theorem Hand.integrable [Rigged] [RailLaw]
    (h : Hand b k τ δ e u) (hm : Phase b R e m) (ho : Hel) (Y : ℋ (X 3)) :
    K.Tails 0 (fun t => signal b R m u ho (ray b R Y t)) ∧
      Ev (Prism.printAmp b.g k m (b.g.reads u) Y ho =
        ∫ t, signal b R m u ho (ray b R Y t)) := by
  have hg := h.good.valid
  have hv (v : ℋ (HV R)) : K.Tails 0 (fun t => term b R m u ho v (ray b R Y t)) := by
    have wt := h.toInstalled.weight_band v ho
    have hp : K.Pays 0 (diode b R m ho v) := fun w => by
      unfold diode
      dominance only [cis_mag (m w), wt.bd.all_val w]
    have hc : Ev (Continuous (diode b R m ho v)) := by
      evt [Scale.band_cont wt, hm.continuous] with wt hm
      unfold diode cis
      fun_prop
    have hu : RowCost R 0 (fun i p => K.Tails p (slice R v (b.g.reads u) i)) :=
      .zero fun i hi => (channel_rapid ((h.input i hi).2.read _) _).tails
    have hit := hg.integrand h.key hp hc hu
    rw [add_zero] at hit
    refine congr_tails (hg.ray h.key hit Y) ?_
    evt [h.toInstalled.wf] with wf
    funext t
    unfold Gate.integrand
    rw [← slice_factors _ _ wf.inj]
    rfl
  obtain ⟨hs, he⟩ := sum_tails (f := fun v t => term b R m u ho v (ray b R Y t))
    ⟨hg, h.key⟩ hv
  refine ⟨hs, ?_⟩
  evt [he, weight_eq b k] with he eq
  unfold Prism.printAmp
  rw [← eq]
  exact he

/-- Change from clock to affine ray parameter on a gate-width interval,
and compare with a whole-line integral with tails.
Here s is the time base, r the rate, and the actual integral
has cut endpoints around c. On the ideal side we can truncate
accordingly: subpower parameters map inside the cuts. -/
theorem gate_integral {c s r : ℋ ℝ} {d : ℝ} {w f : ℋ (ℝ → ℂ)}
    (hs : K.Bd (-a) (s-c)) (hr : K.Mag 0 r) (hp : Ev (0 < r))
    (hw : Ev (ContinuousOn w (Set.uIcc (c-cutWidth) (c+cutWidth))))
    (hf : K.Tails 0 f)
    (far : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc (c-cutWidth) (c+cutWidth)) →
      ¬ K.Bd (-a) (u-c) → K.Bd d (w u))
    (near : ∀ t : ℋ ℝ, Ev (s + (r/H.val)*t ∈ Set.uIcc (c-cutWidth) (c+cutWidth)) → K.Bd 0 t →
      K.Bd d (r * w (s + (r/H.val)*t) - f t)) :
    K.Bd (d + 0.002*a)
      (H.val • (∫ t in c-cutWidth..c+cutWidth, w t) - ∫ t, f t) := by
  let m : ℋ ℝ := r/H.val
  have hm : Ev (0 < m) := hp.mono fun h => div_pos h H.pos
  have hm' : K.Mag (-a) m := by unfold m; dominance only [hr]
  let lo : ℋ ℝ := (c-cutWidth-s)/m
  let hi : ℋ ℝ := (c+cutWidth-s)/m
  have len : K.Bd (0.002*a) (hi-lo) := by
    have e : Ev (hi-lo = 2*cutWidth/m) := by
      evt []
      dsimp only [hi, lo]
      ring
    dominance only [e, hm', Cell.cut_mag]
  have endpoints : Ev (s+m*lo = c-cutWidth ∧ s+m*hi = c+cutWidth) := by
    evt [hm]
    simp only [lo, hi, mul_div_cancel₀ _ hm.ne', add_sub_cancel, and_self]
  have incl (t : ℋ ℝ) (ht : K.Bd 0 t) : Ev (t ∈ Set.Ioc lo hi) := by
    have ht' : Ev (|s-c + m*t| < cutWidth) := by
      dominance only [ht, hs, hm', Cell.cut_mag, Ev.all Cell.cut_pos, a_pos]
    evt [ht', hm]
    exact ⟨(div_lt_iff₀ hm).mpr (by price), (le_div_iff₀ hm).mpr (by price)⟩
  bdrew [hf.truncate incl] only
  refine interval_cmp endpoints hw (hf.continuous.mono fun hf => hf.continuousOn) len
    fun t _ ht => ?_
  have he : Ev (H.val * m = r) := .all (mul_div_cancel₀ _ H.pos.ne')
  evrw [he]
  simp only [Complex.real_smul]
  by_cases ht' : K.Bd 0 t
  · exact near t ht ht'
  · have hz : ¬ K.Bd (-a) (s+m*t-c) := by
      simp only [add_sub_right_comm]
      dominance only [ht', hm', hs]
    dominance only [hr, hf.negl _ ht', far _ ht hz]

theorem ray_clock [Cur] (b : Hall) (r : Far.Row) (Y : X 3) (t : ℝ) :
    b.time (ray b r Y t) =
      b.time (ray b r Y 0) + b.frame.rate r.out / H.val * t := by
  simp only [ray, Label.rayAt, zero_smul, add_zero]
  exact b.time_step ..

/-- Principal row integral, tested against an outgoing probe.

At a width label, take a readout of the normalized launch, through
any suitable polarized probe. It agrees with the ray integral to
high accuracy (even allowing the helicity split). -/
public theorem Hand.packet [Rigged] [RailLaw]
    (h : Hand b k τ δ e u) (hm : Phase b R e m)
    (hy : K.Bd 0 Y) (hq : Probe b (R).out Y e Q) :
    K.Bd (-δ - 0.009)
      (Q (b.initial R e u Y) - Prism.printAmp b.g k m (b.g.reads u) Y) := by
  -- Replace launch with integral. Pay launch error before comparing.
  have : Ladder := inferInstance
  let y : ℋ (X 3) := H.val⁻¹ • Y
  have hy' : K.Bd (-a) y := by unfold y; dominance only [hy]
  obtain ⟨g, hg, he⟩ := h.launch.integral hy'
  let I₀ : ℋ (Ten ℂ) := H.val • ∫ t in b.cell.lo..b.cell.hi, g t
  have e₀ : K.Bd (2*τ - 0.98) (b.initial R e u Y - I₀) := by
    refine he.congr (.all ?_)
    intro
    rw [show H.val • y = Y from smul_inv_smul₀ H.pos.ne' Y]
    rfl
  bdrew [e₀] only [h.save, hq.bound]
  refine .pi fun ho => ?_

  -- Commute probe with integration (componentwise).
  let L : ℋ (Ten ℂ →L[ℂ] ℂ) := (ContinuousLinearMap.proj ho).comp Q
  let f : ℋ (ℝ → ℂ) := fun t => signal b R m u ho (ray b R Y t)
  obtain ⟨hf, heq⟩ := h.integrable hm ho Y
  have hw : Ev (ContinuousOn (fun t => L (g t)) (Set.uIcc b.cell.lo b.cell.hi)) := by
    evt [hg.continuous] with h
    exact L.continuous.comp_continuousOn h
  suffices K.Bd (-δ - 0.0096 + 0.002*a)
      (H.val • (∫ t in b.cell.lo..b.cell.hi, L (g t)) - ∫ t, f t) by
    refine (this.mono (by price only)).congr ?_
    evt [heq, hg.continuous] with he hg
    change _ = L I₀ - Prism.printAmp b.g k m (b.g.reads u) Y ho
    rw [L.intervalIntegral_comp_comm hg.intervalIntegrable, he,
      ← L.map_smul_of_tower]

  -- Compare along the outgoing width ray.
  let s : ℋ ℝ := b.time (ray b R Y 0)
  have out := h.toInstalled.out
  have reg := h.good.valid.clear.label (portOut out)
  have hs : K.Bd (-a) (s-b.cell.center) := by
    exact (h.good.time_bd (reg.rayAt hy .zero)).mono (add_zero _).le
  obtain ⟨hr, hp⟩ := h.good.rate (portOut out)
  refine gate_integral hs hr hp hw hf ?_ ?_
  · intro u hu hu'
    have ok := h.good.root.ok
    have hw := (Cell.window_start ok).uIcc (Cell.window_end ok) hu
    have hh := hw.here (h.good.root.has (portOut out)) (hy'.mono (by price [a_pos]))
    have hsmall := hg.away hu (mt (h.good.contact (portOut out) hh) hu')
    exact ((hq.bound.clm_apply hsmall).coord ho).mono (by price only [h.save])
  · intro t ht ht'
    simp only [s, ← ray_clock] at ht ⊢
    let w : ℋ (X 4) := ray b R Y t
    let x : ℋ (X 4) := Cast.eventPoint b.cell R y (b.time w)
    have hey : Ev (b.labelAt (R).out w = Y) := reg.ok.mono fun h => h.proj_rayAt ..
    have hex : Ev (x = b.event (R).out w) := by
      evt [hey]
      unfold event
      rw [hey]
      rfl
    have hw : K.Bd 0 w := reg.rayAt hy ht'
    let S : ℋ (Ten ℂ) := Cast.source b.cell R b.label b.frame 1 e
      (leaves R u) (b.event (R).out w)
    have hd : K.Bd (2*τ - 0.98) (g (b.time w) - S) := by
      unfold S
      evrw [← hex]
      refine hg.near ht ?_
      change K.Bd (-a) (x - _)
      evrw [hex]
      simpa using (h.good.anchor out hw).loc le_rfl hw
    change K.Bd _ (b.frame.rate (R).out * Q (g (b.time w)) ho - f t)
    bdrew [hd] only [hr, hq.bound, h.save]
    exact h.source hm hq hw hey ho

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall
