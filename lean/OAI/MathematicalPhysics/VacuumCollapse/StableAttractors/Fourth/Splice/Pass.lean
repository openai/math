module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Media
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthPathHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

/-!
# Bundling each column

For a fixed incoming column, form bundles of waves: on one side
a singleton, on the other all voices combined with output coefficients.
`Job.OK` gives our transmission setup including a Bridge.

* We get a Cable in the window: evolve entry port data by window
  transmission. Bridge controls the norm.
* We get a Plug from each leg: each bundle, launched and encoded,
  matches the Cable on its section. For the exit section this uses
  the Bridge trace property. Also this field on the leg solves the
  physical equation to the required accuracy (where needed).
* Track support and compute current.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open Run Axial Torus
open Ep (K)
open Filter Topology
open scoped Accelerate

section Sum
variable {I : ℋ Type} [∀ [Cur], Nonempty I] {t : ℋ (Finset I)}

private lemma each {P : ℋ (I → Prop)}
    (h : ∀ i : ℋ I, Ev (i ∈ t) → Ev (P i)) :
    Ev (∀ i ∈ t, P i) :=
  Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr (h i)

private lemma band_sum {S : Strip} {g : ℋ (I → Signal)}
    (hc : S.K.Modt (t.card : ℋ ℝ))
    (hg : ∀ i : ℋ I, Ev (i ∈ t) → S.Band (g i)) :
    S.Band (∑ i ∈ t, g i) := by
  conv => rhs; ext; rw [sum_enumFin]
  exact Strip.In.finsetSum (by simpa) fun _ hn => hg _ (hn.mono enumFin_mem)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b d : ℝ}

private lemma tame_sum {p : ℋ (X 4)} {g : ℋ (I → X 4 → E)}
    (hc : K.Bd a (t.card : ℋ ℝ))
    (hg : ∀ i : ℋ I, Ev (i ∈ t) → K.Tame p d b (g i)) :
    K.Tame p d (a+b) (∑ i ∈ t, g i) := by
  have e [Cur] : (∑ i ∈ t, g i) = (fun x => ∑ i ∈ t, g i x) :=
    funext fun _ => Finset.sum_apply ..
  simp only [e]
  have hs : Ev (∀ i ∈ t, CAt ⊤ (g i) p) := each (fun i hi => (hg i hi).smooth)
  apply Scale.Tame.of_bound
  · evt [hs]
    exact ContDiffAt.sum hs
  · intro w
    rw [add_assoc]
    refine (hc.dhsum (f := fun i => pds w (g i) p) (fun i hi => (hg i hi).bound w)).congr ?_
    evt [hs]
    exact (pds_sum w (fun i hi => (hs i hi).lower le_top)).symm

end Sum

private lemma act_combo {ι I : Type} [Fintype ι] {p : X 4} {t : Finset I}
    (op : Twin ι) (z : I → ℂ) {u : I → Twin.Field ι ℂ}
    (hu : ∀ i ∈ t, CAt 2 (u i) p) :
    op.act (∑ i ∈ t, z i • u i) p = ∑ i ∈ t, z i • op.act (u i) p := by
  rw [Twin.act_sum op (f := fun i => z i • u i) (fun i hi => (hu i hi).const_smul (z i))]
  exact Finset.sum_congr rfl fun i hi => op.act_smul _ (hu i hi)

private lemma comm_combo {ι I : Type} [Fintype ι] {p : X 4} {t : Finset I}
    (op : Twin ι) {χ : X 4 → ℝ} (hc : CAt 2 χ p)
    (z : I → ℂ) {u : I → Twin.Field ι ℂ}
    (hu : ∀ i ∈ t, CAt 2 (u i) p) :
    op.comm χ (∑ i ∈ t, z i • u i) p = ∑ i ∈ t, z i • op.comm χ (u i) p := by
  have e : (fun y => χ y • (∑ i ∈ t, z i • u i) y) =
      ∑ i ∈ t, z i • (fun y => χ y • u i y) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_comm (χ y)]
  have hg : ∀ i ∈ t, CAt 2 (fun y => χ y • u i y) p := fun i hi => hc.smul (hu i hi)
  rw [Twin.comm, e, act_combo op z hu, act_combo op z hg]
  simp only [Twin.comm, smul_sub, Finset.smul_sum, smul_comm (χ p), Finset.sum_sub_distrib]

variable [Epoch] {R : Region} {k : Shape}

/-- The parameters: fixed incoming tile and fiber `f` in our book. -/
structure Job (s : Stage R k) (f : Fiber k) [Cur] where
  B : LitBook R k
  cols : Stage.Cols R k
  i : R.Tile

/-- One seam column in the bundle, indexed also by spill flag. -/
abbrev Voice (R : Region) (k : Shape) [Cur] := Bool × R.Tile × Fiber k

variable {s : Stage R k} {f : Fiber k}

namespace Job

section
variable [Cur] (j : Job s f)

def data : Window.Data k := (s.port j.B s.entry).data j.i f

/-- Intermediate axial field (Cable). -/
def Q : Window.Signals k := s.win.pass s.C' j.data

def voices : Bool → Finset (Voice R k)
  | false => {(false, j.i, f)}
  | true => Finset.univ ×ˢ (s.exit.tiles ×ˢ Finset.univ)

def coeff : Bool → Voice R k → ℂ
  | false => fun _ => 1
  | true => fun v => j.cols v.1 j.i f v.2.1 v.2.2

variable (d : Bool)

/-- Coefficient for one voice, including price. -/
def weight (v : Voice R k) : ℂ :=
  j.coeff d v * price s.x v.2.2

abbrev song (v : Voice R k) := (s.leg d).pulse j.B v.2.1 v.2.2

abbrev launched (v : Voice R k) := s.launch j.B (s.leg d) v.2.1 v.2.2

/-- The bundle on this side, as a physical field on cylinder space. -/
def wave : k.Field :=
  ∑ v ∈ j.voices d, j.weight d v • j.song d v

/-- Its launch (before encoding). -/
def signal : Physical2 k Signal :=
  ∑ v ∈ j.voices d, j.weight d v • j.launched d v

/-- Its port data (after encoding). -/
def chorus : Window.Data k :=
  ∑ v ∈ j.voices d, j.coeff d v • (s.port j.B (s.leg d)).data v.2.1 v.2.2

/-- Current contribution. -/
def current : k.Field :=
  ∑ v ∈ j.voices d,
    j.coeff d v • price s.x v.2.2 •
      j.B.toBook.J s.C ((s.leg d).atom v.2.1 v.2.2)

lemma wave_entry : j.wave false = price s.x f • s.entry.pulse j.B j.i f := by
  rw [wave, voices, Finset.sum_singleton, weight, coeff, one_mul]; rfl

lemma chorus_entry : j.chorus false = j.data := by
  rw [chorus, voices, Finset.sum_singleton, coeff, one_smul]; rfl

lemma chorus_exit : j.chorus true = s.recompose (s.port j.B s.exit) j.cols j.i f := by
  simp only [chorus, voices, Finset.sum_product]; rfl

lemma encode (b i y) :
    s.encode (j.signal d) b i (X.cons (s.leg d).u y) = j.chorus d b i y := by
  have h : Lin ℂ s.encode := s.win.medium.linear.enc2 _
  rw [signal, h.sum]
  simp only [chorus, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h.smul, weight, mul_smul]; rfl

end

structure OK (j : ℋ (Job s f)) : Prop where
  rich : s.Rich
  lit : s.Lit j.B
  input : Port.Lit s (s.color j.B) s.entry (s.port j.B s.entry)
  bridge : s.Bridge (s.port j.B s.entry) (s.port j.B s.exit) j.cols
  entry : Ev (j.i ∈ s.entry.tiles)

namespace OK
variable {j : ℋ (Job s f)} (h : OK j) {x p : ℋ (X 4)}
include h

lemma shot : Shot s s.entry j.i := ⟨s.entry_good, h.entry⟩

lemma solved :
    s.scene.Solved Window.toll s.win.medium s.pull j.data j.Q (s.win.lead s.C' j.data) :=
  s.scene.solved s.admits (h.input.ready h.entry f)

/-! ### Transmission and traces -/

lemma cable : s.Cable j.Q where
  rich := h.rich
  band := h.solved.full.band
  equation hx hp b i := h.solved.equation b i _ (s.optical hx) hp
  smooth b i := by
    evt [h.solved.smooth] with g; exact fun _ _ => (g b i).2.contDiffAt
  bound b i x := by
    have l2 : K.L2T (10*s.bill) (j.Q b i) := by
      rw [Stage.bill, ← mul_assoc]; exact h.bridge.pass h.entry f b i
    have band := h.solved.full.band b i
    exact (band.sup_of_l2 l2 x).mono (by fees s)

lemma match_chorus (d) (b : k.Pair) (i : Slot k b) (y : ℋ (X 3)) :
    K.Negl (j.Q b i (X.cons (s.leg d).u y) - j.chorus d b i y) := by
  cases d
  · simp only [chorus_entry]; exact h.solved.trace b i y
  · simp only [chorus_exit]; exact h.bridge.trace h.entry f b i y

lemma trace_signal (d) (hx : Ev (x 0 = (s.leg d).u)) (b i) :
    K.Negl (j.Q b i x - s.encode (j.signal d) b i x) :=
  (h.match_chorus d b i (X.tail x)).congr (by
    evt [hx]
    rw [← encode, ← hx, X.cons_tail])

/-! ### Each leg -/

omit h in
lemma voices_size (j : ℋ (Job s f)) (d) : K.Bd (10*s.m) ((j.voices d).card : ℋ ℝ) := by
  cases d
  · simp only [voices, Finset.card_singleton, Nat.cast_one]
    exact (K.const_bd _).mono (by fees s)
  · simp only [voices, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    exact ((K.const_bd _).mul (s.exit_good.card.mul (K.const_bd _))).mono (by simp)

section Voice
variable {d : Bool} {v : ℋ (Voice R k)} (hv : Ev (v ∈ j.voices d))
include hv

lemma active : Shot s (s.leg d) v.2.1 := by
  refine ⟨s.good d, ?_⟩
  evt [hv, h.entry] with hv hi
  cases d <;> simp only [voices, Finset.mem_singleton, Finset.mem_product] at hv
  · rw [hv]; exact hi
  · exact hv.2.1

lemma work : Book.WorksAt s.c s.C j.B.toBook ((s.leg d).atom v.2.1 v.2.2) s.m :=
  (h.active hv).works h.lit _

lemma light (i) : Beam s (s.leg d) v.2.1 (100*s.m) (fun p => j.song d v p i) :=
  (h.active hv).beam h.lit _ i

end Voice

variable (d : Bool)

lemma coeff_bd (v : ℋ (Voice R k)) : K.Bd 0 (j.coeff d v) := by
  cases d
  · exact K.const_bd _
  · refine (h.bridge.low h.entry f v.1 v.2.1).mono_left ?_
    evt []; exact PiLp.norm_apply_le _ _

lemma weight_bd (v : ℋ (Voice R k)) : K.Bd (6*s.bill) (j.weight d v) := by
  obtain ⟨g, e⟩ := Ev.exists_const (v.2.2)
  have hb := (h.coeff_bd d v).mul (s.price_c g)
  rw [zero_add] at hb
  exact hb.congr (by evt [e]; rw [weight, e])

lemma wave_sized (p : ℋ (X 4)) : s.Sized p (20*s.bill) (j.wave d) := by
  refine Scale.Tame.weaken (tame_sum (voices_size j d)
    (b := 6*s.bill + 100*s.m) (d := s.m) ?_) (by fees s) (by fees s)
  intro v hv
  exact (Scale.Tame.const (h.weight_bd d v)).smul ((h.work hv).tame p)

lemma signal_band (i) : s.scene.strip.Band (j.signal d i) := by
  simp only [signal, Finset.sum_apply, Pi.smul_apply]
  refine band_sum (voices_size j d).modt (fun v hv => ?_)
  exact (h.light hv i).band.smul (h.weight_bd d v).modt

lemma signal_germ {q : ℝ} (hx : s.Desk x q) (hl : s.Lap d x) (i) :
    Ev (j.signal d i =ᶠ[𝓝 x] fun y => j.wave d (s.act.y y) i) := by
  have e : Ev (∀ᶠ y in 𝓝 x, ∀ v ∈ j.voices d, j.launched d v i y = j.song d v (s.act.y y) i) := by
    simp only [eventually_all_finset]
    exact each fun v hv => (h.light hv i).germ hx.here (s.belt_time hx.check.belt) hl.mesh
  evt [e]
  filter_upwards [e] with y ey
  simp only [signal, wave, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun v hv => congrArg _ (ey v hv)

lemma songs_smooth (p : ℋ (X 4)) :
    Ev (∀ v ∈ j.voices d, CAt 2 (j.song d v) p) :=
  each (fun _ hv => (h.work hv).tame p |>.smooth |>.mono (fun g => g.lower le_top))

lemma residual {q : ℝ} (hp : s.Check p q) (hout : s.Outside p) :
    K.Bd (20*s.bill+q) (s.op.act (j.wave d) p) := by
  have hb : K.Bd (10*s.m + (6*s.bill + (q+100*s.m)))
      (∑ v ∈ j.voices d, j.weight d v • s.back.act (j.song d v) p) := by
    refine (voices_size j d).dhsum fun v hv => (h.weight_bd d v).smul ?_
    exact (h.work hv).error p q (((s.good d).span hp.belt).mono (fun g => g.le))
      ((hp.book_vac hout).mono (fun g => Or.inr g))
  refine (hb.mono (by fees s)).congr ?_
  evt [(hp.on_host hout).op, h.songs_smooth d p] with e hc
  rw [Twin.act_congr_left e]
  exact (act_combo s.back (j.weight d) hc).symm

lemma plug : s.Plug j.Q d (j.wave d) (j.signal d) where
  band := h.signal_band d
  trace := h.trace_signal d
  sized := h.wave_sized d
  germ := h.signal_germ d
  residual := h.residual d

/-! ### Current and support -/

lemma current_comm (p : ℋ (X 4))
    (hc : Ev (CAt 2 (R.cut (s.leg d).seam) p)) :
    Ev (s.back.comm (R.cut (s.leg d).seam) (j.wave d) p = j.current d p) := by
  evt [hc, h.songs_smooth d p] with hc g
  rw [wave, comm_combo _ hc _ g]
  simp only [weight, Job.current, Finset.sum_apply, Pi.smul_apply, mul_smul]
  rfl

lemma track (hne : ¬ Ev (j.wave d =ᶠ[𝓝 p] 0)) :
    ∃ i : ℋ R.Tile, Shot s (s.leg d) i ∧ Track (s.leg d) i p := by
  by_contra hn
  apply hne
  have g : Ev (∀ᶠ y in 𝓝 p, ∀ v ∈ j.voices d, j.song d v y = 0) := by
    simp only [eventually_all_finset]
    refine each fun v hv => ?_
    by_contra hne
    have hi := h.active hv
    exact hn ⟨_, hi, hi.track_pulse h.lit _ hne⟩
  evt [g]
  filter_upwards [g] with y gy
  simp only [wave, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_eq_zero fun v hv => by rw [gy v hv, smul_zero]

lemma live (hb : s.Belt (p 0)) (hne : ¬ Ev (j.wave d =ᶠ[𝓝 p] 0)) : s.Live p :=
  let ⟨_, hi, ht⟩ := h.track d hne; s.track_live d hi hb ht

end OK
end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
