module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.RetInverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

/-!
# Waves from Volterra kernels

We give a joint calculus for interior (kernel) and boundary (density)
oscillatory integrals. `emit` combines both with a factor of frequency.
The solution ansatz `vol` is emission with only a kernel.
The source ansatz `serve` has yet another factor of frequency.

* Crude bounds, support and the outgoing integral (`Setup.vol_full`).
* Differentiation corresponds to `step` on packs.
* `Setup.wave_vol`: applying the wave operator to `vol` yields a source;
  this motivates the two transport equations of Inverse. Thus a particular
  solution in powers (`Setup.solve`, `Setup.born_sol`).
* Closure of a class of waves under differential operators and retarded solves
  (`Style`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret

set_option autoImplicit false

noncomputable section

open scoped Dominance Price

open Wave
open Ep (K l)
open Filter Topology
open scoped ContDiff Accelerate FastAdditive Like

@[expose] public section

namespace Pack

variable {E ι : Type}

def body [Zero E] (J : Leaf → E) : Pack E :=
  ⟨J, fun _ => 0⟩

def edge [Zero E] (A : Edge → E) : Pack E :=
  ⟨fun _ => 0, A⟩

def pie (f : ι → Pack E) : Pack (ι → E) :=
  ⟨fun z i => (f i).interior z, fun v i => (f i).rim v⟩

def get (p : Pack (ι → E)) (i : ι) : Pack E :=
  ⟨fun z => p.interior z i, fun v => p.rim v i⟩

def add [Add E] (p q : Pack E) : Pack E :=
  ⟨fun z => p.interior z + q.interior z, fun v => p.rim v + q.rim v⟩

def mul [SMul ℂ E] (c : X 4 → ℂ) (p : Pack E) : Pack E :=
  ⟨fun z => c z.1.1 • p.interior z, fun v => c v.1 • p.rim v⟩

end Pack

/-! ## Emission -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Full phase. -/
def kick (g : Front) (z : Leaf) : ℂ :=
  expi (g.L * (g.phase z.1.1 + z.2 * z.1.2))

def hit (g : Front) (J : Leaf → E) (z : Leaf) : E :=
  kick g z • J z

def tap (g : Front) (A : Edge → E) (v : Edge) : E :=
  kick g (diag g v) • A v

def row (g : Front) (J : Leaf → E) (y : X 4 × ℝ) : E :=
  ∫ η in (-6:ℝ)..6, hit g J (y, η)

/-- Boundary emission before normalization. -/
def band (g : Front) (A : Edge → E) (x : X 4) : E :=
  ∫ η in (-6:ℝ)..6, tap g A (x, η)

variable [Epoch] [Cur]

/-- Interior emission before normalization. Note moving upper endpoint. -/
def bulk (g : Front) (J : Leaf → E) (x : X 4) : E :=
  ∫ a in -flight..g.s x, row g J (x, a)

/-- Wave normalization: one factor of the frequency. -/
def emit (g : Front) (P : Pack E) (x : X 4) : E :=
  g.L • (bulk g P.interior x + band g P.rim x)

/-- Source normalization: two factors. -/
def serve (g : Front) (P : Pack E) (x : X 4) : E :=
  g.L • emit g P x

def vol (g : Front) (J : Leaf → E) : X 4 → E :=
  emit g (.body J)

lemma vol_eq (g : Front) (J : Leaf → E) (x : X 4) :
    vol g J x = g.L • bulk g J x := by
  simp [vol, emit, Pack.body, band, tap]

omit [Cur] [Epoch] in
lemma kick_eq (g : Front) (z : Leaf) :
    kick g z = oscillation g z.1.1 * expi (g.L * z.2 * z.1.2) := by
  unfold kick oscillation expi
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

omit [Cur] [Epoch] in
lemma band_eq (g : Front) (A : Edge → E) (x : X 4) :
    band g A x = osc g A x := by
  simp only [band, tap, kick_eq, diag, mul_smul, intervalIntegral.integral_smul, osc]

lemma serve_edge (g : Front) (A : Edge → E) :
    serve g (.edge A) = forcing g A := by
  funext x
  simp [serve, emit, Pack.edge, bulk, row, hit, band_eq, forcing, sq, smul_smul, ← Complex.real_smul]

end

variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι] [Fintype κ]
variable {a b c d e : ℝ}

public section

lemma expi_bd (t : ℋ ℝ) : K.Bd 0 (expi t) := by
  have h : Ev (‖expi t‖ = 1) := by
    evt []
    rw [expi, mul_comm, Complex.norm_exp_ofReal_mul_I]
  dominance only [h]

lemma freq_band {η : ℋ ℝ} (h : Ev (η ∈ Set.uIcc (-6:ℝ) 6)) : Freq η := by
  rw [Set.uIcc_of_le (by norm_num : (-6:ℝ) ≤ 6)] at h
  exact ⟨_, by norm_num, h.mono (fun h => abs_le.mpr h)⟩

lemma len_band : K.Bd 0 ((6:ℝ) - (-6)) := by dominance only

variable [Epoch]

lemma past : Small (-flight) := small_flight.bd.neg

end

variable [Epoch] {p : ℋ (LinearEq ι)} {g : ℋ Front} {x : ℋ (X 4)}
  {z : ℋ Leaf} {v : ℋ Edge} {t : ℋ ℝ}
variable {J : ℋ (Leaf → E)} {A : ℋ (Edge → E)} {P Q : ℋ (Pack E)}

public section

lemma patch_germ {α : Type} {f f' : ℋ (X 4 → α)}
    (h : ∀ y : ℋ (X 4), Patch y → Ev (f y = f' y))
    (hx : Patch x) : Ev (f =ᶠ[𝓝 x] f') := by
  have he : Ev (∀ y ∈ Metric.ball x flight, f y = f' y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => h y (hx.near le_rfl ?_)
    simp only [Metric.mem_ball, dist_eq_norm] at hy
    dominance only [hy, flight_mag]
  evt [he]
  exact mem_of_superset (Metric.ball_mem_nhds x flight_pos) (fun y hy => he y hy)

namespace Packed

lemma mono (h : Packed g d a P) (hle : a ≤ b) : Packed g d b P :=
  ⟨h.kernel.mono hle, h.amp.mono hle⟩

lemma body (h : Kernel g d b J) : Packed g d b (.body J) :=
  ⟨h, .zero⟩

lemma edge (h : Amp g d b A) : Packed g d b (.edge A) :=
  ⟨.zero, h⟩

lemma add (hp : Packed g d b P) (hq : Packed g d b Q) : Packed g d b (P.add Q) :=
  ⟨hp.kernel.add hq.kernel, hp.amp.add hq.amp⟩

lemma mul (hp : Packed g d b P) {f : ℋ (X 4 → ℂ)} (hf : Cap Patch d c f) :
    Packed g d (c+b) (P.mul f) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact fun z hz => ((idW d z).fst.fst.kthen (hf hz.patch)).ksmul (hp.kernel.cap hz)
  · exact fun w z hz => (((idW d z).fst.fst.kthen (hf hz.1.patch)).ksmul
      (hp.kernel.tail (w-c) hz)).kmono (by price)
  · exact fun v hv => ((idW d v).fst.kthen (hf hv.patch)).ksmul (hp.amp.cap hv)
  · exact fun w v hv => (((idW d v).fst.kthen (hf hv.1.patch)).ksmul
      (hp.amp.tail (w-c) hv)).kmono (by price)

lemma pie {f : ℋ (κ → Pack E)} (h : ∀ i : κ, Packed g d b (f i)) :
    Packed g d b (.pie f) :=
  ⟨⟨fun _ hz => .pi fun i => (h i).kernel.cap hz,
     fun _ _ hz => .pi fun i => (h i).kernel.tail _ hz⟩,
    ⟨fun _ hv => .pi fun i => (h i).amp.cap hv,
     fun _ _ hv => .pi fun i => (h i).amp.tail _ hv⟩⟩

lemma get {P : ℋ (Pack (κ → E))} (hp : Packed g d b P) (i : κ) :
    Packed g d b (P.get i) :=
  ⟨⟨fun _ hz => (hp.kernel.cap hz).apply i, fun _ _ hz => (hp.kernel.tail _ hz).apply i⟩,
    ⟨fun _ hv => (hp.amp.cap hv).apply i, fun _ _ hv => (hp.amp.tail _ hv).apply i⟩⟩

end Packed

/-! ## Crude regularity and integrability -/

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma past_range (hx : Patch x) (ht : Ev (t ∈ Set.uIcc (-flight) (g.s x))) :
    Small t := past.between (hs.small_s hx) ht

lemma len_past (hx : Patch x) : K.Bd 0 (g.s x - -flight) :=
  ((hs.small_s hx).bd.sub past.bd).mono (by price only [lp])

lemma unspin (hx : Patch x) :
    K.Sym e 0 (fun y => expi (-(g.L * g.phase y))) x :=
  ((((hs.phase _ hx).1.wander hs.le_fq).ksmul hs.freq.bd).neg.kmono (by price)).kcis

lemma kick_sym (hz : AtLeaf z) : K.Sym e 0 (kick g) z := by
  have hφ := (idW e z).fst.fst.kthenD ((hs.phase _ hz.patch).1.wander hs.le_fq)
  have h := (idW 0 z).kmono (show -0 ≤ 0 by price)
  have ha := h.fst.snd.ksym (hz.small.bd.mono (by price only [lp]))
  have hη := h.snd.ksym hz.freq.bd
  exact (((hφ.add ((hη.kmul₀ ha).drift.kpay hs.ep.le (by price))).ksmul
    hs.freq.bd).kmono (by price)).kcis

lemma hit_sym (hj : Cap AtLeaf d b J) (hz : AtLeaf z) :
    K.Sym e b (hit g J) z :=
  (hs.kick_sym hz).ksmul₀ ((hj hz).kcost hs.de)

lemma tap_sym (ha : Cap AtEdge d b A) (hv : AtEdge v) :
    K.Sym e b (tap g A) v :=
  (((hs.diag_w hv).kpay hs.de (by price)).kthen
    (hs.kick_sym (hs.whole_crown.diag hv))).ksmul₀ ((ha hv).kcost hs.de)

variable [CompleteSpace E]

lemma row_sym (hj : Cap AtLeaf d b J) (hx : Patch x) (ht : Small t) :
    K.Sym e b (row g J) (x, t) :=
  int_sym (fun _ h => hs.hit_sym hj ⟨hx, ht, freq_band h⟩) len_band

lemma band_sym (ha : Cap AtEdge d b A) (hx : Patch x) :
    K.Sym e b (band g A) x :=
  int_sym (fun _ h => hs.tap_sym ha ⟨hx, freq_band h⟩) len_band

lemma bulk_sym (hj : Cap AtLeaf d b J) (hx : Patch x) :
    K.Sym e b (bulk g J) x :=
  (int_sym_var (.const (-flight)) ((hs.sreg _ hx).wander hs.le_fq)
    (fun _ ht => hs.row_sym hj hx (hs.past_range hx ht))
    (by price only [hs.ep]) (hs.len_past hx)).kmono (by price)

lemma emit_sym (hp : Packed g d b P) (hx : Patch x) :
    K.Sym e (e+b) (emit g P) x :=
  (.ksmul (.kconst hs.freq.bd)
    ((hs.bulk_sym hp.kernel.cap hx).add (hs.band_sym hp.amp.cap hx)))

lemma ld2 : 2*l ≤ d := by price only [hs.slow, lp]

lemma forcing_priced_impl (h : Density d b g A) : Priced e (b+2*e) (forcing g A) := by
  intro x hx
  simp only [← serve_edge]
  exact ((Gauge.Sym.kconst hs.freq.bd).ksmul (hs.emit_sym (.edge (h.amp hs.ld2)) hx.1)).kmono
    (by price)

end Setup

/-! ## Integrals on fibers -/

abbrev GoodInt (f : ℋ (ℝ → E)) (s t : ℋ ℝ) :=
  Ev (IntervalIntegrable f MeasureTheory.volume s t)

section
omit [Epoch]

variable {s t : ℋ ℝ} {f g : ℋ (ℝ → E)}

private lemma chain_eq {α : Type} {x y z : ℋ α}
    (h : Ev (x = y)) (g : Ev (y = z)) : Ev (x = z) := by
  evt [h, g]
  exact h.trans g

lemma fiber_ok {D α : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D α] [Fintype α]
    {f : ℋ (D × ℝ → E)} {x : ℋ D}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → K.Sym d b f (x, r)) :
    GoodInt (fun r => f (x, r)) s t :=
  int_ok (fun r hr => ((Gauge.Drift.const x).prodMk (idW d r)).kthen (h r hr))

lemma int_eq {f g : ℋ (ℝ → E)}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → Ev (f r = g r)) :
    Ev (∫ r in s..t, f r = ∫ r in s..t, g r) := by
  have he : Ev (∀ r ∈ Set.uIcc s t, f r = g r) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr (h _)
  exact he.mono fun h => intervalIntegral.integral_congr h

lemma int_add (hf : GoodInt f s t) (hg : GoodInt g s t) {u : ℋ (ℝ → E)}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → Ev (u r = f r + g r)) :
    Ev (∫ r in s..t, u r = (∫ r in s..t, f r) + ∫ r in s..t, g r) := by
  evt [hf, hg, int_eq (g := fun r => f r + g r) h] with hf hg he
  rw [he, intervalIntegral.integral_add hf hg]

lemma int_map [CompleteSpace E] [CompleteSpace F]
    (hf : GoodInt f s t) {u : ℋ (ℝ → F)} (L : ℋ (E →L[ℂ] F))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → Ev (u r = L (f r))) :
    Ev (∫ r in s..t, u r = L (∫ r in s..t, f r)) := by
  evt [hf, int_eq (g := fun r => L (f r)) h] with hf he
  rw [he, L.intervalIntegral_comp_comm hf]

end

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma hit_ok (hj : Cap AtLeaf d b J) (hx : Patch x) (ht : Small t) :
    GoodInt (fun η => hit g J ((x, t), η)) (-6) 6 :=
  fiber_ok fun _ h => hs.hit_sym hj ⟨hx, ht, freq_band h⟩

lemma tap_ok (ha : Cap AtEdge d b A) (hx : Patch x) :
    GoodInt (fun η => tap g A (x, η)) (-6) 6 :=
  fiber_ok fun _ h => hs.tap_sym ha ⟨hx, freq_band h⟩

variable [CompleteSpace E]

lemma row_ok (hj : Cap AtLeaf d b J) (hx : Patch x) {s : ℋ ℝ}
    (hs' : Small s) (ht : Small t) :
    GoodInt (fun a => row g J (x, a)) s t :=
  fiber_ok fun _ h => hs.row_sym hj hx (hs'.between ht h)

/-- Emission commutes with complex-linear maps, applying them on the
fiber (x fixed). -/
lemma emit_map [CompleteSpace F] (hp : Packed g d b P) (hx : Patch x)
    {Q : ℋ (Pack F)} (L : ℋ (E →L[ℂ] F))
    (hj : ∀ t η : ℋ ℝ, Small t → Freq η →
      Ev (Q.interior ((x, t), η) = L (P.interior ((x, t), η))))
    (ha : ∀ η : ℋ ℝ, Freq η → Ev (Q.rim (x, η) = L (P.rim (x, η)))) :
    Ev (emit g Q x = L (emit g P x)) := by
  have hi : Ev (bulk g Q.interior x = L (bulk g P.interior x)) := by
    apply int_map (hs.row_ok hp.kernel.cap hx past (hs.small_s hx))
    intro t ht
    have hv := hs.past_range hx ht
    apply int_map (hs.hit_ok hp.kernel.cap hx hv)
    intro η hη
    evt [hj _ _ hv (freq_band hη)] with h
    rw [hit, hit, h, map_smul]
  have hr : Ev (band g Q.rim x = L (band g P.rim x)) := by
    apply int_map (hs.tap_ok hp.amp.cap hx)
    intro η hη
    evt [ha _ (freq_band hη)] with h
    rw [tap, tap, h, map_smul]
  evt [hi, hr]
  rw [emit, emit, hi, hr, ← map_add]
  exact (L.restrictScalars ℝ).map_smul g.L _ |>.symm

lemma emit_get {P : ℋ (Pack (κ → E))} (hp : Packed g d b P) (hx : Patch x) (i : κ) :
    Ev (emit g (P.get i) x = emit g P x i) :=
  hs.emit_map hp hx (ContinuousLinearMap.proj i) (by intros; exact .all rfl)
    (by intros; exact .all rfl)

lemma emit_pi {P : ℋ (Pack (κ → E))} (hp : Packed g d b P) (hx : Patch x) {u : ℋ (κ → E)}
    (h : ∀ i : κ, Ev (u i = emit g (P.get i) x)) : Ev (u = emit g P x) := by
  have he : Ev (∀ i, u i = emit g P x i) :=
    eventually_all.mpr fun i => chain_eq (h i) (hs.emit_get hp hx i)
  exact he.mono fun h => funext h

lemma emit_mul (hp : Packed g d b P) (hx : Patch x) (f : ℋ (X 4 → ℂ)) :
    Ev (emit g (P.mul f) x = f x • emit g P x) :=
  hs.emit_map hp hx (f x • ContinuousLinearMap.id ℂ E) (by intros; exact .all rfl)
    (by intros; exact .all rfl)

lemma emit_add (hp : Packed g d a P) (hq : Packed g d b Q) (hx : Patch x) :
    Ev (emit g (P.add Q) x = emit g P x + emit g Q x) := by
  have hi : Ev (bulk g (P.add Q).interior x = bulk g P.interior x + bulk g Q.interior x) := by
    apply int_add (hs.row_ok hp.kernel.cap hx past (hs.small_s hx))
      (hs.row_ok hq.kernel.cap hx past (hs.small_s hx))
    intro t ht
    have hv := hs.past_range hx ht
    apply int_add (hs.hit_ok hp.kernel.cap hx hv) (hs.hit_ok hq.kernel.cap hx hv)
    exact fun _ _ => .all (smul_add ..)
  have hr : Ev (band g (P.add Q).rim x = band g P.rim x + band g Q.rim x) :=
    int_add (hs.tap_ok hp.amp.cap hx) (hs.tap_ok hq.amp.cap hx) (fun _ _ => .all (smul_add ..))
  evt [hi, hr]
  rw [emit, emit, emit, hi, hr, add_add_add_comm, smul_add]

lemma serve_add (hp : Packed g d a P) (hq : Packed g d b Q) (hx : Patch x) :
    Ev (serve g (P.add Q) x = serve g P x + serve g Q x) := by
  evt [hs.emit_add hp hq hx] with he
  rw [serve, serve, serve, he, smul_add]

lemma emit_same (hp : Cap AtLeaf d a P.interior) (hp' : Cap AtEdge d b P.rim)
    (hq : Packed g d c Q) (hx : Patch x)
    (hj : ∀ z : ℋ Leaf, AtLeaf z → P.interior z ≈ₖ Q.interior z)
    (ha : ∀ v : ℋ Edge, AtEdge v → P.rim v ≈ₖ Q.rim v) :
    emit g P x ≈ₖ emit g Q x := by
  refine (Like.add ?_ ?_).smul hs.freq.bd.modt
  · apply Like.int (hs.row_ok hp hx past (hs.small_s hx))
      (hs.row_ok hq.kernel.cap hx past (hs.small_s hx)) (hs.len_past hx)
    intro t ht
    have hv := hs.past_range hx ht
    apply Like.int (hs.hit_ok hp hx hv) (hs.hit_ok hq.kernel.cap hx hv) len_band
    intro η hη
    exact (hj ((x, t), η) ⟨hx, hv, freq_band hη⟩).smul (expi_bd _).modt
  · apply Like.int (hs.tap_ok hp' hx) (hs.tap_ok hq.amp.cap hx) len_band
    intro η hη
    exact (ha (x, η) ⟨hx, freq_band hη⟩).smul (expi_bd _).modt

end Setup

/-! ## Support -/

omit [Epoch] in
lemma negl_kick {w : ℋ E} (h : K.Negl w) (t : ℋ ℝ) :
    K.Negl (expi t • w) :=
  fun c => ((expi_bd _).smul (h c)).mono (by price)

lemma band_dead (ha : Amp g d b A) (hx : Patch x) (h : ¬Spot g x) :
    K.Negl (band g A x) :=
  int_negl (fun η hη => negl_kick (by
    by_contra hn
    exact h (ha.lit (z := (x, η)) ⟨hx, freq_band hη⟩ hn).1) _) len_band

lemma segment_dead (hj : Kernel g d b J) (hx : Patch x)
    {s t : ℋ ℝ} (hs : Small s) (ht : Small t)
    (h : ∀ r : ℋ ℝ, Small r → Ev (r ∈ Set.uIcc s t) → ¬Spot g (g.ray (x, r))) :
    K.Negl (∫ r in s..t, row g J (x, r)) := by
  refine int_negl (fun r hr => int_negl (fun η hη => negl_kick ?_ _) len_band)
    (ht.bd.sub hs.bd)
  have hv := hs.between ht hr
  by_contra hn
  exact h _ hv hr (hj.lit (z := ((x, r), η)) ⟨hx, hv, freq_band hη⟩ hn).1

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma emit_compact (hp : Packed g d b P) : Compact (emit g P) := by
  intro x hx hn
  by_contra h
  have hi : K.Negl (bulk g P.interior x) :=
    segment_dead hp.kernel hx.1 past (hs.small_s hx.1)
      (fun _ hv hr hf => h (hs.retarded_spot hx hv hf hr))
  have hr : K.Negl (band g P.rim x) := by
    refine band_dead hp.amp hx.1 (fun hf => h ⟨hs.spot_bd hf, ?_⟩)
    evt [hs.spot_time hf] with ht
    linarith only [ht.1, ht.2]
  apply hn
  unfold emit
  dominance only [hi, hr, hs.freq]

lemma forcing_out_impl (h : Density d b g A) (hx : Out x) : K.Negl (forcing g A x) := by
  simp only [forcing, ← band_eq]
  dominance only [hs.freq, band_dead (h.amp hs.ld2) hx.1 (hs.spot_out hx)]

lemma emit_out (hp : Packed g d b P) (hx : Out x) :
    emit g P x ≈ₖ vol g P.interior x := by
  simp only [Like, vol_eq, emit, ← smul_sub, add_sub_cancel_left]
  dominance only [hs.freq, band_dead hp.amp hx.1 (hs.spot_out hx)]

lemma bulk_out [CompleteSpace E] (hj : Kernel g d b J) (hx : Out x) :
    bulk g J x ≈ₖ (∫ t in -flight..flight, row g J (x, t)) := by
  have hsx := hs.small_s hx.1
  have he := segment_dead hj hx.1 hsx small_flight (fun _ => hs.spot_ray_out hx)
  apply Like.symm
  intro c
  apply (he c).congr
  evt [hs.row_ok hj.cap hx.1 past hsx, hs.row_ok hj.cap hx.1 hsx small_flight] with h h'
  unfold bulk
  rw [← intervalIntegral.integral_add_adjacent_intervals h h', add_sub_cancel_left]

end Setup

@[expose] def rawRow (g : Front) (J : Leaf → E) (y : X 4 × ℝ) : E :=
  ∫ η in (-6:ℝ)..6, expi (g.L * η * y.2) • J (y, η)

/-- Demodulated interior integral with fixed limits; used on Out. -/
@[expose] def full [Cur] (g : Front) (J : Leaf → E) (x : X 4) : E :=
  g.L • ∫ t in -flight..flight, rawRow g J (x, t)

omit [Epoch] in
lemma row_eq (g : Front) (J : Leaf → E) (y : X 4 × ℝ) :
    row g J y = oscillation g y.1 • rawRow g J y := by
  simp only [row, rawRow, hit, kick_eq, mul_smul, intervalIntegral.integral_smul]

lemma Setup.vol_full [CompleteSpace E] (hs : Setup e d p g) (hj : Kernel g d b J)
    (hx : Out x) : demod g (vol g J) x ≈ₖ full g J x := by
  simp only [demod, vol_eq]
  refine (((hs.bulk_out hj hx).smul hs.freq.bd.modt).smul (expi_bd _).modt).trans (Like.of_eq ?_)
  evt []
  simp only [row_eq, intervalIntegral.integral_smul]
  rw [smul_comm _ g.L, smul_smul]
  simp [oscillation, expi, ← Complex.exp_add, full]

end

/-! ## Differentiating emission

Inside and outside differential operators on amplitudes, including cost from the
phase. To these add a jump term from interior to boundary, due to the moving limit.
-/

def cost (g : Front) (v : ℝ) : ℂ := Complex.I * (g.L * v : ℝ)

def inside (g : Front) (J : Leaf → E) (i : Fin 4) (z : Leaf) : E :=
  dx i J z + cost g (pd i g.phase z.1.1) • J z

def outside (g : Front) (A : Edge → E) (i : Fin 4) (v : Edge) : E :=
  pd (.inl i) A v +
    cost g (pd i g.phase v.1 + v.2 * pd i g.s v.1) • A v

/-- Pack representing differentiation. -/
def step (g : Front) (P : Pack E) (i : Fin 4) : Pack E where
  interior := inside g P.interior i
  rim v := jump g P.interior i v + outside g P.rim i v

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma cost_sym {D α : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D α]
    {f : ℋ (D → ℝ)} {x : ℋ D} (hf : K.Sym d 0 f x) :
    K.Sym d e (fun y => cost g (f y)) x :=
  (Gauge.Sym.kfixed Complex.I).kmul₀
    ((((Gauge.Sym.kconst hs.freq.bd).kmul hf).kmono (by price)).clm Complex.ofRealCLM)

variable {W : Gates}

lemma inside_cap (hw : Crown g W) (hj : Cap W.leaf d b J) (i : Fin 4) :
    Cap W.leaf d (e+b) (inside g J i) := fun z hz =>
  (((hj hz).kpd _).kmono (by price only [hs.de])).add
    ((hs.cost_sym (((idW d z).fst.fst.kthen (hs.dφ (hw.leaf hz).patch)).apply i)).ksmul (hj hz))

lemma jump_cap (hw : Crown g W) (hj : Cap W.leaf d b J) (i : Fin 4) :
    Cap W.edge d b (jump g J i) := fun _ hv =>
  hs.jump_sym (hw.edge hv) (hj (hw.diag hv)) i

lemma outside_cap (hw : Crown g W) (ha : Cap W.edge d b A) (i : Fin 4) :
    Cap W.edge d (e+b) (outside g A i) := by
  intro v hv
  have h := hw.edge hv
  have ix := idW d v
  have hη := (ix.snd.kmono (by price only [hs.dp])).ksym h.freq.bd
  exact (((ha hv).kpd _).kmono (by price only [hs.de])).add
    ((hs.cost_sym (((ix.fst.kthen (hs.dφ h.patch)).apply i).add
      (hη.kmul₀ ((ix.fst.kthen (hs.ds h.patch)).apply i)))).ksmul (ha hv))

lemma rim_cap (hw : Crown g W) (hj : Cap W.leaf d b P.interior)
    (ha : Cap W.edge d b P.rim) (i : Fin 4) :
    Cap W.edge d (e+b) (step g P i).rim :=
  ((hs.jump_cap hw hj i).mono (by price only [hs.ep])).add (hs.outside_cap hw ha i)

lemma packed_step (hp : Packed g d b P) (i : Fin 4) :
    Packed g d (e+b) (step g P i) :=
  ⟨⟨hs.inside_cap hs.whole_crown hp.kernel.cap i, fun c =>
      (hs.inside_cap hs.dark_crown (hp.kernel.tail (c-e)) i).mono (by price)⟩,
    ⟨hs.rim_cap hs.whole_crown hp.kernel.cap hp.amp.cap i, fun c =>
      (hs.rim_cap hs.dark_crown (hp.kernel.tail (c-e)) (hp.amp.tail _) i).mono (by price)⟩⟩

end Setup

section
omit [Epoch]

variable {D α : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D α]

lemma pd_cost (g : Front) {f d : D → ℝ} {x : D} {i : α} (hf : PD i f x d) :
    PD i (fun y => cost g (f y)) x (fun y => cost g (d y)) :=
  hf.const_mul.ofReal.const_mul

lemma pd_carrier (g : Front) {f d : D → ℝ} {u : D → E} {x : D} {i : α}
    (hu : CAt 1 u x) (hf : PD i f x d) :
    pd i (fun y => expi (g.L * f y) • u y) x =
      expi (g.L * f x) • (pd i u x + cost g (d x) • u x) := by
  rw [smul_add, smul_smul, add_comm]
  exact ((pd_cost g hf).cexp.smul (.leaf hu)).eq

lemma pd_hit {J : Leaf → E} {g : Front} {z : Leaf}
    (hj : CAt 1 J z) (hφ : CAt 1 g.phase z.1.1) (i : Fin 4) :
    dx i (hit g J) z = hit g (inside g J i) z := by
  have h := PD.id (x := z) (i := .inl (.inl i))
  have hf : PD (.inl (.inl i)) (fun y : Leaf => g.phase y.1.1 + y.2 * y.1.2) z
      (fun y => pd i g.phase y.1.1) := by
    simpa only [pd, axis_inl, zero_mul, mul_zero, add_zero] using
      (h.fst.fst.chain (f := fun y : Leaf => y.1.1) hφ).add (h.snd.mul h.fst.snd)
  exact pd_carrier g hj hf

lemma pd_tap {A : Edge → E} {g : Front} {v : Edge}
    (ha : CAt 1 A v) (hφ : CAt 1 g.phase v.1) (hs : CAt 1 g.s v.1) (i : Fin 4) :
    pd (.inl i) (tap g A) v = tap g (outside g A i) v := by
  have h := PD.id (x := v) (i := .inl i)
  have hf : PD (.inl i) (fun y : Edge => g.phase y.1 + y.2 * g.s y.1) v
      (fun y => pd i g.phase y.1 + y.2 * pd i g.s y.1) := by
    simpa only [pd, axis_inl, zero_mul, zero_add] using
      (h.fst.chain hφ).add (h.snd.mul (h.fst.chain hs))
  exact pd_carrier g ha hf

lemma band_jump (g : Front) (J : Leaf → E) (x : X 4) (i : Fin 4) :
    band g (jump g J i) x = pd i g.s x • row g J (x, g.s x) := by
  unfold band row
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun _ _ => smul_comm _ _ _

lemma fiber_reg {f : ℋ (D × ℝ → E)} {s t : ℋ ℝ} {x : ℋ D}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → K.Sym d b f (x, r)) :
    Ev (∀ r ∈ Set.uIcc s t, CAt 1 f (x, r)) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hr => (h _ hr).uc 1 le_top

lemma fiber_pd [Fintype α] [CompleteSpace E]
    {f g : ℋ (D × ℝ → E)} {s t : ℋ ℝ} {x : ℋ D}
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → K.Sym d b f (x, r))
    (i : α) (he : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → Ev (pd (.inl i) f (x, r) = g (x, r))) :
    Ev (pd i (fun y => ∫ r in s..t, f (y, r)) x = ∫ r in s..t, g (x, r)) :=
  chain_eq ((fiber_reg hf).mono fun h => pd_int h i) (int_eq he)

end

namespace Setup

variable (hs : Setup e d p g) [CompleteSpace E]
include hs

lemma pd_band (ha : Cap AtEdge d b A) (hx : Patch x) (i : Fin 4) :
    Ev (pd i (band g A) x = band g (outside g A i) x) := by
  refine fiber_pd (g := tap g (outside g A i)) (fun _ h =>
    hs.tap_sym ha ⟨hx, freq_band h⟩) i ?_
  intro η hη
  have hv : AtEdge (x, η) := ⟨hx, freq_band hη⟩
  evt [(ha hv).uc 1 le_top, (hs.phase _ hx).1.1.uc 1 le_top, (hs.sreg _ hx).1.uc 1 le_top] with ha hφ h
  exact pd_tap ha hφ h i

lemma pd_row (hj : Cap AtLeaf d b J) (hx : Patch x) (ht : Small t) (i : Fin 4) :
    Ev (pd (.inl i) (row g J) (x, t) = row g (inside g J i) (x, t)) := by
  refine fiber_pd (x := (x, t)) (g := hit g (inside g J i)) (fun _ h =>
    hs.hit_sym hj ⟨hx, ht, freq_band h⟩) _ ?_
  intro η hη
  have hz : AtLeaf ((x, t), η) := ⟨hx, ht, freq_band hη⟩
  evt [(hj hz).uc 1 le_top, (hs.phase _ hx).1.1.uc 1 le_top] with hj hφ
  exact pd_hit hj hφ i

lemma pd_bulk (hj : Cap AtLeaf d b J) (hx : Patch x) (i : Fin 4) :
    Ev (pd i (bulk g J) x = bulk g (inside g J i) x + band g (jump g J i) x) := by
  have hc := fiber_reg (fun _ h => hs.row_sym hj hx (hs.past_range hx h))
  have he : Ev (∫ t in -flight..g.s x, pd (.inl i) (row g J) (x, t) =
      ∫ t in -flight..g.s x, row g (inside g J i) (x, t)) :=
    int_eq (fun _ h => hs.pd_row hj hx (hs.past_range hx h) i)
  evt [hc, he, (hs.sreg _ hx).1.uc.diff le_top] with hc he h
  refine (pd_int_upper hc h i).trans ?_
  rw [he, band_jump, bulk]

lemma pd_emit (hp : Packed g d b P) (hx : Patch x) (i : Fin 4) :
    Ev (pd i (emit g P) x = emit g (step g P i) x) := by
  have hj := hp.kernel.cap
  have ha := hp.amp.cap
  have hr : Ev (band g (step g P i).rim x =
      band g (jump g P.interior i) x + band g (outside g P.rim i) x) :=
    int_add (hs.tap_ok (hs.jump_cap hs.whole_crown hj i) hx)
      (hs.tap_ok (hs.outside_cap hs.whole_crown ha i) hx) (fun _ _ => .all (smul_add ..))
  evt [hr, hs.pd_band ha hx i, hs.pd_bulk hj hx i, (hs.bulk_sym hj hx).uc 1 le_top,
    (hs.band_sym ha hx).uc 1 le_top] with hr hb hh hi ha
  refine (((PD.leaf (i := i) hi).add (.leaf ha)).const_smul (a := g.L)).eq.trans ?_
  rw [hh, hb, emit, hr, add_assoc]
  rfl

lemma emit_pd_of {f : ℋ (X 4 → E)} (hp : Packed g d b P)
    (h : ∀ y : ℋ (X 4), Patch y → Ev (f y = emit g P y))
    (hx : Patch x) (i : Fin 4) : Ev (pd i f x = emit g (step g P i) x) :=
  chain_eq ((patch_germ h hx).mono fun h => pd_congr i h) (hs.pd_emit hp hx i)

end Setup

/-! ## The full 2-jet -/

abbrev Word := Option (Fin 4 × Option (Fin 4))

def words (g : Front) (P : Pack E) : Word → Pack E
  | none => P
  | some (i, none) => step g P i
  | some (i, some j) => step g (step g P j) i

def jets (g : Front) (P : Pack E) : Pack (Word → E) := .pie (words g P)

def jet (u : X 4 → E) (x : X 4) : Word → E
  | none => u x
  | some (i, none) => pd i u x
  | some (i, some j) => pd i (pd j u) x

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma jets_pack (hp : Packed g d b P) : Packed g d (e+(e+b)) (jets g P) := by
  apply Packed.pie
  rintro (_ | ⟨i, _ | j⟩)
  · exact hp.mono (by price only [hs.ep])
  · exact (hs.packed_step hp i).mono (by price only [hs.ep])
  · exact hs.packed_step (hs.packed_step hp j) i

lemma jets_emit [CompleteSpace E] (hp : Packed g d b P) (hx : Patch x) :
    Ev (jet (emit g P) x = emit g (jets g P) x) := by
  refine hs.emit_pi (hs.jets_pack hp) hx ?_
  rintro (_ | ⟨i, _ | j⟩)
  · exact .all rfl
  · exact hs.pd_emit hp hx i
  · exact hs.emit_pd_of (hs.packed_step hp j) (fun _ hy => hs.pd_emit hp hy j) hx i

end Setup

/-! ## Wave operator calculation

We know how to form the 2-jet of any emitted field as an emission. Apply the wave
operator on the packs at each x. Identify the interior and boundary responses
algebraically. A single calculation covers the base and varied operators:
use parameter τ for the time-time coefficient (usual value 1), so the nominal
principal part to compare to has a factor τ.
-/

namespace Op
section
open scoped TensRing
omit [Epoch]

variable (o : Op κ)

def read (x : X 4) (w : Word → Val κ) : Val κ :=
  o.act x (w none) (fun i => w (some (i, none))) (fun i j => w (some (i, some j)))

def readMap (x : X 4) : (Word → Val κ) →L[ℂ] Val κ :=
  LinearMap.toContinuousLinearMap {
    toFun := o.read x
    map_add' u v := by simp only [read, Pi.add_apply, act_add]
    map_smul' c u := by simp only [read, Pi.smul_apply, act_scale, RingHom.id_apply]
  }

def Fits (g : Front) (τ : ℝ) (x : X 4) : Prop :=
  o.bend x = average (o.H x) - τ • (g.q x).ell

def response (g : Front) (τ : ℝ) (J : WaveLeaf κ) : Pack (Val κ) where
  interior z := τ • T₀ g J z + tErr o g J z
  rim v := τ • B₀ g J v + bErr o g J v

variable {g : Front} {J : WaveLeaf κ}

lemma dx_in {J : Leaf → E} {z : Leaf} (hj : CAt 2 J z) (hφ : CAt 2 g.phase z.1.1) (i j : Fin 4) :
    dx i (inside g J j) z =
      dx i (dx j J) z + (cost g (pd i (pd j g.phase) z.1.1) • J z +
        cost g (pd j g.phase z.1.1) • dx i J z) := by
  have h := PD.id (x := z) (i := .inl (.inl i))
  have hp := pd_cost g (h.fst.fst.chain (f := fun y : Leaf => y.1.1) (hφ.pd j le_rfl))
  have hd := PD.leaf (i := .inl (.inl i)) (hj.pd (.inl (.inl j)) le_rfl)
  exact (hd.add (hp.smul (.leaf (hj.lower (by norm_num))))).eq

lemma read_in (τ : ℝ) {z : Leaf} (hL : g.L ≠ 0) (hb : g.b z.1.1 ≠ 0)
    (ho : o.Fits g τ z.1.1)
    (hj : CAt 2 J z) (hφ : CAt 2 g.phase z.1.1) :
    o.read z.1.1 ((jets g (.body J)).interior z) =
      g.L • (o.response g τ J).interior z := by
  change o.act z.1.1 (J z) (fun i => inside g J i z)
    (fun i j => inside g (inside g J j) i z) =
    g.L • (τ • T₀ g J z + tErr o g J z)
  funext k
  unfold T₀ rayD tErr head drag shift tWeak push act Front.velocity
  rw [ho]
  unfold average Mat.bil Mat.mv grad
  simp only [inside, Pi.zero_apply, dx_in hj hφ, cost, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  have hl : (g.L : ℂ) * (g.L : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hL)
  have hv : (g.b z.1.1 : ℂ) * (g.b z.1.1 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hb)
  tens_ring [hl, hv, Complex.I_mul_I]

lemma rim1 (g : Front) (J : WaveLeaf κ) (i : Fin 4) :
    (step g (.body J) i).rim = jump g J i := by
  funext v
  simp [step, Pack.body, outside, pd_const]

lemma read_edge (τ : ℝ) (J : WaveLeaf κ) (v : Edge) (hL : g.L ≠ 0)
    (ho : o.Fits g τ v.1) :
    o.read v.1 ((jets g (.body J)).rim v) =
      g.L • (o.response g τ J).rim v := by
  change o.act v.1 0 (fun i => (step g (.body J) i).rim v)
    (fun i j => jump g (inside g J j) i v + outside g (step g (.body J) j).rim i v) =
    g.L • (τ • B₀ g J v + bErr o g J v)
  simp only [rim1]
  funext k
  unfold outside B₀ Front.divisor Front.b bErr slip act
  rw [ho]
  unfold average Mat.bil grad
  simp only [jump, trace, inside, diag, cost, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  have hl : (g.L : ℂ) * (g.L : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hL)
  tens_ring [hl]

end
end Op

section
omit [Epoch]

lemma read_coeff (o : Op κ) (τ : ℝ) (p : Coeff κ) {x : X 4}
    (hh : o.H x = varied p.p + τ • (0 : WP).ell) (hl : o.low x = -p.low)
    {u : WaveField κ} (hu : CAt 2 u x) :
    o.read x (jet u x) = τ • pds [0, 0] u x - p.acc u x := by
  have tr : (∑ i, ∑ j, o.H x i j • pd i (pd j u) x) =
      τ • pd 0 (pd 0 u) x - p.p.acc u x := by
    simp only [hh, varied, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum, ← WP.acc_eq_trace _ hu, WP.zero_acc, sub_zero]
    abel
  change _ = τ • pd 0 (pd 0 u) x - (p.p.acc u x + p.lower (Wave.jet u (pd 0 u) x))
  rw [← sub_sub, ← tr]
  funext k
  simp only [Op.read, Op.act, hl, jet, Pi.neg_apply, neg_smul, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, Coeff.lower, Fintype.sum_option, jet_pd,
    show Wave.jet u (pd 0 u) x none = u x from rfl, Finset.sum_neg_distrib]
  abel

lemma average_good {p : WP} (hp : p.Good) : average p.ell = p.ell := by
  funext i j
  rw [average, hp.ell_symm j i]
  ring

end

lemma Setup.wave_op (hs : Setup e d p g) {J : ℋ (WaveLeaf κ)}
    (hj : Kernel g d b J) (hx : Patch x) {o : ℋ (Op κ)} {τ : ℝ}
    (q : ℋ (Coeff κ))
    (ho : Ev (o.Fits g τ x ∧ o.H x = varied q.p + τ • (0 : WP).ell ∧ o.low x = -q.low)) :
    Ev (τ • pds [0, 0] (vol g J) x - q.acc (vol g J) x = serve g (o.response g τ J) x) := by
  -- Up to normalization, response at x is read applied to jets.
  -- Commute read with emission.
  have hb : Ev (g.b x ≠ 0) := by dominance only [hs.b_lo hx]
  have hl : Ev (g.L ≠ 0) := hs.pos.mono (fun h => h.ne')
  have h : Ev (emit g (o.response g τ J) x =
      g.L⁻¹ • o.read x (emit g (jets g (.body J)) x)) := by
    refine hs.emit_map (hs.jets_pack (.body hj)) hx (g.L⁻¹ • o.readMap x) ?_ ?_
    · intro t η ht hη
      have hz : AtLeaf ((x, t), η) := ⟨hx, ht, hη⟩
      evt [ho, hl, hb, (hj.cap hz).uc 2 le_top,
        (hs.phase _ hx).1.1.uc 2 le_top] with ho hl hb hj hφ
      change _ = g.L⁻¹ • o.read x _
      rw [o.read_in (z := ((x, t), η)) τ hl hb ho.1 hj hφ, inv_smul_smul₀ hl]
    · intro η _
      evt [ho, hl]
      change _ = g.L⁻¹ • o.read x _
      rw [o.read_edge τ J (x, η) hl ho.1, inv_smul_smul₀ hl]
  -- Now read the wave operator off the emitted 2-jet.
  have hu : Ev (CAt 2 (vol g J) x) := (hs.emit_sym (.body hj) hx).uc 2 le_top
  evt [h, ho, hu, hl, hs.jets_emit (.body hj) hx] with h ho hu hl he
  rw [← read_coeff _ τ q ho.2.1 ho.2.2 hu, vol, he, serve, h, smul_inv_smul₀ hl]

public section

namespace Setup
variable (hs : Setup e d p g)
include hs
variable {J : ℋ (WaveLeaf ι)}

/-- The core calculation: applying P to a wave yields a source,
on the nose locally on our patch. -/
lemma wave_vol (hj : Kernel g d b J) (hx : Patch x) :
    Ev (ShortWave.P p (vol g J) x =
      serve g ⟨transOp p g J, edgeOp p g J⟩ x) := by
  simpa only [Op.response, one_smul] using!
    hs.wave_op hj hx (o := baseOp p g) (τ := 1) (p x) (by
      evt [hs.hyp _ hx] with h
      simp [Op.Fits, baseOp, average_good h, varied])

lemma wave_vol_var (hj : Kernel g d b J) (hx : Patch x) (dp : ℋ (LinearEq ι)) :
    Ev (-(dp x).acc (vol g J) x =
      serve g ⟨tErr (varOp dp) g J, bErr (varOp dp) g J⟩ x) := by
  simpa only [Op.response, zero_smul, zero_sub, zero_add] using!
    hs.wave_op hj hx (o := varOp dp) (τ := 0) (dp x) (by evt []; simp [Op.Fits, varOp])

lemma solve {P : ℋ (Pack (Val ι))} (hp : Packed g d b P) (ha : Answer d b p g P J) :
    Sol e p (serve g P) (vol g J) := by
  have hj := ha.kernel
  refine ⟨hs.emit_compact (.body hj), ⟨_, fun _ hx => hs.emit_sym (.body hj) hx.1⟩, ?_⟩
  intro x hx
  apply (Like.of_eq (hs.wave_vol hj hx.1)).trans
  exact (hs.emit_same (P := ⟨transOp p g J, edgeOp p g J⟩)
    (fun _ hz => hs.trans_sym hz (hj.cap hz))
    (fun _ hv => hs.edge_sym hv (hj.cap (hs.whole_crown.diag hv)))
    hp hx.1 ha.interior ha.rim).smul hs.freq.bd.modt

end Setup

/-- Solution kernel for a density. -/
@[expose] def born [Cur] (b : ℝ) (p : LinearEq ι) (g : Front) (A : WaveDensity ι) :
    WaveLeaf ι := total b p g (fun _ => 0) A

namespace Setup
variable (hs : Setup e d p g)
include hs
variable {F : ℋ (WaveDensity ι)}

lemma born_kernel (hf : Amp g d b F) : Kernel g d b (born b p g F) :=
  (hs.answer (.edge hf)).kernel

lemma born_sol (hf : Amp g d b F) :
    Sol e p (forcing g F) (vol g (born b p g F)) := by
  have h : Sol e p (serve g (.edge F)) (vol g (born b p g F)) :=
    hs.solve (.edge hf) (hs.answer (.edge hf))
  simpa only [serve_edge] using h

lemma born_same (hf : Amp g d b F) {u : ℋ (WaveField ι)}
    (hu : Sol e p (forcing g F) u) (hx : Slab x) :
    u x ≈ₖ vol g (born b p g F) x :=
  hs.toGood.unique_impl hs.le_fq hu (hs.born_sol hf) x hx

end Setup

/-! ## Closure -/

variable {u v : ℋ (X 4 → E)}

lemma Sol.congr {u f f' : ℋ (WaveField ι)} (hu : Sol c p f u)
    (h : ∀ x : ℋ (X 4), Slab x → f x ≈ₖ f' x) : Sol c p f' u :=
  ⟨hu.comp, hu.reg, fun _ hx => Like.trans (hu.wave _ hx) (h _ hx)⟩

/-- Conormal closure class. The representation is conditional on the front
occurring in some setup (for geometry and regularity).

We require exact eventual representation on the patch; in particular,
derivatives are determined too. -/
structure Style (d : ℝ) (g : ℋ Front) (u : ℋ (X 4 → E)) : Prop where
  repr {ι : Type} [Fintype ι] {p : ℋ (LinearEq ι)} {e : ℝ} (hs : Setup e d p g) :
    ∃ (b : ℝ) (P : ℋ (Pack E)), Packed g d b P ∧
      ∀ x : ℋ (X 4), Patch x → Ev (u x = emit g P x)

namespace Style

lemma compact (hu : Style d g u) (hs : Setup e d p g) : Compact u := by
  obtain ⟨_, _, hp, he⟩ := hu.repr hs
  intro x hx hn
  apply hs.emit_compact hp x hx
  exact fun hv => hn (hv.congr ((he _ hx.1).mono fun h => h.symm))

lemma of_emit (hp : Packed g d b P) : Style d g (emit g P) where
  repr _ := ⟨_, _, hp, fun _ _ => .all rfl⟩

lemma zero : Style d g (fun _ => (0:E)) where
  repr _ := by
    refine ⟨0, _, .body .zero, fun _ _ => ?_⟩
    evt []
    rw [← vol, vol_eq]
    simp [bulk, row, hit]

variable [CompleteSpace E]

lemma add (hu : Style d g u) (hv : Style d g v) :
    Style d g (fun x => u x + v x) where
  repr hs := by
    obtain ⟨a, P, hp, he⟩ := hu.repr hs
    obtain ⟨b, Q, hq, he'⟩ := hv.repr hs
    refine ⟨max a b, _, (hp.mono (le_max_left _ _)).add (hq.mono (le_max_right _ _)),
      fun _ hx => ?_⟩
    evt [hs.emit_add hp hq hx, he _ hx, he' _ hx] with h he he'
    rw [h, he, he']

lemma coeff (hu : Style d g u) {f : ℋ (X 4 → ℂ)} (hf : Cap Patch d b f) :
    Style d g (fun x => f x • u x) where
  repr hs := by
    obtain ⟨_, P, hp, he⟩ := hu.repr hs
    refine ⟨_, _, hp.mul hf, fun _ hx => ?_⟩
    evt [hs.emit_mul hp hx f, he _ hx] with h he
    rw [h, he]

lemma partials (hu : Style d g u) (i : Fin 4) : Style d g (pd i u) where
  repr hs := by
    obtain ⟨_, P, hp, he⟩ := hu.repr hs
    exact ⟨_, _, hs.packed_step hp i, fun _ hx => hs.emit_pd_of hp he hx i⟩

lemma forcing (hs : Setup e d p g) (h : Density d b g A) :
    Style d g (forcing g A) := by
  simp only [← serve_edge]
  exact (of_emit (.edge (h.amp hs.ld2))).coeff
    (fun _ _ => (Gauge.Sym.kconst hs.freq.bd).clm Complex.ofRealCLM)

lemma coord {f : ℋ (X 4 → κ → E)} (h : Style d g f) (i : κ) :
    Style d g (fun x => f x i) where
  repr hs := by
    obtain ⟨_, P, hp, he⟩ := h.repr hs
    refine ⟨_, _, hp.get i, fun _ hx => ?_⟩
    evt [hs.emit_get hp hx i, he _ hx] with h he
    rw [h, he]

lemma pi {f : ℋ (X 4 → κ → E)} (h : ∀ i : κ, Style d g (fun x => f x i)) :
    Style d g f where
  repr hs := by
    choose a Q hp he using fun i => (h i).repr hs
    obtain ⟨b, hb⟩ := (Set.finite_range a).bddAbove
    let P : ℋ (Pack (κ → E)) := .pie fun i => Q i
    have hp : Packed g d b P := .pie fun i => (hp i).mono (hb (Set.mem_range_self i))
    exact ⟨_, _, hp, fun _ hx => hs.emit_pi hp hx (fun i => he i _ hx)⟩

end Style

lemma Setup.retarded_impl (hs : Setup e d p g) {f : ℋ (WaveField ι)}
    (h : ∀ i : ι, Style d g (fun x => f x i)) :
    ∃ u : ℋ (WaveField ι), Sol e p f u ∧ ∀ i : ι, Style d g (fun x => u x i) := by
  -- Put in source normalization, then solve by transport.
  have hi : K.Bd (-e) g.L⁻¹ := by dominance only [hs.freq]
  have hf : Style d g (fun x => g.L⁻¹ • f x) :=
    (Style.pi h).coeff (fun _ _ => (Gauge.Sym.kconst hi).clm Complex.ofRealCLM)
  obtain ⟨_, _, hp, he⟩ := hf.repr hs
  have ha := hs.answer hp
  refine ⟨_, (hs.solve hp ha).congr (fun _ hx => .of_eq ?_),
    (Style.of_emit (.body ha.kernel)).coord⟩
  evt [he _ hx.1, hs.pos] with he hl
  rw [serve, ← he, smul_inv_smul₀ hl.ne']

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret
