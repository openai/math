module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfVoices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPlay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Stamping the beam rows

Combines the local algebra in Path with the generator product on the
finite box (Voices). Expand stamp jets and operator defect through
order two.

* `Press`: a deck is played; we're using an approximate version
  (`S`) of the spool it gives.
* `guide`: generator symbols meet the stability/consistency criteria.
* `align`: formal step coefficients from Path agree with plugging in
  the product formula, where cutoff matches (or input is muted).
* `signal`: actual stamp jets with phase and I-powers removed. `pulse`
  steps one derivative further.
* `expansion`: three-term approximation for this signal.
* `defect_series`: for the defect itself (after normalization).

Conclusions: demodulated plane approximation (`plane`);
small error in defect given bounds on the formal errors (`defect_air`).
All with unit-cost symbol estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open scoped Dominance Est

open Filter Topology
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

attribute [local instance] Run.curr
open Gauge Torus
open scoped ComplexConjugate
local notation "ii" => Deck.spiral

open Roll Voices

/-! ### Symbols and box -/

/-- Spool generator symbols, extended by tiling in base. -/
def kit (S : Spool) : Drum := fun p =>
  (S.h (torCell p.1, p.2), S.K (torCell p.1, p.2))

def Room [Trial] (S : Spool) :=
  ∀ p ∈ tsupport S, Large p.1

/-- Playing on a box of size `M` with small parameter `ε`. The spool `S` has
symbol errors within budget `τ` and doesn't leak out of `Large`. -/
structure Press [Run] (M : ℋ ℕ) (ε τ R : ℋ ℝ) (d : ℋ Deck) (S : ℋ Spool) : Prop where
  play : Play R d
  tempo : Tempo ε τ
  box_size : N.g.Dom ((M:ℝ) * ε) 1
  box_buffer : Ev (4*R + 1 ≤ ε * M)
  diff (p : ℋ Phase) : Air p τ (S - d.reel R ε)
  room : Ev (Room S)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]

lemma cell_air [Run] {f : ℋ (X n × P → E)} {b : ℋ ℝ}
    (hb : Ev (b < Real.pi)) (hs : Ev (∀ z, b < ‖z.1‖ → f z = 0))
    {r : ℋ ℝ} {z : ℋ (X n × P)}
    (hf : Air (torCell z.1, z.2) r f) :
    Air z r (fun y => f (torCell y.1, y.2)) := by
  have hh : Air (z + (torCell z.1 - z.1, 0)) r f := by
    convert hf using 1
    funext _
    exact Prod.ext (by simp) (by simp)
  apply hh.translate.congr
  evt [hb, hs]
  filter_upwards [continuous_fst.continuousAt.eventually (torCell_local hb z.1)]
    with ⟨x, y⟩ h
  simp only [Prod.mk_add_mk, add_zero]
  rcases h with h|h
  · rw [h]
  · rw [hs (torCell x, y) h.1, hs (_, y) h.2]

end

lemma Room.zero [Trial] {S : Spool} (h : Room S) (p : Phase) (hp : 2.5 < ‖p.1‖) : S p = 0 := by
  by_contra hn
  exact hp.not_ge (h p (subset_closure hn)).norm_le

lemma kit_per (S : Spool) (p : Phase) : Per (fun x => kit S (horizontal p x)) :=
  ((torCell_per (d := 4)).xslice (p.1 0)).comp fun y => (S.h (y, p.2), S.K (y, p.2))

variable [Run]
variable {R ε τ : ℋ ℝ} {M : ℋ ℕ} {d : ℋ Deck} {S : ℋ Spool}

lemma good_kit {r : ℋ ℝ}
    (hs : Ev (∀ p, 2.5 < ‖p.1‖ → S p = 0))
    (hf : ∀ p : ℋ Phase, Air p r S) : GoodDrum r (kit S) := by
  refine ⟨Ev.all (kit_per _), fun p => ?_⟩
  have h := cell_air (z := p)
    (Ev.all ((show (2.5 : ℝ) < 3 by norm_num).trans Real.pi_gt_three))
    hs (hf _)
  exact h.fst.prodMk h.snd.fst

lemma Play.reel_room (h : Play R d) : Ev (Room (d.reel R ε)) := by
  evt [h.reel_support ε, zone_spec 0] with hs hz
  exact fun p hp => hz.2.1 _ (hs p hp).1

namespace Press
open scoped StableAttractors.Price
variable (h : Press M ε τ R d S)
include h

lemma guide : Guide M ε τ (kit (d.reel R ε)) (kit S) where
  tempo := h.tempo
  ideal := good_kit (h.play.reel_room.mono fun h => h.zero) (h.play.reel_sym h.tempo.small)
  skew := by
    evt []
    intro i j
    funext p
    let q := (torCell p.1, p.2)
    change -((Deck.curtain R q * axle d.bg d.g q j i : ℝ) : ℂ) =
      ((Deck.curtain R q * axle d.bg d.g q i j : ℝ) : ℂ)
    rw [axle_skew]; simp
  hush := by
    evt [h.box_buffer, h.play.reel_support ε] with hb hs
    intro v hv z
    have he : d.reel R ε (torCell z, v) = 0 := by
      by_contra hn
      have hr := (hs _ (subset_closure hn)).2.2
      change len v ≤ 4 * R at hr
      price only [hr, hv, hb, norm_le_len v]
    simp [kit, Spool.h, Spool.K, he]
  perturb := by
    apply good_kit _ h.diff
    evt [h.room, h.play.reel_room (ε := ε)] with hs hr
    intro p hp
    simp only [Pi.sub_apply, hs.zero p hp, hr.zero p hp, sub_self]

lemma η_soft (i : ℋ (Slot M)) : N.g.Dom (η ε i) 1 := by
  refine (Dom.of_le ?_).trans h.box_size
  evt [h.tempo.pos] with he
  rw [η, norm_smul, norm_lat, Real.norm_of_nonneg he.le,
    abs_of_nonneg (by positivity), mul_comm _ ε]
  exact mul_le_mul_of_nonneg_left ((box_iff _ _).mp i.1.property) he.le

end Press

/-! ### Local matching -/

section
omit [Run]

def rawKit [Trial] (d : Deck) : Drum := fun p => (h d.g p, d.K p)

def playF (f : Field) (i : Polar) (p : Phase) := promote (f p i)

lemma pd_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (l : E →L[ℝ] G) (k : G →L[ℝ] E) (h : ∀ v, k (l v) = v)
    (f : Phase → E) (i : Fin 4 ⊕ Fin 3) :
    pd i (fun x => l (f x)) = fun x => l (pd i f x) := by
  funext x
  unfold pd
  by_cases hf : DifferentiableAt ℝ f x
  · exact fderiv_clm l hf _
  have hn : ¬DifferentiableAt ℝ (fun x => l (f x)) x := fun hm =>
    hf (by simpa [Function.comp_def, h] using k.differentiableAt.comp x hm)
  rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hf,
    zero_apply, zero_apply, map_zero]

lemma pv_promote (j) (f : Phase → Mat 4) :
    pv j (fun x => promote (f x)) = fun x => promote (pv j f x) :=
  pd_split promote realPart (fun _ => rfl) f _

lemma px_real (j) (f : Phase → ℝ) :
    px j (fun x => (f x : ℂ)) = fun x => ((px j f x : ℝ) : ℂ) :=
  pd_split Complex.ofRealCLM Complex.reCLM (fun _ => rfl) f _

lemma pv_real (j) (f : Phase → ℝ) :
    pv j (fun x => (f x : ℂ)) = fun x => ((pv j f x : ℝ) : ℂ) :=
  pd_split Complex.ofRealCLM Complex.reCLM (fun _ => rfl) f _

lemma m_promote (l : Phase → ℝ) (f : Phase → Mat 4) (p : Phase) :
    m₁ (fun x => (l x : ℂ)) (fun x => promote (f x)) p = promote (m₁ l f p) ∧
    m₂ (fun x => (l x : ℂ)) (fun x => promote (f x)) p = promote (m₂ l f p) := by
  have h (a : ℝ) : (a : ℂ) / 2 = ((a/2 : ℝ) : ℂ) := by push_cast; rfl
  have k (a : ℝ) : (a : ℂ) / 4 = ((a/4 : ℝ) : ℂ) := by push_cast; rfl
  simp only [m₁, m₂, pv_promote, pv_real, px_real, h, k,
    Complex.coe_smul, map_sum, map_add, map_smul, and_self]

lemma m_switch {p : Phase} (l l' : Phase → ℝ) (f : Phase → Mat 4)
    (h : l =ᶠ[𝓝 p] l' ∨ Muted p f) :
    (l p : ℂ) • promote (f p) = promote (l' p • f p) ∧
    m₁ (fun x => (l x : ℂ)) (fun x => promote (f x)) p = promote (m₁ l' f p) ∧
    m₂ (fun x => (l x : ℂ)) (fun x => promote (f x)) p = promote (m₂ l' f p) := by
  rw [(m_promote l f p).1, (m_promote l f p).2, Complex.coe_smul, map_smul]
  rcases h with h|h
  · have cc (i) (g : Phase → ℝ) : pd i g = pds [i] g := rfl
    rw [h.eq_of_nhds]
    simp only [m₁, m₂, px, pv, cc, ← pds_append, pds_congr _ h, and_self]
  · simp [m₁, m₂, h.val, fun i => (h.pv' i).val, fun i j => ((h.pv' i).pv' j).val]

variable [Trial]

lemma drift_eq (g : Met) (p : Phase) (a : D) :
    drift g p a = (dir a p.1, 0) - dir a p.1 0 •
      ∑ i, px i (h g) p • axis Phase (Sum.inr i) := by
  apply Prod.ext
  · simp [drift, Prod.fst_sum]
  · funext j
    simp [drift, Prod.snd_sum, Finset.sum_apply, neg_mul]

lemma m₁_drift (g : Met) (p : Phase) (a : D)
    (f : Phase → Mat 4) :
    dir a p.1 0 • m₁ (h g) f p =
      fderiv ℝ f p (dir a p.1, 0) - fderiv ℝ f p (drift g p a) +
        dir a p.1 0 • shift g p • f p := by
  simp only [m₁, shift, drift_eq, map_sub, map_smul, map_sum,
    pv, pd, Finset.sum_add_distrib, smul_add, Finset.sum_smul]
  abel

/-- Multiplier from differentiating the spatial phase. -/
def bar (a : D) (z : X 4) (v : X 3) : ℂ :=
  ↑((dir a z).tail ⬝ᵥ v)

/-- Physical-space stamp step (`ink` without factor `ε`). -/
def drag (a : D) (n : ℕ) (f : X 4 → Tay.MX ℂ) (z : X 4) : Tay.MX ℂ :=
  fderiv ℝ f z (dir a z) - (dir a z 0 * C (z 0) * n) • f z

/-- One signed stamp step, locally applied to a real symbol `f`,
using the product formula for the demodulated generator term.
Coefficients match the formal `D₀`, `D₁`, `D₂`. -/
lemma align (d : Deck) (A : Drum) (a : D) (n : ℕ) {f : Field} {p : Phase}
    (hf : DifferentiableAt ℝ f p) (he : A =ᶠ[𝓝 p] rawKit d ∨ Muted p f) (i : Polar) :
    bar a p.1 p.2 • playF f i p + (dir a p.1 0 : ℂ) • A.v0 (playF f) i p =
      playF (D₀ d.g a f) i p ∧
    drag a n (fun z => playF f i (z, p.2)) p.1 + (dir a p.1 0 : ℂ) • A.v1 (playF f) i p =
      playF (D₁ d.g d.K a n f) i p ∧
    (dir a p.1 0 : ℂ) • A.v2 (playF f) i p = playF (D₂ d.g d.K a f) i p := by
  have mute (h : Muted p f) (j : Polar) : Muted p (fun x => f x j) :=
    h.mono fun _ h => congrFun h j
  have hh := m_switch A.h (h d.g) (fun x => f x i)
    (he.imp (fun h => h.mono fun _ h => congrArg Prod.fst h) (fun h => mute h i))
  have hk (j : Polar) := m_switch (fun x => A.r x i j) (fun x => d.K x i j) (fun x => f x j)
    (he.imp (fun h => h.mono fun _ h => congrArg (fun u => u.2 i j) h)
      (fun h => mute h j))

  let Q : Profile →L[ℝ] Mat 4 := ContinuousLinearMap.proj i
  have hj (v : Phase) :
      fderiv ℝ (fun x => f x i) p v = fderiv ℝ f p v i :=
    fderiv_clm Q hf v
  have hz : fderiv ℝ (fun z => promote (f (z, p.2) i)) p.1 (dir a p.1) =
      promote (fderiv ℝ f p (dir a p.1, 0) i) :=
    (fderiv_left ((promote.comp Q).differentiableAt.comp p hf) _).trans
      (fderiv_clm (promote.comp Q) hf _)
  unfold bar drag Drum.v0 Drum.v1 Drum.v2 Drum.H Drum.K playF
  simp only [hh.1, hh.2.1, hh.2.2, fun j => (hk j).1, fun j => (hk j).2.1, hz,
    Complex.coe_smul]

  simp only [← map_sum, ← map_neg, ← map_add, ← map_sub, ← map_smul,
    D₀, D₁, D₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, load, Prod.mk.eta]
  refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩
  · rw [rootDir]
    module
  · rw [smul_add _ (-m₁ _ _ _), smul_neg, m₁_drift, hj, hj]
    module
  · rw [neg_add_eq_sub]

end

lemma Press.local_match (h : Press M ε τ R d S) {f : ℋ Field} (hf : Hum R f) :
    Ev (∀ p, kit (d.reel R ε) =ᶠ[𝓝 p] rawKit d ∨ Muted p f) := by
  evt [hf.quiet, h.play.radius.curtain_eq] with hq hc
  intro p
  by_cases hp : scene R p
  · left
    have hr : ‖p.1‖ < Real.pi := lt_of_le_of_lt hp.1.large.norm_le
      ((show (2.5 : ℝ) < 3 by norm_num).trans Real.pi_gt_three)
    filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hr),
      hc p hp.1 hp.2] with x hx he
    simp [kit, torCell_eq (mem_cube_of_lt hx), rawKit, Spool.K, Spool.h, Deck.reel, he]
  right
  exact hq p hp

/-! ### Demodulated stamp step -/

abbrev Ch (M : ℕ) := Choir M (Tay.MX ℂ)

section
omit [Run]
variable [Trial] {M : ℕ}

/-- One signed stamp step with generator product. -/
def pulse (S : Spool) (ε : ℝ) (a : D) (n : ℕ) (y : Ch M) (i : Slot M)
    (z : X 4) : Tay.MX ℂ :=
  bar a z (η ε i) • y i z + ii ε • drag a n (y i) z +
  (dir a z 0 : ℂ) • (kit S).respond ε y i z

lemma pulse_add (S : Spool) (ε : ℝ) (a : D) (n : ℕ)
    {x y : Ch M} {i : Slot M} {z : X 4}
    (hx : DifferentiableAt ℝ (x i) z) (hy : DifferentiableAt ℝ (y i) z) :
    pulse S ε a n (x+y) i z = pulse S ε a n x i z + pulse S ε a n y i z := by
  simp only [pulse, Drum.respond_add, drag, Pi.add_apply, fderiv_add hx hy,
    add_apply, smul_add, smul_sub]
  abel

lemma pulse_smul (S : Spool) (ε : ℝ) (a : D) (n : ℕ) (c : ℂ)
    {x : Ch M} {i : Slot M} {z : X 4} (hx : DifferentiableAt ℝ (x i) z) :
    pulse S ε a n (c • x) i z = c • pulse S ε a n x i z := by
  simp only [pulse, Drum.respond_mul, drag, Pi.smul_apply, fderiv_const_smul hx,
    smul_apply, smul_add, smul_sub]
  simp only [smul_comm _ c, ← smul_sub]

def ph (n : ℕ) (i : Slot M) (z : X 4) := Complex.I^n * phase i z

omit [Trial] in
lemma ph_inv (n : ℕ) (i : Slot M) (z : X 4) : ph n i z * conj (ph n i z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [ph, phase]

omit [Trial] in
lemma ph_step (n : ℕ) (i : Slot M) (z : X 4) :
    ph (n+1) i z = ph n i z * Complex.I := by unfold ph; rw [pow_succ]; ring

omit [Trial] in
lemma spin_phase (ε : ℝ) : Complex.I * ii ε = ε := by
  rw [Deck.spiral, ← mul_assoc]
  simp

lemma ink_phase (ε : ℝ) (a : D) (n : ℕ) (i : Slot M)
    {y : X 4 → Tay.MX ℂ} {z : X 4} (hy : DifferentiableAt ℝ y z) :
    ink ε a n (fun x => ph n i x • y x) z =
      ph (n+1) i z • (bar a z (η ε i) • y z + ii ε • drag a n y z) := by
  let L : X 4 →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp
    ((dotProductBilin ℝ ℝ (lat (k i))).toContinuousLinearMap.comp (X.tailL 3))
  have hl : HasFDerivAt (ph n i) (ph n i z • L) z := by
    have h := (L.hasFDerivAt (x := z)).cexp.const_smul (Complex.I^n)
    rw [smul_smul] at h
    exact h
  rw [ink, drag, (hl.fun_smul hy.hasFDerivAt).fderiv, ph_step]
  have hb : Complex.I * bar a z (η ε i) = ε * L (dir a z) := by
    change _ = ε * (Complex.I * ↑(lat (k i) ⬝ᵥ (dir a z).tail))
    rw [bar, η, dotProduct_smul, dotProduct_comm]
    rw [smul_eq_mul, Complex.ofReal_mul, mul_left_comm]
  conv_rhs =>
    rw [← smul_smul, smul_add, smul_smul Complex.I, smul_smul Complex.I, hb, spin_phase]
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
  module

/-- Demodulated and with extra factor `(−i)^n`. -/
def signal (S : Spool) (ε : ℝ) (w : List D) : Ch M := fun i z =>
  conj (ph w.length i z) • S.stamp ε w i z

variable {S : Spool} {ε : ℝ}

lemma signal_zero (i : Slot M) (z : X 4) :
    signal S ε [] i z = S.b (z, η ε i) i.2 := by
  rw [signal, Spool.stamp, stamp, row, smul_smul,
    show phase i z = ph ([] : List D).length i z by simp [ph], mul_comm, ph_inv, one_smul]

lemma signal_stamp (w : List D) (i : Slot M) :
    S.stamp ε w i = fun z => ph w.length i z • signal S ε w i z := by
  funext z
  rw [signal, smul_smul, ph_inv, one_smul]

lemma signal_next (a : D) {w : List D} {i : Slot M} {z : X 4}
    (hy : DifferentiableAt ℝ (signal S ε w i) z) :
    signal S ε (a::w) i z = pulse S ε a w.length (signal S ε w) i z := by
  have ht :
      S.stamp ε (a::w) i z = ph (w.length+1) i z • pulse S ε a w.length (signal S ε w) i z := by
    rw [Spool.stamp, stamp]
    dsimp only
    rw [← Spool.stamp]
    simp_rw [signal_stamp]
    rw [ink_phase _ _ _ _ hy]
    conv_rhs => rw [pulse, smul_add, Drum.respond]
    rw [add_right_inj]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Drum.ratio]
    have hp : ph (w.length + 1) i z * ii ε * (conj (phase i z) * phase j z)
        = ε * ph w.length j z := by
      have hr : phase i z * conj (phase i z) = 1 := by simpa [ph] using ph_inv 0 i z
      rw [ph_step, mul_assoc _ Complex.I, spin_phase]
      unfold ph
      linear_combination (Complex.I^w.length * ε * phase j z) * hr
    rw [show (kit S).drive ε (z 0) i j = S.gen ε (z 0) i j by rfl]
    rw [← Complex.coe_smul (ε * dir a z 0)]
    simp only [smul_smul]
    congr 1
    rw [Complex.ofReal_mul]
    linear_combination -(dir a z 0 * S.gen ε (z 0) i j) * hp
  rw [signal, ht, List.length_cons, smul_smul, mul_comm, ph_inv, one_smul]

end

variable {z : ℋ (X 4)}

open scoped EstAuto in
lemma drag_air (hz : Ev (Large z)) (a : D) (n : ℕ)
    {f : ℋ (X 4 → Tay.MX ℂ)} {r : ℋ ℝ} (hf : Air z r f) :
    Air z r (drag a n f) := by
  have hd : Air z 1 _ := dir_f hz a
  have hC : Air z 1 _ := C_f hz
  unfold Air at *
  unfold drag
  simp only [fderiv_eq_sum]
  est

namespace Press
variable (h : Press M ε τ R d S)
include h

lemma bar_air (hz : Ev (Large z)) (a : D) (i : ℋ (Slot M)) :
    Air z 1 (fun x => bar a x (η ε i)) :=
  ((dir_f hz a).tail.dot (Fresh.const (h.η_soft i))).ofReal

open scoped EstAuto in
lemma pulse_air (hz : Ev (Large z)) (a : D) (n : ℕ)
    {y : ℋ (Ch M)} {r : ℋ ℝ} (hy : ∀ i : ℋ (Slot M), Air z r (y i)) (i : ℋ (Slot M)) :
    Air z r (pulse S ε a n y i) := by
  have hd : Air z 1 _ := dir_f hz a
  have hb := h.bar_air hz a i
  have hm := h.guide.stable hy i
  have hg := drag_air hz a n (hy i)
  have he : Air z 1 (fun _ => ii ε) :=
    Sym.const h.tempo.spiral
  unfold Air at *
  unfold pulse
  est

end Press

section Transition

/-- Transfer through one demodulated stamp step. -/
def Transfer (z : ℋ (X 4)) (S : ℋ Spool) (ε τ : ℋ ℝ)
    (a : D) (n : ℕ) (y f g k : ℋ (Ch M)) : Prop :=
  ∀ i : ℋ (Slot M),
    Air z 1 (y i) ∧ Trio z ε τ (pulse S ε a n y i) (f i) (g i) (k i)

variable {a : D} {n : ℕ} {y y' f g k f' g' k' : ℋ (Ch M)}

lemma Transfer.add (h : Transfer z S ε τ a n y f g k)
    (h' : Transfer z S ε τ a n y' f' g' k') :
    Transfer z S ε τ a n (y+y') (f+f') (g+g') (k+k') := by
  intro i
  refine ⟨(h i).1.add (h' i).1, ((h i).2.add (h' i).2).germ ?_⟩
  evt [(h i).1.ev_diff, (h' i).1.ev_diff] with hx hy
  filter_upwards [hx, hy] with x hx hy using ⟨pulse_add S ε a n hx hy, rfl, rfl, rfl⟩

lemma Transfer.shift (h : Transfer z S ε τ a n y f g k) (t : Tempo ε τ) :
    Transfer z S ε τ a n (ii ε • y) 0 f g := by
  intro i
  refine ⟨Fresh.csmul (Fresh.const t.spiral) (h i).1, ((h i).2.shift t).germ ?_⟩
  evt [(h i).1.ev_diff] with hx
  filter_upwards [hx] with x hx using ⟨pulse_smul S ε a n _ hx, rfl, rfl, rfl⟩

lemma Transfer.approx (ht : Transfer z S ε τ a n y f g k)
    (h : Press M ε τ R d S) (hz : Ev (Large z))
    (he : ∀ i : ℋ (Slot M), Air z τ (fun x => y' i x - y i x)) :
    Transfer z S ε τ a n y' f g k := by
  intro i
  have he' : Air z τ ((y'-y) i) := he i
  refine ⟨Air.of_sub ((he i).mono h.tempo.τ_soft) (ht i).1, (ht i).2.approx ?_⟩
  apply (h.pulse_air hz a n (y := y'-y) he i).congr
  evt [he'.ev_diff, (ht i).1.ev_diff] with hx hy
  filter_upwards [hx, hy] with x hx hy
  exact sub_eq_of_eq_add (by simpa using pulse_add S ε a n hx hy)

end Transition

/-- Real symbol cast to a complex row (without phases). -/
def listenF (ε : ℝ) (f : Field) {M : ℕ} : Ch M :=
  notes ε (playF f)

namespace Press
variable (h : Press M ε τ R d S)
include h

/-- Apply a single step to a symbol; get three terms (`align`) plus error within budget. -/
lemma transfer (hz : Ev (Large z)) {f : ℋ Field} (hf : Hum R f) (a : D) (n : ℕ) :
    Transfer (M := M) z S ε τ a n (listenF ε f) (listenF ε (D₀ d.g a f))
      (listenF ε (D₁ d.g d.K a n f)) (listenF ε (D₂ d.g d.K a f)) := by
  intro i
  have hy (j : ℋ Polar) (p : ℋ Phase) : Air p 1 (playF f j) :=
    (Air.choose (hf.sym p) j).clm promote
  have hb : Air z 1 (listenF ε f i) := slice (hy i.2 (z, _))

  have h0 : Air z 1 (fun x => bar a x (η ε i) • listenF ε f i x) :=
    Fresh.csmul (h.bar_air hz a i) hb
  have h1 := drag_air hz a n hb
  have hd := ((dir_f hz a).apply 0).clm Complex.ofRealCLM
  have ht := ((Trio.of_air h0).add ((Trio.of_air h1).shift h.tempo)).add
    ((h.guide.series (f := playF f) hy i z).mul hd)
  refine ⟨hb, ht.rel ?_⟩
  evt [h.local_match hf, ev_regular hf.sym 1] with hm hf'
  intro x
  have hu := align d _ a n ((hf' _).diff (by simp)) (hm (x, η ε i)) i.2
  simp only [Pi.zero_apply, add_zero, zero_add]
  exact ⟨rfl, hu.1.symm, hu.2.1.symm, hu.2.2.symm⟩

end Press

/-! ### Stamp coefficients -/

section
omit [Run]

lemma listenF_add (ε : ℝ) (f g : Field) {M : ℕ} :
    listenF (M := M) ε (f+g) = listenF ε f + listenF ε g :=
  funext fun _ => funext fun _ => map_add promote _ _

lemma listenF_zero (ε : ℝ) {M : ℕ} : listenF (M := M) ε 0 = 0 :=
  funext fun _ => funext fun _ => map_zero promote

variable [Trial]

/-! Stamps of the spool have contributions from `B` at order zero,
`b` and `j` at order one, `last` at order two. Collect by degree to
get the three coefficients P. -/

def P₀ (d : Deck) (w : List D) := A₀ d.g d.B w

def P₁ (d : Deck) (w : List D) :=
  A₁ d.g d.K d.B w + A₀ d.g d.b w + A₀ d.g d.j w

def P₂ (d : Deck) (w : List D) :=
  A₂ d.g d.K d.B w + A₁ d.g d.K d.b w + A₁ d.g d.K d.j w + A₀ d.g d.last w

end

def expand (M : ℋ ℕ) (z : ℋ (X 4)) (S : ℋ Spool) (ε τ : ℋ ℝ)
    (d : ℋ Deck) (w : List D) :=
  ∀ i : ℋ (Slot M),
    Trio z ε τ (signal S ε w i) (listenF ε (P₀ d w) i)
      (listenF ε (P₁ d w) i) (listenF ε (P₂ d w) i)

namespace Press
variable (h : Press M ε τ R d S)
include h

/-- Formal prediction for the signal through order two. -/
def voices [Trial] {M : ℕ} (d : Deck) (ε : ℝ) (w : List D) : Ch M :=
  listenF ε (P₀ d w) + ii ε • (listenF ε (P₁ d w) + ii ε • listenF ε (P₂ d w))

/-- The prediction steps correctly: transfer each summand. -/
lemma voices_transfer (hz : Ev (Large z)) (a : D) (w : List D) :
    Transfer (M := M) z S ε τ a w.length (voices d ε w)
      (listenF ε (P₀ d (a::w))) (listenF ε (P₁ d (a::w))) (listenF ε (P₂ d (a::w))) := by
  have p := h.play
  have l0 := h.transfer hz (p.stamp0 p.B w) a w.length
  have l1 := ((h.transfer hz (p.stamp1 p.B w) a w.length).add
    (h.transfer hz (p.stamp0 p.b w) a w.length)).add
    (h.transfer hz (p.stamp0 p.j w) a w.length)
  have l2 := (((h.transfer hz (p.stamp2 p.B w) a w.length).add
    (h.transfer hz (p.stamp1 p.b w) a w.length)).add
    (h.transfer hz (p.stamp1 p.j w) a w.length)).add
    (h.transfer hz (p.stamp0 p.last w) a w.length)
  have ht := l0.add ((l1.add (l2.shift h.tempo)).shift h.tempo)
  simp only [voices, P₀, P₁, P₂, A₀, A₁, A₂, listenF_add]
  simp only [add_zero] at ht
  convert ht using 1 <;> funext _ <;> abel

lemma expand_nil : expand M z S ε τ d [] := by
  intro i
  simp only [P₀, P₁, P₂, A₀, A₁, A₂, zero_add]
  have ha {f : ℋ Field} (hf : Hum R f) : Air z 1 (listenF ε f i) :=
    slice ((Air.choose (hf.sym (z, _)) i.2).clm promote)
  rw [show (fun [Cur] => listenF ε (d.b + d.j) i) =
    fun [Cur] => listenF ε d.b i + listenF ε d.j i by
      funext _; rw [listenF_add]; rfl]
  refine ⟨ha h.play.B, (ha h.play.b).add (ha h.play.j), ha h.play.last, ?_⟩
  have hs := Air.choose (slice (h.diff (z, η ε i))).snd.snd i.2
  apply hs.repl
  evt [h.play.reel_song ε] with hh
  funext x
  change S.b (x, η ε i) i.2 - (d.reel R ε).b (x, η ε i) i.2 = _
  rw [signal_zero, hh]
  rfl

lemma expansion_large (hz : Ev (Large z)) (w : List D) : expand M z S ε τ d w := by
  induction w with
  | nil => exact h.expand_nil
  | cons a w ih =>
    have he (i : ℋ (Slot M)) :
        Air z τ (fun x => signal S ε w i x - voices d ε w i x) := by
      apply Air.repl (ih i).err
      evt []
      funext x
      simp only [hum, voices, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul, pow_two, add_assoc]
    intro i
    -- Errors are stable under one more step.
    obtain ⟨hc, ht⟩ := ((h.voices_transfer hz a w).approx h hz (y' := signal S ε w) he) i
    refine ht.germ ?_
    evt [hc.ev_diff] with hc
    filter_upwards [hc] with x hx using ⟨signal_next a hx, rfl, rfl, rfl⟩

end Press

/-! ### Stamp support -/

omit [Run] in
lemma Room.silence [Trial] {M : ℕ} {S : Spool} (h : Room S) (ε : ℝ) {z : X 4}
    (hz : ¬Large z) (w : List D) (i : Slot M) : S.stamp ε w i z = 0 :=
  stamp_quiet compact_large.isClosed h ε _ w i hz

lemma Hum.add {f g : ℋ Field} (hf : Hum R f) (hg : Hum R g) : Hum R (f+g) :=
  ⟨fun p => (hf.sym p).add (hg.sym p), by
    evt [hf.quiet, hg.quiet] with hf hg
    exact fun p hn => (hf p hn).plus (hg p hn)⟩

lemma Play.P0 (h : Play R d) (w : List D) : Hum R (P₀ d w) :=
  h.stamp0 h.B w

lemma Play.P1 (h : Play R d) (w : List D) : Hum R (P₁ d w) :=
  ((h.stamp1 h.B w).add (h.stamp0 h.b w)).add (h.stamp0 h.j w)

lemma Play.P2 (h : Play R d) (w : List D) : Hum R (P₂ d w) :=
  (((h.stamp2 h.B w).add (h.stamp1 h.b w)).add (h.stamp1 h.j w)).add (h.stamp0 h.last w)

/-- Three-term signal expansion. Outside `Large` the terms vanish. -/
lemma Press.expansion (h : Press M ε τ R d S) (w : List D) : expand M z S ε τ d w := by
  by_cases hz : Ev (Large z)
  · exact h.expansion_large hz w
  rw [← Ev.not_iff] at hz
  intro i
  refine (Trio.of_air (Sym.fixed (0 : Tay.MX ℂ))).germ ?_
  evt [hz, h.room, (h.play.P0 w).quiet, (h.play.P1 w).quiet, (h.play.P2 w).quiet]
    with hz hs h0 h1 h2
  filter_upwards [compact_large.isClosed.isOpen_compl.mem_nhds hz] with x hn
  have hn' : ¬scene R (x, η ε i) := fun h => hn h.1.large
  simp [signal, hs.silence ε hn w i, listenF, notes, playF,
    (h0 _ hn').val, (h1 _ hn').val, (h2 _ hn').val]

/-! ### Comparison to leading planes -/

section
omit [Run]
variable [Trial]

lemma P0_eq (d : Deck) (w : List D) :
    P₀ d w = frontJet d.g d.a w := by
  induction w with
  | nil => ext; simp [P₀, A₀, frontJet, Deck.B]
  | cons a w ih =>
    funext p
    rw [P₀, A₀, ← P₀, ih]
    simp [frontJet, D₀, mul_smul]

lemma plane_eq {M : ℕ} (S : Spool) (d : Deck) (ε : ℝ) (w : List D) (i : Slot M) :
    planeErr ε d.g d.a S w i =
      fun x => signal S ε w i x - listenF ε (P₀ d w) i x := by
  simp only [P0_eq, signal, ph, map_mul, map_pow, Complex.conj_I]
  rfl

omit [Trial] in
lemma imaginary (ε : ℝ) (x : Mat 4) :
    realPart (ii ε • promote x) = 0 := by
  funext i j
  change ((ii ε) * (x i j)).re = 0
  simp [Deck.spiral]

end

/-- Plane accuracy: second order on real part. -/
lemma Press.plane (h : Press M ε τ R d S) (w : List D) (i : ℋ (Slot M)) :
    Air z ε (planeErr ε d.g d.a S w i) ∧
    Air z (ε^2) (re ∘ planeErr ε d.g d.a S w i) := by
  simp only [plane_eq]
  have ht := h.expansion (z := z) w i
  refine ⟨ht.first h.tempo, Air.repl ((ht.second h.tempo).clm realPart) ?_⟩
  evt []
  funext x
  unfold listenF notes playF
  rw [← sub_sub, map_sub, imaginary, sub_zero]
  rfl

/-! ### Defect by blocks -/

section
omit [Run]
variable [Trial] {M : ℕ} (S : Spool) (d : Deck) {ε : ℝ} (i : Slot M)

/-- Demodulated block. -/
def group (ε : ℝ) (b : Tay.Dr) (x : X 4) : Tay.MX ℂ :=
  -(∑ j, ∑ l, signal S ε b.word i x j l •
    promote (coeff d.bg d.g (x, η ε i) (b, j, l)))

variable {x : X 4}

omit [Trial] in
lemma weight {ε u : ℝ} (he : ε ≠ 0) (hu : u ≠ 0) (b : Tay.Dr) (r : ℂ) :
    ((↑(u⁻¹^2 : ℝ) : ℂ) * r * ↑(ε^2 : ℝ)) * ↑((u/ε) ^ b.word.length : ℝ) =
      - (ii ε * (↑(u⁻¹) : ℂ)) ^ (2-b.word.length) * ((-Complex.I)^b.word.length * r) := by
  have he' : (ε:ℂ) ≠ 0 := by exact_mod_cast he
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu
  cases b <;> simp [Deck.spiral, Tay.Dr.word] <;> field_simp <;>
    ring_nf <;> simp [Complex.I_sq]

lemma defect_group (he : ε ≠ 0) (hu : u x ≠ 0) :
    ((u x)⁻¹ ^ 2) • defect ε d.bg d.g S i x =
      ∑ b : Tay.Dr, (ii ε * (↑((u x)⁻¹) : ℂ)) ^ (2-b.word.length) •
        group S d i ε b x := by
  simp only [defect, Tay.lin, Tay.sum_slot, Tay.scale, Tay.deg, group,
    ← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [signal, ph, map_mul, map_pow, Complex.conj_I, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]
  rw [← Complex.coe_smul ((u x)⁻¹ ^ 2), ← Complex.coe_smul (ε ^ 2),
    smul_neg, ← neg_smul]
  simp only [smul_smul, ← mul_assoc, weight he hu]
  rfl

lemma defect_split (he : ε ≠ 0) (hu : u x ≠ 0) :
    ((u x)⁻¹ ^ 2) • defect ε d.bg d.g S i x =
      (∑ a, ∑ b, group S d i ε (.two a b) x) +
      ii ε • (↑((u x)⁻¹) : ℂ) • (∑ a, group S d i ε (.one a) x) +
      ii ε • ii ε • (↑((u x)⁻¹ ^ 2) : ℂ) • group S d i ε .val x := by
  rw [defect_group _ _ _ he hu, Tay.sum_dr]
  simp [Tay.Dr.word, ← Finset.smul_sum]
  module

variable (bg g : Met) (f j : List D → Field)

lemma block_add (b : Tay.Dr) (p : Phase) :
    block bg g (f+j) b p = block bg g f b p + block bg g j b p := by
  funext i
  simp only [block, Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]

lemma two_add :
    two bg g (f+j) = two bg g f + two bg g j := by
  funext p
  simp [two, block_add, Finset.sum_add_distrib]

lemma one_add :
    one bg g (f+j) = one bg g f + one bg g j := by
  funext p
  simp [one, block_add, Finset.sum_add_distrib]

lemma err1_eq :
    d.err1 = two d.bg d.g (P₁ d) + one d.bg d.g (P₀ d) := by
  unfold P₀ P₁
  simp only [← Pi.add_def, two_add]
  funext p
  simp only [Deck.err1, R₀, R₁, Pi.add_apply]
  abel

def full₂ : Field := fun p => d.err2 p + ((u p.1)⁻¹ ^ 2) • d.m p

lemma err2_eq :
    full₂ d = two d.bg d.g (P₂ d) + one d.bg d.g (P₁ d) + zero d.bg d.g (P₀ d) := by
  unfold P₀ P₁ P₂
  simp only [← Pi.add_def, two_add, one_add]
  funext p
  simp only [full₂, Deck.err2, Deck.drive, R₀, R₁, R₂, Pi.add_apply]
  abel

omit [Trial] in
lemma promote_entry (x : Mat 4) (a b : D) : promote x a b = (x a b : ℂ) := rfl

end

/-! ### Defect expansion -/

lemma active_one (hz : Ev (Large z)) : Active (z, (1 : X 3)) := by
  refine ⟨hz, ?_⟩
  change N.Mag 0 (1 : ℋ (X 3))
  dominance only [show Ev (‖(1 : X 3)‖ = 1) by evt []; simp]

lemma Trio.act {f a b c r : ℋ (X 4 → Tay.MX ℂ)}
    (h : Trio z ε τ f a b c) (i j : D) (hr : Air z 1 r) :
    Trio z ε τ (fun x => f x i j • r x) (fun x => a x i j • r x)
      (fun x => b x i j • r x) (fun x => c x i j • r x) := by
  constructor
  · simpa using! ((h.ha.apply i).apply j).smul hr
  · simpa using! ((h.hb.apply i).apply j).smul hr
  · simpa using! ((h.hc.apply i).apply j).smul hr
  · have hs := ((h.err.apply i).apply j).smul hr
    simp only [mul_one] at hs
    apply Air.repl hs
    evt []
    funext x
    simp [hum, add_smul, sub_smul, smul_smul]

namespace Press
variable (h : Press M ε τ R d S) (hz : Ev (Large z)) (i : ℋ (Slot M))
include h hz

lemma group_series (b : Tay.Dr) :
    Trio z ε τ (group S d i ε b)
      (listenF ε (block d.bg d.g (P₀ d) b) i)
      (listenF ε (block d.bg d.g (P₁ d) b) i)
      (listenF ε (block d.bg d.g (P₂ d) b) i) := by
  have hc : Air z 1 (fun x => coeff d.bg d.g (x, η ε i)) := by
    change Air z 1 (fun x => coeff d.bg d.g (x, 1))
    exact slice (h.play.ready (active_one hz)).coeff_ac.unit
  refine (Trio.sum fun a => Trio.sum fun c =>
    (h.expansion b.word i).act a c ((hc.apply (b, a, c)).clm promote)).neg.rel ?_
  evt []
  intro x
  simp only [group, listenF, notes, playF, block, map_neg, map_sum, map_smul,
    promote_entry, Complex.coe_smul, and_self]

/-- Collect stamp expansions according to operator blocks. This gives an
expansion with vanishing leading coefficient. -/
lemma defect_series :
    Trio z ε τ (fun x => ((u x)⁻¹ ^ 2) • defect ε d.bg d.g S i x)
      0 (listenF ε d.err1 i) (listenF ε (full₂ d) i) := by
  have hu := uinv_f hz
  have hs := hu.pow 2
  have hg := h.group_series hz i
  have h2 := Trio.sum fun a => Trio.sum fun b => hg (.two a b)
  have h1 := (Trio.sum fun a => hg (.one a)).mul (hu.clm Complex.ofRealCLM)
  have h0 := (hg .val).mul (hs.clm Complex.ofRealCLM)
  refine ((h2.add (h1.shift h.tempo)).add ((h0.shift h.tempo).shift h.tempo)).germ ?_
  evt [h.tempo.pos, h.play.lead_zero, (u_mag hz).2.ne_zero, (u_sym hz).uc 0 le_top]
    with he hl hu hc
  filter_upwards [hc.continuousAt.eventually_ne hu] with x hx
  refine ⟨defect_split _ _ _ he.ne' hx, ?_⟩
  change two _ _ (P₀ d) = 0 at hl
  simp only [Pi.zero_apply, add_zero]
  conv => lhs; lhs; rw [show 0 = listenF ε (two d.bg d.g (P₀ d)) i x by
    rw [hl, listenF_zero]; rfl]
  simp only [err1_eq, err2_eq, listenF, notes, playF, two, one, zero,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, map_sum, map_add, map_smul,
    Complex.ofRealCLM_apply, Complex.coe_smul, and_self]

omit h hz [Run] in
lemma ii_sq (ε : ℝ) : ii ε ^ 2 = -(↑(ε ^ 2) : ℂ) := by simp [Deck.spiral, mul_pow]

lemma defect_large
    (h₁ : Air (z, η ε i) (τ / ε) d.err1)
    (h₂ : Air (z, η ε i) (τ / ε^2) d.err2) :
    Air z τ (fun x => defect ε d.bg d.g S i x + ε^2 • listenF ε d.m i x) := by
  have hs := spiral_dom ε
  have h1 : Air z τ (fun x => ii ε • listenF ε d.err1 i x) :=
    ((Sym.const hs).smul (slice ((Air.choose h₁ i.2).clm promote))).mono (by dominance only)
  have h2 : Air z τ (fun x => ii ε ^ 2 • listenF ε d.err2 i x) :=
    ((Sym.const (hs.pow 2)).smul (slice ((Air.choose h₂ i.2).clm promote))).mono (by dominance only)
  have hu : Air z 1 (fun x => u x ^ 2) := Fresh.pow (u_sym hz) 2
  have ha := hu.smul ((h.defect_series hz i).err.add (h1.add h2))
  simp only [one_mul] at ha
  apply ha.congr
  evt [(u_mag hz).2.ne_zero, (u_sym hz).uc 0 le_top] with hn hc
  filter_upwards [hc.continuousAt.eventually_ne hn] with x hx
  simp only [hum, Pi.zero_apply, zero_add, listenF, notes, playF, full₂, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, ii_sq, neg_smul, Complex.coe_smul]
  generalize ii ε • (_ : Tay.MX ℂ) = v
  match_scalars <;> field_simp <;> ring

omit hz

/-- Accuracy including prescribed second-order source, if first and second
error coefficients meet size requirements. -/
lemma defect_air
    (h₁ : Air (z, η ε i) (τ / ε) d.err1)
    (h₂ : Air (z, η ε i) (τ / ε^2) d.err2) :
    Air z τ (fun x => defect ε d.bg d.g S i x + ε^2 • listenF ε d.m i x) := by
  by_cases hz : Ev (Large z)
  · exact h.defect_large hz i h₁ h₂
  rw [← Ev.not_iff] at hz
  apply Sym.zero.congr
  evt [h.room, h.play.quiet, hz] with hr hq hz
  filter_upwards [compact_large.isClosed.isOpen_compl.mem_nhds hz] with x hx
  have hs (w : List D) := hr.silence ε hx w i
  have hm : d.m (x, η ε i) = 0 := (hq (x, η ε i) (fun h => hx h.1.large)).m.val
  simp [defect, Tay.lin, Tay.scale, hs, listenF, notes, playF, hm]

end Press

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
