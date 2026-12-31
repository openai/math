module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymLength
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl.Helm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.RadAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# Cap localization for the outgoing correction

We prove exact reproduction for a provisional conic field plus a Green correction.
Filter by any multiplier equal to one near the frequency ball. The difference then
solves the homogeneous equation. Taylor moments (`Mult.estimate`) acting on
conormal waves give pure outgoing asymptotics of the difference, hence it vanishes
by radiation uniqueness. In turn we obtain cap support: the profile of the
correction is flat at spatial infinity away from the cap.

* `Modes`: limiting directions of the provisional field.
* `Run`: unlimited radius, limiting direction; geometry near infinity.
* `Run.packet`: a demodulated estimate near that direction.
* `Modes.filter`, `filter_helm`: actions of multipliers at infinity.
* `Model`: cap argument in its ordinary, single-band setting. Homogeneous
  difference vanishes; the corrected field is bandlimited; off band,
  the outgoing correction is rapid, hence its profile flat.
* `correct` applies this eventually with intermediate widths, and
  incorporates gauge estimates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl

set_option autoImplicit false
open scoped Accelerate

open scoped Dominance Price

open Corner
open Set Filter Topology Function MeasureTheory Torus Gauge
open scoped ContDiff

variable {S : Set ℝ} {t k : ℝ} {u f : W}
variable {D d c : V} {R : ℝ}

/-! ## Conic hypotheses in the limit direction

As `dir x` approaches a fixed direction D: either a conormal wave with
carrier frequency in the band, or rapid decay.
-/

/-- A single limiting direction of the provisional field. Either

* branch: behaves there like `cis (κ*r)` times a symbol, with frequency
  `κ • D` in the band (this includes the zero-mode case);
* rapid: rapid there including all derivatives. -/
inductive Mode (S : Set ℝ) (u : W) (c : V) (R : ℝ) (D : V) (n : ℕ) : Prop
  | branch (κ : ℝ) (freq : len (κ • D - c) ≤ R)
    (bd : ∀ x : ℋ Pt, Ev (x ∈ cyl S) → Ev (1 ≤ rad x) → Cv (dir x) D →
      ordinary.Sym ⊤ (fun z => cis (-κ * rad z) * u z) x (cost x) (rad x ^ n))
  | rapid (bd : ∀ N : ℕ, ∀ x : ℋ Pt, Ev (x ∈ cyl S) → Ev (1 ≤ rad x) → Cv (dir x) D →
      ordinary.Sym ⊤ u x (fun _ => 1) (rad x ^ N)⁻¹)

structure Modes (S : Set ℝ) (u : W) (c : V) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  smooth : COn ⊤ u (cyl S)
  along : ∃ n, ∀ D, Mode S u c R D n

theorem cv_len {x : ℋ V} (h : Cv x D) : Cv (len x) (len D) :=
  h.post continuous_len.continuousAt

theorem modes {ε : ℝ} (hu : IsConic S d k ε u) (hs : ε < 1 / 4)
    (hR : 0 ≤ R) (he : |k| * ε ≤ R) : Modes S u (-k • d) R where
  nonneg := hR
  smooth := hu.1
  along := by
    have h := hu.2
    split at h
    · subst k
      obtain ⟨n, hn⟩ := h
      refine ⟨n, fun D => .branch 0 (by simpa using hR) fun x hx hr _ => ?_⟩
      simpa [cis] using hn x (by evt [hx, hr] with hx hr; exact ⟨hx, hr⟩)
    obtain ⟨cap, rapid⟩ := h
    obtain ⟨n, hn⟩ := cap 1 (.inl rfl)
    obtain ⟨m, hm⟩ := cap (-1) (.inr rfl)
    refine ⟨max n m, fun D => ?_⟩
    by_cases caps : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ len (D + σ • d) ≤ ε
    · obtain ⟨σ, hσ, hl⟩ := caps
      refine .branch (k * σ) ?_ (fun x hx hr hd => ?_)
      · have eq : (k * σ) • D - -k • d = (k * σ) • (D + σ • d) := by
          rcases hσ with rfl | rfl <;> simp [smul_add]
        have one : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [eq, len_smul, abs_mul, one, mul_one]
        exact (mul_le_mul_of_nonneg_left hl (abs_nonneg k)).trans he
      · have hl' := (cv_len (hd.add (cv_const (a := σ • d)))).ev
          (gt_mem_nhds (hl.trans_lt hs))
        have hz : Ev (x ∈ cyl S ∧ 1 ≤ rad x ∧ len (dir x + σ • d) ≤ 1 / 4) := by
          evt [hx, hr, hl'] with hx hr hl
          exact ⟨hx, hr, hl.le⟩
        simp only [← neg_mul]
        rcases hσ with rfl | rfl
        · exact (hn x hz).mono (by dominance only [hr, le_max_left n m])
        · exact (hm x hz).mono (by dominance only [hr, le_max_right n m])
    · refine .rapid (fun N x hx hr hd => rapid N x ?_)
      push Not at caps
      have ha : ε < len (D + d) := by simpa using caps 1 (.inl rfl)
      have hb : ε < len (D - d) := by simpa [sub_eq_add_neg] using caps (-1) (.inr rfl)
      evt [hx, hr, (cv_len (hd.add cv_const)).ev (lt_mem_nhds ha),
        (cv_len (hd.sub cv_const)).ev (lt_mem_nhds hb)] with hx hr ha hb
      exact ⟨hx, hr, ha.le, hb.le⟩

theorem carrier_sym (κ : ℝ) {x : ℋ Pt} (hr : Ev (1 ≤ rad x)) :
    ordinary.Sym ⊤ (fun z => cis (κ * rad z)) x (fun _ => 1) 1 := by
  have ht : ordinary.Drift ⊤ X.tail x (fun _ => (rad x)⁻¹) (rad x) :=
    SymbolEst.Linear.tail (SymbolEst.drift_id (fun _ => by dominance only [hr]))
  have hl : ordinary.Sym ⊤ rad x (fun _ => (rad x)⁻¹) (rad x) :=
    ht.length Dom.refl (by evt [hr] with h; exact zero_lt_one.trans_le h)
  exact Amp.cis_sym (Amp.boost ((Sym.const (Dom.const κ)).mul hl).drift
    (by dominance only [hr]) (by dominance only [hr]))

theorem Mode.raw {n : ℕ} (h : Mode S u c R D n)
    (x : ℋ Pt) (hx : Ev (x ∈ cyl S)) (hr : Ev (1 ≤ rad x)) (hd : Cv (dir x) D) :
    ordinary.Sym ⊤ u x (fun _ => 1) (rad x ^ n) := by
  cases h with
  | rapid bd => exact (bd 0 x hx hr hd).mono (by dominance only [hr])
  | branch κ _ bd =>
    refine (((carrier_sym κ hr).mul ((bd x hx hr hd).cost ?_)).mono (by dominance only)).congr ?_
    · intro i
      unfold cost
      by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;> dominance only [hr]
    · refine .all (.of_forall fun z => ?_)
      dsimp only
      rw [← mul_assoc, ← Globe.cis_add]
      simp [cis]

theorem cv_cons {a : ℋ ℝ} {x : ℋ V} (ha : Cv a t) (hx : Cv x D) :
    Cv (X.cons a x) (X.cons t D) :=
  Cv.post (ha.prodMk_nhds hx) X.continuous_cons.continuousAt

theorem Modes.temperate (h : Modes S u c R) : Temperate S u where
  smooth := h.smooth
  bound := by
    obtain ⟨n, hn⟩ := h.along
    refine ⟨n, fun T hT hts x hx w => ?_⟩
    by_cases hr : Ev (1 ≤ rad x)
    · obtain ⟨D, -, hd⟩ := exists_cv_mem (isCompact_shell 3) (x := dir x)
        (by evt [hr] with h; exact ang_mem (len_pos.mp (zero_lt_one.trans_le h)))
      have hb : ordinary.Dom (rad x) (br (X.tail x)) := br_len _
      exact (unit ((hn D).raw x (by evt [hx] with hx; exact hts hx) hr hd) w).trans
        (by dominance only [hb])
    · obtain ⟨t, ht, ht'⟩ := exists_cv_mem hT (x := x 0) hx
      obtain ⟨z, -, hz⟩ := exists_cv_mem (isCompact_len_le 3 1) (x := X.tail x)
        (by evt [Ev.not_iff.mpr hr] with h; exact le_of_not_ge h)
      have hc : Cv x (X.cons t z) := by simpa using cv_cons ht' hz
      exact (hc.post (h.smooth.pds (l := 0) w le_top _ (cyl_cons (hts ht) z)).continuousAt).dom.trans
        (by dominance only [br_lower (X.tail x)])

/-! ## Geometry for Taylor filtering -/

/-- Observation at infinity: unlimited radius, limiting direction. -/
structure Run (r : ℋ ℝ) (a : ℋ V) (D : V) : Prop where
  pos : Ev (0 < r)
  huge : ¬ ordinary.Dom r 1
  mem : Ev (a ∈ shell 3)
  cv : Cv a D

variable {r : ℋ ℝ} {a y : ℋ V}

namespace Run

variable (h : Run r a D)
include h

theorem mem' : D ∈ shell 3 := h.cv.mem_closed (isClosed_shell _) h.mem

theorem one : Ev (1 ≤ r) := by dominance only [h.pos, h.huge]

theorem inv : Cv r⁻¹ 0 := cv_zero_iff.mpr (by dominance only [h.huge])

theorem offset (hy : ordinary.Dom y (√r)) :
    Cv (r⁻¹ • (r • a - y)) D := by
  have hn : Cv (r⁻¹ • y) 0 := cv_zero_iff.mpr (by dominance only [hy, h.pos, h.huge])
  have hc : Cv (a - r⁻¹ • y) D := by simpa using h.cv.sub hn
  apply hc.congr_ev
  evt [h.pos] with hp
  rw [smul_sub, inv_smul_smul₀ hp.ne']

theorem angle (hy : ordinary.Dom y (√r)) : Cv (ang (r • a - y)) D := by
  have hc := (h.offset hy).post (continuousAt_ang (ne_zero_of_mem_shell h.mem'))
  rw [ang_of_mem h.mem'] at hc
  apply hc.congr_ev
  evt [h.pos] with hp
  exact ang_smul (inv_pos.mpr hp) _

theorem radius (hy : ordinary.Dom y (√r)) :
    Cv (r⁻¹ * len (r • a - y)) 1 := by
  rw [← len_of_mem_shell h.mem']
  apply (cv_len (h.offset hy)).congr_ev
  evt [h.pos] with hp
  rw [len_smul, abs_of_pos (inv_pos.mpr hp)]

theorem upper (hy : ordinary.Dom y (√r)) : ordinary.Dom (len (r • a - y)) r := by
  dominance only [h.pos, (h.radius hy).dom]

theorem lower (hy : ordinary.Dom y (√r)) : ordinary.Dom r (len (r • a - y)) := by
  have h' := (h.radius hy).ev (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  dominance only [h.pos, h']

theorem far (hy : ordinary.Dom y (√r)) : Ev (1 < len (r • a - y)) := by
  have hp : Ev (0 ≤ len (r • a - y)) := .all (len_nonneg _)
  dominance only [h.lower hy, h.huge, hp]

end Run

/-! ### Tangent modulation gains half a power per derivative -/

/-- Second-order remainder after subtracting the tangent plane to the radius. -/
def tangent (r : ℝ) (a : V) (y : V) : ℝ := len (r • a - y) - r + a ⬝ᵥ y
def denom (r : ℝ) (a : V) (y : V) : ℝ := len (r • a - y) + r - a ⬝ᵥ y

theorem tangent_eq {r : ℝ} {a y : V} (ha : a ∈ shell 3) (hne : denom r a y ≠ 0) :
    tangent r a y =
      (y ⬝ᵥ y - (a ⬝ᵥ y) * (a ⬝ᵥ y)) * (denom r a y)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff hne, tangent, denom]
  have h := len_sq_dot (r • a - y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dot_of_mem_shell ha, dotProduct_comm y a] at h
  simp only [smul_eq_mul] at h
  linear_combination h

theorem Run.tangent_sym (h : Run r a D) (hy : ordinary.Dom y (√r)) :
    ordinary.Sym ⊤ (tangent r a) y (fun _ => (√r)⁻¹) 1 := by
  have hid : ordinary.Sym ⊤ (fun z => z) y (fun _ => (√r)⁻¹) (√r) :=
    (SymbolEst.drift_id (fun _ => by dominance only [h.pos])).sym hy
  have hv : ordinary.Sym ⊤ (fun z => r • a - z) y (fun _ => (√r)⁻¹) r :=
    (Sym.const (by dominance only [h.cv.dom])).sub (hid.mono (by dominance only [h.one]))
  have hg := h.far hy
  have hl := hv.length (h.lower hy) (by evt [hg] with h; price only [h])
  have hd : ordinary.Sym ⊤ (fun z => a ⬝ᵥ z) y (fun _ => (√r)⁻¹) (√r) :=
    (SymbolEst.dot (Sym.const h.cv.dom) hid).mono (by dominance only)
  have hs : ordinary.Sym ⊤ (denom r a) y (fun _ => (√r)⁻¹) r :=
    (hl.add (Sym.const Dom.refl)).sub (hd.mono (by dominance only [h.one]))
  have hb : ordinary.Dom r ‖denom r a y‖ := by
    unfold denom
    dominance only [h.pos, h.huge, hd.val, hg]
  have hn : Ev (denom r a y ≠ 0) := by dominance only [h.pos, hb]
  refine ((((SymbolEst.dot hid hid).sub (hd.mul hd)).mul (hs.inv hb hn)).mono
    (by dominance only [h.pos])).congr ?_
  evt [h.mem, hn] with ha hn
  have hc : Continuous (denom r a) := by unfold denom dotProduct; fun_prop
  filter_upwards [hc.continuousAt.eventually_ne hn] with z hz using tangent_eq ha hz

/-- Shift by `-y` and demodulate the plane of frequency `w` in this expression;
we Taylor-expand as a function of offset `y`. -/
def packet (g : V → ℂ) (w x y : V) := wave w y * g (x - y)

/-- Demodulate `cis (κ*r)`. -/
def phaseOut (κ : ℝ) (g : V → ℂ) (x : V) := cis (-κ * len x) * g x

variable {g : V → ℂ} {κ : ℝ} {s : ℋ ℝ}

/-- On short offsets, modulation by the tangent frequency gives symbol estimates
with derivative cost `r^{-1/2}`. -/
theorem Run.packet (h : Run r a D) (hy : ordinary.Dom y (√r))
    (hg : ordinary.Sym ⊤ (phaseOut κ g) (r • a - y) (fun _ => r⁻¹) s) :
    ordinary.Sym ⊤ (packet g (κ • a) (r • a)) y (fun _ => (√r)⁻¹) s := by
  have hp : ordinary.Sym ⊤ (fun z => cis (κ * tangent r a z)) y (fun _ => (√r)⁻¹) 1 :=
    Amp.cis_sym (((Sym.fixed κ).mul (h.tangent_sym hy)).mono (by dominance only)).drift
  have ha : ordinary.Sym ⊤ (fun z => phaseOut κ g (r • a - z)) y (fun _ => (√r)⁻¹) s :=
    (hg.cost (fun _ => by dominance only [h.one])).comp ((Fits.const (r • a)).sub Fits.id)
  refine (((Sym.const (cis_dom (κ * r))).mul (hp.mul ha)).mono (by dominance only)).congr ?_
  refine .all (.of_forall fun z => ?_)
  change cis ((κ • a) ⬝ᵥ z) * _ = cis _ * (cis _ * (cis _ * _))
  rw [← mul_assoc (cis (_ * tangent _ _ _)), ← mul_assoc, ← Globe.cis_add, ← Globe.cis_add]
  rw [tangent, smul_dotProduct, smul_eq_mul]
  congr 2
  ring

variable {w : ℋ V}

theorem wave_sym (hw : ordinary.Dom w 1) (y : ℋ V) :
    ordinary.Sym ⊤ (wave w) y (fun _ => 1) 1 := by
  have ht : ordinary.Sym ⊤ (fun z => z - y) y (fun _ => 1) 1 :=
    (Drift.id.sub (Drift.const y)).sym (by simp only [sub_self]; exact Dom.zero)
  have hp : ordinary.Sym ⊤ (fun z => wave w (z - y)) y (fun _ => 1) 1 :=
    Amp.cis_sym ((SymbolEst.dot (Sym.const hw) ht).mono (by dominance only)).drift
  refine ((hp.mul (Sym.const (dom_wave w y))).mono (by dominance only)).congr ?_
  refine .all (.of_forall fun z => ?_)
  simp [← wave_add]

theorem packet_unit {x : ℋ V} (hw : ordinary.Dom w 1)
    (hg : ordinary.Sym ⊤ g (x - y) (fun _ => 1) s) :
    ordinary.Sym ⊤ (packet g w x) y (fun _ => 1) s :=
  ((wave_sym hw y).mul (hg.comp ((Fits.const x).sub Fits.id))).mono (by dominance only)

theorem packet_smooth (hg : ContDiff ℝ ∞ g) (w x : V) :
    ContDiff ℝ ∞ (packet g w x) :=
  (contDiff_wave_right w).mul (hg.comp (contDiff_const.sub contDiff_id))

theorem packet_poly (hg : Poly g) (w x : V) : Poly (packet g w x) :=
  Poly.mul ⟨continuous_wave_right w, 0, fun _ => by simpa using dom_wave w _⟩ (hg.subLeft x)

theorem Mult.packet_eq (m : Mult) (g : V → ℂ) (w x : V) :
    (∫ y, wave (-w) y * m.ker y * packet g w x y) = m.op g x := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [packet]
  linear_combination m.ker y * g (x - y) * wave_neg_mul w y

/-! ## Taylor filters at infinity -/

theorem Temperate.spatial (hf : Temperate S f) (ht : t ∈ S) :
    ∃ n : ℕ, ∀ x : ℋ V, ordinary.Sym ⊤ (slice f t) x (fun _ => 1) (br x ^ n) := by
  obtain ⟨n, hn⟩ := hf.bound
  refine ⟨n, fun x => mk_unit (.of_ev (.all (slice_smooth hf.smooth ht).contDiffAt)) (fun v => ?_)⟩
  rw [pds_slice hf.smooth ht v]
  simpa [slice] using hn {t} isCompact_singleton (singleton_subset_iff.mpr ht) (X.cons t x)
    (.all (cyl_cons (mem_singleton t) _)) (v.map Fin.succ)

/-- To apply Taylor filtering at infinity it suffices to give estimates at short offsets:
for longer ones we have polynomial growth, and can pay entirely by powers of offset. -/
theorem filter_short (m : Mult) (hf : Temperate S f) (ht : t ∈ S)
    (h : Run r a D) (hw : ordinary.Dom w 1) {n : ℕ} (hn : 0 < n)
    (hc : Ev (1 < n → m.val =ᶠ[𝓝 w] fun _ => m w))
    (q : ℕ) (hs : ordinary.Dom ((r ^ q)⁻¹) s)
    (hb : ∀ y : ℋ V, ordinary.Dom y (√r) → ∀ v : List (Fin 3), v.length = n →
      ordinary.Dom (pds v (packet (slice f t) w (r • a)) y) s) :
    ordinary.Dom (m.op (slice f t) (r • a) - m w * slice f t (r • a)) s := by
  refine Dom.congr (m.estimate hn w (packet (slice f t) w (r • a)) hc
    (.all (packet_smooth (slice_smooth hf.smooth ht) _ _))
    (.all (packet_poly (hf.poly ht) _ _)) ?_) ?_

  · intro y v hv
    by_cases hy : ordinary.Dom y (√r)
    · exact ⟨0, by simpa using hb y hy v hv⟩
    obtain ⟨p, hp⟩ := hf.spatial ht
    have hr : ordinary.Dom r (br y ^ 2) := by
      dominance only [h.one, hy, br_norm y]
    have hx : ordinary.Dom (br (r • a - y)) (br y ^ 2) :=
      (br_upper _).trans (by dominance only [hr, br_lower y, br_norm y, h.cv.dom])
    refine ⟨2 * p + 2 * q, (unit (packet_unit hw (hp _)) v).trans ?_⟩
    dominance only [hr, hx, hs, h.one, br_lower y]
  · refine .all ?_
    intro
    rw [m.packet_eq]
    simp [packet, wave_zero]

/-- Action on the outgoing correction; filter value at the exact tangent frequency.
For arbitrary multiplier this gives the leading term; for multipliers locally constant,
an estimate to all orders. -/
theorem filter_helm (m : Mult) (hf : StdRapid S f) (hS : IsOpen S) (ht : t ∈ S)
    (k : ℝ) (h : Run r a D) {n : ℕ} (hn : 0 < n)
    (hc : Ev (1 < n → m.val =ᶠ[𝓝 (-k • a)] fun _ => m (-k • a))) :
    ordinary.Dom (m.op (slice (helm4 k f) t) (r • a) -
      m (-k • a) * slice (helm4 k f) t (r • a)) (r⁻¹ * (√r)⁻¹ ^ n) := by
  refine filter_short m (std_temperate (helm_std hf hS k)) ht h
    (by dominance only [h.cv.dom]) hn hc (n + 1) (by dominance only [h.one]) ?_
  intro y hy v hv
  subst n
  refine iso (h.packet hy ?_) v
  unfold phaseOut
  simp only [neg_neg]
  have hg := Amp.outgoing hf hS k ht _ (h.far hy)
  have hm : ordinary.Dom (len (r • a - y))⁻¹ r⁻¹ := by
    dominance only [h.lower hy, h.one]
  exact (hg.cost (fun _ => hm)).mono hm

variable {m : Mult}

theorem Run.offsetRad (h : Run r a D) (hy : ordinary.Dom y (√r)) (t : ℝ) :
    Ev (1 ≤ rad (X.cons t (r • a - y))) := by
  evt [h.far hy] with h
  simpa [rad] using h.le

theorem Run.offsetDir (h : Run r a D) (hy : ordinary.Dom y (√r)) (t : ℝ) :
    Cv (dir (X.cons t (r • a - y))) D := by simpa [dir] using h.angle hy

/-- Adapted filter acts almost as identity along every limiting direction.
On branch, use exact tangent frequency; in rapid case we can take a fixed frequency. -/
theorem Modes.filter (hu : Modes S u c R) (hm : Adapted c R m) (ht : t ∈ S)
    (h : Run r a D) (N : ℕ) :
    ordinary.Dom (m.op (slice u t) (r • a) - slice u t (r • a)) (r ^ N)⁻¹ := by
  obtain ⟨p, hp⟩ := hu.along
  cases hp D with
  | branch κ freq bd =>
    have hc : Cv (κ • a) (κ • D) := cv_const.smul h.cv
    have he : Ev (m.val =ᶠ[𝓝 (κ • a)] fun _ => 1) := hc.ev (hm.germ freq).eventually_nhds
    have hw : ordinary.Dom (κ • a) 1 := hc.dom
    refine (filter_short m hu.temperate ht h hw (by omega : 0 < 2 * (p + N + 1))
      ?_ N Dom.refl ?_).congr ?_
    · evt [he] with he; rw [he.self_of_nhds]; exact fun _ => he
    · intro y hy v hv
      have hl := bd _ (.all (cyl_cons ht _)) (h.offsetRad hy t) (h.offsetDir hy t)
      have hs : ordinary.Sym ⊤ (phaseOut κ (slice u t)) (r • a - y) (fun _ => r⁻¹) (r ^ p) := by
        refine ((hl.pullAxes _ (.all (axes_cons t)) ?_ (fun _ _ _ => trivial)).mono ?_).congr ?_
        · intro i j hij
          simp only [comp_apply, Option.some.injEq] at hij
          subst j
          simp only [cost, Fin.succ_ne_zero, ↓reduceIte, rad, X.tail_cons]
          dominance only [h.lower hy, h.one]
        · simp only [rad, X.tail_cons]
          dominance only [h.upper hy]
        · exact .all (.of_forall fun z => by simp [phaseOut, slice, rad])
      refine (iso (h.packet hy hs) v).trans ?_
      rw [hv]
      dominance only [h.one]
    · evt [he] with he; rw [he.self_of_nhds]; simp
  | rapid bd =>
    have he : m c = 1 := (hm.germ (by simpa using hu.nonneg)).self_of_nhds
    refine (filter_short m hu.temperate ht h (Dom.const c) (by decide : 0 < 1)
      (.all fun h => False.elim (lt_irrefl _ h)) N Dom.refl ?_).congr (.all (by simp [he]))
    intro y hy v _
    have hl := bd N _ (.all (cyl_cons ht _)) (h.offsetRad hy t) (h.offsetDir hy t)
    refine unit (packet_unit (Dom.const c)
      ((hl.pullAxes _ (.all (axes_cons t)) (fun _ _ _ => Dom.refl) (fun _ _ _ => trivial)).mono ?_)) v
    simp only [rad, X.tail_cons]
    dominance only [h.lower hy, h.one]

/-! ## Radiation uniqueness -/

theorem run (hr : Follows r atTop) (ha : Ev (a ∈ shell 3)) : ∃ D, Run r a D := by
  obtain ⟨D, -, hD⟩ := exists_cv_mem (isCompact_shell _) ha
  have hp := hr.ev (eventually_gt_atTop 0)
  have hi : Cv r⁻¹ 0 := tendsto_inv_atTop_zero.comp hr
  exact ⟨D, hp, by dominance only [hp, cv_zero_iff.mp hi], ha, hD⟩

/-- Entire homogeneous solution vanishes given pure outgoing leading radiation
along all runs. At zero mode, the `O(r⁻¹)` decay suffices. -/
theorem unique (hg : ContDiff ℝ ∞ g) (eqn : ∀ x, hel k g x = 0)
    (B : V → ℂ) (hb : COn ⊤ B (shell 3))
    (rad : ∀ {r : ℋ ℝ} {a : ℋ V} {D : V}, Run r a D →
      Cv (r • g (r • a) - cis (-k * r) * B a) 0) :
    g = 0 := by
  have hg' : COn ⊤ g univ := fun _ _ => hg.contDiffAt
  by_cases hk : k = 0
  · subst k
    refine harmonic_decay hg' eqn
      (Tendsto.mono_left (tendsto_of_follows fun x hx => ?_)
        (tendsto_iff_comap.mp tendsto_norm_cocompact_atTop))
    have hr : Follows (len x) atTop :=
      tendsto_atTop_mono (fun _ => norm_le_len _) (tendsto_comap_iff.mp hx)
    have ha : Ev (ang x ∈ shell 3) := by
      evt [hr.ev (eventually_gt_atTop 0)] with h
      exact ang_mem (len_pos.mp h)
    obtain ⟨D, h⟩ := run hr ha
    have hd : Cv (len x • g x - B (ang x)) 0 := by simpa [cis] using rad h
    apply cv_zero_iff.mpr
    dominance only [h.pos, h.huge, hd.dom, (h.cv.post (hb D h.mem').continuousAt).dom]
  · have hrad : Radiates k g (fun _ => 0) B := by
      intro ε hε
      simp only [mul_zero, zero_add]
      refine eventually_atTop.mp (eventually_of_follows fun r hr =>
        Ev.forall_iff.mpr fun a => Ev.imp_iff.mpr fun ha => ?_)
      obtain ⟨D, h⟩ := run hr ha
      apply (rad h).ev (p := fun z => ‖z‖ ≤ ε)
      exact continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa))
    rw [(radiation hk hg' eqn (fun _ _ => contDiffAt_const) hb hrad).1]
    funext x
    simp [plane]

theorem face (ht : t ∈ S) (hd : d ∈ shell 3) : (0, X.cons t d) ∈ Amp.zone S := by
  norm_num [Amp.zone, Amp.base, Amp.time, ht, len_of_mem_shell hd]

/-- Radiation amplitude of the outgoing correction. -/
def traceB (k : ℝ) (f : W) (t : ℝ) (a : V) : ℂ := Amp.profile k f (0, X.cons t a)

theorem trace_smooth (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (ht : t ∈ S) :
    COn ⊤ (traceB k f t) (shell 3) :=
  fun _ ha => (Amp.smooth hf hS k _ (face ht ha)).comp
    (f := fun a => (0, X.cons t a)) _ (contDiffAt_const.prodMk
    (X.contDiff_cons.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)))

theorem eval_r (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (ht : t ∈ S)
    {r : ℝ} (hr : 1 ≤ r) {a : V} (ha : a ∈ shell 3) :
    r • slice (helm4 k f) t (r • a) = cis (-k * r) * Amp.profile k f (r⁻¹, X.cons t a) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have h : rad (X.cons t (r • a)) = r := by
    simp [rad, len_smul, abs_of_pos hp, len_of_mem_shell ha]
  rw [slice, Amp.eval hf hS k (cyl_cons ht _) (by rwa [h]), h, smul_inv_smul₀ hp.ne']
  simp [dir, ang_smul hp, ang_of_mem ha]

theorem helm_rad (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (ht : t ∈ S)
    (h : Run r a D) :
    Cv (r • slice (helm4 k f) t (r • a) - cis (-k * r) * traceB k f t a) 0 := by
  have hz : Cv (r⁻¹, X.cons t a) (0, X.cons t D) :=
    h.inv.prodMk_nhds (cv_cons cv_const h.cv)
  have hp : Cv (Amp.profile k f (r⁻¹, X.cons t a)) (traceB k f t D) :=
    hz.post (Amp.smooth hf hS k _ (face ht h.mem')).continuousAt
  have ht' := h.cv.post (trace_smooth hf hS k ht _ h.mem').continuousAt
  have hd : Cv (Amp.profile k f (r⁻¹, X.cons t a) - traceB k f t a) 0 := by
    simpa using hp.sub ht'
  have he : Cv (cis (-k * r) * (Amp.profile k f (r⁻¹, X.cons t a) - traceB k f t a)) 0 :=
    cv_zero_iff.mpr (by dominance only [cv_zero_iff.mp hd, cis_dom (-k * r)])
  apply he.congr_ev
  evt [h.one, h.mem] with hr ha
  rw [mul_sub, eval_r hf hS k ht hr ha]

/-! ## Exact reproduction -/

/-- The ordinary model. Source bandlimited; provisional field has good
asymptotics; discrepancy between provisional image and target is rapid. -/
structure Model (S : Set ℝ) (k : ℝ) (u f : W) (c : V) (R : ℝ) : Prop where
  isOpen : IsOpen S
  rapid : StdRapid S f
  modes : Modes S u c R
  source : Band S c R (hel4 k u + f)

/-- Error in reproduction. -/
def residual (m : Mult) (v : W) : W := conv m.ker v - v

namespace Model

variable (M : Model S k u f c R)
include M

theorem helm_temp : Temperate S (helm4 k f) :=
  std_temperate (helm_std M.rapid M.isOpen k)

theorem temp : Temperate S (u + helm4 k f) := M.modes.temperate.add M.helm_temp

theorem good (m : Mult) : Good S m.ker (u + helm4 k f) := M.temp.good_mult M.isOpen m

theorem regular (m : Mult) : COn ⊤ (residual m (u + helm4 k f)) (cyl S) :=
  fun x hx => ((M.good m).reg x hx).sub (M.temp.smooth x hx)

theorem corrected : EqOn (hel4 k (u + helm4 k f)) (hel4 k u + f) (cyl S) := by
  intro x hx
  rw [hel4_add k M.modes.smooth M.helm_temp.smooth hx, helm_solved M.rapid M.isOpen k hx]
  rfl

/-- For the corrected field the residual is an entire homogeneous solution. -/
theorem homogeneous (hm : Adapted c R m) {x : Pt} (hx : x ∈ cyl S) :
    hel4 k (residual m (u + helm4 k f)) x = 0 := by
  rw [residual, hel4_sub k (M.good m).reg M.temp.smooth hx, (M.good m).commute_hel hx,
    conv_congr M.corrected hx, M.corrected hx, sub_eq_zero]
  have hs : slice (conv m.ker (hel4 k u + f)) (x 0) = slice (hel4 k u + f) (x 0) := by
    rw [conv_slice]
    exact (M.source.fs [] hx).reproduce m hm
  simpa [slice] using congrFun hs (X.tail x)

theorem split (m : Mult) (ht : t ∈ S) (x : V) :
    slice (residual m (u + helm4 k f)) t x =
      (m.op (slice u t) x - slice u t x) +
      (m.op (slice (helm4 k f) t) x - slice (helm4 k f) t x) := by
  change slice (conv m.ker (u + helm4 k f)) t x - (slice u t x + slice (helm4 k f) t x) = _
  rw [conv_slice, ← add_sub_add_comm]
  exact congrArg (· - _) (m.op_add (M.modes.temperate.poly ht) (M.helm_temp.poly ht) x)

/-- The residual has outgoing radiation, given by applying the multiplier minus one
to the radiation of the Green correction. -/
theorem residual_rad (hm : Adapted c R m) (ht : t ∈ S) (h : Run r a D) :
    Cv (r • slice (residual m (u + helm4 k f)) t (r • a) -
      cis (-k * r) * ((m (-k • a) - 1) * traceB k f t a)) 0 := by
  have hu : Cv (r • (m.op (slice u t) (r • a) - slice u t (r • a))) 0 :=
    cv_zero_iff.mpr (by dominance only [h.pos, h.huge, M.modes.filter hm ht h 2])
  have hh : Cv (r • (m.op (slice (helm4 k f) t) (r • a) -
      m (-k • a) * slice (helm4 k f) t (r • a))) 0 := by
    have hd := filter_helm m M.rapid M.isOpen ht k h (n := 1) (by decide)
      (.all fun h => False.elim (lt_irrefl _ h))
    apply cv_zero_iff.mpr
    dominance only [h.pos, h.huge, hd]
  have ht' : Cv ((m (-k • a) - 1) * (r • slice (helm4 k f) t (r • a) -
      cis (-k * r) * traceB k f t a)) 0 :=
    cv_zero_iff.mpr (by
      dominance only [cv_zero_iff.mp (helm_rad M.rapid M.isOpen k ht h),
        m.bounded (-k • a)])
  rw [show (0 : ℂ) = 0 + 0 + 0 by ring]
  refine Cv.congr_ev ((hu.add hh).add ht') (.all ?_)
  intro
  rw [M.split m ht]
  simp only [Complex.real_smul]
  ring

theorem residual_zero (hm : Adapted c R m) (ht : t ∈ S) :
    slice (residual m (u + helm4 k f)) t = 0 := by
  refine unique (k := k) (slice_smooth (M.regular m) ht) (fun x => ?_)
    (fun a => (m (-k • a) - 1) * traceB k f t a) ?_ (fun h => M.residual_rad hm ht h)
  · unfold slice
    simpa [hel4] using M.homogeneous hm (cyl_cons ht x)
  · intro a ha
    exact ((m.smooth.comp (show ContDiff ℝ ∞ (fun a : V => -k • a) from by fun_prop)).sub
      contDiff_const).contDiffAt.mul (trace_smooth M.rapid M.isOpen k ht a ha)

/-- The corrected field is bandlimited. -/
theorem band : Band S c R (u + helm4 k f) := by
  refine M.temp.band M.isOpen fun m hm x hx => ?_
  have he := congrFun (M.residual_zero hm hx) (X.tail x)
  simpa [slice, residual, sub_eq_zero] using he

/-! ## Flatness off band -/

/-- Rapid down a ray where outgoing frequency is outside the band.
Use reproduction of the sum for a multiplier zero near that frequency. -/
theorem rapid_ray (ht : t ∈ S) (h : Run r D D) (hoff : R < len (-k • D - c)) (N : ℕ) :
    ordinary.Dom (slice (helm4 k f) t (r • D)) (r ^ N)⁻¹ := by
  obtain ⟨m, ha, hz⟩ := Adapted.cutoff c hoff
  have he := hz (-k • D) le_rfl
  have hf := filter_helm m M.rapid M.isOpen ht k h (by omega : 0 < 2 * N + 1)
    (.all fun _ => by rw [he.self_of_nhds]; exact he)
  simp only [he.self_of_nhds, zero_mul, sub_zero] at hf
  refine ((M.modes.filter ha ht h N).add (hf.trans (by dominance only [h.one]))).congr (.all ?_)
  intro
  rw [← sub_eq_zero, add_sub_assoc, ← M.split m ht, M.residual_zero ha ht]
  rfl

end Model

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vanishing to high order on a face, expressed as decay down each normal line.
A single nonzero infinitesimal suffices as a test step. -/
structure Fades (s : ℋ ℝ) (O : Set E) (f : ℝ × E → ℂ) : Prop where
  ne : Ev (s ≠ 0)
  cv : Cv s 0
  smooth (x : E) (hx : x ∈ O) : CAt ⊤ f (0, x)
  decay (x : E) (hx : x ∈ O) (N : ℕ) : ordinary.Dom (f (s, x)) (s ^ N)

namespace Fades

variable {O : Set E} {F : ℝ × E → ℂ} {x : E} (H : Fades s O F)

/-- Divide smoothly by boundary defining function when the trace is zero. -/
def step (F : ℝ × E → ℂ) (z : ℝ × E) := slopeAt F (0, z.2) (1, 0) z.1

include H

theorem face_zero (hx : x ∈ O) : F (0, x) = 0 :=
  tendsto_nhds_unique
    (Cv.post (H.cv.prodMk_nhds (cv_const (a := x))) (H.smooth x hx).continuousAt)
    ((H.decay x hx 1).cv_zero (by simpa using H.cv))

theorem factor (hx : x ∈ O) (t : ℝ) : t • step F (t, x) = F (t, x) := by
  rw [step, smul_slopeAt]
  simp [H.face_zero hx]

theorem next : Fades s O (step F) where
  ne := H.ne
  cv := H.cv
  smooth x hx := by
    have h : ContDiffAt ℝ ((⊤ : ℕ∞) + 1) F (0, x) := by simpa using H.smooth x hx
    exact contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd)
      contDiffAt_const contDiffAt_fst h (by simpa using h)
  decay x hx N := by
    have he : Ev (s • step F (s, x) = F (s, x)) := .all (H.factor hx _)
    dominance only [he, H.ne, H.decay x hx (N + 1)]

/-- Vanishing of all jets, by repeated smooth division. -/
theorem flat {ι : Type} [Axes (ℝ × E) ι] (hx : O ∈ 𝓝 x) (w : List ι) :
    pds w F (0, x) = 0 := by
  induction hw : w.length using Nat.strong_induction_on generalizing w F with
  | h n ih =>
    have he : F =ᶠ[𝓝 (0, x)] fun z => z.1 • step F z := by
      filter_upwards [continuous_snd.continuousAt hx] with z hz using (H.factor hz z.1).symm
    have hs := H.next.smooth x (mem_of_mem_nhds hx)
    rw [pds_congr w he, pds_smul w contDiffAt_fst (hs.of_le (by exact_mod_cast le_top))]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hy
    have hlen : (a ++ b).length = w.length := (splits_perm hab).length_eq
    cases a with
    | nil => simp
    | cons i a =>
      have hlt : b.length < n := by rw [List.length_append, List.length_cons] at hlen; omega
      simp [ih _ hlt H.next b rfl]

end Fades

end

theorem Model.profile_decay (M : Model S k u f c R)
    (hs : Cv s 0) (hp : Ev (0 < s)) (x : Pt) (hx : (0, x) ∈ Amp.zone S)
    (hoff : R < len (-k • dir x - c)) (N : ℕ) :
    ordinary.Dom (Amp.profile k f (s, x)) (s ^ N) := by
  have hz : Ev ((s, x) ∈ Amp.zone S) :=
    (hs.prodMk_nhds cv_const) ((Amp.zone_open M.isOpen).mem_nhds hx)
  have hl : 0 < rad x := lt_trans (by norm_num) hx.2.2.1
  have hd : dir x ∈ shell 3 := ang_mem (len_pos.mp hl)
  have h : Run (s⁻¹ * rad x) (dir x) (dir x) := {
    pos := by evt [hp] with hp; positivity
    huge := by dominance only [cv_zero_iff.mp hs, hp, hl]
    mem := .all hd
    cv := cv_const
  }
  have hb := M.rapid_ray (t := x 0) hx.1 h hoff (N + 1)
  have hf : ordinary.Dom (Amp.front k (s, x)) s⁻¹ := by
    change ordinary.Dom (s⁻¹ • cis (k * (s⁻¹ * rad x))) _
    dominance only [cis_dom (k * (s⁻¹ * rad x))]
  refine ((hf.mul hb).trans (by dominance only [hp, hl])).congr ?_
  evt [hz, hp] with hz hp
  rw [Amp.profile_eq M.rapid M.isOpen k hz hp, mul_smul, rad, dir, len_smul_ang]
  rfl

/-- The profile is flat at boundary points off band. We can use `Fades` there,
since the profile on the full `zone` also reconstructs along rays. -/
theorem Model.flat (M : Model S k u f c R)
    (x : Pt) (hx : x ∈ cyl S) (hr : rad x = 1)
    (hoff : R < len (-k • dir x - c)) :
    ∀ w, pds w (Amp.profile k f) (0, x) = 0 := by
  let O := {x | (0, x) ∈ Amp.zone S ∧ R < len (-k • dir x - c)}
  have hz : (0, x) ∈ Amp.zone S :=
    ⟨hx, by norm_num, show rad x ∈ _ from by rw [hr]; norm_num⟩
  have hn : X.tail x ≠ 0 := ne_zero_of_mem_shell hr
  have hc : ContinuousAt (fun x => len (-k • dir x - c)) x :=
    continuous_len.continuousAt.comp (((continuousAt_const (y := -k)).smul
      ((continuousAt_ang hn).comp X.continuous_tail.continuousAt)).sub continuousAt_const)
  have hO : O ∈ 𝓝 x := inter_mem
    ((continuousAt_const.prodMk_nhds continuousAt_id) ((Amp.zone_open M.isOpen).mem_nhds hz))
    (hc (lt_mem_nhds hoff))
  obtain ⟨s, hs, hp⟩ := exists_follows
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).frequently
  have h0 : Cv s 0 := hs.mono_right nhdsWithin_le_nhds
  have H : Fades s O (Amp.profile k f) := {
    ne := by evt [hp] with hp; exact ne_of_gt hp
    cv := h0
    smooth := fun _ hx => Amp.smooth M.rapid M.isOpen k _ hx.1
    decay := fun _ hx => M.profile_decay h0 hp _ hx.1 hx.2
  }
  exact H.flat hO

/-! ## Hyper fields: use intermediate widths -/

variable {G : Gauge} {U F : ℋ W} {b : ℝ}

theorem ev_model (h : ErrorData G S d b k U F)
    (hS : IsOpen S) (hb : 0 ≤ b) (hb' : b < 1 / 4) (hR : |k| * b < R) :
    Ev (Model S k U F (-k • d) R) := by
  have ho : ∀ᶠ ε in 𝓝[>] b, b < ε ∧ ε < 1 / 4 ∧ |k| * ε < R :=
    (show ∀ᶠ ε in 𝓝[>] b, b < ε from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds
      ((gt_mem_nhds hb').and ((continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds hR))))
  obtain ⟨ε, hε, hε', hεR⟩ := ho.exists
  have hpos : 0 ≤ R := (mul_nonneg (abs_nonneg k) hb).trans hR.le
  evt [h.rapid_ev, h.conic ε hε, h.source R hR] with rapid conic source
  exact ⟨hS, rapid, modes conic hε' hpos hεR.le, source⟩

public theorem correct {d : X 3} (h : ErrorData G S d b k U F)
    (hS : IsOpen S) (hb : 0 ≤ b) (hb' : b < 1 / 4) :
    ∃ a : ℋ (ℝ × Pt → ℂ), Correction G S d b k U F a := by
  refine ⟨Amp.profile k F, {
    solved := ?_
    bd := helm_bd h.rapid h.rapid_ev hS k
    bd_ev := ?_
    band := ?_
    amp := Amp.bound h.rapid h.rapid_ev hS k
    amp_ev := ?_
    eval := ?_
    flat := ?_
  }⟩
  · evt [h.rapid_ev] with hf; exact fun _ hx => helm_solved hf hS k hx
  · evt [h.rapid_ev] with hf; exact helm_std hf hS k
  · intro R hR
    evt [ev_model h hS hb hb' hR] with M
    exact M.band
  · evt [h.rapid_ev] with hf; exact Amp.bound hf (.all hf) hS k
  · evt [h.rapid_ev] with hf; exact fun _ hx => Amp.eval hf hS k hx
  · intro hk ε hε
    obtain ⟨R, hR, hR'⟩ := exists_between (mul_lt_mul_of_pos_left hε (abs_pos.mpr hk))
    evt [ev_model h hS hb hb' hR] with M
    intro x hx hr hoff
    apply M.flat x hx hr
    rw [← smul_sub, len_smul, abs_neg]
    exact hR'.trans_le (mul_le_mul_of_nonneg_left hoff (abs_nonneg k))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl
