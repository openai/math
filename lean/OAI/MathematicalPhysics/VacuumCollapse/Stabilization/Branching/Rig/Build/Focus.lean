module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.FocusAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Launch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build.Focus
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.Costs
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Building the focus

Here we prove `FocusAPI`.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

/-!
# Frequency lattice and packet launch for focusing

Here we pick frequencies in a small ball about the desired carrier,
work out launch momenta and polarizations, and check the firing conditions
(in particular, angle tolerance). All launches admit safe flights.
-/

section
namespace Focus
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Build SmoothBranching.Rig.Build.Focus

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Rig.Zoom _root_.Filter SmoothBranching.EAlg Branching.Rig.Flight SmoothBranching.Rig.Flight Bench
open Probe.Gaussian _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-! ## Keeping the launch geometric data in macro-compact sets -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal

theorem kept_change {P : E → Prop} {x y : Hy E}
    (hx : Kept x P) (hy : Kept y P) {f : E → F}
    (hf : ∀ a, P a → ContDiffAt ℝ 1 f a) :
    ‖f x - f y‖ ≲[mac] ‖x - y‖ := by
  let K (s : Set E) : ℝ≥0 := Classical.epsilon fun L => LipschitzOnWith L f s
  obtain ⟨k, sk, hx⟩ := hx
  obtain ⟨l, sl, hy⟩ := hy
  have h : Ev (‖f x - f y‖ ≤ K (k ∪ l) * ‖x - y‖) := by
    filter_upwards [hx, hy] with i hx hy
    have u : LipschitzOnWith (K (k ∪ l)) f (k ∪ l) := by
      apply Classical.epsilon_spec (p := fun L => LipschitzOnWith L f (k ∪ l))
      apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hx.1.union hy.1)
      intro a ha
      obtain ⟨L, t, ht, hf⟩ :=
        (hf a (ha.elim (hx.2.2 a) (hy.2.2 a))).exists_lipschitzOnWith
      exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hf⟩
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact u.dist_le_mul _ (.inl hx.2.1) _ (.inr hy.2.1)
  have s : Std 2 (fun [UIdx] => (K (k ∪ l) : ℝ)) := by ustd [sk, sl]
  ugrow [s.level_bound, h]

theorem kept_change_right {P : E → Prop} {Q : F → Prop} {x : Hy E} {y z : Hy F}
    (hx : Kept x P) (hy : Kept y Q) (hz : Kept z Q) {f : E × F → G}
    (hf : ∀ a : E × F, P a.1 → Q a.2 → ContDiffAt ℝ 1 f a) :
    ‖f (x, y) - f (x, z)‖ ≲[mac] ‖y - z‖ := by
  refine (kept_change (hx.prodMk hy) (hx.prodMk hz) (fun a h => hf a h.1 h.2)).trans
    (.of_ev_eq (.of_forall ?_))
  intro
  rw [Prod.norm_def]
  change max ‖x - x‖ ‖y - z‖ = _
  rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]

end

lemma kept_rad {x : Hy (V 3)} : Kept x (· ≠ 0) ↔ rad x ≐[mac] 1 := by
  constructor
  · intro h
    have h' : (rad x)⁻¹ ≲[mac] 1 := h.cost fun _ n =>
      continuous_rad.continuousAt.inv₀ (rad_pos_iff.mpr n).ne'
    ugrow [h', h.norm, Hop.radial x, h.mem.mono rad_pos_iff.mpr]
  intro h
  have h' : Kept x (fun _ => True) := .of_bound (by ugrow [h, Hop.radial x])
  have k : Kept (rad x)⁻¹ (fun _ => True) := .of_bound (by ugrow [h])
  have c : IsClosed {p : V 3 × ℝ | rad p.1 * p.2 = 1} :=
    isClosed_eq ((continuous_rad.comp continuous_fst).mul continuous_snd) continuous_const
  have r := (h'.prodMk k).restrict c ((show Ev (rad x ≠ 0) from by ugrow [h]).mono
    (fun h => mul_inv_cancel₀ h))
  refine r.map (f := Prod.fst) (fun _ _ => continuousAt_fst) ?_
  exact fun p h' n => (mul_ne_zero_iff.mp
    ((show rad p.1 * p.2 = 1 from h'.2).trans_ne one_ne_zero)).1 (by rw [n, rad_zero])

local notation "Pair" => Mat 4 4 × Mat 4 4

def KeptFrame (a : Pair) : Prop := WaveFrame (eta 4) a.1 a.2

lemma kept_frame {g e : Hy (Mat 4 4)}
    (hg : Kept g Sliced) (he : ‖e‖ ≲[mac] 1)
    (hp : Ev (pull g e = eta 4)) (ht : Ev (0 < e 0 0)) :
    Kept (g, e) KeptFrame := by
  have c : IsClosed {p : Pair | pull p.1 p.2 = eta 4 ∧ 0 ≤ p.2 0 0} := by
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · exact isClosed_eq (by unfold pull; fun_prop) continuous_const
    exact isClosed_le continuous_const (by fun_prop)
  refine ((hg.prodMk (.of_bound he)).restrict c (hp.and (ht.mono le_of_lt))).mono ?_
  rintro ⟨g,e⟩ ⟨⟨hg,_⟩,hp,ht⟩
  change WaveFrame (eta 4) g e
  dsimp only at hg hp ht
  apply WaveFrame.of_eta hg zero_lt_one (by rw [one_smul, hp])
  let v : V 4 := Pi.single 0 1
  have ev : (e *ᵥ v) 0 = e 0 0 := by simp [v]
  have b : bil g (e *ᵥ v) (e *ᵥ v) < 0 := by
    rw [← bil_pull, hp]
    simp [v, bil, eta]
  rw [← ev] at ht ⊢
  refine hg.causal_pos (hg.causal_iff.mpr ⟨b.le, ht⟩) ?_
  intro h
  rw [h] at b
  simp [bil] at b

/-! ## Launch formulas

For any nonzero spatial frame frequency `ξ`, write `ζ` for the corresponding
Minkowski covector. Its physical version has spatial part `k/L` — we split
this as `f` times the unit-normalized `p` used in flight tests.
-/

def ζ (ξ : V 3) : V 4 := tx (rad ξ) (-ξ)

def k (e : Mat 4 4) (ξ : V 3) := WaveFrame.push (eta 4) e (-ξ)

def p (v : Vertex) (ξ : V 3) := (rad v.x)⁻¹ • dir (k v.E ξ)
def f (v : Vertex) (ξ : V 3) := rad v.x * rad (k v.E ξ) / v.L

section

variable {g e : Mat 4 4} {v : Vertex} {ξ : V 3}

lemma k_ne (he : WaveFrame (eta 4) g e) (hξ : ξ ≠ 0) : k e ξ ≠ 0 :=
  he.push_ne (neg_ne_zero.mpr hξ)

lemma norm_p (hv : v.x ∈ X) (he : WaveFrame (eta 4) g v.E) (hξ : ξ ≠ 0) :
    rad (p v ξ) * rad v.x = 1 := by
  have pos := rad_pos_iff.mpr hv
  rw [p, rad_smul, rad_dir (k_ne he hξ), mul_one, abs_of_pos (inv_pos.mpr pos),
    inv_mul_cancel₀ pos.ne']

lemma f_pos (hv : v.x ∈ X) (he : WaveFrame (eta 4) g v.E) (hl : 0 < v.L) (hξ : ξ ≠ 0) :
    0 < f v ξ :=
  div_pos (mul_pos (rad_pos_iff.mpr hv) (rad_pos_iff.mpr (k_ne he hξ))) hl

lemma actual (hv : v.x ∈ X) : f v ξ • p v ξ = v.L⁻¹ • k v.E ξ := by
  have q : f v ξ * (rad v.x)⁻¹ = v.L⁻¹ * rad (k v.E ξ) := by
    rw [f, div_eq_mul_inv, mul_assoc, mul_comm (rad v.x), mul_assoc,
      mul_left_comm (rad v.x), mul_inv_cancel₀ (rad_pos_iff.mpr hv).ne', mul_one, mul_comm]
  rw [p, smul_smul, q, mul_smul, rad_smul_dir]

lemma null (hv : v.x ∈ X) (he : WaveFrame (eta 4) g v.E) (hl : 0 < v.L) (hξ : ξ ≠ 0) :
    f v ξ • wav g (p v ξ) = v.L⁻¹ • ((v.E⁻¹)ᵀ *ᵥ ζ ξ) := by
  rw [← wav_smul _ _ (f_pos hv he hl hξ).le, actual hv,
    wav_smul _ _ (inv_pos.mpr hl).le, k, he.wav_push, WaveFrame.wav_eta, rad_neg]
  rfl

lemma bearing (v : Vertex) (ξ : V 3) :
    (v.E⁻¹)ᵀ *ᵥ ζ ξ = rad ξ • v.k (dir ξ) := by
  rw [ζ, Vertex.k, ← mulVec_smul, ← tx_smul, mul_one, smul_neg, rad_smul_dir]

lemma heading (v : Vertex) (hξ : ξ ≠ 0) :
    dir (sp (v.k (dir ξ))) = dir (k v.E ξ) := by
  rw [k, WaveFrame.push, WaveFrame.wav_eta, rad_neg]
  change _ = dir (sp ((v.E⁻¹)ᵀ *ᵥ ζ ξ))
  rw [bearing, sp_smul, dir_smul (rad_pos_iff.mpr hξ)]

end

section

variable {g e : Hy (Mat 4 4)} {ξ ξ' : Hy (V 3)}

lemma cd_k (a : (Pair) × V 3) (he : KeptFrame a.1) (hξ : a.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun z : (Pair) × V 3 => k z.1.2 z.2) a := by
  unfold KeptFrame at he
  exact WaveFrame.cd_push contDiffAt_const (by fun_prop) (by fun_prop)
    he.source he.det_ne (neg_ne_zero.mpr hξ)

lemma kept_k (he : Kept (g,e) KeptFrame) (hξ : Kept ξ (· ≠ 0)) :
    Kept (k e ξ) (· ≠ 0) :=
  (he.prodMk hξ).map (fun a h => (cd_k a h.1 h.2).continuousAt) fun _ h =>
    k_ne h.1 h.2

lemma dir_change (he : Kept (g,e) KeptFrame) (hξ : Kept ξ (· ≠ 0))
    (hξ' : Kept ξ' (· ≠ 0)) :
    ‖dir (k e ξ) - dir (k e ξ')‖ ≲[mac] ‖ξ - ξ'‖ := by
  refine kept_change_right he hξ hξ' (f := fun z => dir (k z.1.2 z.2)) ?_
  exact fun a h h' => ContDiffAt.comp (g := dir) a (contDiffAt_dir (k_ne h h')) (cd_k a h h')

lemma k_inj (he : Kept (g,e) KeptFrame) (hξ : Kept ξ (· ≠ 0))
    (hξ' : Kept ξ' (· ≠ 0)) :
    ‖ξ - ξ'‖ ≲[mac] ‖k e ξ - k e ξ'‖ := by
  have b := kept_change_right he (kept_k he hξ) (kept_k he hξ')
    (f := fun z => -WaveFrame.back z.1.1 z.1.2 z.2) (fun a h h' => by
      apply ContDiffAt.neg
      exact WaveFrame.cd_back (by fun_prop) (by fun_prop) (by fun_prop) (WaveFrame.target h) h')
  refine Budget.Bound.trans (.of_ev_eq (he.mem.mono fun h => ?_)) b
  simp only [k, WaveFrame.back_push h, neg_neg]

end

def proj (ξ : V 3) (h : Ten ℝ) := Pulse.tt (dir ξ) *ᵥ h

lemma tt_proj {ξ : V 3} (hξ : ξ ≠ 0) (h : Ten ℝ) : Pulse.TT (dir ξ) (proj ξ h) :=
  Pulse.tt_TT (by rw [← rad_sq, rad_dir hξ, one_pow]) h

lemma proj_cd (z : Ten ℝ × V 3) (h : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun z : Ten ℝ × V 3 => proj z.2 z.1) z := by
  apply ContDiffAt.matrix_mulVec _ contDiffAt_fst
  rw [← contDiffWithinAt_univ]
  exact Pulse.smooth_tt ((contDiffAt_dir h).comp z contDiffAt_snd).contDiffWithinAt

lemma proj_change {ξ ξ' : Hy (V 3)} {h : Hy (Ten ℝ)}
    (hh : ‖h‖ ≲[mac] 1) (hξ : Kept ξ (· ≠ 0)) (hξ' : Kept ξ' (· ≠ 0))
    (ht : Ev (Pulse.TT (dir ξ) h)) :
    ‖proj ξ' h - h‖ ≲[mac] ‖ξ' - ξ‖ :=
  Budget.Bound.trans (.of_ev_eq (ht.mono fun h => by rw [proj, proj, h.tt_eq]))
    (kept_change_right (.of_bound hh) hξ' hξ (fun z _ => proj_cd z))

lemma proj_norm {ξ : Hy (V 3)} {h : Hy (Ten ℝ)}
    (hh : ‖h‖ ≲[mac] 1) (hξ : Kept ξ (· ≠ 0)) :
    ‖proj ξ h‖ ≲[mac] 1 :=
  ((Kept.of_bound hh).prodMk hξ).cost (f := fun z => ‖proj z.2 z.1‖)
    (fun z hz => (proj_cd z hz.2).continuousAt.norm)

/-! ## The frequency lattice -/

abbrev Index := Fin 3 → ℕ

def vec (i : Index) : V 3 := fun j => i j

lemma vec_le {n : ℕ} {i : Index} (hi : i ∈ Fintype.piFinset (fun _ => Finset.range n)) :
    ‖vec i‖ ≤ n := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
  intro j
  rw [vec, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.mem_range.mp (Fintype.mem_piFinset.mp hi j)).le

lemma vec_gap {i j : Index} (h : i ≠ j) :
    1 ≤ ‖vec i - vec j‖ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (norm_le_pi_norm (vec i - vec j) k)
  change (1:ℝ) ≤ |(i k : ℝ) - j k|
  exact_mod_cast (show (1:ℤ) ≤ |(i k : ℤ) - j k| from by rw [le_abs]; omega)

section

variable [Zoom] [Depth]

def depth : Hy ℕ := ⌈r ^ (-0.4995 : ℝ)⌉₊
def grid : Hy (Finset Index) := Fintype.piFinset (fun _ => Finset.range depth)
def freq : Hy (Flash → Index → V 3) :=
  fun c i => c.ξ + (r ^ (0.4997 : ℝ)) • vec i

variable [Early] [Slow]

lemma depth_rate : depth ≐[subp] r ^ (-0.4995 : ℝ) := by
  have h : Ev (r ^ (-0.4995 : ℝ) ≤ depth ∧ depth < r ^ (-0.4995 : ℝ) + 1) :=
    pitch.1.mono fun h => ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  ugrow [pitch, h]

lemma grid_count : grid.card ≐[subp] r ^ (-1.4985 : ℝ) := by
  simp only [grid, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  ugrow [pitch, depth_rate]

lemma grid_ne : Ev ((grid.card : ℝ) ≠ 0) := by ugrow [pitch, grid_count]

lemma drift (c : Hy Flash) {i : Hy Index} (hi : Ev (i ∈ grid)) :
    ‖freq c i - c.ξ‖ ≲[subp] r ^ (0.0002 : ℝ) := by
  simp only [freq, add_sub_cancel_left, norm_smul]
  ugrow [pitch, hi.mono vec_le, depth_rate]

omit [Early] [Slow] in
lemma gap (c : Hy Flash) {i j : Hy Index} (h : Ev (i ≠ j)) :
    r ^ (0.4997 : ℝ) ≲[subp] ‖freq c i - freq c j‖ := by
  simp only [freq, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
  ugrow [h.mono vec_gap]

end

section
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Plateau.Tac

/-! ## Flights -/

variable [Zoom] [Depth] [Bench]

lemma background {d : Hy Kit} (h : Post d) : Background d.g where
  compact := by
    obtain ⟨C, s, e⟩ := h.fair.range
    refine ⟨ten '' C, s.map _, ?_⟩
    filter_upwards [e] with i t
    refine ⟨t.1.image ten.continuous, ?_, fun x hx => ⟨_, t.2.2 x hx, ten_mat _⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    have k := t.2.1 y hy
    rwa [mat_ten_of_isSymm k.isSymm]
  jet hx := by
    have b := h.g_jet hx
    unfold Optic.RawJet Optic.Raw at b
    simpa only [one_mul] using b

/-- One of the two prescribed waves at a weak setup. -/
structure Scene (d : Hy Kit) (c : Hy Flash) : Prop where
  hw : weak = true
  capped : Ev (d.cap < 1)
  base : Post d
  routes : Ev (d.FocusGood S budget c)
  good : Ev c.Good
  size : MacroFlash c

lemma scene_pair {d : Hy Kit} (hw : weak = true) (hc : Ev (cap < 1)) (h : Post d) :
    Scene d d.flash1 ∧ Scene d d.flash2 :=
  have b : Ev (d.cap < 1) := filter_all _ => (¡(h.cap_eq)).trans_lt ¡hc
  ⟨⟨hw, b, h, b.mp ((h.weakTests hw).mono Kit.WeakTests.focus1),
    b.mp ((h.request hw).mono Placement.Weak.flash1), h.flash1 hw hc⟩,
   ⟨hw, b, h, b.mp ((h.weakTests hw).mono Kit.WeakTests.focus2),
    b.mp ((h.request hw).mono Placement.Weak.flash2), h.flash2 hw hc⟩⟩

/-- A slightly higher latitude than `protect`, to also obtain estimates at
the endpoint of its cap. -/
def limit : Hy ℝ := cap + (cap0 - cap) / 3

def path : Hy (Kit → Flash → Index → BeamPath) := fun d c i =>
  let ξ := freq c i
  focusPath T d.mid budget d.g d.red (p d.red ξ) (f d.red ξ)
    (proj ξ c.re) (proj ξ c.im)

omit [Zoom] [Depth] in
lemma limit_fit [Brief] : Ev (protect < limit ∧ limit < cap0) :=
  caps.mono (by
    intro i h; unfold protect limit
    constructor <;> linarith only [h.2.1])

namespace Scene

variable {d : Hy Kit} {c : Hy Flash} (s : Scene d c)

include s

lemma data : Ev (Ready d.cap budget d.g d.red) :=
  s.capped.mp ((s.base.weakTests s.hw).mono Kit.WeakTests.redReady)

lemma mem : Ev (d.red.x ∈ X) := s.data.mono fun h => h.mem
lemma pull_eq : Ev (pull (met d.g d.red.x) d.red.E = eta 4) :=
  s.data.mono fun h => h.pull
lemma pos : Ev (0 < d.red.L) := s.data.mono fun h => h.pos

lemma center : Kept c.ξ (· ≠ 0) := kept_rad.mpr s.size.freq

variable [Brief]

lemma vac : Ev (Cap limit (grav d.g)) := by
  filter_upwards [s.base.reg, limit_fit] with i h t x hx
  exact h.vac x ⟨hx.1, hx.2.trans t.2⟩

lemma frame : ‖d.red.E‖ ≲[mac] 1 := by
  ugrow [s.data.mono Ready.frame, budget_tick]

lemma rad_x : rad d.red.x ≐[mac] 1 := by
  ugrow [s.data.mono (fun h => h.rad.1), s.data.mono (fun h => h.rad.2), budget_tick]

lemma len : d.red.L ≐[mac] 1 := by
  ugrow [s.data.mono (fun h => h.length.1), s.data.mono (fun h => h.length.2), budget_tick]

lemma pair : Kept (met d.g d.red.x, d.red.E) KeptFrame := by
  refine kept_frame ?_ s.frame s.pull_eq (s.data.mono fun h => h.future)
  obtain ⟨C, t, e⟩ := s.base.fair.range
  exact ⟨C, t, (e.and s.mem).mono fun h => ⟨h.1.1, h.1.2.2 _ h.2, h.1.2.1⟩⟩

lemma mid : Ev (d.mid < 1) := by
  filter_upwards [caps, s.base.cap_eq, s.base.cap0_eq, s.capped] with _ b e f hc
  rw [e] at hc
  rw [Kit.mid, e, f]
  linarith only [hc, b.2.2.resolve_right hc.asymm]

lemma margin : Ev (limit < d.mid) ∧ 1 ≲[mac] d.mid - limit := by
  have e : Ev (limit < d.mid ∧ d.mid - limit = (cap0 - cap) / 6) := by
    filter_upwards [caps, s.base.cap_eq, s.base.cap0_eq] with i h g k
    rw [limit, Kit.mid, g, k]
    exact ⟨by linarith only [h.2.1], by ring⟩
  have a : Std 2 ((cap0 - cap) / 6)⁻¹ := by ustd [cap_std, cap0_std]
  ugrow [e, a.level_bound]

lemma rise : 1 ≲[mac] d.mid - lat d.red.x := by
  have e : Ev (2 / budget ≤ d.mid - lat d.red.x) := by
    filter_upwards [caps, s.data, s.base.cap_eq, s.base.cap0_eq] with i h a g k
    unfold Kit.mid
    linarith only [h.2.1, a.lat, g, k]
  ugrow [e, budget_tick]

variable [Early] [Slow] {i : Hy Index} (hi : Ev (i ∈ grid))

include hi

omit [Brief] in
lemma key : Kept (freq c i) (· ≠ 0) :=
  kept_rad.mpr (by
    have h : ‖freq c i - c.ξ‖ ≺[mac] rad c.ξ := by
      ugrow [mac_subp, s.size.freq, pitch, drift c hi]
    ugrow [Hop.change_rad h, s.size.freq])

lemma fast : Ev (0 < (path d c i).freq) := by
  filter_upwards [s.mem, s.pair.mem, s.pos, (s.key hi).mem] with j m a l n using f_pos m a l n

lemma normal : Ev (rad (p d.red (freq c i)) * rad d.red.x = 1) := by
  filter_upwards [s.mem, s.pair.mem, (s.key hi).mem] with j m a n using norm_p m a n

lemma steered :
    Ev (‖dir (p d.red (freq c i)) - dir (sp (d.red.k (dir c.ξ)))‖ ≤ budget⁻¹) := by
  have h : Ev (‖dir (k d.red.E (freq c i)) - dir (k d.red.E c.ξ)‖ ≤ budget⁻¹) := by
    ugrow [dir_change s.pair (s.key hi) s.center, drift c hi, pitch, budget_tick, mac_subp]
  filter_upwards [h, s.mem, s.center.mem] with j h m n
  rwa [heading _ n, p, dir_smul (inv_pos.mpr (rad_pos_iff.mpr m)), dir_dir]

lemma flights :
    Ev (∀ side, Flight.Good d.mid budget (Flight.rate S) (met d.g) side d.red.x
      (p d.red (freq c i))) := by
  filter_upwards [s.routes, s.normal hi, s.steered hi] with j r n a side
  exact (r _ n a side).1

lemma mission : Mission limit budget (Flight.rate S) (path d c i) := by
  have n := s.key hi
  unfold path
  refine focus (w := dir (freq c i)) (a := d.red.L⁻¹ * rad (freq c i))
    (background s.base) s.vac ?_ s.pull_eq ?_ s.mid ?_ ?_ ?_ (s.flights hi)
    s.margin.1 ?_ ?_ ?_ ?_ (n.mem.mono fun e => ⟨tt_proj e _, tt_proj e _⟩) ?_ ?_
  · ugrow [mac_subp, s.rad_x]
  · ugrow [mac_subp, s.frame]
  · ugrow [mac_subp, s.rise]
  · ugrow [mac_subp, budget_tick]
  · ugrow [s.normal hi]
  · ugrow [mac_subp, s.margin]
  · filter_upwards [s.mem, s.pair.mem, s.pos, n.mem] with j m a l n
    exact ⟨rad_dir n, by rw [null m a l n, bearing, smul_smul]⟩
  · unfold f
    ugrow [mac_subp, kept_rad.mp (kept_k s.pair n), s.rad_x, s.len]
  · ugrow [mac_subp, s.len, kept_rad.mp n]
  · ugrow [mac_subp, proj_norm s.size.re n]
  · ugrow [mac_subp, proj_norm s.size.im n]

/-- Actual spatial launch momenta retain essentially the frequency spacing. -/
lemma separation {j : Hy Index} (hj : Ev (j ∈ grid)) (h : Ev (i ≠ j)) :
    r ^ (0.4997 : ℝ) ≲[subp]
      ‖(path d c i).freq • (path d c i).p - (path d c j).freq • (path d c j).p‖ := by
  refine Budget.Bound.trans
    (y := ‖d.red.L⁻¹‖ * ‖k d.red.E (freq c i) - k d.red.E (freq c j)‖)
    ?_ (.of_ev_eq ?_)
  · ugrow [mac_subp, gap c h, s.len, k_inj s.pair (s.key hi) (s.key hj)]
  filter_upwards [s.mem] with k m
  dsimp only [path, focusPath]
  rw [actual m, actual m, ← smul_sub, norm_smul]

/-- Phase derivative at the event, in frame notation. -/
lemma tangent :
    Ev ((path d c i).covector (d.red.x 0) =
      d.red.L⁻¹ • ((d.red.E⁻¹)ᵀ *ᵥ ζ (freq c i))) := by
  filter_upwards [s.mem, s.pair.mem, s.pos, (s.key hi).mem] with k m a l n
  exact (path d c i).covector_event.trans (null m a l n)

end Scene

/-! ## Fire -/

structure Packet where
  φ : V 4 → ℂ
  A : CField
  u : CField
deriving Inhabited

def line : Hy (Kit → Flash → Index → BeamPath) :=
  fun d c i => trimmed (path d c i)

structure Fired (d : Hy Kit) (c : Hy Flash) (i : Hy Index) (w : Hy Packet) : Prop
    extends Scene d c where
  idx : Ev (i ∈ grid)
  pk : PacketSpec limit (line d c i) w.φ w.A w.u

structure FiredAll (d : Hy Kit) (c : Hy Flash) (w : Hy (Index → Packet)) : Prop
    extends Scene d c where
  each {i : Hy Index} : Ev (i ∈ grid) → Fired d c i (w i)

variable [Brief] [Early] [Slow] [TrailTheory]
  {d : Hy Kit} {c : Hy Flash}

lemma Scene.fire [PacketAPI] (s : Scene d c) :
    ∃ w : Hy (Index → Packet), FiredAll d c w := by
  obtain ⟨w, h⟩ := Plateau.select (p := fun (i : Hy Index) (z : Hy Packet) =>
    PacketSpec limit (line d c i) z.φ z.A z.u) (by plateau [plat_packet])
  refine ⟨w, s, fun {i} hi => ⟨s, hi, h i ?_⟩⟩
  obtain ⟨φ, A, u, m⟩ := PacketAPI.make (s.mission hi).packet
  exact ⟨⟨φ, A, u⟩, m⟩

namespace Fired

variable {i : Hy Index} {w : Hy Packet} (s : Fired d c i w)

include s

lemma input : Probe.Gaussian.Input (line d c i) := (s.mission s.idx).packet.toInput

lemma tube {y : Hy (V 4)} (hy : Ev (y ∈ tsupport w.u)) :
    OnTube (line d c i) y := s.pk.tube s.input hy

omit s [Depth] [Bench] [Brief] [Early] [Slow] [TrailTheory] in
lemma near_triangle {x y z : Hy (V 4)}
    (h₁ : dist y x ≺[subp] rad x) (h₂ : dist y z ≺[subp] rad z) :
    dist z x ≺[subp] rad x := by
  ugrow [h₁, h₂, (rad_cmp h₁.strict).2, (rad_cmp h₂.strict).2,
    show Ev (dist z x ≤ dist y z + dist y x ∧ 0 ≤ dist z x) from
      .of_forall ⟨dist_triangle_left .., dist_nonneg⟩]

/-- No nontrivial echo of the packet shows up near the focus.
Use self-clearance through this age (fee is subpower). -/
lemma missed {x : Hy (V 4)} (hx : dist x d.red.x ≺[subp] 1)
    {j : Hy ℤ} (hj : Ev (j ≠ 0)) :
    Ev (dy (j * period) x ∉ tsupport w.u) := by
  let y : Hy (V 4) := dy (j * period) x
  let z : Hy (V 4) := dy (j * period) d.red.x
  let D : Hy BeamPath := line d c i
  refine ev_not.mpr fun hy => ?_
  have t : OnTube D y := s.tube hy
  have h : dist y z ≺[subp] rad z := by
    simp only [y, z, rad_smul, dy, dist_smul₀]
    ugrow [hx, mac_subp, s.rad_x, show Ev (0 < (2 : ℝ) ^ (j * period)) from
      .of_forall (by intro; positivity)]
  have far : Ev (0 ≤ rad z ∧ rad z ≤ cost budget (Flight.rate S) d.red.x (y 0) *
      dist (D.center (y 0)) z) := by
    filter_upwards [t.time, s.flights s.idx, s.routes, s.normal s.idx,
      s.steered s.idx, hj, s.base.period_eq, s.mid] with k g b r n a hj e hm
    obtain ⟨side, seg⟩ := endpoint_segment hm b g.2.le
    have ez : d.redLift j = z := by rw [Kit.redLift, e]
    refine ⟨rad_nonneg _, ?_⟩
    rw [← ez, dist_eq_norm]
    exact ((r _ n a side).2 _ seg).2 j hj
  have fee : cost budget (Flight.rate S) d.red.x (y 0) ≲[subp] 1 :=
    (s.mission s.idx).fee_on t.time
  exact near_triangle h t.close (by ugrow [far, fee])

end Fired

end

/-! ## Separation at overlap -/

/-- Propagate closeness of actual momenta back to the event.
The arc follows normalized momenta; rescale one of them before following. -/
lemma retrodict {β : Budget} {g : Hy Met} {x : Hy (V 4)} {p p' : Hy (V 3)}
    {q ε a b' : Hy ℝ}
    (t : Trail β g x p q) (h' : Ev (Reach g x p' q)) (small : ε ≺[β] 1)
    (pa : Ev (0 < a)) (pb : Ev (0 < b')) (ha : a ≐[β] 1)
    (near : ‖pos g x p' q - pos g x p q‖ ≲[β] ε * radius g x p q)
    (parallel : ‖b' • Flight.mom g x p' q - a • Flight.mom g x p q‖ ≲[β] ε * (radius g x p q)⁻¹) :
    ‖b' • p' - a • p‖ ≲[β] ε * (rad x)⁻¹ := by
  have m : ∀ (u v : Hy (V 3)), Ev
      (‖b' • v - a • u‖ = a * ‖(b'/a) • v - u‖) := fun u v => by
    filter_upwards [pa] with i h
    rw [← norm_smul_of_nonneg h.le, smul_sub, smul_smul, mul_div_cancel₀ _ h.ne']

  have hp : ‖(b'/a) • Flight.mom g x p' q - Flight.mom g x p q‖ ≲[β] ε * (radius g x p q)⁻¹ := by
    ugrow [parallel, ha, m (Flight.mom g x p q) (Flight.mom g x p' q)]
  have k := (t.reverse.follow small near hp (q' := x 0) (by ugrow [])).2
  have s : ‖(b'/a) • p' - p‖ ≲[β] ε * (rad x)⁻¹ := by
    refine Budget.Bound.trans (.of_ev_eq ?_) (k.trans (.of_ev_eq ?_))
    · filter_upwards [pa,pb,t.reach,h'] with i a b g g'
      rw [mom_smul (div_pos b a), g'.mom_back, g.mom_back]
    filter_upwards [t.reach] with i g
    rw [radius, g.pos_back]
  ugrow [m p p', s, ha]

def Packet.θ (w : Packet) : V 4 → ℝ := fun y => (w.φ y).re

variable [Zoom] [Depth] [Bench]

structure Hit (d : Hy Kit) (c : Hy Flash) (i : Hy Index) (w : Hy Packet) (y : Hy (V 4)) : Prop
    extends Fired d c i w where
  hit : Ev (y ∈ tsupport w.u)

variable [Brief] [Early] [Slow] [TrailTheory]
  {d : Hy Kit} {c : Hy Flash} {i j : Hy Index} {w w' : Hy Packet}
  {y z : Hy (V 4)}

namespace Hit

variable (s : Hit d c i w y)
include s

lemma on : OnTube (line d c i) y := s.tube s.hit

omit [Brief] [Early] [Slow] [TrailTheory] in
abbrev D (_s : Hit d c i w y) : Hy BeamPath := line d c i

omit [Brief] [Early] [Slow] [TrailTheory] in
abbrev R : Hy (V 4) := s.D.center (y 0)

lemma phase : Grade 1 1 w.θ y :=
  (s.pk.phase.slow s.on.tube).map Complex.reCLM

lemma diff : Ev (DifferentiableAt ℝ w.θ y) := s.phase.diff s.on.one

lemma radial : rad s.R ≐[subp] rad y := by ugrow [s.on.near_rad.2]

lemma width : dist y s.R ≲[subp] r ^ (0.49995 : ℝ) * rad y := by
  have e : Ev (0 ≤ dist y s.R ∧ dist y s.R < r ^ (0.49995 : ℝ) * rad s.R) :=
    (s.pk.support.and s.hit).mono fun h => ⟨dist_nonneg, (h.1 h.2).2⟩
  ugrow [e, s.radial]

lemma turn :
    ‖fderiv ℝ w.θ y - fderiv ℝ w.θ s.R‖ ≲[subp] r ^ (0.49995 : ℝ) * (rad y)⁻¹ := by
  refine (Grade.segment (A := (rad y)⁻¹) s.on.close.strict ?_).trans
    (by ugrow [s.width, s.radial])
  intro z hz
  have t := s.on.segment hz
  have k := (rad_cmp (x := s.R) (y := z) (by ugrow [s.on.close, seg_dist hz])).2
  exact (((s.pk.phase.slow t.tube).map Complex.reCLM).fderiv t.one).mono
    (by ugrow [k, s.radial])

lemma transport :
    Ev (∀ a : Fin 3, fderiv ℝ w.θ s.R (Pi.single a.succ 1) =
      (s.D.freq • Flight.mom (met d.g) d.red.x s.D.p (y 0)) a) := by
  have t := s.on.segment (.of_forall (left_mem_segment ℝ s.R y))
  have cd := (s.pk.phase.slow t.tube).diff t.one
  filter_upwards [s.pk.phase.ray, s.on.time, cd] with u h t g a
  have h' := (h _ t).2 a.succ
  unfold pd at h'
  unfold Packet.θ
  rw [show (fun y => (w.φ y).re) = Complex.reCLM ∘ w.φ from rfl,
    fderiv_comp _ Complex.reCLM.differentiableAt g, Complex.reCLM.fderiv,
    ContinuousLinearMap.comp_apply, h', Complex.reCLM_apply, Complex.ofReal_re]
  change sp (s.D.covector (y 0)) a = _
  rw [BeamPath.terminal, sp_smul, Flight.terminal, sp_wav]
  rfl

lemma arc : Arc (met d.g) d.red.x s.D.p (y 0) :=
  (s.mission s.idx).arc_on s.on.time

variable (t : Hit d c j w' y)
include t

lemma close : ‖t.R - s.R‖ ≲[subp] r ^ (0.4998 : ℝ) * rad s.R := by
  have e : Ev (‖t.R - s.R‖ ≤ dist y t.R + dist y s.R) :=
    .of_forall (by intro; rw [← dist_eq_norm]; exact dist_triangle_left ..)
  ugrow [e, pitch, s.radial, s.width, t.width]

lemma parallel
    (h : ‖fderiv ℝ w'.θ y - fderiv ℝ w.θ y‖ ≲[subp] r ^ (0.4998 : ℝ) * (rad y)⁻¹) :
    ‖t.D.freq • Flight.mom (met d.g) d.red.x t.D.p (y 0) -
      s.D.freq • Flight.mom (met d.g) d.red.x s.D.p (y 0)‖ ≲[subp]
      r ^ (0.4998 : ℝ) * (rad s.R)⁻¹ := by
  refine Budget.Bound.trans (y := ‖fderiv ℝ w'.θ t.R - fderiv ℝ w.θ s.R‖)
    (.of_le (.of_forall (norm_nonneg _)) ?_) ?_
  · filter_upwards [t.transport, s.transport] with n a b
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    rw [Pi.sub_apply, ← a, ← b, ← _root_.sub_apply]
    simpa only [Pi.norm_single, norm_one, mul_one] using
      (fderiv ℝ w'.θ t.R - fderiv ℝ w.θ s.R).le_opNorm (Pi.single k.succ 1)
  have e : Ev (‖fderiv ℝ w'.θ t.R - fderiv ℝ w.θ s.R‖ ≤
      ‖fderiv ℝ w'.θ y - fderiv ℝ w'.θ t.R‖ + ‖fderiv ℝ w'.θ y - fderiv ℝ w.θ y‖ +
      ‖fderiv ℝ w.θ y - fderiv ℝ w.θ s.R‖) := by
    simp only [← dist_eq_norm]
    exact .of_forall (by intro; rw [dist_comm _ (fderiv ℝ w'.θ t.R)]; exact dist_triangle4 ..)
  ugrow [e, t.turn, s.turn, s.radial, pitch, h]

/-- Nonstationarity: on the support overlap, phase gradients cannot
be too close. Otherwise the two center trajectories, already close
spatially, also have close actual spatial momenta. Following back,
this contradicts launch separation. -/
theorem gradient (hne : Ev (i ≠ j)) :
    r ^ (0.4998 : ℝ) * (rad y)⁻¹ ≲[subp] ‖fderiv ℝ (w.θ - w'.θ) y‖ := by
  by_contra h
  have h' : ‖fderiv ℝ w.θ y - fderiv ℝ w'.θ y‖ ≲[subp] r ^ (0.4998 : ℝ) * (rad y)⁻¹ := by
    ugrow [h, show Ev (‖fderiv ℝ (w.θ - w'.θ) y‖ = ‖fderiv ℝ w.θ y - fderiv ℝ w'.θ y‖)
      from (s.diff.and t.diff).mono fun d => by rw [fderiv_sub d.1 d.2]]
  have close := retrodict (a := t.D.freq) (b' := s.D.freq) t.arc s.arc.reach
    (by ugrow [pitch]) (t.fast t.idx) (s.fast s.idx) t.input.freq (t.close s)
    (t.parallel s h')
  have sep := s.separation s.idx t.idx hne
  change _ ≲[subp] ‖s.D.freq • s.D.p - t.D.freq • t.D.p‖ at sep
  exact pitch.2 (by ugrow [close, sep, s.rad_x, mac_subp, pitch])

end Hit

end Focus
end

/-!
# Picking up the waves and weak-placement focus estimates

At a red site, for one desired wave. Take the lattice average, periodize,
obtain the accurate reading, tiny residual, and boosted X bounds.
-/

section
namespace Focus
open scoped Probe.Gaussian.BJ
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Build SmoothBranching.Rig.Build.Focus

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Rig.Zoom _root_.Filter SmoothBranching.EAlg Branching.Rig.Flight SmoothBranching.Rig.Flight Bench
open Probe.Gaussian _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-! ## The reading on a single lattice wave -/

def offset (r : ℝ) (v : Vertex) (z : V 4) := (v.L * r) • (v.E *ᵥ z)
def site (r : ℝ) (v : Vertex) (z : V 4) := v.x + offset r v z

def tint (c : Flash) (z : V 4) : ℂ := Complex.exp (Complex.I * (ζ c.ξ ⬝ᵥ z))

lemma tint_wave (c : Flash) (z : V 4) :
    (tint c z).re • c.re - (tint c z).im • c.im = c.wave z := by
  rw [tint, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

open Probe.Gaussian renaming realPart → reC

lemma tint_encode {E : Mat 4 4} (h : E.det ≠ 0) (u v : Ten ℝ) (t : ℂ) :
    Pulse.action E *ᵥ reC (t • Polar.encode E u v) =
      t.re • u - t.im • v := by
  rw [show reC (t • Polar.encode E u v) =
    t.re • (Pulse.action E⁻¹ *ᵥ u) - t.im • (Pulse.action E⁻¹ *ᵥ v) from by
      ext i
      simp [Polar.encode, Complex.mul_re],
    mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
    ← Pulse.action_mul, mat_inv_mul h, Pulse.action_one, one_mulVec, one_mulVec]

lemma cd_ζ (ξ : V 3) (h : ξ ≠ 0) : ContDiffAt ℝ 1 ζ ξ := by
  unfold ζ
  rw [contDiffAt_pi]
  intro i
  cases i using Fin.cases
  · exact contDiffAt_rad h
  rename_i i
  simp only [tx, Fin.cons_succ]
  fun_prop

/-- Uniform C-bounds for the exponential at subpower points
in the closed left half-plane. -/
lemma exp_jet {β : Budget} {x : Hy ℂ} (hx : ‖x‖ ≲[β] 1) (he : Ev (x.re ≤ 0)) :
    AllJetAt β 1 Complex.exp x := by
  have c : ‖Complex.exp x‖ ≲[β] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (he.mono fun h => by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr h)
  have g := ((AllJetAt.id hx).sub (.const hx)).comp_left (g := Complex.exp) (A := 1) (by
    simp only [sub_self]
    exact AllJetAt.of_near Complex.contDiff_exp.contDiffAt tendsto_const_nhds)
  simpa only [one_mul, ← Complex.exp_add, sub_add_cancel] using g.mul (.const c)

lemma exp_line {β : Budget} {x y z : Hy ℂ}
    (hx : ‖x‖ ≲[β] 1) (hy : ‖y‖ ≲[β] 1)
    (a : Ev (x.re ≤ 0)) (b : Ev (y.re ≤ 0))
    (h : Ev (z ∈ segment ℝ x y)) :
    AllJetAt β 1 Complex.exp z := by
  apply exp_jet
  · have e : Ev (‖z‖ ≤ max ‖x‖ ‖y‖) := by
      filter_upwards [h] with i h
      rw [← mem_closedBall_zero_iff]
      exact (convex_closedBall ..).segment_subset (by simp) (by simp) h
    have g : Ev (‖z‖ ≤ ‖x‖ + ‖y‖) :=
      e.mono fun h => h.trans (max_le (by simp) (by simp))
    ugrow [hx, hy, g]
  · filter_upwards [a,b,h] with i a b h
    exact (convex_halfSpace_le (Complex.reCLM.isLinear) 0).segment_subset a b h

section
variable [Zoom] [Depth] [Bench] [Brief] [Early] [Slow]
    {d : Hy Kit} {c : Hy Flash} {z : Hy (V 4)}

def hue (ξ : V 3) (y : V 4) : ℂ := Complex.I * (ζ ξ ⬝ᵥ y)

def ink (r : ℝ) (d : Kit) (w : Packet) (y : V 4) : ℂ :=
  Complex.I * w.φ (site r d.red y) / r

namespace Scene

variable (s : Scene d c)

include s

omit [Slow] in
lemma norm_x : ‖d.red.x‖ ≲[subp] 1 := by
  ugrow [mac_subp, s.rad_x, Hop.radial d.red.x]

omit [Slow] in
lemma chart (hz : ‖z‖ ≲[subp] 1) :
    AllJetAt subp r (offset r d.red) z := by
  unfold offset
  bjet [mac_subp, s.len, s.frame, hz]

omit [Slow] in
lemma walk (hz : ‖z‖ ≲[subp] 1) : dist (site r d.red z) d.red.x ≲[subp] r := by
  simpa only [site, dist_eq_norm, add_sub_cancel_left] using (s.chart hz).val

omit [Slow] in
lemma segment_walk (hz : ‖z‖ ≲[subp] 1) {y : Hy (V 4)}
    (hy : Ev (y ∈ segment ℝ (site r d.red z) d.red.x)) :
    dist y d.red.x ≲[subp] r := by
  have hy' : Ev (y ∈ segment ℝ d.red.x (site r d.red z)) :=
    hy.mono fun h => by rw [segment_symm]; exact h
  ugrow [seg_dist hy', s.walk hz]

lemma inside {y : Hy (V 4)} (h : dist y d.red.x ≲[subp] r) :
    Ev (y ∈ X) ∧ rad y ≐[subp] 1 :=
  let q := rad_cmp (x := d.red.x) (y := y) (by ugrow [h, s.rad_x, pitch, mac_subp])
  ⟨q.1, by ugrow [q.2, s.rad_x, mac_subp]⟩

/-- From a cylinder grade estimate to a standard jet estimate,
near the readout point. -/
lemma to_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Hy ℝ} {u : Hy (V 4 → F)} {y : Hy (V 4)}
    (hy : dist y d.red.x ≲[subp] r) (g : Grade 1 A u y) :
    AllJetAt subp A u y := by
  obtain ⟨m,n⟩ := s.inside hy
  refine g.plot (.one m) (w := fun z => z) (.of_forall rfl) ?_
  bjet [n, Hop.radial y]

end Scene

namespace Fired

variable {i : Hy Index} {w : Hy Packet} [TrailTheory]
    (s : Fired d c i w)

include s

lemma launch_near {y : Hy (V 4)} (hy : dist y d.red.x ≲[subp] r) :
    Ev (y ∈ (line d c i).tube (Probe.Gaussian.width r) ∧
       |y 0 - (line d c i).x 0| < Probe.Gaussian.width r) := by
  let D : Hy BeamPath := path d c i
  have m := s.mission s.idx
  have n := (s.inside hy).2
  change dist y D.x ≲[subp] r at hy
  have q : y 0 - D.x 0 ≲[subp] r := by
    ugrow [hy, show Ev (|y 0 - D.x 0| ≤ dist y D.x) from
      .of_forall (by intro; rw [dist_eq_norm]; exact norm_le_pi_norm (y-D.x) 0)]
  have k := ((m.arc_on m.event.right).follow (x' := D.x) (p' := D.p) (q' := y 0)
    pitch.2 ?_ ?_ ?_).1
  · simp only [radius_start, pos_start] at k
    change ‖D.center (y 0) - D.x‖ ≲[subp] r * rad D.x at k
    have e : Ev (dist y (D.center (y 0)) ≤ dist y D.x + ‖D.center (y 0) - D.x‖) :=
      .of_forall (by intro; rw [← dist_eq_norm]; exact dist_triangle_right ..)
    have u := m.near_event (y := y) (by ugrow [hy, pitch])
    unfold Probe.Gaussian.width
    refine ev_and.mpr ⟨ev_and.mpr ⟨u.1, ?_⟩, ?_⟩
    · change Ev (dist y (D.center (y 0)) < _ * rad (D.center (y 0)))
      ugrow [pitch, hy, k, e, u.2, n, m.size, show Ev (0 ≤ rad (D.center (y 0))) from
        .of_forall (rad_nonneg _)]
    change Ev (|y 0 - D.x 0| < _)
    ugrow [pitch, q]
  · simp only [D, sub_self, norm_zero]; ugrow []
  · simp only [D, sub_self, norm_zero]; ugrow []
  · simp only [radius_start]
    ugrow [q, m.size]

variable (hz : ‖z‖ ≲[subp] 1)
include hz

omit [TrailTheory] in
lemma site_jet : AllJetAt subp 1 (site r d.red) z :=
  (AllJetAt.const s.norm_x).add ((s.chart hz).mono pitch.2.bound)

lemma amplitude :
    AllJetAt subp r (fun y => w.A (site r d.red y) - (line d c i).H) z := by
  have k : AllJetAt subp r (fun y => site r d.red y - d.red.x) z := by
    simp only [site, add_sub_cancel_left]
    exact s.chart hz
  have m := k.comp_sub (h := w.A) (s.site_jet hz) (.const s.norm_x) (fun y h => by
    have g := s.segment_walk hz h
    have u := s.pk.amp.slow (s.launch_near g).left
    exact (s.to_jet g u).mono (show _ ≲[subp] 1 by ugrow [(s.inside g).2]))
  simp only [one_mul] at m
  have n : ‖w.A d.red.x - (line d c i).H‖ ≲[subp] r := s.pk.amp.event
  simpa only [sub_add_sub_cancel] using m.add (.const n)

lemma wave_err :
    AllJetAt subp r
      (fun y => w.u (site r d.red y) - wave r w.φ w.A (site r d.red y)) z := by
  have g := s.walk hz
  have u := s.pk.full (s.launch_near g) 1
  simp only [pow_one] at u
  exact (s.site_jet hz).comp_left (s.to_jet g u)

lemma phase :
    AllJetAt subp (r^2)
      (fun y => w.φ (site r d.red y) - ↑r * ↑(ζ (freq c i) ⬝ᵥ y)) z := by
  have k := taylor_all (.const s.norm_x) (s.chart hz) pitch.2.bound (f := w.φ)
    (fun y hy =>
      let e := s.segment_walk hz hy
      s.to_jet e (s.pk.phase.slow (s.launch_near e).left))
  refine k.congr ?_
  filter_upwards [s.pk.phase.ray, s.tangent s.idx, s.input.event, s.pos, s.pair.mem]
    with j g t e l p
  let k : V 4 := d.red.L⁻¹ • ((d.red.E⁻¹)ᵀ *ᵥ ζ (freq c i))
  have h := g _ e.2
  rw [BeamPath.center, pos_start] at h
  change w.φ d.red.x = 0 ∧ ∀ a, pd a w.φ d.red.x =
    (path d c i).covector (d.red.x 0) a at h
  rw [t] at h
  have lnr (u : V 4) : fderiv ℝ w.φ d.red.x u = (k ⬝ᵥ u : ℝ) := by
    rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
    simp [dotProduct, h.2, k]
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [taylor, site, h.1, sub_zero, lnr, offset]
  unfold k
  rw [smul_dotProduct, dotProduct_smul, transpose_mulVec_dot,
    inv_mulVec_mulVec₀ (WaveFrame.det_ne p), smul_smul, inv_mul_cancel_left₀ l.ne',
    smul_eq_mul, Complex.ofReal_mul]

omit [TrailTheory] [Brief] [Slow] in
lemma hue_jet : AllJetAt subp 1 (hue c.ξ) z := by
  have b : ‖ζ c.ξ‖ ≲[mac] 1 :=
    s.center.cost (fun ξ h => (cd_ζ ξ h).continuousAt.norm)
  unfold hue
  bjet [mac_subp, hz, b]

omit s hz [Zoom] [Depth] [Bench] [Brief] [Early] [Slow] [TrailTheory] in
lemma hue_left : Ev ((hue c.ξ z).re ≤ 0) := .of_forall (by simp [hue])

omit [TrailTheory] [Brief] [Slow] in
lemma tint_jet : AllJetAt subp 1 (tint c) z :=
  (s.hue_jet hz).comp_left (exp_jet (s.hue_jet hz).val hue_left)

lemma ink_left : Ev ((ink r d w z).re ≤ 0) := by
  filter_upwards [pitch.1, s.pk.phase.pos, (s.launch_near (s.walk hz)).left] with j r h g
  simp only [ink, Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h _ g)) r.le

lemma hue_error :
    AllJetAt subp (r ^ (0.0002 : ℝ)) (fun y => ink r d w y - hue c.ξ y) z := by
  have k : AllJetAt subp (r ^ (0.0002 : ℝ))
      (fun y => ink r d w y - hue (freq c i) y) z := by
    have m : AllJetAt subp r⁻¹ (fun _ => Complex.I * (r:ℂ)⁻¹) z := by
      apply AllJetAt.const
      simp only [norm_mul, norm_inv, Complex.norm_real, Complex.norm_I]
      ugrow []
    refine ((m.mul (s.phase hz)).mono (by ugrow [pitch])).congr ?_
    filter_upwards [pitch.1] with j g
    exact .of_forall fun y => by
      have e : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.ne'
      dsimp only [ink, hue]
      rw [mul_sub, mul_assoc Complex.I _ ((r:ℂ) * _), inv_mul_cancel_left₀ e]
      rw [div_eq_mul_inv, mul_right_comm]
  have b : AllJetAt subp (r ^ (0.0002 : ℝ)) (fun y => hue (freq c i) y - hue c.ξ y) z := by
    simp only [hue, ← mul_sub, ← Complex.ofReal_sub, ← sub_dotProduct]
    have e := kept_change (s.key s.idx) s.center cd_ζ
    bjet [e, mac_subp, drift c s.idx, hz]
  simpa only [sub_add_sub_cancel] using k.add b

lemma cast_error :
    AllJetAt subp (r ^ (0.0002 : ℝ))
      (fun y => w.u (site r d.red y) - tint c y • (line d c i).H) z := by
  have a := s.amplitude hz
  have a' : AllJetAt subp 1 (fun y => w.A (site r d.red y)) z := by
    simpa only [sub_add_cancel] using
      (a.mono pitch.2.bound).add (.const s.input.pol_size)
  have e := s.hue_error hz
  have f := s.hue_jet hz
  have v : AllJetAt subp 1 (ink r d w) z := by
    simpa only [sub_add_cancel] using (e.mono (by ugrow [pitch])).add f
  have g : AllJetAt subp (r ^ (0.0002 : ℝ))
      (fun y => Complex.exp (ink r d w y) - tint c y) z := by
    simpa only [one_mul, hue, tint] using e.comp_sub v f
      (fun _ => exp_line v.val f.val (s.ink_left hz) hue_left)
  have k := ((g.bilinear (.lsmul ℝ ℂ) a').mono (by ugrow [] : _ ≲[subp] r ^ (0.0002 : ℝ))).add
    (((s.tint_jet hz).bilinear (.lsmul ℝ ℂ) a).mono (by ugrow [pitch]))
  simp only [ContinuousLinearMap.lsmul_apply, sub_smul, smul_sub, sub_add_sub_cancel] at k
  exact (((s.wave_err hz).mono (by ugrow [pitch])).add k).congr
    (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma read :
    AllJetAt subp (r ^ (0.0002 : ℝ))
      (Optic.inFrame r d.red (fun x => reC (w.u x)) - c.wave) z := by
  have h := (s.cast_error hz).map reC
  have k : AllJetAt subp (r ^ (0.0002 : ℝ))
      (fun y => Pulse.action d.red.E *ᵥ reC (w.u (site r d.red y) -
        tint c y • (line d c i).H)) z := by
    simp_rw [Pulse.action_mulVec, pull]
    bjet [h, s.frame, mac_subp, show Ev (‖d.red.Eᵀ‖ = ‖d.red.E‖) from
      .of_forall (by simp)]
  have g : AllJetAt subp (r ^ (0.0002 : ℝ))
      (fun y => (tint c y).re • (proj (freq c i) c.re - c.re) -
          (tint c y).im • (proj (freq c i) c.im - c.im)) z := by
    have a := proj_change s.size.re s.center (s.key s.idx) (s.good.mono Flash.Good.re)
    have b := proj_change s.size.im s.center (s.key s.idx) (s.good.mono Flash.Good.im)
    bjet [a, b, mac_subp, s.tint_jet hz, drift c s.idx]
  refine (k.add g).congr ?_
  filter_upwards [s.pair.mem] with j e
  apply Eventually.of_forall
  intro y
  change Pulse.action d.red.E *ᵥ reC (w.u (site r d.red y)) - c.wave y = _
  dsimp only
  rw [map_sub, mulVec_sub, ← tint_wave]
  have t : (line d c i).H = Polar.encode d.red.E (proj (freq c i) c.re)
      (proj (freq c i) c.im) := rfl
  rw [t, tint_encode (WaveFrame.det_ne e), smul_sub, smul_sub, sub_sub_sub_comm]
  abel

end Fired
end

/-! ## Almost orthogonality -/

lemma scroll_slope (u : V 4 → ℝ) (j : ℤ) (x : V 4) :
    ‖fderiv ℝ (scroll j u) x‖ = (2:ℝ)^j * ‖fderiv ℝ u (dy j x)‖ := by
  change ‖fderiv ℝ (fun x => u (((2:ℝ)^j) • x)) x‖ = _
  rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  rfl

section
variable [Zoom] [Depth]

/-- Coherent fields with this packet's phase and support. -/
structure Kind (w : Hy Packet) (u : Hy CField) : Prop where
  sup : Ev (tsupport u ⊆ tsupport w.u)
  wave {x : Hy (V 4)} : Ev (x ∈ X) → Grade pixel 1 (demod r w.φ u) x

lemma pix_plot (x : Hy (V 4)) :
    AllJetAt subp pixel (fun z => pixel • z - pixel • x) x := by
  have v : ‖pixel • ContinuousLinearMap.id ℝ (V 4)‖ ≲[subp] pixel := by
    simp only [norm_smul]; ugrow []
  intro k
  refine (JetAt.of_hasFDerivAt (k := k) (.const v) ?_ ?_).of_le (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]; ugrow []
  exact .of_forall (.of_forall fun z =>
    (pixel • ContinuousLinearMap.id ℝ (V 4)).hasFDerivAt.sub_const _)

variable [Bench] {d : Hy Kit} {c : Hy Flash}
    {i : Hy Index} {w : Hy Packet} {u : Hy CField}
    {x y : Hy (V 4)} {j : Hy ℤ}

namespace Fired

lemma lit (s : Fired d c i w) (k : Kind w u) (h : Focus.Lit (scroll j u) x) :
    Hit d c i w (dy j x) := by
  refine ⟨s, ?_⟩
  filter_upwards [h.mem, k.sup] with a h sup
  exact sup (tsupport_comp_subset_preimage _ (contDiff_dy (m := 0) j).continuous h)

omit [Depth] [Bench] [Zoom] in
lemma dist_slice {x y : V 4} (C : ℝ → V 4) (j : ℤ) (h : x 0 = y 0) :
    (2:ℝ)^j * dist x y ≤
      dist (dy j x) (C (dy j x 0)) + dist (dy j y) (C (dy j y 0)) := by
  have e : dy j x 0 = dy j y 0 := by simp [dy,h]
  have a := dist_triangle_right (dy j x) (dy j y) (C (dy j y 0))
  rw [e]
  simpa only [dy, dist_smul₀, Real.norm_of_nonneg (show 0 ≤ (2:ℝ)^j by positivity)] using a

variable [Brief] [Early] [Slow] [TrailTheory]

lemma sharp (s : Fired d c i w) (k : Kind w u) (j : Hy ℤ) :
    Sharp (scroll j w.θ) (scroll j u) where
  span {x y} hx hy h := by
    have t := s.lit k hx
    have t' := s.lit k hy
    have a := t.width
    have b := t'.width
    unfold Hit.R Hit.D at a b
    simp only [rad_dy] at a b
    ugrow [a, b, h.mono (dist_slice (line d c i).center j), hx.size, hy.size,
      show Ev (0 ≤ dist x y ∧ 0 < (2:ℝ)^j) from .of_forall ⟨dist_nonneg, by positivity⟩]
  phase {x} h := by
    have t := s.lit k h
    have x' : Ev (x ∈ X) := t.on.mem.mono fun g => (dy_eq_zero j).not.mp g
    refine t.phase.scroll.plot (.one x') (w := id) (.of_forall rfl) ?_
    simp only [id_eq]
    bjet [h.size, Hop.radial x]

  wave {x} h := by
    have t := s.lit k h
    have x' : Ev (pixel • x ∈ X) := t.on.mem.mono fun g => (dy_eq_zero j).not.mp g
    have b := (k.wave t.on.mem).scroll.plot (.rpow x' (by norm_num))
      (w := fun z => pixel • z) (.of_forall rfl) ((pix_plot x).mono (by ugrow [h.size]))
    simpa only [Packet.θ, osc, scroll_apply, demod, wave, Complex.ofReal_neg] using b

end Fired

lemma FiredAll.spray [Brief] [Early] [Slow] [TrailTheory] {w : Hy (Index → Packet)}
    (s : FiredAll d c w) {u : Hy (Index → CField)}
    (k : ∀ i : Hy Index, Ev (i ∈ grid) → Kind (w i) (u i)) (j : Hy ℤ) :
    Spray grid (fun i => scroll j (w i).θ) (fun i => scroll j (u i)) where
  card := grid_count
  packet i hi := (s.each hi).sharp (k i hi) j
  separated i i' hi hi' h x hx hx' := by
    have t := (s.each hi).lit (k i hi) hx
    have t' := (s.each hi').lit (k i' hi') hx'
    have a := t.gradient t' h
    simp only [rad_dy] at a
    simp only [← map_sub, scroll_slope]
    ugrow [a, hx.size, show Ev (0 < (2:ℝ)^j) from .of_forall (by intro; positivity)]

lemma Fired.kind (s : Fired d c i w) : Kind w w.u :=
  ⟨.of_forall id, s.pk.profile⟩

end

/-! ## Wave operator algebra -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radius-squared scaled principal wave operator. -/
def Box (g : Met) (u : V 4 → E) (x : V 4) :=
  WJ.boxJet (g x)⁻¹ (rj2 u x).2

lemma box_linear (g : Met) : Gravity.Linear (E := E) 2 (Box g) where
  add hu hv := by
    funext
    simp [Box, rj2_linear.add hu hv, WJ.boxJet, Finset.sum_add_distrib, smul_add]
  smul c u := by
    funext
    simp [Box, rj2_linear.smul, WJ.boxJet, Finset.smul_sum, smul_comm c]

lemma box_scroll (g : Met) (u : V 4 → E) (j : ℤ) :
    Box (scroll j g) (scroll j u) = scroll j (Box g u) := by
  funext
  simp only [Box, rj2_scroll, scroll_apply]

lemma box_germ (g : Met) {u v : V 4 → E} {x : V 4} (h : u =ᶠ[𝓝 x] v) :
    Box g u =ᶠ[𝓝 x] Box g v :=
  h.eventually_nhds.mono (fun _ e => by rw [Box, Box, rj2_congr e])

lemma box_sup (g : Met) (u : V 4 → E) : tsupport (Box g u) ⊆ tsupport u := by
  intro x
  contrapose
  rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  exact fun h => by simpa only [(box_linear g).zero] using box_germ g h

lemma box_trace (g : Met) (u : V 4 → E) (x : V 4) :
    Box g u x = rad x ^ 2 • Spaces.traceBox g⁻¹ u x := by
  simp [Box, WJ.boxJet, rj2, scaleJet2, WJ.j2, WJ.hess, Spaces.traceBox,
    Finset.smul_sum, smul_comm (rad x ^ 2)]

lemma box_map (g : Met) {u : V 4 → E} (h : IsCd 2 u) (L : E →L[ℝ] F) :
    Box g (fun x => L (u x)) = fun x => L (Box g u x) := by
  funext x
  rw [box_trace, box_trace, map_smul]
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have p (i j : Fin 4) : pd i (pd j (fun x => L (u x))) x = L (pd i (pd j u) x) :=
    pds_clm_comp (l := [i,j]) L (by simpa using h.contDiffAt hx)
  simp only [Spaces.traceBox, p, map_sum, map_smul]

end

lemma Fired.kind_box [Zoom] [Depth] [Bench] [Early] [Slow]
    {d : Hy Kit} {c : Hy Flash} {w : Hy Packet} {i : Hy Index}
    (s : Fired d c i w) :
    Kind w (r • Box (met d.g) w.u) where
  sup := .of_forall (fun h => box_sup _ _ ((tsupport_smul_subset_right (fun _ => r) _) h))
  wave hx := by
    have h : Grade pixel r⁻¹ (demod r w.φ (Box (met d.g) w.u)) _ :=
      s.pk.box_profile hx
    refine ((h.jet.const_smul (c := r) .rfl).mono (by ugrow [pitch])).congr ?_
    exact .of_forall (.of_forall fun _ => by
      simp only [demod, Probe.Gaussian.wave, Pi.smul_apply]; exact smul_comm _ _ _)

/-! ## Average the packets -/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def mix (s : Finset Index) (u : Index → E) :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, u i

lemma mix_apply {α : Type} (s : Finset Index) (u : Index → α → E) (x : α) :
    mix s u x = mix s (fun i => u i x) := by
  simp [mix]

lemma mix_sub {s : Finset Index} (h : (s.card : ℝ) ≠ 0) (u : Index → E) (x : E) :
    mix s (fun i => u i - x) = mix s u - x := by
  simp [mix, Finset.sum_sub_distrib, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h]

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cd_mix {s : Finset Index} {u : Index → V 4 → E} {n : ℕ∞ω}
    (hc : ∀ i ∈ s, IsCd n (u i)) : IsCd n (mix s u) :=
  (IsCd.sum hc).const_smul _

lemma linear_mix {F : Type} [AddCommGroup F] [Module ℝ F]
    {s : Finset Index} {u : Index → V 4 → E} {n : ℕ∞ω}
    {D : (V 4 → E) → F} (h : Gravity.Linear n D) (hc : ∀ i ∈ s, IsCd n (u i)) :
    D (mix s u) = mix s (fun i => D (u i)) := by
  rw [mix, h.smul, linear_sum h hc]
  rfl

lemma sup_mix {s : Finset Index} {u : Index → V 4 → E} {x : V 4}
    (hx : x ∈ tsupport (mix s u)) :
    ∃ i ∈ s, x ∈ tsupport (u i) := by
  contrapose! hx
  simp only [notMem_tsupport_iff_eventuallyEq] at hx ⊢
  filter_upwards [(eventually_all_finset s (p := fun i y => u i y = 0)).mpr hx] with y h
  rw [mix_apply, mix, Finset.sum_eq_zero h, smul_zero]
  rfl

lemma jet_mix {β : Budget} {A : Hy ℝ} {s : Hy (Finset Index)}
    {u : Hy (Index → V 4 → E)} {x : Hy (V 4)}
    (h : ∀ i : Hy Index, Ev (i ∈ s) → AllJetAt β A (u i) x) :
    AllJetAt β A (mix s u) x := by
  intro n
  have t := jet_fsum (A := fun _ => A) (fun i hi => h i hi n)
  simp only [Finset.sum_const, nsmul_eq_mul] at t
  exact (t.const_smul .rfl).mono (by ugrow [])

variable [Zoom] [Depth]

lemma tiny_mix {s : Hy (Finset Index)} {u : Hy (Index → V 4 → E)} {x : Hy (V 4)}
    (h : ∀ i : Hy Index, Ev (i ∈ s) → TinyJet (u i) x) :
    TinyJet (mix s u) x := by
  intro n
  refine (jet_mix (u := fun i z => u i (x + (1 * rad x) • z))
    (fun i hi => h i hi n)).congr ?_
  exact .of_forall (.of_forall fun _ => by simp only [mix_apply])

end

def raw (w : Packet) : Fabric := fun x => reC (w.u x)

lemma raw_cd {n : ℕ∞ω} {w : Packet} (h : IsCd n w.u) :
    IsCd n (raw w) :=
  ⟨by simp [raw, h.at_zero], fun hx => (reC (ι := SymIx)).contDiff.comp_contDiffAt _ (h.contDiffAt hx)⟩

lemma raw_sup (w : Packet) : tsupport (raw w) ⊆ tsupport w.u :=
  tsupport_comp_subset (g := reC) (map_zero _) _

lemma read_mix {s : Finset Index} (hs : (s.card : ℝ) ≠ 0)
    (r : ℝ) (d : Kit) (c : Flash) (u : Index → Fabric) :
    Optic.inFrame r d.red (mix s u) - c.wave =
      mix s (fun i => Optic.inFrame r d.red (u i) - c.wave) := by
  rw [mix_sub hs]
  congr 1
  ext z : 1
  rw [Optic.inFrame, mix_apply, mix_apply]
  simp [mix, mulVec_smul, mulVec_sum, Optic.inFrame]

section

variable [Zoom] [Depth] [Bench]

def stack : Hy ((Index → Packet) → Fabric) :=
  fun w => mix grid (fun i => raw (w i))

namespace FiredAll

variable [Brief] [Early] [Slow] [TrailTheory]
    {d : Hy Kit} {c : Hy Flash} {w : Hy (Index → Packet)}
    {x z : Hy (V 4)}
    (s : FiredAll d c w)
include s

omit [Brief] [Early] [Slow] [TrailTheory] in
lemma member (hx : Ev (x ∈ tsupport (stack w))) :
    ∃ i : Hy Index, Hit d c i (w i) x := by
  obtain ⟨i,h⟩ := ev_exists.mp (hx.mono sup_mix)
  exact ⟨i, s.each h.left, h.right.mono fun h => raw_sup _ h⟩

lemma shelf : Shelf (stack w) := fun _ _ hx =>
  let ⟨_,h⟩ := s.member hx
  h.on.log_bound

lemma fields (n : ℕ) : Ev (∀ i ∈ grid, IsCd n (w i).u) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
    (s.each hi).pk.cd (s.each hi).input n

lemma real (n : ℕ) : Ev (∀ i ∈ grid, IsCd n (raw (w i))) :=
  (s.fields n).mono fun h i hi => raw_cd (h i hi)

lemma cd (n : ℕ) : Ev (IsCd n (stack w)) :=
  (s.real n).mono cd_mix

lemma read (hz : ‖z‖ ≲[subp] 1) :
    AllJetAt subp (r ^ (0.0002 : ℝ))
      (Optic.inFrame r d.red (stack w) - c.wave) z := by
  refine (jet_mix (u := fun i => Optic.inFrame r d.red (raw (w i)) - c.wave)
    (fun i hi => (s.each hi).read hz)).congr ?_
  exact grid_ne.mono fun e => Filter.EventuallyEq.of_eq (read_mix e r d c _)

lemma res (hx : Ev (x ∈ region limit)) :
    TinyJet (gravLin d.g (stack w)) x := by
  refine (tiny_mix (s := grid) (u := fun i => gravLin d.g (raw (w i))) ?_).congr ?_
  · intro i hi
    exact ((s.each hi).pk.residual hx).map reC
  · have h := s.real 2
    norm_num at h
    exact h.mono fun t => Filter.EventuallyEq.of_eq (linear_mix (gravLin_linear d.g) t)

lemma avg {u : Hy (Index → CField)}
    (k : ∀ i : Hy Index, Ev (i ∈ grid) → Kind (w i) (u i)) (j : Hy ℤ) :
    Mass (r ^ (1.499 : ℝ))
      (scroll j (mix grid (fun i x => reC (u i x)))) := by
  have h : Mass (r ^ (1.499 : ℝ)) (mix grid (fun i => scroll j (u i))) :=
    (s.spray k j).average
  refine (h.map reC).congr ?_
  filter_upwards with n x _
  apply Eventually.of_forall
  intro y
  simp [scroll_apply, mix]

lemma mass (j : Hy ℤ) : Mass (r ^ (1.499 : ℝ)) (scroll j (stack w)) :=
  s.avg (fun _ hi => (s.each hi).kind) j

lemma mass_box (j : Hy ℤ) :
    Mass (r ^ (1.499 : ℝ)) (scroll j (r • Box (met d.g) (stack w))) := by
  refine (s.avg (u := fun i => r • Box (met d.g) (w i).u)
    (fun i hi => (s.each hi).kind_box) j).congr ?_
  have h := s.fields 2
  norm_num at h
  filter_upwards [h] with n h x _
  rw [stack, linear_mix (box_linear _) (fun i hi => raw_cd (h i hi))]
  apply Filter.EventuallyEq.of_eq
  congr 1
  rw [mix, mix, smul_comm r, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold raw
  rw [box_map _ (h i hi)]
  ext y : 1
  rw [Pi.smul_apply, Pi.smul_apply, map_smul]

lemma clean (hz : ‖z‖ ≲[subp] 1) :
    Ev (replay period (stack w) =ᶠ[𝓝 (site r d.red z)] stack w) := by
  have d₀ := s.walk hz
  refine s.shelf.clean period_pos (s.inside d₀).1
    (ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_not.mpr fun h => ?_)
  obtain ⟨i,t⟩ := s.member h
  exact ev_not.mp (t.missed (by ugrow [d₀, pitch]) hj) t.hit

end FiredAll
end

/-! ## Echo -/

lemma box_echo {p : ℕ} {s : Finset ℤ} {u : Fabric} {x : V 4} {g : Met}
    (hc : IsCd 2 u) (he : Echo p g)
    (h : replay p u =ᶠ[𝓝 x] ∑ i ∈ s, scroll (i*p) u) :
    Box g (replay p u) =ᶠ[𝓝 x] ∑ i ∈ s, scroll (i*p) (Box g u) := by
  have e := box_germ g h
  rw [linear_sum (box_linear _) (fun i _ => cd_scroll hc (i*p))] at e
  simpa only [← box_scroll, echo_scroll he] using e

open SmoothBranching.Rig.Spaces

variable [Zoom] [Depth]

lemma replay_paired {p : Hy ℕ} {u : Hy Fabric} {g : Hy Met} {A : Hy ℝ}
    (hp : Ev (0 < p)) (hu : Shelf u) (hc : Ev (IsCd 2 u)) (he : Ev (Echo p g))
    (m : ∀ j : Hy ℤ, Mass A (scroll j u))
    (b : ∀ j : Hy ℤ, Mass (A/r) (scroll j (Box g u))) (j : Hy ℤ) :
    Mass A (scroll j (replay p u)) ∧ Mass (A/r) (scroll j (Box g (replay p u))) := by
  obtain ⟨s,k,e⟩ := hu.annulus hp j
  have band {x : V 4} (hx : x ∈ ringSet) : rad x ∈ Set.Icc (1/256) 1 :=
    ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩
  constructor
  · refine (Mass.sum (g := fun i => scroll (j + i*p) u) k (fun i _ => m _)).congr ?_

    filter_upwards [e] with n e x hx
    simp only [scroll_add, ← map_sum]
    exact (e x (band hx)).comp_tendsto ((contDiff_dy (m := 0) j).continuous.tendsto x)
  · refine (Mass.sum (g := fun i => scroll (j + i*p) (Box g u)) k (fun i _ => b _)).congr ?_
    filter_upwards [e,hc,he] with n e hc he x hx
    simp only [scroll_add, ← map_sum]
    exact (box_echo hc he (e x (band hx))).comp_tendsto
      ((contDiff_dy (m := 0) j).continuous.tendsto x)

lemma trace_mass [Early] [Slow] {g : Hy Met} {u : Hy Fabric} {A : Hy ℝ} {j : Hy ℤ}
    (h : Mass A (scroll j (Box g u))) :
    Mass A (traceBox (recenter j g)⁻¹ (recenter j u)) := by
  have p {x : V 4} (hx : x ∈ ringSet) : 0 < rad x :=
    lt_of_lt_of_le (by norm_num) hx.1
  refine (h.weight (fun x => (rad x ^ 2)⁻¹) (fun x hx =>
    ((contDiffAt_rad (rad_pos_iff.mp (p hx))).pow 2).inv
      (pow_ne_zero _ (p hx).ne'))).congr ?_
  filter_upwards with n x hx
  filter_upwards [continuous_rad.continuousAt.eventually
    (lt_mem_nhds (p hx))] with y hy
  change _ = (rad y ^ 2)⁻¹ • scroll j (Box g u) y
  rw [← box_scroll, box_trace, inv_smul_smul₀ (pow_ne_zero _ hy.ne')]
  rfl

variable [Bench]

/-- Focus estimates for a prescribed readout. -/
structure One (d : Hy Kit) (u : Hy Fabric) (showing : Hy Fabric) : Prop where
  echo : Ev (Echo period u)
  cd (n : ℕ) : Ev (IsCd n u)
  norm (n : ℕ) : u ≲g[subp, Spaces.X (met d.g) (tw r n)] r ^ (0.999 : ℝ)
  read {z : Hy (V 4)} : ‖z‖ ≲[subp] 1 →
    AllJetAt subp (r ^ (0.0002 : ℝ)) (Optic.inFrame r d.red u - showing) z
  tiny {x : Hy (V 4)} : Ev (x ∈ region limit) → TinyJet (gravLin d.g u) x

variable {d : Hy Kit}

omit [Zoom] [Depth] [Bench] in
lemma screen_add (r : ℝ) (v : Vertex) (u w : Fabric) :
    Optic.inFrame r v (u+w) = Optic.inFrame r v u + Optic.inFrame r v w := by
  ext z : 1
  simp [Optic.inFrame, mulVec_add]

lemma One.cd_two {u f : Hy Fabric} (h : One d u f) :
    Ev (IsCd 2 u) := by simpa using h.cd 2

lemma One.add {u v f g : Hy Fabric} (h : One d u f) (k : One d v g) :
    One d (u+v) (f+g) where
  echo := (h.echo.and k.echo).mono fun e x => congrArg₂ (·+·) (e.1 x) (e.2 x)
  cd n := ((h.cd n).and (k.cd n)).mono fun e => e.1.add e.2
  norm n := x_ok.add (h.norm n) (k.norm n)
  read hz := ((h.read hz).add (k.read hz)).congr
    (.of_forall (by intro; rw [screen_add, add_sub_add_comm]; exact .rfl))
  tiny hx := ((h.tiny hx).add (k.tiny hx)).congr ((h.cd_two.and k.cd_two).mono fun e =>
    Filter.EventuallyEq.of_eq ((gravLin_linear _).add e.1 e.2))

variable [Brief] [Early] [Slow] [TrailTheory] [PacketAPI] [CylAPI]

lemma Scene.ring {c : Hy Flash} (s : Scene d c) :
    ∃ u : Hy Fabric, One d u c.wave := by
  obtain ⟨w,t⟩ := s.fire
  have a (n : ℕ) := t.shelf.cd period_pos (t.cd n)
  have h : Ev (IsCd 2 (stack w)) := by simpa using t.cd 2
  refine ⟨_, .of_forall (echo_replay _ _), a, ?_, ?_,
    fun hx => t.shelf.residual period_pos h s.base.echo (fun _ => t.res) hx⟩
  · intro n
    have he : Ev (Echo period (met d.g)) :=
      s.base.echo.mono fun e x => congrArg mat (e x)
    have b (j : Hy ℤ) : Mass (r ^ (1.499 : ℝ) / r)
        (scroll j (Box (met d.g) (stack w))) := by
      refine (((t.mass_box j).smul r⁻¹).mono (by ugrow [])).congr ?_
      filter_upwards [pitch.1] with _ p
      rw [map_smul, inv_smul_smul₀ p.ne']
      exact fun _ _ => .rfl
    have m := replay_paired period_pos t.shelf h he t.mass b
    exact ((spaces le_rfl).x_focus (firm s.base).metric n (a _)
      (fun j => (m j).1.l2 _) (fun j => (trace_mass (m j).2).l2 _)).trans (by ugrow [pitch])
  · intro z hz
    refine (t.read hz).congr ?_
    filter_upwards [t.clean hz] with n e
    have hc : Continuous (site r d.red) := by unfold site offset; fun_prop
    filter_upwards [(hc.tendsto z).eventually e] with y g
    simp only [site, offset] at g
    rw [Pi.sub_apply, Pi.sub_apply, Optic.inFrame, g]; rfl

theorem ring (hw : weak = true) (hc : Ev (cap < 1)) (h : Post d) :
    ∃ u : Hy Fabric, One d u (d.flash1.wave + d.flash2.wave) := by
  obtain ⟨s,t⟩ := scene_pair hw hc h
  obtain ⟨_,a⟩ := s.ring
  obtain ⟨_,b⟩ := t.ring
  exact ⟨_, a.add b⟩

end Focus
end

/-!
# Family of focusing fields

At one lot point we have built a field with the desired costs
and readings. The construction at this point was non-canonical.
Instead of requiring continuous choices a priori, we set up
convex finite tests for this field, and use local persistence,
partition of unity and overspill.
-/

section
namespace Focus
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Build SmoothBranching.Rig.Build.Focus

open SmoothBranching.Ultra SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Branching.Rig.Flight SmoothBranching.Rig.Flight Bench SmoothBranching.Rig.Spaces Solve _root_.Filter SmoothBranching.EAlg Probe.Gaussian
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Shortcut

sb_fix_matrix

/-! ## Convex finite tests -/

structure Check {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : V 4 → F) (z : V 4) (R : ℝ) : Prop where
  cd : ContDiffAt ℝ n f z
  bound : jnorm n f z ≤ R

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V 4 → F} {z : V 4} {R S : ℝ} {n : ℕ}

lemma Check.add (h : Check n f z R) (k : Check n g z S) :
    Check n (f+g) z (R+S) :=
  ⟨h.cd.add k.cd, (jnorm_add h.cd k.cd).trans (add_le_add h.bound k.bound)⟩

lemma Check.smul (h : Check n f z R) {c : ℝ} (hc : 0 ≤ c) :
    Check n (c • f) z (c*R) := by
  refine ⟨h.cd.const_smul c, ?_⟩
  rw [jnorm_const_smul _ h.cd, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h.bound hc

lemma Check.convex (h : Check n f z R) (k : Check n g z R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    Check n (a • f + b • g) z R := by
  simpa only [← add_mul, e, one_mul] using (h.smul ha).add (k.smul hb)

lemma Check.bump (h : Check n f z (R/2)) (k : Check n (g-f) z (R/2)) :
    Check n g z R := by simpa using k.add h

end

def imageErr (r : ℝ) (d : Kit) (u : Fabric) : Fabric :=
  Optic.inFrame r d.red u - (d.flash1.wave + d.flash2.wave)

def window (r : ℝ) : Set (V 4) := Metric.closedBall 0 (Real.log r⁻¹)

structure Ticket (p : ℕ) (r α : ℝ) (n : ℕ) (d : Kit) (u : Fabric) : Prop where
  echo : Echo p u
  cd : IsCd 2 u
  fee : Spaces.X (met d.g) (tw r n) u (r ^ (0.997 : ℝ))
  res (x) : x ∈ region α →
    Check n (Optic.Raw 1 (gravLin d.g u) x) 0 (r^n)
  read (z) : z ∈ window r → Check n (imageErr r d u) z (r ^ (0.00005 : ℝ))

lemma screen_smul (r a : ℝ) (v : Vertex) (u : Fabric) :
    Optic.inFrame r v (a • u) = a • Optic.inFrame r v u :=
  funext fun _ => by simp only [Optic.inFrame, Pi.smul_apply, Matrix.mulVec_smul]

lemma Ticket.convex {p : ℕ} {r α : ℝ} {n : ℕ} {d : Kit} {u v : Fabric}
    (h : Ticket p r α n d u) (k : Ticket p r α n d v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    Ticket p r α n d (a • u + b • v) where
  echo x := congrArg₂ (fun y z => a • y + b • z) (h.echo x) (k.echo x)
  cd := (h.cd.const_smul a).add (k.cd.const_smul b)
  fee := by
    simpa only [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, e, one_mul] using
      x_valid.add (x_valid.smul a h.fee) (x_valid.smul b k.fee)
  res x hx := by
    rw [(gravLin_linear _).add (h.cd.const_smul _) (k.cd.const_smul _),
      (gravLin_linear _).smul, (gravLin_linear _).smul]
    exact (h.res x hx).convex (k.res x hx) ha hb e
  read z hz := by
    have c := (h.read z hz).convex (k.read z hz) ha hb e
    unfold imageErr at *
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, e, one_smul] at c
    rwa [screen_add, screen_smul, screen_smul]

/-! ## Persistence lemmas -/

section

variable {n : ℕ} {l : Filter Param} {z : V 4}

lemma screen_tends {v : Param → Vertex} {v₀ : Vertex} {u : Fabric} {r : ℝ}
    (hv : Tendsto v l (𝓝 v₀)) (hu : ContDiffAt ℝ n u (site r v₀ z)) :
    TendsCAt n l (fun s => Optic.inFrame r (v s) u) (Optic.inFrame r v₀ u) z := by
  have e := tendsCAt_const (n := (n : ℕ∞ω)) (x := z)
    ((Vertex.continuous_E.tendsto v₀).comp hv)
  have a := e.post (g := Pulse.action) (Pulse.smooth_action contDiffWithinAt_id)
  have x := tendsCAt_const (n := (n : ℕ∞ω)) (x := z)
    ((Vertex.continuous_x.tendsto v₀).comp hv)
  have s := tendsCAt_const (n := (n : ℕ∞ω)) (x := z)
    (((Vertex.continuous_L.tendsto v₀).comp hv).mul_const r)
  have h := x.add (s.smul ((e.prodMk tendsCAt_id).post
    (g := fun p => p.1 *ᵥ p.2) (contDiffAt_fst.matrix_mulVec contDiffAt_snd)))
  exact (a.prodMk (h.post hu)).post
    (g := fun p => p.1 *ᵥ p.2) (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

lemma wave_tends {c : Param → Flash} {c₀ : Flash} (hc : Tendsto c l (𝓝 c₀)) :
    TendsCAt n l (fun s => (c s).wave) c₀.wave z := by
  have a := Flash.continuous_freq
  have b := (continuous_rad.comp a).tx a.neg
  have k := tendsCAt_const (n := (n : ℕ∞ω)) (x := z) ((b.tendsto c₀).comp hc)
  have p := (k.prodMk tendsCAt_id).post
    (g := fun v => v.1 ⬝ᵥ v.2) (contDiffAt_fst.dotProduct contDiffAt_snd)
  exact ((p.post Real.contDiff_cos.contDiffAt).smul
    (tendsCAt_const ((Flash.continuous_re.tendsto c₀).comp hc))).sub
    ((p.post Real.contDiff_sin.contDiffAt).smul
    (tendsCAt_const ((Flash.continuous_im.tendsto c₀).comp hc)))

variable {a : Lot} {t : Param} {r R : ℝ} {u : Fabric}

lemma read_persists (pos : 0 < R) (ht : t ∈ a.K) (ha : a.Steady 0)
    (cd : IsCd n u)
    (inward : ∀ z ∈ window r, site r (a.d t).red z ∈ Cyl.X)
    (h : ∀ z ∈ window r, Check n (imageErr r (a.d t) u) z (R/2)) :
    ∀ᶠ s in 𝓝[a.K] t, ∀ z ∈ window r, Check n (imageErr r (a.d s) u) z R := by
  have k : IsCompact (window r) := isCompact_closedBall _ _
  refine k.eventually_all fun z hz => ?_
  have g : TendsCAt n (𝓝[a.K] t) (fun s => imageErr r (a.d s) u) (imageErr r (a.d t) u) z :=
    (screen_tends (ha.red t ht) (cd.contDiffAt (inward z hz))).sub
      ((wave_tends (ha.flash1 t ht)).add (wave_tends (ha.flash2 t ht)))
  have lt := (h z hz).bound.trans_lt (half_lt_self pos)
  filter_upwards [g.eventually_contDiffAt le_rfl (by simp),
    (g.tendsto_jnorm le_rfl).eventually (ge_mem_nhds lt)] with x c b using ⟨c,b⟩

lemma res_persists (pos : 0 < R) {f : Param → Fabric} {f₀ : Fabric} {α : ℝ}
    (c : GTends (cdGauge n) f l f₀)
    (h : ∀ x ∈ region α, Check n (Optic.Raw 1 f₀ x) 0 (R/2)) :
    ∀ᶠ s in l, ∀ x ∈ region α, Check n (Optic.Raw 1 (f s) x) 0 R := by
  filter_upwards [c.tendsto _ (half_pos pos)] with s hs x hx
  apply (h x hx).bump
  change Check n (Optic.Raw 1 (f s - f₀) x) 0 _
  constructor
  · have h : ContDiffAt ℝ n (fun y => x + (1 * rad x) • y) 0 := by fun_prop
    refine ContDiffAt.comp _ (g := f s - f₀) ?_ h
    simpa using hs.isCd.contDiffAt hx.1
  · rw [← Optic.cnorm_raw]
    exact hs.bound hx.1

lemma fee_persists (pos : 0 < R) {g : Param → Coeff} {g₀ : Coeff}
    (c : GTends (cdGauge (n+10)) g l g₀)
    (up : Upper (E := Ten ℝ) (fun g => Spaces.X g (tw r n)) g₀ (n+10))
    (m : (cdGauge (n+10)).mem u) (h : Spaces.X g₀ (tw r n) u (R/2)) :
    ∀ᶠ s in l, Spaces.X (g s) (tw r n) u R := by
  obtain ⟨δ,p,e⟩ := up _ m _ h _ (half_pos pos)
  filter_upwards [c.tendsto δ p] with s hs
  simpa using e (g s) u hs (by
    rw [sub_self]
    exact (cdGauge_valid _).mono (cdGauge_valid _).zero p.le)

end

/-! ## Local solutions -/

section

variable [Zoom] [Depth] [Early] [Slow]

lemma window_size {z : Hy (V 4)} (hz : Ev (z ∈ window r)) :
    ‖z‖ ≲[subp] 1 := by
  have h : Ev (‖z‖ ≤ Real.log r⁻¹) := by simpa [window] using hz
  ugrow [h, log_r_tick]

lemma tw_height (n : ℕ) (k : Hy ℝ) (hk : Ev (1 ≤ k)) :
    tw r n k ≲[subp] 1 * k^n := by
  simp only [tw, tau, Real.rpow_natCast, one_mul]
  exact Budget.Bound.pow (by ugrow [pitch, hk]) _

variable [Bench] {a : Hy Lot} {t : Hy Param} {u : Hy Fabric}
  (h : One (a.d t) u ((a.d t).flash1.wave + (a.d t).flash2.wave))

include h

lemma read_half (n : ℕ) :
    Ev (∀ z ∈ window r, Check n (imageErr r (a.d t) u) z (r ^ (0.00005 : ℝ)/2)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have j : JetAt subp n (r ^ (0.0002 : ℝ)) (imageErr r (a.d t) u) z :=
    h.read (window_size hz) n
  have b : Ev (jnorm n (imageErr r (a.d t) u) z ≤ r ^ (0.00005 : ℝ)/2) := by
    ugrow [pitch, j.bound]
  filter_upwards [j.cd,b] with _ d g using ⟨d,g⟩

lemma res_half (n : ℕ) :
    Ev (∀ x ∈ region limit, Check n (Optic.Raw 1 (gravLin (a.d t).g u) x) 0 (r^n/2)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have j : JetAt subp n (r^(n+1)) (Optic.Raw 1 (gravLin (a.d t).g u) x) 0 :=
    h.tiny hx (n+1) n
  simp only [pow_succ] at j
  have p : Ev (0 < r^n) := r_pos.mono fun p => pow_pos p _
  have b : Ev (jnorm n (Optic.Raw 1 (gravLin (a.d t).g u) x) 0 ≤ r^n/2) := by
    ugrow [pitch, j.bound, p]
  filter_upwards [j.cd,b] with _ d g using ⟨d,g⟩

lemma fee_half (n : ℕ) :
    Ev (Spaces.X (met (a.d t).g) (tw r n) u (r ^ (0.997 : ℝ)/2)) := by
  obtain ⟨s,b,k⟩ := h.norm n
  have c : Ev (s ≤ r ^ (0.997 : ℝ)/2) := by ugrow [k,pitch]
  filter_upwards [b,c] with _ b c using x_valid.mono b c

lemma persists [Brief] [CylAPI]
    (ha : Sweep a) (hw : weak = true) (hc : Ev (cap < 1)) (ht : Ev (t ∈ a.K)) (n : ℕ) :
    Ev (∀ᶠ s in 𝓝[a.K] t, Ticket period r limit n (a.d s) u) := by
  have sp := (ha.spot ht).toPost
  have sc := (scene_pair hw hc sp).1
  have inward : Ev (∀ z ∈ window r, site r (a.d t).red z ∈ Cyl.X) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => (sc.inside (sc.walk (window_size hz))).1
  have slick := slick_echo period_pos h.echo h.cd
  have tu : Tune a.K (fun _ => u) :=
    .const slick (h.echo.mono fun e => (loops_field _).mpr e)
  have tg := tune_base ha
  have tm : Tune a.K (fun s => met (a.d s).g) := tg.map mat.contDiff (map_zero _)
  have tr := tg.gravLin (sound_base ha) tu
  have up := (spaces (E := Ten ℝ) le_rfl).x_upper (firm sp).metric (moderate n) n (tw_height n)
  filter_upwards [ht, ha.steady 0, inward, h.cd n, h.cd_two, h.echo, r_pos, read_half h n,
    res_half h n, fee_half h n, slick (n+10), tr.cont n, tm.cont (n+10), up]
    with i ht a₀ i₀ cd d e p a b c m r₀ g up
  filter_upwards [read_persists (Real.rpow_pos_of_pos p _) ht a₀ cd i₀ a,
    res_persists (pow_pos p _) (r₀ t ht) b,
    fee_persists (Real.rpow_pos_of_pos p _) (g t ht) up m c]
    with s a b c using ⟨e,d,c,b,a⟩

end

/-! ## Selection -/

lemma select {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
    (hg : g.Valid) (C : Param → Set E) (hc : ∀ t, Convex ℝ (C t))
    {K : Set Param} (hK : IsClosed K)
    (hl : ∀ t ∈ K, ∃ u, g.mem u ∧ ∀ᶠ s in 𝓝[K] t, u ∈ C s) :
    ∃ f : Param → E, GCont g K f ∧ ∀ s ∈ K, f s ∈ C s := by
  let A (t) := {u : hg.Space | t ∈ K → u.val ∈ C t}
  have cv : ∀ t, Convex ℝ (A t) :=
    fun t _ hx _ hy _ _ a b e ht => hc t (hx ht) (hy ht) a b e
  have loc (t) : ∃ u, ∀ᶠ s in 𝓝 t, u ∈ A s := by
    by_cases ht : t ∈ K
    · obtain ⟨u,m,h⟩ := hl t ht
      exact ⟨⟨u,m⟩, eventually_nhdsWithin_iff.mp h⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds ht] with s hs hs' using (hs hs').elim
  let := TopologicalSpace.metrizableSpaceMetric Param
  obtain ⟨f,h⟩ := exists_continuous_forall_mem_convex_of_local_const cv loc
  exact ⟨fun t => (f t).val, fun t _ => ⟨(f t).property,
    hg.tendsto_iff.mp ((f.continuous.tendsto t).mono_left nhdsWithin_le_nhds)⟩, h⟩

def pool (p : ℕ) (r α : ℝ) (a : Lot) (N : ℕ) (s : Param) : Set Fabric :=
  {u | ∀ n ≤ N, Ticket p r α n (a.d s) u}

def Stage (p : ℕ) (r α : ℝ) (a : Lot) (n : ℕ) (u : Param → Fabric) : Prop :=
  Tracks n a.K u ∧ ∀ s ∈ a.K, Ticket p r α n (a.d s) (u s)

lemma stages {p : ℕ} {r α : ℝ} {a : Lot} {N : ℕ} (hk : IsClosed a.K)
    (loc : ∀ t ∈ a.K, ∃ u, (cdGauge N).mem u ∧
      ∀ᶠ s in 𝓝[a.K] t, u ∈ pool p r α a N s) :
    ∃ u, ∀ n ≤ N, Stage p r α a n u := by
  have cv : ∀ s, Convex ℝ (pool p r α a N s) :=
    fun _ _ h _ k _ _ x y e n l => (h n l).convex (k n l) x y e
  obtain ⟨u,c,h⟩ := select (cdGauge_valid N) _ cv hk loc
  have m : Tracks N a.K u := GCont.tracks c
  exact ⟨u, fun n l => ⟨m.of_le l, fun s hs => h s hs n l⟩⟩

variable [Zoom] [Depth] [Bench] [Brief] [Early] [Slow]

lemma family [TrailTheory] [PacketAPI] [CylAPI]
    {a : Hy Lot} (hw : weak = true) (hc : Ev (cap < 1)) (ha : Sweep a) :
    ∃ u : Hy (Param → Fabric), ∀ n : ℕ, Ev (Stage period r limit a n u) := by
  refine sat (Stage period r limit a) fun N => ?_
  have loc : Ev (∀ t ∈ a.K, ∃ u, (cdGauge N).mem u ∧
      ∀ᶠ s in 𝓝[a.K] t, u ∈ pool period r limit a N s) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨u,h⟩ := ring hw hc (ha.spot ht).toPost
    have m := slick_echo period_pos h.echo h.cd N
    have b : Ev (∀ n ∈ Set.Iic N,
        ∀ᶠ s in 𝓝[a.K] t, Ticket period r limit n (a.d s) u) := by
      unfold Ev
      exact (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => persists h ha hw hc ht n
    filter_upwards [m,b] with _ m b using
      ⟨u,m,(eventually_all_finite (Set.finite_Iic N)).mpr b⟩
  filter_upwards [ha.compact,loc] with _ k l using stages k.isClosed l

/-! ## Returning to asymptotic estimates -/

omit [Depth] [Bench] [Brief] [Early] [Slow] in
lemma of_check {n : ℕ} {f : Hy Fabric} {z : Hy (V 4)} {R : Hy ℝ}
    (h : Ev (Check n f z R)) : JetAt poly n R f z :=
  ⟨h.mono Check.cd, .of_le (.of_forall (jnorm_nonneg ..)) (h.mono Check.bound)⟩

lemma focused {d : Hy Kit} {u : Hy Fabric}
    (h : ∀ n : ℕ, Ev (Ticket period r limit n d u)) : Focused d u where
  echo := (h 0).mono Ticket.echo
  zero := (h 0).mono fun g => g.cd.at_zero
  cost n := ⟨_,(h n).mono Ticket.fee,Budget.Bound.refl _⟩
  tiny j x hx n := by
    apply of_check
    filter_upwards [h (max n j),hx,caps,r_pos,r_lt] with _ k hx c p q
    have a := k.res x (region_mono (by unfold protect limit; linarith [c.2.1]) hx)
    exact ⟨a.cd.of_le (by exact_mod_cast le_max_left n j),
      (jnorm_mono (le_max_left n j)).trans
        (a.bound.trans (pow_le_pow_of_le_one p.le q.le (le_max_right n j)))⟩
  read z hz n := by
    have w : Ev (z ∈ window r) := by
      simp only [window, Metric.mem_closedBall, dist_zero_right]
      ugrow [hz, log_r_tick]
    apply of_check
    filter_upwards [h n,w] with _ k hw using k.read z hw

end Focus
end

public section
section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Build

theorem focusAPI [Flight.TrailTheory] [Probe.Gaussian.PacketAPI] [Spaces.CylAPI] :
    FocusAPI where
  focus hw hc ha := by
    obtain ⟨u,h⟩ := Focus.family hw hc ha
    refine ⟨u,fun n => (h n).mono And.left, fun t ht => Focus.focused fun n => ?_⟩
    filter_upwards [h n,ht] with _ g e using g.2 t e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Build.focusAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
