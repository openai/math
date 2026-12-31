module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Micro.Morse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Charting collisions and adding boundary legs

ADS, "Distinguishing the collisions in one circuit."

We pass between the collision equations and conservation of null
momenta in the flat frame. Tools for completing templates with
nonzero symbol, in particular:

* repairing conservation by adjusting four charges,
* openness at an aim and template permanence properties including
  conjugation and restoration,
* conversion of an open five-leg arrangement with rank and collision
  into a template at the same angle and with direction constraints.

The second part treats attachment of a boundary leg, giving growth
of templates to any length.

The final part supplies our five-leg seed at each angle. This gives
the implementations of the template interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section
section

open Filter
open scoped Matrix Topology

/-! ## Four-charge repair -/

variable {N : ℕ}

abbrev Col := Fin 4 → ℝ

def testLeg (j : Fin 4) : Quire N := .inl j.castSucc

def block4 (p : Quire N → Col) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => p (testLeg j) i

def total (p : Quire N → Col) (r : Quire N → ℝ) : Col :=
  ∑ i, r i • p i

/-- Insert four charges to realize a given total. -/
def split4 (p : Quire N → Col) (v : Col) (i : Quire N) :=
  ∑ j, if i = testLeg j then ((block4 p)⁻¹ *ᵥ v) j else 0

def repair (p : Quire N → Col) (r : Quire N → ℝ) : Quire N → ℝ :=
  r - split4 p (total p r)

variable {p : Quire N → Col} {r : Quire N → ℝ}

lemma total_apply (p : Quire N → Col) (r) (j) :
    total p r j = ∑ i, r i * p i j := by
  simp only [total, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma total_split4 (h : (block4 p).det ≠ 0) (v) : total p (split4 p v) = v := by
  calc
    _ = block4 p *ᵥ ((block4 p)⁻¹ *ᵥ v) := by
      funext k
      simp only [total_apply, split4, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.isUnit, Matrix.one_mulVec]

lemma total_repair (h : (block4 p).det ≠ 0) (r) : total p (repair p r) = 0 := by
  calc
    _ = total p r - total p (split4 p (total p r)) := by
      simp only [total, repair, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr (total_split4 h _).symm

lemma repair_self (h : total p r = 0) : repair p r = r := by
  funext i
  simp [repair, h, split4]

lemma repair_apply {i} (h : ∀ j, i ≠ testLeg j) : repair p r i = r i := by
  simp [repair, split4, h]

variable {α : Type} {l : Filter α}

lemma lim_block4 {P} (hp : Tendsto P l (𝓝 p)) :
    Tendsto (fun x => block4 (P x)) l (𝓝 (block4 p)) :=
  tendsto_mat fun i _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp _) i

lemma lim_repair {P R} (hp : Tendsto P l (𝓝 p)) (hr : Tendsto R l (𝓝 r))
    (h : (block4 p).det ≠ 0) :
    Tendsto (fun x => repair (P x) (R x)) l (𝓝 (repair p r)) := by
  have hc : ContinuousAt Ring.inverse (block4 p).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  have hi := (continuousAt_matrix_inv _ hc).tendsto.comp (lim_block4 hp)
  have ht : Tendsto (fun x => total (P x) (R x)) l (𝓝 (total p r)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hr i).smul (tendsto_pi_nhds.mp hp i)
  have g := ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hi.prodMk_nhds ht)
  unfold repair split4
  refine hr.sub (tendsto_pi_nhds.mpr fun i => tendsto_finsetSum _ fun j _ => ?_)
  split_ifs
  · exact tendsto_pi_nhds.mp g j
  · exact tendsto_const_nhds

/-! ## Momentum conservation -/

variable (m : Model)

def cols (w : Shape ℝ N) (e : Event ℝ N) (i) :=
  m.dome.column e.s (y w i) (e.V i)

def η (s : ℝ) := m.ρ s / m.A s

def flat (s : ℝ) (v : Col) : Col :=
  ![v 0, v 2 + m.D s * v 1, η m s * v 1, v 3]

def flatL (s : ℝ) : Col →ₗ[ℝ] Col where
  toFun := flat m s
  map_add' x y := by
    funext i
    fin_cases i <;> simp [flat] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [flat] <;> ring

lemma omega_eq (w : Shape ℝ N) (e : Event ℝ N) (i) :
    SW.Rosen.omega 1 (Seed.vel m w e i) = m.dome.ham e.s (y w i) (e.V i) := by
  simp [SW.Rosen.omega, EE.half, dotProduct, Fin.sum_univ_two, Seed.vel, Dome.ham,
    Dome.vel, Model.dome, Model.E, y]
  ring

lemma mom_flat (w : Shape ℝ N) (e : Event ℝ N) (r : Quire N → ℝ) :
    Tree.mom (Gen.momenta 1 (Seed.vel m w e) r) Finset.univ =
      flatL m e.s (total (cols m w e) r) := by
  rw [total, map_sum]
  unfold Tree.mom Gen.momenta SW.Rosen.mom
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [omega_eq, map_smul]
  rfl

def Signs (w : Shape ℝ N) := ∀ i, σ w i = 1 ∨ σ w i = -1

def Oval (w : Shape ℝ N) (e : Event ℝ N) :=
  ∀ i, e.V i ^ 2 = m.dome.rad (w i) e.X e.s

variable {m} {w : Shape ℝ N} {e : Event ℝ N}

lemma ModelOK.eta_pos (hm : ModelOK m) (s) : 0 < η m s := div_pos (hm.ρ_pos s) (hm.A_pos s)

lemma ModelOK.flat_bij (hm : ModelOK m) (s) : Function.Bijective (flatL m s) := by
  have h : Function.Injective (flatL m s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (show η m s * v 1 = 0 from
      congrFun hv 2)).resolve_left (hm.eta_pos s).ne'
    funext i
    fin_cases i
    · exact congrFun hv 0
    · exact hv1
    · have g : v 2 + m.D s * v 1 = 0 := congrFun hv 1
      simpa [hv1] using g
    · exact congrFun hv 3
  exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩

lemma ModelOK.full (hm : ModelOK m) (h : (m.dome.minor w e).det ≠ 0) :
    Gen.Full Finset.univ (Seed.vel m w e) := by
  intro v
  obtain ⟨u, rfl⟩ := (hm.flat_bij e.s).surjective v
  refine ⟨split4 (cols m w e) u, ?_⟩
  dsimp only
  rw [mom_flat, total_split4]
  exact h

lemma cost_total (ho : Oval m w e) (hb : w.Balanced) :
    ∑ i, (w i).q * m.dome.cost (w i) e.s (e.V i) = total (cols m w e) (q w) 3 := by
  calc
    _ = total (cols m w e) (q w) 3 + (∑ i, (w i).q) * (e.X^2/2) -
        (∑ i, (w i).q * (w i).y) * (e.X * m.dome.d e.s) := by
      simp only [total_apply, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have g := ho i
      unfold Dome.rad at g
      simp [cols, Dome.column, Dome.ham, Dome.vel, Dome.cost, q, y]
      linear_combination -(w i).q/2 * g
    _ = _ := by rw [hb.charge, hb.pitch]; ring

lemma total_first (m : Model) (w : Shape ℝ N) (e : Event ℝ N) :
    total (cols m w e) (q w) 0 = ∑ i, (w i).q := by
  simp [total_apply, cols, Dome.column, q, -Fintype.sum_sum_type]

lemma total_zero (hb : w.Balanced) (he : m.dome.Hit w e) :
    total (cols m w e) (q w) = 0 := by
  funext i
  fin_cases i
  · exact (total_first ..).trans hb.charge
  · rw [total_apply]
    exact hb.pitch
  · rw [total_apply]
    exact he.radial
  · exact (cost_total he.oval hb).symm.trans he.cost

lemma of_total (hs : Signs w) (ho : Oval m w e) (ht : total (cols m w e) (q w) = 0) :
    w.Balanced ∧ m.dome.Hit w e := by
  have g i := (total_apply ..).symm.trans (congrFun ht i)
  have hb : w.Balanced := ⟨hs, (total_first ..).symm.trans (congrFun ht 0), g 1⟩
  exact ⟨hb, ho, g 2, (cost_total ho hb).trans (congrFun ht 3)⟩

lemma conserve (hb : w.Balanced) (he : m.dome.Hit w e) :
    Tree.mom (Gen.momenta 1 (Seed.vel m w e) (q w)) Finset.univ = 0 := by
  rw [mom_flat, total_zero hb he, map_zero]

lemma ModelOK.of_conserve (hm : ModelOK m) (hs : Signs w) (ho : Oval m w e)
    (hc : Tree.mom (Gen.momenta 1 (Seed.vel m w e) (q w)) Finset.univ = 0) :
    w.Balanced ∧ m.dome.Hit w e := by
  apply of_total hs ho
  apply (hm.flat_bij e.s).injective
  rwa [map_zero, ← mom_flat]

/-! ## Repair for shapes -/

def relabel (w : Shape ℝ N) (r s : Quire N → ℝ) : Shape ℝ N :=
  fun i => ((r i, y w i, s i), action w i)

def correct (m : Model) (w : Shape ℝ N) (e : Event ℝ N) : Shape ℝ N :=
  relabel w (repair (cols m w e) (q w)) (σ w)

lemma correct_hit (h : (m.dome.minor w e).det ≠ 0) (hs : Signs w) (ho : Oval m w e) :
    (correct m w e).Balanced ∧ m.dome.Hit (correct m w e) e :=
  of_total hs ho (total_repair (p := cols m w e) h _)

lemma ModelOK.lim_cols (hm : ModelOK m) {a b}
    (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => cols m (a x) (b x)) l (𝓝 (cols m w e)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact tendsto_const_nhds
  · exact lim_y ha i
  · exact lim_V hb i
  · exact hm.lim_ham ha hb i

lemma ModelOK.lim_correct (hm : ModelOK m) (h : (m.dome.minor w e).det ≠ 0)
    (hw : w.Balanced) (he : m.dome.Hit w e)
    {a b} (ha : Tendsto a l (𝓝 w)) (hb : Tendsto b l (𝓝 e)) :
    Tendsto (fun x => correct m (a x) (b x)) l (𝓝 w) := by
  have hc := lim_repair (hm.lim_cols ha hb) (tendsto_pi_nhds.mpr (lim_q ha)) h
  rw [repair_self (total_zero hw he)] at hc
  exact tendsto_pi_nhds.mpr fun i =>
    ((tendsto_pi_nhds.mp hc i).prodMk_nhds ((lim_y ha i).prodMk_nhds (lim_σ ha i))).prodMk_nhds
      (lim_action ha i)

/-! ## Permanence -/

lemma Signs.local_fixed (hs : Signs w) :
    ∀ᶠ z in 𝓝 w, Signs z → σ z = σ w := by
  have h : ∀ᶠ z in 𝓝 w, ∀ i, σ z i = 1 ∨ σ z i = -1 → σ z i = σ w i := by
    refine eventually_all.mpr fun i => ?_
    rcases hs i with h | h
    · filter_upwards [(lim_σ tendsto_id i).eventually_ne
        (show σ w i ≠ -1 by rw [h]; norm_num)] with z hz hs
      exact (hs.resolve_right hz).trans h.symm
    · filter_upwards [(lim_σ tendsto_id i).eventually_ne
        (show σ w i ≠ 1 by rw [h]; norm_num)] with z hz hs
      exact (hs.resolve_left hz).trans h.symm
  exact h.mono fun _ h hz => funext fun i => h i (hz i)

namespace Aim

theorem open_aim [Gen.Spin] (h : Aim m w e) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 (w, e), z.1.Balanced → m.dome.Hit z.1 z.2 → Aim m z.1 z.2 := by
  have ha := continuous_fst.tendsto (w, e)
  have hb := continuous_snd.tendsto (w, e)
  have hv := (hm.lim_vel ha hb).prodMk_nhds (tendsto_pi_nhds.mpr (lim_q ha))
  have hs : Signs w := h.balanced.spin
  have hl := Gen.Spin.persistent h.regular (s := σ w) h.loud
  filter_upwards [ha.eventually (h.toReady.persist hm), ha.eventually hs.local_fixed,
    (tendsto_det (hm.lim_minor ha hb)).eventually_ne h.minor, hv.eventually hl]
    with z hr hs hd hl hb he
  obtain ⟨r, l⟩ := hl (conserve hb he)
  rw [← hs hb.spin] at l
  exact ⟨hr, hb, he, hd, r, l⟩

theorem persist [Gen.Spin] (h : Aim m w e) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 w, z.Balanced → ∃ f, Aim m z f := by
  obtain ⟨φ, hφ, hg⟩ := h.persist_hit hm h.hit
  filter_upwards [hg, (tendsto_id.prodMk_nhds hφ).eventually (h.open_aim hm)]
    with z hg h hb
  exact ⟨φ z, h hb hg⟩

theorem restore [Gen.Spin] (h : Aim m w e) (hm : ModelOK m) {U} (hU : U ∈ 𝓝 w) :
    ∀ᶠ z in 𝓝 (w, e.s), z.1.Balanced →
      ∃ I f, z.1.setI I ∈ U ∧ Aim m (z.1.setI I) f ∧ f.s = z.2 := by
  have g := h.restore_hit hm h.hit (P := fun a b => a ∈ U ∧ Aim m a b) (by
    filter_upwards [continuousAt_fst hU, h.open_aim hm] with _ hu h hb he
    exact ⟨hu, h hb he⟩)
  simpa only [and_assoc] using g

theorem period (h : Aim m w e) (hm : ModelOK m) {s} (hs : Model.SameAngle s e.s) :
    Aim m w (atAngle e s) := by
  have hv : Seed.vel m w (atAngle e s) = Seed.vel m w e := by
    funext i
    simp only [Seed.vel, atAngle, Event.s, period_eq hm.D_periodic hs,
      period_eq hm.ρ_reg.periodic hs, period_eq hm.A_reg.periodic hs]
  have hd : m.dome.minor w (atAngle e s) = m.dome.minor w e := by
    simp only [Dome.minor, Dome.column, Dome.ham, Dome.vel, Model.dome, atAngle, Event.s,
      period_eq hm.D_periodic hs, period_eq hm.E.periodic hs]
  exact ⟨h.toReady, h.balanced, hm.period_hit h.hit hs,
    hd.symm ▸ h.minor, by rw [hv]; exact h.regular,
    by rw [Seed.symbol, hv]; exact h.loud⟩

end Aim

/-! ### Scaling and conjugation of the symbol -/

private lemma scaled_momenta (v : Quire N → Gen.V2 ℝ) (r : Quire N → ℝ) (c : ℝ) (i) :
    Gen.momenta 1 v (c • r) i = c • Gen.momenta 1 v r i :=
  (smul_smul ..).symm

private lemma scaled_mom (v : Quire N → Gen.V2 ℝ) (r : Quire N → ℝ) (c : ℝ) (I) :
    Tree.mom (Gen.momenta 1 v (c • r)) I = c • Tree.mom (Gen.momenta 1 v r) I := by
  simp only [Tree.mom, scaled_momenta, Finset.smul_sum]

private lemma scaled_regular {v : Quire N → Gen.V2 ℝ} {r : Quire N → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Gen.Regular Finset.univ v r) :
    Gen.Regular Finset.univ v (c • r) := by
  constructor
  · rw [scaled_mom, h.conserve, smul_zero]
  · intro I hi hi' hn
    rw [scaled_mom, Tree.sq, Tree.dot, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero hc (mul_ne_zero hc (h.hard I hi hi' hn))

private lemma pol_symm (v : Gen.V2 ℝ) (i) : (Gen.pol 1 1 v i).IsSymm := by
  unfold Gen.pol SW.pols
  generalize SW.Rosen.co 1 1 v = p
  split <;> ext <;> simp [Matrix.vecMulVec, EE.sym] <;> ring

private lemma circle_symm (v : Gen.V2 ℝ) (s) : (Gen.circle v s).IsSymm :=
  (((pol_symm v 0).map _).add (((pol_symm v 1).map _).smul _)).smul _

private lemma rosen : (SW.Rosen.metric 1 : Tree.M ℂ) =
    !![0, 0, 0, -1;0, 1, 0, 0;0, 0, 1, 0;-1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma tree_metric : EE.IsMetric (SW.Rosen.metric 1 : Tree.M ℂ) := by
  let g : Tree.M ℂ := SW.Rosen.metric 1
  have h : g*g = 1 := by
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, g, rosen, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · exact (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨g, g, h, h⟩, rfl⟩

private def complexMom (v : Quire N → Gen.V2 ℝ) (r : Quire N → ℝ) (i : Quire N) (j : Fin 4) : ℂ :=
  Complex.ofReal (Gen.momenta 1 v r i j)

private lemma scaled_amp [Tree.Theory] {v : Quire N → Gen.V2 ℝ} {r s : Quire N → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Gen.circular v r Finset.univ s ≠ 0) :
    Gen.circular v (c • r) Finset.univ s ≠ 0 := by
  let g : Tree.M ℂ := SW.Rosen.metric 1
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hf : Tree.Frame 1 (c : ℂ) 1 Finset.univ g g (complexMom v r) (complexMom v (c • r)) := by
    refine ⟨one_ne_zero, hn, by simp, tree_metric, by simp, fun i _ => ?_⟩
    rw [Matrix.transpose_one, Matrix.one_mulVec]
    funext j
    simp [complexMom, scaled_momenta]
  let p i := Gen.circle (v i) (s i)
  have he := hf.frameFacts (h := p) (h' := p) (fun _ _ => circle_symm ..) (fun i _ => by simp)
  change Tree.amp g (complexMom v (c • r)) p Finset.univ ≠ 0
  rw [he.amp, div_one]
  exact mul_ne_zero (pow_ne_zero _ hn) h

open scoped ComplexConjugate in
private lemma circle_neg (v : Gen.V2 ℝ) (s) :
    (Gen.circle v s).map conj = Gen.circle v (-s) := by
  ext
  simp [Gen.circle, map_ofNat]

open scoped ComplexConjugate in
private lemma neg_amp [Tree.Theory] {v : Quire N → Gen.V2 ℝ} {r s : Quire N → ℝ}
    (h : Gen.circular v r Finset.univ s ≠ 0) :
    Gen.circular v r Finset.univ (-s) ≠ 0 := by
  let g : Tree.M ℂ := SW.Rosen.metric 1
  let φ : ℂ →+* ℂ := conj
  have hm : Tree.Map φ Finset.univ g g (complexMom v r) (complexMom v r) := by
    constructor
    · rw [← Matrix.ext_iff]
      simp [g, rosen, Fin.forall_fin_succ]
    · intro i _
      funext j
      exact Complex.conj_ofReal _
  have ha : φ (Gen.circular v r Finset.univ s) = Gen.circular v r Finset.univ (-s) :=
    hm.amp (h := fun i => Gen.circle _ (s i)) (h' := fun i => Gen.circle (v i) (-s i))
      (fun i _ => circle_neg _ _)
  rw [← ha]
  exact (map_ne_zero φ).mpr h

private lemma scales_easy {c : ℝ} (hc : c ≠ 0) {z : Shape ℝ N}
    (hq : q z = c • q w) (hy : y z = y w) (ha : action z = action w) :
    Scales 1 c w z :=
  ⟨zero_lt_one, hc, fun i => congrFun hq i,
    by intros; rw [hy, one_mul], by intros; rw [ha, one_pow, one_mul]⟩

theorem Aim.times [Tree.Theory] (h : Aim m w e) {c : ℝ} (hc : c ≠ 0) :
    Aim m (w.times c) e := by
  have hq : q (w.times c) = c • q w := funext fun _ => mul_comm _ _
  have hs := scales_easy hc hq rfl rfl
  refine ⟨hs.ready h.toReady, hs.balanced h.balanced h.balanced.spin,
    hs.hit (stretch_one _) h.hit, h.minor, ?_, ?_⟩
  · rw [hq]; exact scaled_regular hc h.regular
  · change Gen.circular (Seed.vel m w e) (q (w.times c)) Finset.univ (σ w) ≠ 0
    rw [hq]
    exact scaled_amp hc h.loud

theorem Aim.opp [Tree.Theory] (h : Aim m w e) : Aim m w.opp e := by
  have hq : q w.opp = (-1:ℝ) • q w := by rw [neg_one_smul]; rfl
  have hc : (-1:ℝ) ≠ 0 := by norm_num
  have hs := scales_easy hc hq rfl rfl
  refine ⟨hs.ready h.toReady, hs.balanced h.balanced ?_,
    hs.hit (stretch_one _) h.hit, h.minor, ?_, ?_⟩
  · intro i
    change -(w i).spin = 1 ∨ -(w i).spin = -1
    rcases h.balanced.spin i with g|g <;> simp [g]
  · rw [hq]; exact scaled_regular hc h.regular
  · change Gen.circular (Seed.vel m w e) (q w.opp) Finset.univ (-σ w) ≠ 0
    rw [hq]
    exact scaled_amp hc (neg_amp h.loud)

/-! ## Velocity chart

At fixed X, s, the chart sends a flat velocity to direction (y, I).
There is an inverse on the positive branch.
-/

abbrev Dir := ℝ × ℝ
abbrev Vel := Gen.V2 ℝ

variable (m) (X s : ℝ)

def energy (y v : ℝ) := (v^2 + (X - m.d s * y)^2)/2

def square (d : Dir) := 2*d.2 - (X - m.d s * d.1)^2
def plusV (d : Dir) := Real.sqrt (square m X s d)
def plus (d : Dir) : Vel :=
  ![plusV m X s d + m.D s*d.1, η m s*d.1]

def pitch (v : Vel) := v 1 / η m s
def speed (v : Vel) := v 0 - m.D s * pitch m s v
def dir (v : Vel) : Dir := (pitch m s v, energy m X s (pitch m s v) (speed m s v))

lemma cont_square : Continuous (square m X s) := by unfold square; fun_prop
lemma cont_plusV : Continuous (plusV m X s) := (cont_square ..).sqrt
lemma cont_plus : Continuous (plus m X s) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (cont_plusV ..).add (continuous_const.mul continuous_fst)
  · exact continuous_const.mul continuous_fst
lemma cont_speed : Continuous (speed m s) := by unfold speed pitch; fun_prop
lemma cont_dir : Continuous (dir m X s) := by
  unfold dir energy speed pitch
  fun_prop

lemma oval_energy (y v : ℝ) :
    v^2 = square m X s (y, energy m X s y v) := by
  simp only [square, energy]
  ring

lemma speed_pitch_vel (v : Vel) (hm : ModelOK m) :
    ![speed m s v + m.D s * pitch m s v, η m s * pitch m s v] = v := by
  funext i
  fin_cases i
  · exact sub_add_cancel ..
  · exact mul_div_cancel₀ _ (hm.eta_pos s).ne'

variable {m X s}

lemma pitch_plus (hm : ModelOK m) (d : Dir) :
    pitch m s (plus m X s d) = d.1 :=
  mul_div_cancel_left₀ _ (hm.eta_pos s).ne'

lemma speed_plus (hm : ModelOK m) (d : Dir) :
    speed m s (plus m X s d) = plusV m X s d := by
  rw [speed, pitch_plus hm]
  exact add_sub_cancel_right ..

lemma dir_plus (hm : ModelOK m) {d : Dir} (hd : 0 ≤ square m X s d) :
    dir m X s (plus m X s d) = d := by
  rw [dir, speed_plus hm, pitch_plus hm, energy, plusV, Real.sq_sqrt hd]
  refine Prod.ext rfl ?_
  simp only [square]
  ring

lemma plus_dir (hm : ModelOK m) (v : Vel) (hv : 0 ≤ speed m s v) :
    plus m X s (dir m X s v) = v := by
  rw [plus, plusV, dir, ← oval_energy, Real.sqrt_sq hv]
  exact speed_pitch_vel _ _ _ hm

/-- Pull a dense condition on velocities into the direction chart on
the positive branch. -/
lemma plus_dense (hm : ModelOK m) {d} (hd : 0 < square m X s d)
    {U : Set Vel} (hU : Dense U) :
    ∃ᶠ z in 𝓝 d, plus m X s z ∈ U := by
  have g := (cont_dir m X s).tendsto (plus m X s d)
  rw [dir_plus hm hd.le] at g
  have hp : 0 < speed m s (plus m X s d) := by
    rw [speed_plus hm]
    exact Real.sqrt_pos.mpr hd
  apply g.frequently
  exact ((mem_closure_iff_frequently.mp (hU _)).and_eventually
    (((cont_speed m s).tendsto _).eventually (lt_mem_nhds hp))).mono
      (fun v ⟨hv, g⟩ => by rw [plus_dir hm _ (le_of_lt g)]; exact hv)

/-! ## Completing an arrangement at five legs -/

abbrev Dirs (N : ℕ) := Quire N → Dir

private lemma dense_two {i j : Quire N} (h : i ≠ j) :
    Dense {z : Dirs N | (z i).1 ≠ (z j).1} := by
  intro z
  let p (r : ℝ) : Dirs N := fun k => if k = i then (r, (z k).2) else z k
  have hp : Tendsto p (𝓝 (z i).1) (𝓝 z) := by
    unfold p
    refine tendsto_pi_nhds.mpr fun k => ?_
    split_ifs with hk
    · subst k
      exact tendsto_id.prodMk_nhds tendsto_const_nhds
    · exact tendsto_const_nhds
  apply mem_closure_iff_frequently.mpr
  apply hp.frequently
  simpa [p, h.symm] using
    mem_closure_iff_frequently.mp (dense_compl_singleton (z j).1 (z i).1)

lemma fresh_dirs {U : Set Dir} (ho : IsOpen U) (hu : Dense U) (d : Dirs N) :
    ∃ᶠ z in 𝓝 d, (∀ i, z i ∈ U) ∧ Function.Injective (fun i => (z i).1) := by
  have hf : IsOpen (⋂ i, {z : Dirs N | z i ∈ U}) :=
    isOpen_iInter_of_finite fun i => ho.preimage (continuous_apply i)
  have hd : Dense (⋂ i, {z : Dirs N | z i ∈ U}) := dense_iInter_of_isOpen
    (fun i => ho.preimage (continuous_apply i))
    (fun i => hu.preimage (isOpenMap_eval i))
  have ht : Dense (⋂ p : {p : Quire N × Quire N // p.1 ≠ p.2},
      {z : Dirs N | (z p.val.1).1 ≠ (z p.val.2).1}) :=
    dense_iInter_of_isOpen
      (fun _ => isOpen_ne_fun (continuous_apply _).fst (continuous_apply _).fst)
      (fun p => dense_two p.property)
  refine (mem_closure_iff_frequently.mp ((hd.inter_of_isOpen_left ht hf) d)).mono
    fun z ⟨hz, hz'⟩ => ⟨Set.mem_iInter.mp hz, fun i j e => by_contra fun h => ?_⟩
  exact Set.mem_iInter.mp hz' ⟨(i, j), h⟩ e

/-- The arrangement obtained before final perturbations. No
distinct-pitch or symbol condition. Velocity positivity makes the
direction chart especially easy to use. -/
structure Proto (m : Model) (w : Shape ℝ N) (e : Event ℝ N) : Prop extends Run m w where
  ahead : Ahead w
  balanced : w.Balanced
  hit : m.dome.Hit w e
  minor : (m.dome.minor w e).det ≠ 0
  positive (i) : 0 < e.V i

def InDirs (w : Shape ℝ N) (D : Set Dir) := ∀ i, (w i).dir ∈ D

lemma InDirs.persist {D} (h : InDirs w D) (ho : IsOpen D) :
    ∀ᶠ z in 𝓝 w, InDirs z D :=
  eventually_all.mpr fun i => (dir_lim i).eventually (ho.eventually_mem (h i))

lemma Proto.open_proto (h : Proto m w e) (hm : ModelOK m) :
    ∀ᶠ z in 𝓝 (w, e), z.1.Balanced → m.dome.Hit z.1 z.2 → Proto m z.1 z.2 := by
  have ha := continuous_fst.tendsto (w, e)
  have hb := continuous_snd.tendsto (w, e)
  have hp : ∀ᶠ z in 𝓝 (w, e), ∀ i, 0 < z.2.V i :=
    eventually_all.mpr fun i => tendsto_const_nhds.eventually_lt (lim_V hb i) (h.positive i)
  filter_upwards [ha.eventually (h.toRun.persist hm), ha.eventually (ahead_persist h.ahead),
    (tendsto_det (hm.lim_minor ha hb)).eventually_ne h.minor, hp]
    with z hr ha hd hp hb he
  exact ⟨hr, ha, hb, he, hd, hp⟩

lemma Proto.perturb (h : Proto m w e) (hm : ModelOK m) {O D : Set Dir}
    (ho : IsOpen O) (hw : InDirs w O) (hd : IsOpen D) (hd' : Dense D) :
    ∃ (a : Shape ℝ N) (b : Event ℝ N), Proto m a b ∧ b.s = e.s ∧
      Function.Injective (y a) ∧ InDirs a (O ∩ D) := by
  let d i := (w i).dir
  let A (z : Dirs N) : Shape ℝ N := fun i => ((q w i, (z i).1, σ w i), (z i).2)
  let B (z : Dirs N) : Event ℝ N := (e.1, fun i => plusV m e.X e.s (z i))
  have ha : Tendsto A (𝓝 d) (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have ht := (continuous_apply i).tendsto d
    exact (tendsto_const_nhds.prodMk_nhds
      (ht.fst_nhds.prodMk_nhds tendsto_const_nhds)).prodMk_nhds ht.snd_nhds
  have sqd (i) : square m e.X e.s (d i) = e.V i ^ 2 := (h.hit.oval i).symm
  have hb : Tendsto B (𝓝 d) (𝓝 e) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    have hv : plusV m e.X e.s (d i) = e.2 i := by
      rw [plusV, sqd, Real.sqrt_sq (h.positive i).le]
    rw [← hv]
    exact ((cont_plusV ..).tendsto _).comp ((continuous_apply i).tendsto _)
  have hc := hm.lim_correct h.minor h.balanced h.hit ha hb
  have hov : ∀ᶠ z in 𝓝 d, Oval m (A z) (B z) := by
    refine eventually_all.mpr fun i => ?_
    have ht := ((cont_square m e.X e.s).tendsto _).comp ((continuous_apply i).tendsto d)
    filter_upwards [tendsto_const_nhds.eventually_lt ht
      (show 0 < _ by rw [sqd]; exact pow_pos (h.positive i) _)] with z hz
    exact Real.sq_sqrt hz.le
  have g : ∀ᶠ z in 𝓝 d, Proto m (correct m (A z) (B z)) (B z) ∧ InDirs (A z) O := by
    filter_upwards [(hc.prodMk_nhds hb).eventually (h.open_proto hm),
      ha.eventually (hw.persist ho), hov, (tendsto_det (hm.lim_minor ha hb)).eventually_ne h.minor]
      with z hp hd ho hg
    obtain ⟨hb, he⟩ := correct_hit hg h.balanced.spin ho
    exact ⟨hp hb he, hd⟩
  obtain ⟨z, ⟨hz, hi⟩, hp, ho⟩ := ((fresh_dirs hd hd' d).and_eventually g).exists
  exact ⟨_, _, hp, rfl, hi, fun i => ⟨ho i, hz i⟩⟩

lemma oval_coord (hm : ModelOK m) (ho : Oval m w e) (i) :
    dir m e.X e.s (Seed.vel m w e i) = (w i).dir ∧
    speed m e.s (Seed.vel m w e i) = e.V i := by
  have hp : pitch m e.s (Seed.vel m w e i) = y w i :=
    mul_div_cancel_left₀ _ (hm.eta_pos e.s).ne'
  have hs : speed m e.s (Seed.vel m w e i) = e.V i := by
    rw [speed, hp]
    exact add_sub_cancel_right ..
  rw [dir, hp, hs, energy, ho i]
  simp only [Dome.rad, Model.dome, y, Leg.dir, sub_add_cancel]
  simp

/-- Upgrade to an aim when regular conserving perturbations with
nonzero symbol are available. -/
lemma Proto.finish (h : Proto m w e) (hm : ModelOK m) {O : Set Dir}
    (hy : Function.Injective (y w)) (ho : IsOpen O) (hw : InDirs w O)
    (hg : ∃ᶠ z in 𝓝 (Seed.vel m w e, q w), Gen.Regular Finset.univ z.1 z.2 ∧
      ∃ s, (∀ i, s i = 1 ∨ s i = -1) ∧ Gen.circular z.1 z.2 Finset.univ s ≠ 0) :
    ∃ (a : Shape ℝ N) (b : Event ℝ N), Aim m a b ∧ b.s = e.s ∧ Ahead a ∧ InDirs a O := by
  let x := (Seed.vel m w e, q w)
  let D (z : (Quire N → Vel) × (Quire N → ℝ)) i := dir m e.X e.s (z.1 i)
  let A (z : (Quire N → Vel) × (Quire N → ℝ)) : Shape ℝ N := fun i => ((z.2 i, (D z i).1, σ w i), (D z i).2)
  let B (z : (Quire N → Vel) × (Quire N → ℝ)) : Event ℝ N :=
    (e.1, fun i => speed m e.s (z.1 i))
  have ha := continuous_fst.tendsto x
  have a : Tendsto A (𝓝 x) (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have ht : Tendsto (fun z => D z i) (𝓝 x) (𝓝 (w i).dir) := by
      rw [← (oval_coord hm h.hit.oval i).1]
      exact ((cont_dir ..).tendsto _).comp (tendsto_pi_nhds.mp ha i)
    have hq := tendsto_pi_nhds.mp (continuous_snd.tendsto x) i
    exact (hq.prodMk_nhds (ht.fst_nhds.prodMk_nhds tendsto_const_nhds)).prodMk_nhds ht.snd_nhds
  have b : Tendsto B (𝓝 x) (𝓝 e) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    rw [show e.2 i = _ from (oval_coord hm h.hit.oval i).2.symm]
    exact ((cont_speed ..).tendsto _).comp (tendsto_pi_nhds.mp ha i)
  have hr : Ready m w := ⟨h.toRun, ahead_charge h.ahead, hy⟩
  obtain ⟨z, ⟨reg, s, hs, loud⟩, hd, hr', ahead, ho⟩ :=
    (hg.and_eventually (((tendsto_det (hm.lim_minor a b)).eventually_ne h.minor).and
      (a.eventually ((hr.persist hm).and ((ahead_persist h.ahead).and (hw.persist ho)))))).exists
  let t := relabel (A z) z.2 s
  have hc : Scales 1 1 (A z) t := scales_easy one_ne_zero (by rw [one_smul]; rfl) rfl rfl
  have hv : Seed.vel m t (B z) = z.1 :=
    funext fun i => speed_pitch_vel m e.s (z.1 i) hm
  have hov : Oval m t (B z) := fun i =>
    oval_energy m e.X e.s (pitch m e.s (z.1 i)) _
  have reg' : Gen.Regular Finset.univ (Seed.vel m t (B z)) (q t) := by rw [hv]; exact reg
  obtain ⟨bal, hit⟩ := hm.of_conserve (w := t) hs hov reg'.conserve
  refine ⟨t, B z, ⟨hc.ready hr', bal, hit, hd, reg', ?_⟩, rfl, ahead, ho⟩
  rw [Seed.symbol, hv]; exact loud

theorem Proto.five [Gen.Spin] {w : Shape ℝ 0} {e : Event ℝ 0}
    (h : Proto m w e) (hm : ModelOK m) {O D : Set Dir}
    (ho : IsOpen O) (hw : InDirs w O) (hd : IsOpen D) (hd' : Dense D) :
    ∃ (a : Shape ℝ 0) (b : Event ℝ 0), Aim m a b ∧ b.s = e.s ∧ Ahead a ∧ InDirs a (O ∩ D) := by
  obtain ⟨a, b, h, he, hy, hd''⟩ := h.perturb hm ho hw hd hd'
  rw [← he]
  exact h.finish hm hy (ho.inter hd) hd'' ((Gen.Spin.five (by simp [Quire])
    (hm.full h.minor) (conserve h.balanced h.hit)).mono fun _ g => g.2)

/-- If the widths dominate the pitches with a suitable ratio, we
can achieve spaciousness by dilation. -/
theorem Proto.spacious (h : Proto m w e) (R : ℝ)
    (hR : ∀ i, (R * |y w i|)^2 < 2 * action w i) :
    ∃ (z : Shape ℝ N) (f : Event ℝ N), Proto m z f ∧ f.s = e.s ∧
      ∀ i, Spacious R (z i).dir := by
  have g : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i, (R * (x + |y w i|))^2 < 2 * action w i := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    refine eventually_all.mpr fun i => ?_
    exact (((tendsto_id.add tendsto_const_nhds).const_mul _).pow 2).eventually_lt
      tendsto_const_nhds (by simpa using hR i)
  obtain ⟨x, hx, g⟩ := (eventually_mem_nhdsWithin.and g).exists
  change 0 < x at hx
  let k := x⁻¹
  let z : Shape ℝ N := fun i => ((q w i, k*y w i, σ w i), k^2 * action w i)
  have hk : 0 < k := inv_pos.mpr hx
  have hs : Scales k 1 w z :=
    ⟨hk, one_ne_zero, fun _ => (one_mul _).symm, fun _ => rfl, fun _ => rfl⟩
  have hf := stretch k e
  refine ⟨z, dilate k e, ⟨hs.run h.toRun, h.ahead, hs.balanced h.balanced h.balanced.spin,
    hs.hit hf h.hit, hs.minor_ne hf h.minor, fun i => mul_pos hk (h.positive i)⟩, rfl, fun i => ?_⟩
  change (R * (1 + |k*y w i|))^2 < 2 * (k^2 * action w i)
  rw [abs_mul, abs_of_pos hk, ← show k*x = 1 from inv_mul_cancel₀ hx.ne',
    ← mul_add, mul_left_comm R, mul_pow, mul_left_comm 2]
  exact mul_lt_mul_of_pos_left (g i) (pow_pos hk 2)

end

/-!
# Adding a boundary leg

ADS, "Distinguishing the collisions in one circuit"; fitting
interaction vertices together. We show any template may incorporate
a new sufficiently wide and generic leg:

* Add at zero charge. The open conditions survive.
* Soft-leg nonvanishing forces nonvanishing for all nearby
  conserving data with that charge nonzero.
* Consequently, near the enlarged arrangement, the *whole* shape
  may vary, subject only to balance and that charge being nonzero.
* We can also arrange existence while keeping an exact collision
  angle, sign and direction conditions.

Thus one can, for example, make a vertex accept an edge with
independently chosen direction (subject to a wide-open condition),
and the vertex will survive fitting the charges.
-/

section

open Filter
open scoped Matrix Topology

/-! ## The last leg -/

variable {N : ℕ}

/-- The old leg embedding. -/
def emb : Quire N ↪ Quire (N+1) :=
  ⟨Quire.old, by rintro (i|i) (j|j) <;> simp [Quire.old]⟩

lemma emb_ne (i : Quire N) : emb i ≠ Quire.last := by
  cases i <;> simp [emb, Quire.old, Quire.last, Fin.castSucc_ne_last]

lemma emb_pos (i : Quire N) : (emb i).pos = i.pos := by cases i <;> rfl

lemma old_or_last (i : Quire (N+1)) : (∃ j, emb j = i) ∨ i = Quire.last := by
  cases i with
  | inl i => exact .inl ⟨.inl i, rfl⟩
  | inr i =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact .inr rfl
    · exact .inl ⟨.inr k, rfl⟩

lemma emb_lt (i : Quire N) : (emb i).pos < (Quire.last (N := N)).pos := by
  rw [emb_pos]
  cases i <;> simp [Quire.pos, Quire.last]
  omega

def pre (I : Finset (Quire (N+1))) := I.preimage emb emb.injective.injOn

lemma count_pre (I : Finset (Quire (N+1))) : Quire.count (pre I) = Quire.count I := by
  simp [Quire.count, pre, emb, Quire.old]

lemma map_pre (I : Finset (Quire (N+1))) :
    (pre I).map emb = I.erase Quire.last := by
  ext i
  simp only [Finset.mem_map, pre, Finset.mem_preimage, Finset.mem_erase]
  constructor
  · rintro ⟨j, h, rfl⟩
    exact ⟨emb_ne _, h⟩
  · rintro ⟨hi, g⟩
    obtain ⟨j, rfl⟩ := (old_or_last i).resolve_right hi
    exact ⟨j, g, rfl⟩

lemma card_pre {I : Finset (Quire (N+1))} {k} (h : k+1 ≤ I.card) :
    k ≤ (pre I).card := by
  rw [← Finset.card_map (f := emb), map_pre]
  by_cases hi : Quire.last ∈ I
  · rw [Finset.card_erase_of_mem hi]; omega
  rw [Finset.erase_eq_of_notMem hi]; omega

variable {α : Type}

lemma sum_pre [AddCommMonoid α] (f : Quire (N+1) → α) (h : f Quire.last = 0) (I) :
    ∑ i ∈ I, f i = ∑ i ∈ pre I, f (emb i) := by
  rw [← Finset.sum_map, map_pre]
  by_cases hi : Quire.last ∈ I
  · simpa [h] using (I.sum_erase_add f hi).symm
  rw [Finset.erase_eq_of_notMem hi]

lemma sum_old [AddCommMonoid α] (f : Quire (N+1) → α) (h : f Quire.last = 0) :
    ∑ i, f i = ∑ i, f (emb i) := by rw [sum_pre _ h]; simp [pre]

def snoc (f : Quire N → α) (x : α) : Quire (N+1) → α
  | .inl i => f (.inl i)
  | .inr i => Fin.lastCases x (fun j => f (.inr j)) i

lemma snoc_old (f : Quire N → α) (x) (i) : snoc f x (emb i) = f i := by
  cases i <;> simp [snoc, emb, Quire.old]

lemma snoc_last (f : Quire N → α) (x) : snoc f x Quire.last = x := by
  simp [snoc, Quire.last]

lemma lim_snoc {β : Type} [TopologicalSpace β] {l : Filter α} {g : α → Quire (N+1) → β}
    {f : Quire N → β} {x}
    (ho : Tendsto (fun z => g z ∘ Quire.old) l (𝓝 f))
    (hx : Tendsto (fun z => g z Quire.last) l (𝓝 x)) :
    Tendsto g l (𝓝 (snoc f x)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  rcases old_or_last i with ⟨j, rfl⟩|rfl
  · rw [snoc_old]; exact tendsto_pi_nhds.mp ho j
  rw [snoc_last]; exact hx

/-! ## Preserving the generation conditions -/

def oldEvent (e : Event ℝ (N+1)) : Event ℝ N := (e.1, e.V ∘ emb)

variable {m : Model} {w : Shape ℝ N} {e : Event ℝ N}
    {z : Shape ℝ (N+1)} {f : Event ℝ (N+1)}

def oldShape (z : Shape ℝ (N+1)) : Shape ℝ N := z ∘ emb

lemma hit_old (hq : (z Quire.last).q = 0) :
    m.dome.Hit z f ↔ m.dome.Hit (oldShape z) (oldEvent f) ∧
      (f.V Quire.last)^2 = m.dome.rad (z Quire.last) f.X f.s := by
  constructor
  · rintro ⟨ho, r, c⟩
    rw [sum_old _ (by rw [hq, zero_mul])] at r c
    exact ⟨⟨fun i => ho (emb i), r, c⟩, ho _⟩
  · rintro ⟨h, g⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rcases old_or_last i with ⟨j, rfl⟩|rfl
      · exact h.oval j
      exact g
    · rw [sum_old _ (by rw [hq, zero_mul])]; exact h.radial
    · rw [sum_old _ (by rw [hq, zero_mul])]; exact h.cost

lemma mass_pre (hq : (z Quire.last).q = 0) (I) :
    m.dome.mass z f I = m.dome.mass (oldShape z) (oldEvent f) (pre I) := by
  unfold Dome.mass
  rw [sum_pre, sum_pre (fun i => (z i).q * (z i).y), sum_pre _ hq,
    sum_pre (fun i => (z i).q * m.dome.ham _ _ _)]
  · rfl
  all_goals rw [hq, zero_mul]

lemma last_rad (hm : ModelOK m) (hs : Static m z)
    (hf : m.dome.Hit (oldShape z) e) :
    0 < m.dome.rad (z Quire.last) e.X e.s :=
  (sq_nonneg _).trans_lt (hs.width_sep hm (emb_lt (.inl 0)) (hf.oval _))

lemma clean_last (hm : ModelOK m) (hs : Static m z)
    (hw : Ready m (oldShape z)) (hq : q z Quire.last = 0) (hf : m.dome.Hit z f) :
    Clean m z f := by
  obtain ⟨he, ov⟩ := (hit_old hq).mp hf
  have ce := hw.clean he
  refine ⟨fun i => ?_, ?_, ce.rank, fun I hi hi' => ?_⟩
  · rcases old_or_last i with ⟨j, rfl⟩|rfl
    · exact ce.off j
    have hp : 0 < (f.V Quire.last)^2 := ov.symm ▸ last_rad hm hs he
    exact (sq_pos_iff.mp hp)
  · unfold L FlowJet.L
    unfold q at hq
    rw [sum_old _ (by rw [hq, zero_smul])]
    exact ce.det
  · rw [sum_pre _ (by rw [hq, zero_mul])]
    exact hw.radial_ne he (I := pre I) (by rwa [count_pre]) (Finset.card_pos.mp (card_pre hi'))

lemma run_last (hm : ModelOK m) (hs : Static m z)
    (hw : Ready m (oldShape z)) (hq : q z Quire.last = 0)
    (ha : 0 < action z Quire.last) :
    Run m z where
  toStatic := hs
  pos i := by
    rcases old_or_last i with ⟨j, rfl⟩|rfl
    · exact hw.pos j
    exact ha
  rank := hw.rank
  second := by rw [sum_old _ (by rw [hq, zero_mul])]; exact hw.second
  sum I hi hi' := by
    rw [sum_pre _ hq]
    exact hw.charge_ne (I := pre I) (by rwa [count_pre]) (Finset.card_pos.mp (card_pre hi'))
  hard I hi hi' f hf := by
    rw [mass_pre hq]
    exact hw.mass_ne hm (by rwa [count_pre]) (card_pre hi') ⟨hf.1, fun i => hf.2 (emb i)⟩
  clean := clean_last hm hs hw hq

structure Wide (m : Model) (w : Shape ℝ N) (d : Dir) : Prop where
  pos : 0 < d.2
  gap (i) : W w i + M m * |y w i - d.1| < Real.sqrt (2*d.2)

lemma wide_threshold (hm : ModelOK m) (w : Shape ℝ N) :
    ∃ R > 0, ∀ d, Spacious R d → Wide m w d := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => W w i + M m * |y w i|)).bddAbove
  let R := max (max 1 B) (M m)
  have hr : 0 < R := lt_of_lt_of_le (lt_max_of_lt_left zero_lt_one) (le_max_left ..)
  refine ⟨R, hr, fun d hd => ⟨?_, fun i => ?_⟩⟩
  · exact pos_of_mul_pos_right ((sq_nonneg _).trans_lt hd) (by norm_num)
  calc
    _ ≤ W w i + M m * (|y w i| + |d.1|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_sub ..) hm.M_nonneg)
    _ ≤ R * (1 + |d.1|) := by
      rw [mul_add, mul_add, mul_one, ← add_assoc]
      exact add_le_add ((hB (Set.mem_range_self i)).trans (le_max_of_le_left (le_max_right ..)))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
    _ < _ := Real.lt_sqrt_of_sq_lt hd

lemma static_last (hs : Static m (oldShape z))
    (hw : Wide m (oldShape z) (z Quire.last).dir) : Static m z := by
  refine ⟨?_, hs.grow⟩
  intro i j hij
  rcases old_or_last i with ⟨i, rfl⟩|rfl <;> rcases old_or_last j with ⟨j, rfl⟩|rfl
  · rw [emb_pos, emb_pos] at hij
    exact hs.gap hij
  · exact hw.gap i
  · exact ((emb_lt j).not_gt hij).elim
  · exact (lt_irrefl _ hij).elim

lemma pitch_last (hp : Function.Injective (y (oldShape z)))
    (hl : ∀ i, y z Quire.last ≠ y (oldShape z) i) : Function.Injective (y z) := by
  intro i j he
  rcases old_or_last i with ⟨i, rfl⟩|rfl <;> rcases old_or_last j with ⟨j, rfl⟩|rfl
  · exact congrArg _ (hp (a₁ := i) (a₂ := j) he)
  · exact (hl i he.symm).elim
  · exact (hl j he).elim
  · rfl

def attach (w : Shape ℝ N) (d : Dir) (b r : ℝ) : Shape ℝ (N+1) :=
  snoc w ((r, d.1, b), d.2)

def extendEvent (m : Model) (e : Event ℝ N) (d : Dir) : Event ℝ (N+1) :=
  (e.1, snoc e.V (plusV m e.X e.s d))

variable {d : Dir} {b r : ℝ}

lemma old_attach : oldShape (attach w d b r) = w := funext fun _ => snoc_old ..
lemma last_attach : attach w d b r Quire.last = ((r, d.1, b), d.2) := snoc_last ..
lemma q_attach : q (attach w d b r) Quire.last = r := congrArg Leg.q last_attach
lemma old_extend : oldEvent (extendEvent m e d) = e := Prod.ext rfl (funext fun _ => snoc_old ..)
lemma last_extend : (extendEvent m e d).V Quire.last = plusV m e.X e.s d := snoc_last ..

lemma minor_attach : m.dome.minor (attach w d b r) (extendEvent m e d) =
    m.dome.minor w e := rfl

lemma signs_attach (hs : Signs w) (hb : b = 1 ∨ b = -1) : Signs (attach w d b r) := by
  intro i
  unfold σ
  rcases old_or_last i with ⟨j, rfl⟩|rfl
  · rw [attach, snoc_old]; exact hs j
  · rw [last_attach]; exact hb

lemma balanced_attach (hs : w.Balanced) (hb : b = 1 ∨ b = -1) :
    (attach w d b 0).Balanced := by
  refine ⟨signs_attach hs.spin hb, ?_, ?_⟩
  · rw [sum_old _ q_attach]; simpa only [q, attach, snoc_old] using hs.charge
  · rw [sum_old _ (by rw [last_attach]; exact zero_mul _)]
    simpa only [attach, snoc_old] using hs.pitch

lemma static_attach (h : Static m w) (hd : Wide m w d) : Static m (attach w d b r) :=
  static_last (by rwa [old_attach]) (by rw [old_attach, last_attach]; exact hd)

lemma run_attach (hm : ModelOK m) (h : Ready m w) (hd : Wide m w d) :
    Run m (attach w d b 0) :=
  run_last hm (static_attach h.toStatic hd) (by rwa [old_attach]) q_attach
    (by rw [action, last_attach]; exact hd.pos)

lemma wide_square (hm : ModelOK m) (h : Aim m w e) (hd : Wide m w d) :
    0 < square m e.X e.s d := by
  have g := last_rad hm (static_attach h.toStatic hd (b := 1) (r := 0)) (e := e)
    (by rw [old_attach]; exact h.hit)
  rw [last_attach] at g
  exact g

lemma oval_attach (hm : ModelOK m) (h : Aim m w e) (hd : Wide m w d) :
    Oval m (attach w d b r) (extendEvent m e d) := by
  intro i
  rcases old_or_last i with ⟨j, rfl⟩|rfl
  · simp only [attach, extendEvent, Event.V, snoc_old]
    exact h.hit.oval j
  · rw [last_attach, last_extend]
    exact Real.sq_sqrt (wide_square hm h hd).le

lemma hit_attach (hm : ModelOK m) (h : Aim m w e) (hd : Wide m w d) :
    m.dome.Hit (attach w d b 0) (extendEvent m e d) :=
  (hit_old q_attach).mpr ⟨by rw [old_attach, old_extend]; exact h.hit, oval_attach hm h hd _⟩

/-! ## Soft nonvanishing -/

def inherited : Finset (Quire (N+1)) := Finset.univ.map emb

lemma last_not : Quire.last (N := N) ∉ inherited := by simp [inherited, emb_ne]
lemma insert_inherited : insert Quire.last (inherited (N := N)) = Finset.univ := by
  ext i
  simpa [inherited] using (old_or_last i).symm

lemma regular_inherited {t : Quire (N+1) → Vel} {p : Quire (N+1) → ℝ}
    (h : Gen.Regular Finset.univ (t ∘ emb) (p ∘ emb)) :
    Gen.Regular inherited t p := by
  constructor
  · rw [Tree.mom, inherited, Finset.sum_map]
    exact h.conserve
  · intro I hi hi' hn
    have he : (pre I).map emb = I := by
      rw [map_pre, Finset.erase_eq_of_notMem (fun h => last_not (hi h))]
    have hc : (pre I).card = I.card := by rw [← Finset.card_map (f := emb), he]
    have ch : pre I ∈ Tree.channel Finset.univ :=
      ⟨Finset.subset_univ _, by simpa [hc, inherited] using hi'.2⟩
    rw [← he, Tree.mom, Finset.sum_map]
    exact h.hard (pre I) (Finset.subset_univ _) ch (by rwa [hc])

lemma amp_inherited [Tree.Theory] (t : Quire (N+1) → Vel) (p s : Quire (N+1) → ℝ) :
    Gen.circular t p inherited s =
      Gen.circular (t ∘ emb) (p ∘ emb) Finset.univ (s ∘ emb) :=
  (Tree.treeFacts ..).embed_amp emb (fun _ _ => rfl) (fun _ _ => rfl)

lemma vel_emb (j) :
    Seed.vel m (attach w d b r) (extendEvent m e d) (emb j) = Seed.vel m w e j := by
  simp [Seed.vel, attach, extendEvent, Event.s, Event.V, snoc_old]

lemma vel_last :
    Seed.vel m (attach w d b r) (extendEvent m e d) Quire.last = plus m e.X e.s d := by
  rw [Seed.vel, last_extend, last_attach]
  rfl

lemma soft_velocity [Tree.Theory] [Gen.Spin] (h : Aim m w e) :
    ∃ U : Set Vel, IsOpen U ∧ Dense U ∧
      ∀ d, plus m e.X e.s d ∈ U → ∀ b, b = 1 ∨ b = -1 →
      let z := attach w d b 0
      ∀ᶠ p in 𝓝 (Seed.vel m z (extendEvent m e d), q z),
        Tree.mom (Gen.momenta 1 p.1 p.2) Finset.univ = 0 → p.2 Quire.last ≠ 0 →
        Gen.Regular Finset.univ p.1 p.2 ∧ Gen.circular p.1 p.2 Finset.univ (σ z) ≠ 0 := by
  let t := snoc (Seed.vel m w e) 0
  let r := snoc (q w) 0
  have te : t ∘ emb = Seed.vel m w e := funext fun _ => snoc_old ..
  have re : r ∘ emb = q w := funext fun _ => snoc_old ..
  have hr : Gen.Regular inherited t r :=
    regular_inherited (by rw [te, re]; exact h.regular)
  obtain ⟨U, ho, hd, g⟩ := Gen.Spin.soft (by simp [inherited, Quire]; omega) last_not hr
  refine ⟨U, ho, hd, fun d hu b hb => ?_⟩
  intro z
  have se : σ z ∘ emb = σ w := by
    funext i
    simp [σ, z, attach, snoc_old]
  specialize g _ hu (σ z) (signs_attach h.balanced.spin hb _)
    (by rw [amp_inherited, te, re, se]; exact h.loud)
  have tu : Function.update t Quire.last (plus m e.X e.s d) =
      Seed.vel m z (extendEvent m e d) := by
    funext i
    rcases old_or_last i with ⟨j, rfl⟩|rfl
    · rw [Function.update_of_ne (emb_ne _), vel_emb]
      exact congrFun te j
    · rw [Function.update_self, vel_last]
  have ru : Function.update r Quire.last 0 = q z := by
    funext i
    rcases old_or_last i with ⟨j, rfl⟩|rfl
    · rw [Function.update_of_ne (emb_ne _)]
      simp only [z, q, attach, snoc_old]
      exact congrFun re j
    · rw [Function.update_self, q_attach]
  rwa [tu, ru, insert_inherited] at g

/-- Stability even though strict readiness and nonzero amplitude
are only required on the punctured set. -/
def Stable (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (d : Dir) : Prop :=
  ∀ b, b = 1 ∨ b = -1 →
    ∀ᶠ p in 𝓝 (attach w d b 0, extendEvent m e d),
      p.1.Balanced → m.dome.Hit p.1 p.2 → q p.1 Quire.last ≠ 0 →
      Aim m p.1 p.2

lemma soft_stable [Tree.Theory] [Gen.Spin] (hm : ModelOK m) (h : Aim m w e) :
    ∃ D : Set Dir, IsOpen D ∧ Dense D ∧
      ∀ d ∈ D, Wide m w d → Stable m w e d := by
  obtain ⟨U, ou, du, g⟩ := soft_velocity h
  let S := {d | 0 < square m e.X e.s d}
  let V := plus m e.X e.s ⁻¹' U ∪ (closure S)ᶜ
  have ov : IsOpen V := (ou.preimage (cont_plus ..)).union isClosed_closure.isOpen_compl
  have dv : Dense V := by
    have hs : S ⊆ closure V := fun d hd => mem_closure_iff_frequently.mpr
      ((plus_dense hm hd du).mono (fun _ g => Or.inl g))
    intro d
    by_cases hd : d ∈ closure S
    · exact closure_minimal hs isClosed_closure hd
    · exact subset_closure (Or.inr hd : d ∈ V)
  let P : Set Dir := ⋂ i, Prod.fst ⁻¹' ({y w i}ᶜ)
  have op : IsOpen P := isOpen_iInter_of_finite fun i =>
    isClosed_singleton.isOpen_compl.preimage continuous_fst
  have dp : Dense P := dense_iInter_of_isOpen
    (fun i => isClosed_singleton.isOpen_compl.preimage continuous_fst)
    (fun i => (dense_compl_singleton _).preimage isOpenMap_fst)
  refine ⟨V ∩ P, ov.inter op, dv.inter_of_isOpen_left dp ov, ?_⟩
  rintro d ⟨hd, hp⟩ hw b hb
  specialize g d (hd.resolve_right (fun hn => hn (subset_closure (wide_square hm h hw)))) b hb
  let z := attach w d b 0
  let f := extendEvent m e d
  have ha := continuous_fst.tendsto (z, f)
  have hf := continuous_snd.tendsto (z, f)
  have tv := (hm.lim_vel ha hf).prodMk_nhds (tendsto_pi_nhds.mpr (lim_q ha))
  have hi : Function.Injective (y z) :=
    pitch_last (by rw [old_attach]; exact h.pitch)
      (fun i => by unfold z; rw [old_attach, y, last_attach]; exact Set.mem_iInter.mp hp i)
  have hr : Run m z := run_attach hm h.toReady hw
  have hm' : (m.dome.minor z f).det ≠ 0 := by rw [minor_attach]; exact h.minor
  have hs : Signs z := signs_attach h.balanced.spin hb
  have hq : ∀ᶠ p in 𝓝 (z, f), ∀ i, q p.1 (emb i) ≠ 0 :=
    eventually_all.mpr fun i => (lim_q ha (emb i)).eventually_ne
      (show q z (emb i) ≠ 0 by rw [q, show z _ = _ from snoc_old ..]; exact h.charge _)
  filter_upwards [tv.eventually g, ha.eventually (pitch_persist hi),
    ha.eventually (hr.persist hm), (tendsto_det (hm.lim_minor ha hf)).eventually_ne hm',
    ha.eventually hs.local_fixed, hq]
    with p g hi hr hd hs hq bal hit hn
  obtain ⟨reg, loud⟩ := g (conserve bal hit) hn
  change Gen.circular (Seed.vel m p.1 p.2) (q p.1) Finset.univ (σ z) ≠ 0 at loud
  rw [← hs bal.spin] at loud
  refine ⟨⟨hr, fun i => ?_, hi⟩, bal, hit, hd, reg, loud⟩
  rcases old_or_last i with ⟨j, rfl⟩|rfl
  · exact hq j
  exact hn

/-! ## Adding any generic sufficiently wide, sufficiently light leg -/

lemma attach_self (z : Shape ℝ (N+1)) :
    attach (oldShape z) (z Quire.last).dir (σ z Quire.last) (q z Quire.last) = z := by
  funext i
  rcases old_or_last i with ⟨j, rfl⟩|rfl
  · rw [attach, snoc_old]; rfl
  · rw [last_attach]; rfl

lemma lim_attach {l : Filter α} {a : α → Shape ℝ N} {u : α → Dir} {c p : α → ℝ}
    (ha : Tendsto a l (𝓝 w)) (hu : Tendsto u l (𝓝 d))
    (hc : Tendsto c l (𝓝 b)) (hp : Tendsto p l (𝓝 r)) :
    Tendsto (fun x => attach (a x) (u x) (c x) (p x)) l (𝓝 (attach w d b r)) := by
  apply lim_snoc
  · change Tendsto (fun x => oldShape (attach (a x) (u x) (c x) (p x))) l (𝓝 w)
    simpa only [old_attach]
  · simp only [last_attach]
    exact (hp.prodMk_nhds (hu.fst_nhds.prodMk_nhds hc)).prodMk_nhds hu.snd_nhds

theorem Stable.tail (g : Stable m w e d) (hm : ModelOK m)
    (h : Aim m w e) (hw : Wide m w d) :
    ∃ δ > 0, ∀ z : Shape ℝ (N+1), z.Balanced →
      dist (z ∘ Quire.old) w < δ → dist (z Quire.last).dir d < δ →
      q z Quire.last ≠ 0 → |q z Quire.last| < δ →
      ∃ f, Aim m z f := by
  let T (z : Shape ℝ (N+1)) := z.Balanced → q z Quire.last ≠ 0 → ∃ f, Aim m z f
  have p (b : ℝ) (hb : b = 1 ∨ b = -1) :
      ∀ᶠ t in 𝓝 (w, d, (0:ℝ)), T (attach t.1 t.2.1 b t.2.2) := by
    have ta : Tendsto (fun t => attach t.1 t.2.1 b t.2.2) (𝓝 (w, d, (0:ℝ)))
        (𝓝 (attach w d b 0)) :=
      lim_attach continuousAt_fst tendsto_id.snd_nhds.fst_nhds tendsto_const_nhds
        tendsto_id.snd_nhds.snd_nhds
    apply ta.eventually
    obtain ⟨φ, hφ, hit⟩ := (run_attach hm h.toReady hw (b := b)).persist_hit hm (hit_attach hm h hw)
    filter_upwards [hit, (tendsto_id.prodMk_nhds hφ).eventually (g b hb)]
      with z hit aim bal hn
    exact ⟨φ z, aim bal hit hn⟩
  obtain ⟨δ, hδ, eδ⟩ := Metric.eventually_nhds_iff.mp
    ((p 1 (.inl rfl)).and (p (-1) (.inr rfl)))
  refine ⟨δ, hδ, fun z bal hu hv hn hr => ?_⟩
  have hd : dist (oldShape z, (z Quire.last).dir, q z Quire.last) (w, d, 0) < δ := by
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff] at hv ⊢
    exact ⟨hu, hv, hr⟩
  have hz : T z := by
    rw [← attach_self z]
    unfold σ
    rcases bal.spin Quire.last with g | g
    · rw [g]; exact (eδ hd).1
    · rw [g]; exact (eδ hd).2
  exact hz bal hn

/-! ## Growing a seed -/

lemma ahead_last (h : Ahead (oldShape z)) (hq : 0 < q z Quire.last) : Ahead z := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h⟩ := h
  refine ⟨h₀, h₁, h₂, h₃, h₄, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun k => ?_) i
  · exact hq
  exact h k

structure Built (m : Model) (s b R : ℝ) (D : Set Dir)
    (w : Shape ℝ N) (e : Event ℝ N) : Prop extends Aim m w e where
  angle : e.s = s
  ahead : Ahead w
  spin (i) : σ w (.inr i) = b
  dirs : InDirs w ({d | Spacious R d} ∩ D)

variable {s R : ℝ} {D : Set Dir}

lemma Built.extend (h : Built m s b R D w e) (hm : ModelOK m)
    (hb : b = 1 ∨ b = -1) (hd : Spacious R d ∧ d ∈ D)
    (hw : Wide m w d) (g : Stable m w e d) :
    ∃ (z : Shape ℝ (N+1)), ∃ f, Built m s b R D z f := by
  let f := extendEvent m e d
  let a := attach w d b
  let A r := correct m (a r) f
  have ha : Tendsto a (𝓝[>] 0) (𝓝 (a 0)) :=
    lim_attach tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hmn (r) : (m.dome.minor (a r) f).det ≠ 0 := h.minor
  have hc : Tendsto A (𝓝[>] 0) (𝓝 (a 0)) :=
    hm.lim_correct (hmn _) (balanced_attach h.balanced hb)
      (hit_attach hm h.toAim hw) ha tendsto_const_nhds
  have tho : Tendsto (fun r => oldShape (A r)) (𝓝[>] 0) (𝓝 w) := by
    have he : oldShape (a 0) = w := old_attach
    rw [← he]
    exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp hc _
  obtain ⟨r, hr, ao, aim⟩ := (eventually_mem_nhdsWithin.and
    ((tho.eventually (ahead_persist h.ahead)).and
      ((hc.prodMk_nhds tendsto_const_nhds).eventually (g b hb)))).exists
  have hq : 0 < q (A r) Quire.last := by
    change 0 < repair (cols m (a r) f) (q (a r)) Quire.last
    rw [repair_apply (by simp [testLeg, Quire.last])]
    unfold a
    rw [q_attach]
    exact hr
  obtain ⟨bal, hit⟩ := correct_hit (hmn r) (signs_attach h.balanced.spin hb)
    (oval_attach hm h.toAim hw)
  refine ⟨A r, f, aim bal hit hq.ne', h.angle, ahead_last ao hq, ?_, ?_⟩
  · intro i
    change (attach w d b r (.inr i)).spin = b
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Leg.spin last_attach
    · change (snoc w _ (emb (.inr j))).spin = b
      rw [snoc_old]
      exact h.spin j
  · intro i
    change (attach w d b r i).dir ∈ _
    rcases old_or_last i with ⟨j, rfl⟩|rfl
    · rw [attach, snoc_old]; exact h.dirs j
    · rw [last_attach]; exact hd

/-- Build all lengths from the five-leg case. -/
theorem all_lengths [Tree.Theory] [Gen.Spin] (hm : ModelOK m)
    (hb : b = 1 ∨ b = -1) (ho : IsOpen D) (hd : Dense D)
    (h : ∃ (w : Shape ℝ 0), ∃ e, Built m s b R D w e) (N : ℕ) :
    ∃ (w : Shape ℝ N), ∃ e, Built m s b R D w e := by
  induction N with
  | zero => exact h
  | succ n ih =>
    obtain ⟨w, e, h⟩ := ih
    obtain ⟨B, -, wide⟩ := wide_threshold hm w
    obtain ⟨V, -, hv, g⟩ := soft_stable hm h.toAim
    let S := {d | Spacious R d} ∩ {d | Spacious B d}
    have hs : S.Nonempty := by
      refine ⟨(0, R^2+B^2+1), ?_, ?_⟩ <;>
        simp [Spacious] <;> linarith only [sq_nonneg R, sq_nonneg B]
    obtain ⟨d, ⟨hR, hB⟩, hd, hv⟩ := (hd.inter_of_isOpen_left hv ho).inter_open_nonempty S
      ((spacious_open R).inter (spacious_open B)) hs
    exact h.extend hm hb ⟨hR, hd⟩ (wide d hB) (g d hv (wide d hB))

end

/-!
# Starting a separating arrangement

ADS, "Distinguishing the collisions in one circuit."

We produce a five-leg proto-arrangement at any angle. This completes
the construction of templates and proof of separation along with
nonvanishing of the interaction symbol on target.

Our seed construction is a variant designed to make all competing
collisions particularly tractable:

* Sparse pitches with only two active legs. Charges are solved to
  yield a collision with prescribed velocities.
* Start with one other leg's oscillator band collapsed to a point.
  At a competing collision, X is fixed; up to reversal the velocities
  have prescribed signs. Radial conservation determines d; there are
  only finitely many candidate angles. Energy then pins down D and E.
* Slightly open the collapsed band. There is still a reference
  collision even at each angle of a competing limiting collision.
  And in the collapsed configuration we can check a partial
  nondegeneracy and slope condition at every such angle, so the
  opening lemma controls even collisions forming near a competing
  collision.

This bypasses analysis of generic critical value copies under
perturbation of a whole seed.
-/

section

open Filter
open scoped Matrix Topology

namespace Start

abbrev I := Quire 0
abbrev i₀ : I := .inl 0
abbrev i₁ : I := .inl 1
abbrev i₂ : I := .inl 2
abbrev i₃ : I := .inl 3
abbrev i₄ : I := .inl 4

def five (a b c d e : ℝ) : I → ℝ
  | .inl i => ![a, b, c, d, e] i
  | .inr i => Fin.elim0 i

lemma cases5 {P : I → Prop}
    (a : P i₀) (b : P i₁) (c : P i₂) (d : P i₃) (e : P i₄) : ∀ i, P i := by
  rintro (i|i)
  · fin_cases i
    exact a
    exact b
    exact c
    exact d
    exact e
  exact i.elim0

lemma sum5 {α : Type} [AddCommMonoid α] (f : I → α) :
    ∑ i, f i = f i₀ + f i₁ + f i₂ + f i₃ + f i₄ := by
  simp [Fin.sum_univ_five, i₀, i₁, i₂, i₃, i₄]

lemma f0 (a b c d e) : five a b c d e i₀ = a := rfl
lemma f1 (a b c d e) : five a b c d e i₁ = b := rfl
lemma f2 (a b c d e) : five a b c d e i₂ = c := rfl
lemma f3 (a b c d e) : five a b c d e i₃ = d := rfl
lemma f4 (a b c d e) : five a b c d e i₄ = e := rfl

attribute [local simp] f0 f1 f2 f3 f4

/-! ## Setting up a reference collision

The pitches are t times Y, and we plan a collision at angle s with
X=δ and velocities (δ, 7, 13, 15, 16). First solve for charges to
conserve all momenta, using Y in the pitch row (including at t=0).
-/

def Y := five 0 0 0 19 15
def v (δ : ℝ) := five δ 7 13 15 16
def base := five 3 (-11) 12 15 (-19)

def pitch0 (t : ℝ) (i : I) := t * Y i

variable (m : Model) (s : ℝ)

def refEvent (δ : ℝ) : Event ℝ 0 := ((δ, s), v δ)

def p (t δ : ℝ) (i : I) : Col :=
  ![1, Y i, v δ i, m.dome.ham s (pitch0 t i) (v δ i)]

def r (t δ : ℝ) := repair (p m s t δ) base

def w (t δ : ℝ) : Shape ℝ 0 := fun i =>
  ((r m s t δ i, pitch0 t i, 1), energy m δ s (pitch0 t i) (v δ i))

lemma base_total : total (p m s 0 0) base = 0 := by
  funext i
  rw [total_apply, sum5]
  fin_cases i <;> norm_num [base, p, v, Y, pitch0, Dome.ham, Dome.vel]

lemma r_base : r m s 0 0 = base := repair_self (base_total m s)

lemma cont_v (i : I) : Continuous (fun δ => v δ i) := by
  revert i
  apply cases5 <;> simp [v] <;> fun_prop

lemma base_det : (block4 (p m s 0 0)).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have g (j) : let i := testLeg (N := 0) j
      x 0 * 1 + x 1 * Y i + x 2 * v 0 i + x 3 * m.dome.ham s (pitch0 0 i) (v 0 i) = 0 := by
    have e := congrFun h j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four] at e
    exact e
  have a := g 0
  have b := g 1
  have c := g 2
  have d := g 3
  rw [show testLeg 0 = i₀ from rfl] at a
  rw [show testLeg 1 = i₁ from rfl] at b
  rw [show testLeg 2 = i₂ from rfl] at c
  rw [show testLeg 3 = i₃ from rfl] at d
  simp [pitch0, Dome.ham, Dome.vel, v, Y] at a b c d
  apply hx
  funext i
  rw [Pi.zero_apply]
  fin_cases i <;> linarith! only [a, b, c, d]

lemma cont_p : Continuous (fun z : ℝ × ℝ => p m s z.1 z.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hv := (cont_v i).comp (continuous_snd (X := ℝ))
  simp only [Function.comp_def] at hv
  fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact hv
  · change Continuous (fun z : ℝ × ℝ => m.dome.ham s (pitch0 z.1 i) (v z.2 i))
    unfold Dome.ham Dome.vel pitch0
    fun_prop

lemma cont_w {t δ} (h : (block4 (p m s t δ)).det ≠ 0) :
    ContinuousAt (fun z : ℝ × ℝ => w m s z.1 z.2) (t, δ) := by
  have hr : ContinuousAt (fun z : ℝ × ℝ => r m s z.1 z.2) (t, δ) :=
    lim_repair ((cont_p ..).tendsto _) tendsto_const_nhds h
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hp := (continuous_fst.tendsto (t, δ)).mul_const (Y i)
  unfold w
  refine ((tendsto_pi_nhds.mp hr i).prodMk_nhds
    (hp.prodMk_nhds tendsto_const_nhds)).prodMk_nhds ?_
  have hv := ((cont_v i).comp continuous_snd).tendsto (t, δ)
  exact ((hv.pow 2).add (((continuous_snd.tendsto (t, δ)).sub
    (hp.const_mul _)).pow 2)).div_const _

structure Good (t δ : ℝ) : Prop where
  det : (block4 (p m s t δ)).det ≠ 0
  static : Static m (w m s t δ)
  ahead : Ahead (w m s t δ)
  first : 1 < r m s t δ i₀

lemma width_base (i) : W (w m s 0 0) i = v 0 i := by
  have hn : 0 ≤ v 0 i := by revert i; apply cases5 <;> norm_num [v]
  change Real.sqrt (2 * energy m 0 s (pitch0 0 i) (v 0 i)) = _
  rw [energy, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simpa [pitch0] using Real.sqrt_sq hn

private lemma mono5 (f : I → ℝ) (a : f i₀ < f i₁) (b : f i₁ < f i₂)
    (c : f i₂ < f i₃) (d : f i₃ < f i₄) :
    StrictMono fun i => f (.inl i) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  exact a
  exact b
  exact c
  exact d

lemma base_good : Good m s 0 0 := by
  refine ⟨base_det m s, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    rw [width_base, width_base]
    have hz (i) : y (w m s 0 0) i = 0 := zero_mul _
    rw [hz, hz, sub_zero, abs_zero, mul_zero, add_zero]
    have hm : StrictMono fun i => v 0 (.inl i) := by apply mono5 <;> norm_num [v]
    rcases i with i|i
    · rcases j with j|j
      · exact hm hij
      exact j.elim0
    exact i.elim0
  · change StrictMono fun i => |r m s 0 0 (.inl i)|
    rw [r_base]
    apply mono5 (fun i => |base i|) <;> norm_num [base]
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun i => i.elim0⟩
    · change 0 < r m s 0 0 i₀; norm_num [r_base, base]
    · change r m s 0 0 i₁ < 0; norm_num [r_base, base]
    · change 0 < r m s 0 0 i₂; norm_num [r_base, base]
    · change 0 < r m s 0 0 i₃; norm_num [r_base, base]
    · change r m s 0 0 i₄ < 0; norm_num [r_base, base]
  · norm_num [r_base, base]

def ReadyWidth (t δ R : ℝ) : Prop :=
  ∀ i, i ≠ i₀ → (R * |y (w m s t δ) i|)^2 < 2 * action (w m s t δ) i

lemma near_good (R : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ᶠ δ in 𝓝 (0:ℝ), Good m s t δ ∧ ReadyWidth m s t δ R := by
  have g := base_good m s
  have h := (cont_w m s g.det).tendsto
  have hp := lim_block4 ((cont_p m s).tendsto (0, 0))
  have hr := tendsto_const_nhds.eventually_lt (lim_q h i₀)
    (show 1 < q _ _ from g.first)
  have hw : ReadyWidth m s 0 0 R := by
    -- first leg has zero width here
    unfold ReadyWidth action Leg.I y Leg.y w
    simp only [energy, pitch0, zero_mul, mul_zero, sub_zero, abs_zero]
    apply cases5
    · exact fun h => (h rfl).elim
    all_goals intro; norm_num [v]
  have hw' : ∀ᶠ z in 𝓝 ((0:ℝ), (0:ℝ)), ReadyWidth m s z.1 z.2 R :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      (((lim_y h i).abs.const_mul _).pow 2).eventually_lt
        ((lim_action h i).const_mul _) (hw i hi)
  have he : ∀ᶠ z in 𝓝 ((0:ℝ), (0:ℝ)), Good m s z.1 z.2 ∧ ReadyWidth m s z.1 z.2 R := by
    filter_upwards [(tendsto_det hp).eventually_ne g.det, h.eventually g.static.persist,
      h.eventually (ahead_persist g.ahead), hr, hw']
      with z hd hs ha hr hw
    exact ⟨⟨hd, hs, ha, hr⟩, hw⟩
  rw [nhds_prod_eq] at he
  exact he.curry

def row (t : ℝ) : Fin 4 → ℝ := ![1, t, 1, 1]

lemma col_eq (t δ : ℝ) (i) (j) :
    cols m (w m s t δ) (refEvent s δ) i j = row t j * p m s t δ i j := by
  fin_cases j
  · exact (one_mul _).symm
  · rfl
  · exact (one_mul _).symm
  · exact (one_mul _).symm

variable {m s} {t δ R : ℝ}

namespace Good

lemma total_p (h : Good m s t δ) :
    total (p m s t δ) (r m s t δ) = 0 := total_repair h.det _

lemma ref_good (h : Good m s t δ) :
    (w m s t δ).Balanced ∧ m.dome.Hit (w m s t δ) (refEvent s δ) := by
  apply of_total (fun _ => .inl rfl) (fun _ => oval_energy ..)
  funext j
  calc
    _ = row t j * total (p m s t δ) (r m s t δ) j := by
      rw [total_apply, total_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [col_eq, mul_left_comm]
      rfl
    _ = 0 := by rw [h.total_p]; exact mul_zero _

lemma minor (h : Good m s t δ) (ht : t ≠ 0) :
    (m.dome.minor (w m s t δ) (refEvent s δ)).det ≠ 0 := by
  refine Scales.diag_det (row t) (fun _ => 1) ?_ (fun _ => one_ne_zero) ?_ h.det
  · intro i
    fin_cases i
    exact one_ne_zero
    exact ht
    exact one_ne_zero
    exact one_ne_zero
  · intro j i
    rw [mul_one]
    exact col_eq _ _ _ _ (testLeg i) j

lemma charges (h : Good m s t δ) : r m s t δ i₃ = 15 ∧ r m s t δ i₄ = -19 := by
  have b : r m s t δ i₄ = -19 := (repair_apply (by decide : ∀ j, i₄ ≠ testLeg j))
  have h1 : ∑ i, r m s t δ i * Y i = 0 :=
    (total_apply (p m s t δ) (r m s t δ) 1).symm.trans (congrFun h.total_p 1)
  rw [sum5] at h1
  simp [Y, b] at h1
  exact ⟨by linarith only [h1], b⟩

end Good

/-! ## Automatic sparse properties -/

lemma rank_sparse {a b : I → ℝ} (ha : a i₀ ≠ a i₁) (hb : b i₃ ≠ b i₄)
    (ht : t ≠ 0) : (grid a (pitch0 t) b).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have g (j) : let i := strip (N := 0) j
      1*x 0 + a i*x 1 + pitch0 t i*x 2 + b i*pitch0 t i*x 3 = 0 := by
    have e := congrFun h j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e
    exact e
  have u := g 0
  have v := g 1
  rw [show strip 0 = i₀ from rfl] at u
  rw [show strip 1 = i₁ from rfl] at v
  simp [pitch0, Y] at u v
  have h1 : x 1 = 0 := (mul_eq_zero.mp
    (show (a i₀ - a i₁)*x 1 = 0 by linear_combination u-v)).resolve_left
      (sub_ne_zero.mpr ha)
  rw [h1, mul_zero, add_zero] at u
  have k (j) (hp : pitch0 t (strip j) ≠ 0) : x 2 + b (strip j)*x 3 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hp
    have e := g j
    rw [u, h1] at e
    linear_combination e
  have r : x 2 + b i₃*x 3 = 0 := k 2 (mul_ne_zero ht (show Y i₃ ≠ 0 by norm_num [Y]))
  have s : x 2 + b i₄*x 3 = 0 := k 3 (mul_ne_zero ht (show Y i₄ ≠ 0 by norm_num [Y]))
  have h3 : x 3 = 0 := (mul_eq_zero.mp
    (show (b i₃ - b i₄)*x 3 = 0 by linear_combination r-s)).resolve_left
      (sub_ne_zero.mpr hb)
  rw [h3, mul_zero, add_zero] at r
  apply hx
  funext i
  fin_cases i
  exact u
  exact h1
  exact r
  exact h3

lemma count_eq (S : Finset I) : Quire.count S = S.card := by
  apply Finset.card_bij (fun i _ => Sum.inl i)
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ => Sum.inl.inj
  · rintro (i|i) hi
    · exact ⟨i, by simpa, rfl⟩
    exact i.elim0

def MorseHit (m : Model) (w : Shape ℝ 0) (e : Event ℝ 0) : Prop :=
  (∀ i, e.V i ≠ 0) ∧ (L m w e).det ≠ 0

lemma Good.proto (h : Good m s t δ) (hm : ModelOK m) (ht : t ≠ 0) (hδ : 0 < δ)
    (hg : ∀ e : Event ℝ 0, e.s ∈ arc → m.dome.Hit (w m s t δ) e →
      MorseHit m (w m s t δ) e) :
    Proto m (w m s t δ) (refEvent s δ) := by
  have hp : ∀ i, 0 < v δ i := by apply cases5 <;> norm_num [v]; assumption
  refine ⟨⟨h.static, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.ahead, h.ref_good.1, h.ref_good.2, h.minor ht, hp⟩
  · intro i
    have := hp i
    change 0 < energy m δ s (pitch0 t i) (v δ i)
    unfold energy
    positivity
  · refine rank_sparse ?_ ?_ ht
    · intro he
      have g := h.static.gap (by decide : i₀.pos < i₁.pos)
      have hy : y (w m s t δ) i₀ = y (w m s t δ) i₁ := rfl
      unfold action at he
      rw [hy, sub_self, abs_zero, mul_zero, add_zero] at g
      unfold W width at g
      rw [he] at g
      exact (lt_irrefl _ g)
    · change pitch0 t i₃ ≠ pitch0 t i₄
      intro g
      simp [pitch0, Y] at g
      apply ht
      linarith only [g]
  · change ∑ i, r m s t δ i * (pitch0 t i)^2 ≠ 0
    rw [sum5]
    simp [pitch0, Y, h.charges.1, h.charges.2]
    intro he
    linarith only [he, sq_pos_of_ne_zero ht]
  · intro S hc hk
    rw [count_eq] at hc
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (le_antisymm hc hk)
    rcases i with i|i
    swap; exact i.elim0
    rcases j with j|j
    swap; exact j.elim0
    rw [Finset.sum_pair hij]
    intro he
    apply hij
    exact congrArg _ (h.static.grow.injective (by
      rw [eq_neg_of_add_eq_zero_left he, abs_neg]))
  · intro S hc hk; rw [count_eq] at hc; omega
  · exact fun {e} => hm.clean_arc (fun f hs hf =>
      ⟨(hg f hs hf).1, (hg f hs hf).2, rank_sparse (h.static.u_sep hm hf (by decide))
        (h.static.u_sep hm hf (by decide)) ht,
        fun S hc hk => by rw [count_eq] at hc; omega⟩)

/-! ## Reversal -/

variable {e : Event ℝ 0}

def reverse (e : Event ℝ 0) : Event ℝ 0 := ((e.X, -e.s), -e.V)

lemma reverse_hit (hm : ModelOK m) {z : Shape ℝ 0} (he : m.dome.Hit z e) :
    m.dome.Hit z (reverse e) := by
  have hv (i) : (reverse e).V i = -e.V i := rfl
  have hs : (reverse e).s = -e.s := rfl
  constructor
  · intro i
    simp only [hv, neg_sq, hs, he.oval, Dome.rad, Model.dome, hm.d.even e.s]
    rfl
  · simp only [hv, mul_neg, Finset.sum_neg_distrib, he.radial, neg_zero]
  · rw [← he.cost]
    simp only [hv, hs, Dome.cost, Model.dome, hm.D_odd e.s, hm.d.even e.s, hm.E.even e.s,
      neg_sq, neg_mul, mul_neg, neg_neg]

lemma reverse_morse (hm : ModelOK m) {z : Shape ℝ 0}
    (h : MorseHit m z (reverse e)) : MorseHit m z e := by
  let a : Fin 2 → ℝ := ![-1, 1]
  let b : Fin 2 → ℝ := ![1, -1]
  refine ⟨fun i => neg_ne_zero.mp (h.1 i), Scales.diag_det a b ?_ ?_ ?_ h.2⟩
  · intro i; fin_cases i <;> simp [a]
  · intro i; fin_cases i <;> simp [b]
  intro i j
  simp only [L, FlowJet.L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (a i * b j)]
  congr 1
  rw [show (reverse e).X = e.X from rfl, show (reverse e).s = -e.s from rfl,
    show (reverse e).V k = -e.V k from rfl]
  fin_cases i <;> fin_cases j <;>
    simp [a, b, Seed.jet, FlowJet.block, FlowJet.xx, FlowJet.mixed, FlowJet.tt,
      hm.d.even e.s, hm.D_odd e.s, hm.ρ_reg.even e.s, hm.deriv_D_neg, hm.deriv_E_neg, div_neg]
  ring

/-! ## Finiteness of d-levels -/

def window := Set.Icc (-(2*Real.pi)) (2*Real.pi)

def levels (m : Model) (s : ℝ) := window ∩ {x | m.d x = m.d s}

lemma levels_finite (hm : ModelOK m) (s : ℝ) : (levels m s).Finite := by
  have c := hm.d.smooth.continuous
  apply finite_isolated (isCompact_Icc.inter_right (isClosed_eq c continuous_const))
  rintro x ⟨-, hx⟩
  have h : ∀ᶠ z in 𝓝[≠] x, m.D z ≠ 0 := by
    by_cases hd : m.D x = 0
    · exact (hm.D_smooth.differentiable (by norm_num) _).hasDerivAt.eventually_ne
        (fun e => hm.crit_ne x e hd)
    exact ((hm.D_smooth.continuous.tendsto _).eventually_ne hd).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, g⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have n (z : ℝ) (h : dist z x < ε) (hne : z ≠ x) : deriv m.d z ≠ 0 := by
    rw [hm.d_deriv]
    exact div_ne_zero (g h hne) (pow_ne_zero _ (hm.ρ_pos _).ne')
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩
  rintro y hy ⟨-, hy'⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨z, ⟨h₁, h₂⟩, hz⟩ := exists_deriv_eq_zero hl c.continuousOn (hy'.trans hx.symm)
    apply n z _ h₂.ne hz
    rw [Real.dist_eq, abs_lt] at *
    constructor <;> linarith only [hε, h₁, h₂, hy]
  · obtain ⟨z, ⟨h₁, h₂⟩, hz⟩ := exists_deriv_eq_zero hl c.continuousOn (hx.trans hy'.symm)
    apply n z _ h₁.ne' hz
    rw [Real.dist_eq, abs_lt] at *
    constructor <;> linarith only [hε, h₁, h₂, hy]

/-! ## Competitors in the collapsed configuration -/

def Positive (e : Event ℝ 0) :=
  0 < e.V i₁ ∧ 0 < e.V i₂ ∧ 0 < e.V i₃ ∧ 0 < e.V i₄

lemma oval0 (he : m.dome.Hit (w m s t 0) e) (i) :
    (e.V i)^2 + (e.X - m.d e.s * pitch0 t i)^2 =
      (v 0 i)^2 + (m.d s * pitch0 t i)^2 := by
  rw [he.oval]
  change 2 * energy m 0 s _ _ - (e.X - m.d e.s * pitch0 t i)^2 + _ = _
  unfold energy
  ring

lemma collapsed (he : m.dome.Hit (w m s t 0) e) : e.X = 0 ∧ e.V i₀ = 0 := by
  have g := oval0 he i₀
  simp [pitch0, Y, v] at g
  obtain ⟨h₀, hx⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp g
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp h₀⟩

lemma positive_limit (he : m.dome.Hit (w m s 0 0) e) (hp : 0 ≤ e.V i₁) :
    Positive e := by
  obtain ⟨hx, h₀⟩ := collapsed he
  have g (i) : e.V i ^ 2 = v 0 i ^ 2 := by simpa [hx, pitch0] using oval0 he i
  have h₁ := (sq_eq_sq₀ hp (by norm_num [v])).mp (g i₁)
  have l : ∑ i, r m s 0 0 i * e.V i = 0 := he.radial
  rw [sum5, r_base, h₀, h₁] at l
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (g i₂) with b|b <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (g i₃) with c|c <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (g i₄) with d|d <;>
    norm_num [b, c, d, v, base] at l
  norm_num [Positive, h₁, b, c, d, v]

lemma positive_near (hm : ModelOK m) (s : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ e : Event ℝ 0, e.s ∈ window →
      m.dome.Hit (w m s t 0) e → 0 ≤ e.V i₁ → Positive e := by
  have tp : Tendsto (fun t : ℝ => (t, (0:ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tw := (cont_w m s (t := 0) (δ := 0) (base_det m s)).tendsto.comp tp
  simp only [Function.comp_def] at tw
  refine hm.local_hit isCompact_Icc tw
    (P := fun _ e => 0 ≤ e.V i₁ → Positive e) (a := fun t => w m s t 0) fun e _ he => ?_
  have hv := lim_V (continuous_snd.tendsto ((0:ℝ), e))
  by_cases hp : 0 ≤ e.V i₁
  · obtain ⟨a, b, c, d⟩ := positive_limit he hp
    have pos i := tendsto_const_nhds (x := (0:ℝ)) |>.eventually_lt (hv i)
    filter_upwards [pos _ a, pos _ b, pos _ c, pos _ d] with z a b c d _ _
    exact ⟨a, b, c, d⟩
  · filter_upwards [(hv _).eventually_lt tendsto_const_nhds (not_le.mp hp)] with z g _ h
    exact (g.not_ge h).elim

lemma identify_d (hm : ModelOK m) (h : Good m s t 0) (ht : t ≠ 0)
    (he : m.dome.Hit (w m s t 0) e) (hp : Positive e) :
    m.d e.s = m.d s ∧ e.V = v 0 := by
  obtain ⟨hx, h₀⟩ := collapsed he
  have h₁ : e.V i₁ = v 0 i₁ := by
    apply (sq_eq_sq₀ hp.1.le (by norm_num [v])).mp
    simpa [pitch0, Y, hx] using oval0 he i₁
  have h₂ : e.V i₂ = v 0 i₂ := by
    apply (sq_eq_sq₀ hp.2.1.le (by norm_num [v])).mp
    simpa [pitch0, Y, hx] using oval0 he i₂
  have radial : ∑ i, r m s t 0 i * (e.V i - v 0 i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (he.radial.trans h.ref_good.2.radial.symm)
  rw [sum5, h₀, h₁, h₂, h.charges.1, h.charges.2] at radial
  simp [v] at radial
  -- The two remaining velocity differences are proportional
  -- to the pitches; their normalized changes of squares agree.
  let u := (e.V i₃ - 15) / 19
  have h₃ : e.V i₃ = 15 + 19*u := by unfold u; ring
  have h₄ : e.V i₄ = 16 + 15*u := by unfold u; linarith only [radial]
  have g := oval0 he i₃
  have f := oval0 he i₄
  rw [hx, h₃] at g
  rw [hx, h₄] at f
  simp only [pitch0, v, Y, f3, f4] at g f
  have hu : u = 0 := by linarith only [g, f]
  rw [hu, mul_zero, add_zero] at h₃ h₄ g
  constructor
  · apply (sq_eq_sq₀ (hm.d_pos _).le (hm.d_pos _).le).mp
    apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    linarith only [g]
  · exact funext (cases5 h₀ h₁ h₂ h₃ h₄)

/-- Cost difference factor, after identifying d. -/
def mismatch (m : Model) (s x t : ℝ) :=
  -(m.D x - m.D s) + 2*t*(m.D x^2 + m.E x - (m.D s^2 + m.E s))

lemma mismatch_zero (h : Good m s t 0) (ht : t ≠ 0)
    (he : m.dome.Hit (w m s t 0) e) (hd : m.d e.s = m.d s) (hv : e.V = v 0) :
    mismatch m s e.s t = 0 := by
  have g := sub_eq_zero.mpr (he.cost.trans h.ref_good.2.cost.symm)
  rw [hv, ← Finset.sum_sub_distrib] at g
  change ∑ i, (r m s t 0 i * m.dome.cost (w m s t 0 i) e.s (v 0 i) -
    r m s t 0 i * m.dome.cost (w m s t 0 i) s (v 0 i)) = 0 at g
  rw [sum5, h.charges.1, h.charges.2] at g
  simp [Dome.cost, Model.dome, Leg.y, w, pitch0, Y, v, hd] at g
  suffices k : (285*t)*mismatch m s e.s t = 0 from
    (mul_eq_zero.mp k).resolve_left (mul_ne_zero (by norm_num) ht)
  unfold mismatch
  linear_combination g

lemma mismatch_near (m : Model) (s x : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → mismatch m s x t = 0 →
      m.D x = m.D s ∧ m.E x = m.E s := by
  by_cases h : m.D x = m.D s
  · refine Eventually.of_forall fun t ht he => ⟨h, ?_⟩
    simpa [mismatch, h, ht, sub_eq_zero] using he
  · have c : Continuous (mismatch m s x) := by unfold mismatch; fun_prop
    filter_upwards [(c.tendsto 0).eventually_ne
      (show mismatch m s x 0 ≠ 0 by simpa [mismatch, sub_ne_zero] using Ne.symm h)] with t g _ he
    exact (g he).elim

/-! ## The partial Hessian -/

def A (p : FlowJet ℝ) := p.d * (19/16)
def B (p : FlowJet ℝ) := -p.d * p.D * (1501/16)
def C₁ (p : FlowJet ℝ) := 285 * p.DDot
def C₂ (p : FlowJet ℝ) := -1140 * (p.D*p.DDot + p.EDot/2 - p.d*p.D)
def C₃ (p : FlowJet ℝ) := (45619/16) * p.d * p.D^2
def C (p : FlowJet ℝ) (t : ℝ) := t * (C₁ p + t * (C₂ p + t * C₃ p))

lemma block_zero (p : FlowJet ℝ) (v : ℝ) : p.block 0 0 v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FlowJet.block, FlowJet.xx, FlowJet.mixed, FlowJet.tt]

private lemma active_blocks (p : FlowJet ℝ) (t : ℝ) :
    (15:ℝ) • p.block 0 (t*19) 15 + (-19:ℝ) • p.block 0 (t*15) 16 =
      !![t*A p, t^2*B p;t^2*B p, C p t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FlowJet.block, FlowJet.xx, FlowJet.mixed, FlowJet.tt, A, B, C, C₁, C₂, C₃] <;>
    ring

lemma part_eq (h : Good m s t 0) (hx : e.X = 0) (hv : e.V = v 0) :
    let p := Seed.jet m e.s
    part m (w m s t 0) e i₀ = !![t*A p, t^2*B p;t^2*B p, C p t] := by
  intro p
  change ∑ i ∈ ({i₀} : Finset I)ᶜ, r m s t 0 i • p.block e.X (pitch0 t i) (e.V i) = _
  rw [hx, hv, ← active_blocks]
  apply add_left_cancel (a := ∑ i ∈ ({i₀} : Finset I),
    r m s t 0 i • p.block 0 (pitch0 t i) (v 0 i))
  rw [Finset.sum_add_sum_compl, sum5, h.charges.1, h.charges.2]
  simp [pitch0, Y, v, block_zero]

private lemma slope_generic (c g : ℝ → ℝ) (a b : ℝ)
    (hc : Continuous c) (hg : Continuous g) (hn : c 0 ≠ 0) (hz : g 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ k : ℝ, 0 < k → t^4 = k * g t →
      10 * |t*a * (k*c t) - (t^2*b)*(t^2*b)| < |k*c t| := by
  have h : Continuous (fun t => 10 * |t*a * c t - g t * b^2|) := by fun_prop
  filter_upwards [(h.tendsto 0).eventually_lt (hc.abs.tendsto _)
    (by simpa [hz] using (abs_pos.mpr hn))] with t h k hk e
  rw [show t*a * (k*c t) - (t^2*b)*(t^2*b) = k * (t*a * c t - g t * b^2) by
      linear_combination -b^2 * e, abs_mul, abs_mul, mul_left_comm]
  exact mul_lt_mul_of_pos_left h (abs_pos.mpr hk.ne')

lemma slope_small (hm : ModelOK m) (x : ℝ) :
    let p := Seed.jet m x
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
      10 * |t*A p * C p t - (t^2*B p)*(t^2*B p)| < |C p t| := by
  intro p
  by_cases h₁ : C₁ p ≠ 0
  · filter_upwards [slope_generic (fun t => C₁ p + t * (C₂ p + t*C₃ p)) (fun t => t^3)
      (A p) (B p) (by fun_prop) (by fun_prop) (by simpa) (by norm_num)] with t h ht
    exact h t ht (by ring)
  replace h₁ := not_ne_iff.mp h₁
  by_cases h₂ : C₂ p ≠ 0
  · filter_upwards [slope_generic (fun t => C₂ p + t*C₃ p) (fun t => t^2)
      (A p) (B p) (by fun_prop) (by fun_prop) (by simpa) (by norm_num)] with t h ht
    rw [C, h₁, zero_add, ← mul_assoc t t]
    exact h _ (by positivity) (by ring)
  replace h₂ := not_ne_iff.mp h₂
  have he : deriv m.D x = 0 := by
    simpa [C₁, p, Seed.jet, (hm.ρ_pos x).ne'] using h₁
  have h₃ : C₃ p ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (hm.d_pos x).ne')
    (pow_ne_zero _ (hm.crit_ne x he))
  filter_upwards [slope_generic (fun _ => C₃ p) (fun t => t) (A p) (B p)
    continuous_const continuous_id h₃ rfl] with t h ht
  rw [show C p t = t^3 * C₃ p by rw [C, h₁, h₂]; ring]
  exact h _ (by positivity) (by ring)

structure Copy (m : Model) (s t : ℝ) (e : Event ℝ 0) : Prop where
  loc : e.X = 0
  vel : e.V = v 0
  d : m.d e.s = m.d s
  D : m.D e.s = m.D s
  E : m.E e.s = m.E s
  shallow : Shallow m (w m s t 0) e i₀

theorem copies (hm : ModelOK m) (s : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Good m s t 0 →
      ∀ e : Event ℝ 0, e.s ∈ window → m.dome.Hit (w m s t 0) e →
        0 ≤ e.V i₁ → Copy m s t e := by
  filter_upwards [positive_near hm s,
    (eventually_all_finite (levels_finite hm s)).mpr (fun x _ => mismatch_near m s x),
    (eventually_all_finite (levels_finite hm s)).mpr (fun x _ => slope_small hm x)]
    with t pos identify slope ht h e hw he he₁
  have hp := pos e hw he he₁
  obtain ⟨hd, hv⟩ := identify_d hm h ht.ne' he hp
  have hl : e.s ∈ levels m s := ⟨hw, hd⟩
  obtain ⟨hD, hE⟩ := identify e.s hl ht.ne' (mismatch_zero h ht.ne' he hd hv)
  have hx := (collapsed he).1
  refine ⟨hx, hv, hd, hD, hE, ?_, ?_⟩
  · rw [hv]
    apply cases5
    · simp [others]
    all_goals intro; norm_num [v]
  · rw [abs_mul]
    have hq : 1 ≤ |q (w m s t 0) i₀| := h.first.le.trans (le_abs_self _)
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (abs_nonneg _) hq)
    rw [part_eq h hx hv, Matrix.det_fin_two]
    exact slope _ hl ht

/-! ## Opening -/

lemma Good.lim (h : Good m s t 0) : Tendsto (w m s t) (𝓝 0) (𝓝 (w m s t 0)) := by
  have a : Tendsto (fun δ => (t, δ)) (𝓝 0) (𝓝 (t, (0:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have b := (cont_w m s h.det).tendsto.comp a
  simpa only [Function.comp_def] using b

lemma Copy.local_morse (hm : ModelOK m) (h : Good m s t 0)
    (hc : Copy m s t e) :
    ∀ᶠ z in 𝓝 ((0:ℝ), e), 0 < z.1 → Good m s t z.1 →
      m.dome.Hit (w m s t z.1) z.2 → MorseHit m (w m s t z.1) z.2 := by
  let f δ := atAngle (refEvent s δ) e.s
  have hf : Tendsto f (𝓝 0) (𝓝 e) := by
    have hv : Tendsto v (𝓝 0) (𝓝 e.V) := by
      rw [hc.vel]
      exact tendsto_pi_nhds.mpr fun i => (cont_v i).tendsto _
    have hx : Tendsto (fun z => z) (𝓝 0) (𝓝 e.X) := by rw [hc.loc]; exact tendsto_id
    exact (hx.prodMk_nhds tendsto_const_nhds).prodMk_nhds hv
  have ta := continuous_fst.tendsto ((0:ℝ), e)
  have tb := continuous_snd.tendsto ((0:ℝ), e)
  have u := (h.lim.comp ta).prodMk_nhds (tb.prodMk_nhds (hf.comp ta))
  simp only [Function.comp_def] at u
  have hy (δ) : y (w m s t δ) i₀ = 0 := mul_zero t
  filter_upwards [u.eventually (hc.shallow.opening hm (hy 0))]
    with z g hz good hit
  exact g (hy _) hit (angle_hit good.ref_good.2 hc.d hc.D hc.E) rfl hz.ne'

lemma proto_near (hm : ModelOK m) (ht : t ≠ 0) (h : Good m s t 0)
    (hc : ∀ e : Event ℝ 0, e.s ∈ window → m.dome.Hit (w m s t 0) e →
      0 ≤ e.V i₁ → Copy m s t e) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → Good m s t δ →
      Proto m (w m s t δ) (refEvent s δ) := by
  have g := hm.local_hit (S := window) isCompact_Icc h.lim
    (P := fun δ f => 0 < δ → Good m s t δ → 0 ≤ f.V i₁ → MorseHit m (w m s t δ) f) (by
      intro e hw he
      by_cases hp : 0 ≤ e.V i₁
      · exact ((hc e hw he hp).local_morse hm h).mono fun _ p hit hd good _ => p hd good hit
      · filter_upwards [((lim_V (continuous_snd.tendsto ((0:ℝ), e)) i₁).eventually_lt
          tendsto_const_nhds (not_le.mp hp))] with z hz _ _ _ h
        exact (hz.not_ge h).elim)
  filter_upwards [g] with δ g hd good
  apply good.proto hm ht hd
  rintro f ⟨ha, hb⟩ hit
  by_cases hp : 0 ≤ f.V i₁
  · exact g f ⟨(neg_nonpos.mpr Real.two_pi_pos.le).trans ha, hb⟩ hit hd good hp
  · apply reverse_morse hm
    exact g _ ⟨neg_le_neg hb, (neg_nonpos.mpr ha).trans Real.two_pi_pos.le⟩ (reverse_hit hm hit)
      hd good (neg_nonneg.mpr (not_le.mp hp).le)

private lemma choose_pos {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ t > 0, P t :=
  ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem seed (hm : ModelOK m) (s R : ℝ) :
    ∃ (z : Shape ℝ 0) (f : Event ℝ 0), Proto m z f ∧ f.s = s ∧
      ∀ i, Spacious R (z i).dir := by
  obtain ⟨t, ht, g, c⟩ := choose_pos ((near_good m s R).and (copies hm s))
  have h := g.self_of_nhds.1
  obtain ⟨δ, hδ, ⟨good, width⟩, proto⟩ :=
    choose_pos (g.and (proto_near hm ht.ne' h (c ht h)))
  have p := proto hδ good
  apply p.spacious
  intro i
  by_cases hi : i = i₀
  · subst i
    rw [show y (w m s t δ) i₀ = 0 from mul_zero t, abs_zero, mul_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos (by norm_num) (p.pos _)
  exact width i hi

end Start

/-! ## The template contracts -/

@[instance_reducible] def stencil : Stencil where
  Target m := Aim m

attribute [local instance] stencil

lemma aim {m : Model} {N : ℕ} {z : Shape ℝ N} {e}
    (h : Target m z e) : Aim m z e := h

theorem stencilLaw [ModelTheory] [Gen.Spin] [Tree.Theory] : @StencilLaw stencil := by
  constructor
  intro m hm
  have g := modelOK hm
  refine {
    arranged := by
      rintro _ _ ⟨_, h⟩
      exact (aim h).arranged g (aim h).balanced
    hit := fun h => (aim h).hit
    minor := fun h => (aim h).minor
    build := ?_
    opp := by
      rintro _ _ ⟨e, h⟩
      exact ⟨e, (aim h).opp⟩
    times := fun h hr => (aim h).times hr.ne'
    period := fun h => (aim h).period g
    persist := by rintro _ _ ⟨_, h⟩; exact (aim h).persist g
    restore := fun h _ hu => (aim h).restore g hu
    tail := ?_
    cut_dense := by rintro _ _ ⟨_, h⟩; exact (aim h).cut_dense g
    cut_persist := fun _ => g.cut_persist
  }
  · intro N s b R D hb ho hd
    obtain ⟨z, f, p, hfs, hz⟩ := Start.seed g s R
    obtain ⟨w, e, a, hes, ha, hdirs⟩ := p.five g (spacious_open R) hz ho hd
    have built : Built m s b R D w e :=
      ⟨a, hes.trans hfs, ha, fun i => i.elim0, hdirs⟩
    obtain ⟨u, v, h⟩ := all_lengths g hb ho hd ⟨w, e, built⟩ N
    exact ⟨u, v, h.toAim, h.angle, h.ahead, h.spin, h.dirs⟩
  · rintro N w ⟨e, h⟩
    obtain ⟨R, hr, hw⟩ := wide_threshold g w
    obtain ⟨D, ho, hd, stable⟩ := soft_stable g (aim h)
    exact ⟨R, hr, D, ho, hd, fun d hD hs =>
      (stable d hD (hw d hs)).tail g (aim h) (hw d hs)⟩

theorem seedTheory [ModelTheory] : @SeedTheory stencil := by
  constructor
  rintro m N w hm ⟨e, h⟩
  have g := modelOK hm
  have h := aim h
  exact {
    finite := fun _ _ => h.finite g isCompact_Icc
    det := fun hit => (h.clean hit).det
    distinguish := fun h₁ h₂ => h.distinguish g h₁ h₂
    amplitude := fun t => (aim t).loud
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Det.Micro.stencil
  SmoothBranching.ADS.Ext.J.Det.Micro.stencilLaw
  SmoothBranching.ADS.Ext.J.Det.Micro.seedTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Micro
