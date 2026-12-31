module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Perturbations of frame estimates

A plot-in-parameters trick. If two input coframes differ by
order `δ` and the reference is the flat one, promote the perturbation
size to an extra parameter, using estimates from unit-profile operators
in that parameter too. Applied to compare the linear coefficients
between plane, conic, and flat charts.

Also estimates the transport weights near unit input.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10
local notation "N" => V 3

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {b : Budget} {A l δ : Hy ℝ} {p : Hy P} {z : Hy X}

lemma cell_gap {f : Hy (P × ℝ → X → F)}
    (h : ∀ s : Hy ℝ, Ev (s ∈ uIcc 0 δ) → Cell b l A f (p,s) z) :
    Cell b l (A*δ) (fun q x => f (q,δ) x - f (q,0) x) p z := by
  let r : Hy (ℝ → (P × X) → (P × ℝ) × X) := fun s y => ((y.1,s),y.2)
  have hr (s : Hy ℝ) : AllJetAt b 1 (fun y => r s y - r s (p,0)) (p,0) := by
    simp only [r,Prod.mk_sub_mk,sub_self]
    refine .prodMk (.prodMk ?_ .zero) ?_
    · exact jet_center_fst b p 0
    · exact jet_center_snd b p 0
  have hd : AllJetAt b δ (fun y => r δ y - r 0 y) (p,0) := by
    simp only [r,Prod.mk_sub_mk,sub_self,sub_zero]
    exact .prodMk (.prodMk .zero (.const (by ugrow []))) .zero
  refine hd.comp_sub_centered (h := fun y => f y.1 (z+l • y.2)) (hr δ) (hr 0) ?_
  intro y hy
  have e : Ev (y.1.2 ∈ uIcc 0 δ ∧ r y.1.2 (p,0) = y) := by
    filter_upwards [hy] with i h
    obtain ⟨a,c,ha,hc,hac,he⟩ := h
    rw [← he]
    dsimp only [r]
    constructor
    · rw [uIcc_comm,← segment_eq_uIcc]
      exact ⟨a,c,ha,hc,hac,rfl⟩
    · refine Prod.ext (Prod.ext ?_ rfl) ?_
      · change p = a • p + c • p
        rw [← add_smul,hac,one_smul]
      · change 0 = a • (0:X) + c • (0:X)
        simp
  exact (h _ (e.mono fun a => a.1)).congr_point (e.mono fun a => a.2)

/-- If the central slice is small then a joint estimate gains on a short cell. -/
lemma cell_gain {B : Hy ℝ} {f : Hy (P → X → F)} (hf : Pulse.Joint b A f p z)
    (hl : l ≲[b] 1) (hb : A*l ≲[b] B)
    (h : AllJetAt b B (fun q => f q z) p) :
    Cell b l B f p z := by
  let u : Hy (P × X → P × X) := fun y => (y.1,z+l • y.2)
  let v : Hy (P × X → P × X) := fun y => (y.1,z)
  have hd : AllJetAt b l (fun y => u y - v y) (p,0) := by
    simp only [u,v,Prod.mk_sub_mk,sub_self,add_sub_cancel_left]
    refine .prodMk .zero ?_
    pjet [jet_snd_zero (E := X) b p]
  have hu : AllJetAt b 1 (fun y => u y - u (p,0)) (p,0) := by
    simp only [u,Prod.mk_sub_mk,smul_zero,add_zero,add_sub_cancel_left]
    refine .prodMk (jet_center_fst b p 0) ?_
    pjet [jet_snd_zero (E := X) b p,hl]
  have hv : AllJetAt b 1 (fun y => v y - v (p,0)) (p,0) := by
    simp only [v,Prod.mk_sub_mk,sub_self]
    exact .prodMk (jet_center_fst b p 0) .zero
  have t : Cell b l (A*l) (fun q x => f q x - f q z) p z := by
    refine hd.comp_sub_centered (h := fun y => f y.1 y.2) hu hv ?_
    intro y hy
    refine hf.congr_point (hy.mono fun e => Eq.symm ?_)
    simpa [u,v] using e
  simpa only [sub_add_cancel] using (t.mono hb).add (Cell.first h z)

/-- Perturbative frame. -/
structure Waver (b : Budget) (l δ : Hy ℝ) (S : Hy (P → Co)) (p : Hy P) (z : Hy X)
    : Prop extends Sturdy b l 1 S p z where
  nonzero : Ev (δ ≠ 0)
  change : Cell b l δ (fun q x => S q x - 1) p z

/-- Introduce a perturbation-size parameter between frames. -/
def perturb (δ : ℝ) (S : P → Co) : P × ℝ → Co :=
  fun q x => 1 + (q.2 / δ) • (S q.1 x - 1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma perturb_end {d : ℝ} (hd : d ≠ 0) (S : P → Co) (q : P) :
    perturb d S (q,d) = S q := by
  funext x
  simp [perturb,hd]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma perturb_zero (d : ℝ) (S : P → Co) (q : P) : perturb d S (q,0) = 1 := by
  funext x
  simp [perturb]

lemma sturdy_one (hl : Ev (0 < l)) : Sturdy b l 1 (fun _ => 1) p z :=
  ⟨.of_forall one_pos,hl, Cell.const (by ugrow []), .of_forall (by simp),
   by simp only [Pi.one_apply]; ugrow []⟩

omit [CompleteSpace F] in
lemma Cell.extra {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s : Hy Y)
    {f : Hy (P → X → F)} (hf : Cell b l A f p z) :
    Cell b l A (fun q => f q.1) (p,s) z :=
  hf.jet.probe (u := fun y => y.1.1) (v := Prod.snd) (.of_forall rfl) (.of_forall rfl)
    (jet_center_fst b (p,s) 0).fst (jet_center_snd b (p,s) 0)

namespace Waver
open SmoothBranching.Extensions

variable {S : Hy (P → Co)} (hs : Waver b l δ S p z)
include hs

lemma passes (hd : δ ≺[b] 1) {s : Hy ℝ} (hs' : s ≲[b] δ) :
    Sturdy b l 1 (perturb δ S) (p,s) z := by
  have hp : Cell b l 1 (fun q _ => q.2) (p,s) z := by
    refine .first ?_ _
    exact (AllJetAt.id (by ugrow [hd,hs'])).comp_centered (f := Prod.snd) (jet_center_snd b p s)
  have n : Near (𝓝 (1:M)) (perturb δ S (p,s) z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    change Ev (dist (perturb δ S (p,s) z) 1 < ε)
    simp only [dist_eq_norm_sub,perturb,add_sub_cancel_left,norm_smul]
    ugrow [hd,hs',hs.nonzero,hs.change.val,hε]
  refine ⟨hs.size,hs.width,?_,?_,?_⟩
  · unfold perturb
    pjet [hs.change.extra s,hp,hs.nonzero]
  · exact n.tendsto.eventually ((contDiffAt_id (𝕜 := ℝ) (n := 0)).matrix_det.continuousAt.eventually_ne (by simp))
  · simp only [inv_one]
    exact (AllJetAt.of_near (contDiffAt_id.matrix_inv (by simp)) n).val

lemma test (Q : Hy (P → Co → X → F))
    (h : ∀ T : Hy (P → Co), Sturdy b l 1 T p z → Cell b l A (fun q => Q q (T q)) p z)
    (h' : ∀ (T : Hy (P × ℝ → Co)) (s : Hy ℝ), Sturdy b l 1 T (p,s) z →
      Cell b l A (fun q => Q q.1 (T q)) (p,s) z) :
    Cell b l (A*δ) (fun q x => Q q (S q) x - Q q 1 x) p z := by
  by_cases d : 1 ≲[b] δ
  · have h₀ := h _ (sturdy_one hs.width)
    have h₁ := h _ hs.toSturdy
    pjet [h₀,h₁,d]
  · have hv (s : Hy ℝ) (e : Ev (s ∈ uIcc 0 δ)) :=
      h' _ _ (hs.passes d (s := s) (by
        have v : Ev (|s| ≤ |δ|) := e.mono fun a => abs_le.mpr
          ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans a.1,
           a.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
        ugrow [v]))
    refine (cell_gap hv).congr (hs.nonzero.mono fun ne => .of_forall fun _ => ?_)
    rw [perturb_end ne,perturb_zero]

lemma density :
    Cell b l δ (fun q x => Pulse.density (S q x) - 1) p z := by
  have h := hs.test (fun _ T x => Pulse.density (T x))
    (fun _ h => h.density_cell) (fun _ _ h => h.density_cell)
  simpa [Pulse.density] using h

lemma speed {w : Hy (P → X → N)} (hw : Cell b l 1 w p z) :
    Cell b l δ (fun q x => Pulse.speed (S q x) (w q x) - 1) p z := by
  have h := hs.test (fun q T x => Pulse.speed (T x) (w q x))
    (fun _ h => h.speed_cell hw) (fun _ _ h => h.speed_cell (hw.extra _))
  simpa [speed_one] using h

lemma principal (i j : Ix) :
    Cell b l δ (fun q x => Pulse.principal (S q x) i j - Pulse.principal 1 i j) p z := by
  have h := hs.test (fun _ T x => Pulse.principal (T x) i j)
    (fun _ h => h.principal_cell i j) (fun _ _ h => h.principal_cell i j)
  simpa using h

variable [Gravity.API] [CovarianceAPI] [Calibrated]

lemma one (i : Ix) :
    Cell b l (δ/l) (fun q => lowerOne (S q) i) p z := by
  have h := hs.test (fun _ T => lowerOne T i)
    (fun _ h => h.rates.one i) (fun _ _ h => h.rates.one i)
  simp only [lowerOne_one,sub_zero] at h
  exact h.mono (by ugrow [])

lemma zero :
    Cell b l (δ/l^2) (fun q => lowerZero (S q)) p z := by
  have h := hs.test (fun _ T => lowerZero T)
    (fun _ h => h.rates.zero) (fun _ _ h => h.rates.zero)
  simp only [lowerZero_one,sub_zero] at h
  exact h.mono (by ugrow [])

lemma sheet_sublead {w : Hy (P → N)} (hw : AllJetAt b 1 w p) :
    Cell b l (δ/l) (fun q => sublead (S q) (Profile.U (w q))) p z := by
  change Cell _ _ _ (fun q x => sublead (S q) (Profile.U (w q)) x) _ _
  simp only [sublead_U,wick]
  refine AllJetAt.neg (.sum fun i _ => ?_)
  pjet [Cell.first (l := l) hw z,hs.one i]

end Waver

lemma Cell.sqrt_near {g : Hy (P → X → ℝ)}
    (hd : Cell b l δ (fun q x => g q x - 1) p z)
    (hn : Ev (0 < g p z))
    (hs : Cell b l 1 (fun q x => √(g q x)) p z) (hl : Ev (0 < l)) :
    Cell b l δ (fun q x => √(g q x) - 1) p z := by
  have hg : Ev (∀ᶠ y in 𝓝 (p,z), 0 < g y.1 y.2) := by
    filter_upwards [hd.cd hl 0,hn] with i h n
    have c := h.continuousAt.add_const 1
    simp only [sub_add_cancel] at c
    exact c.eventually (lt_mem_nhds n)
  have hp : Ev (1 ≤ √(g p z) + 1) := .of_forall (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have e := (hs.add (.const (v := 1) (by ugrow []))).inv (by ugrow [hp]) (by ugrow [hp])
  have h : Cell b l δ (fun q x => (g q x-1)*(√(g q x)+1)⁻¹) p z := by pjet [hd,e]
  refine h.congr (hg.mono fun e => e.mono fun _ a => ?_)
  rw [← div_eq_mul_inv]
  refine (eq_div_iff (by positivity)).2 ?_
  rw [sub_mul, mul_add, ← sq, Real.sq_sqrt a.le]
  ring

namespace RideCell

variable {w : Hy (P → N)} {S : Hy (P → Co)}
  (h : RideCell b l 1 1 (fun q => sheet (w q)) S p z) (hs : Waver b l δ S p z)
include h hs

lemma sheet_mass :
    Cell b l δ (fun q x => (sheet (w q)).mass (S q) x - 1) p z := by
  have t := hs.speed h.w
  have prod : Cell b l δ (fun q x =>
      (density (S q x)-1) * (sheet (w q)).rate (S q) x +
      (speed (S q x) ((sheet (w q)).w x) - 1)) p z := by
    pjet [hs.density,t,h.rate]
  change Cell b l δ (fun q x =>
    (density (S q x)-1) * (sheet (w q)).rate (S q) x +
    ((sheet (w q)).rate (S q) x - 1)) p z at prod
  simp only [sub_mul,one_mul,sub_add_sub_cancel] at prod
  have c := h.mass
  have e : ∀ w, (sheet w).area = fun _ => 1 := fun _ => rfl
  change Cell b l (1*1) (fun q x => (sheet (w q)).mass (S q) x) p z at c
  simp only [Front.mass,e,mul_one] at c ⊢
  exact prod.sqrt_near (h.ride.mono fun a => mul_pos a.density_pos a.rate_pos) c h.width

lemma sheet_inv :
    Cell b l δ (fun q x => ((sheet (w q)).mass (S q) x)⁻¹ - 1) p z := by
  have t : Cell b l δ (fun q x =>
      -((sheet (w q)).mass (S q) x - 1) * ((sheet (w q)).mass (S q) x)⁻¹) p z := by
    pjet [h.sheet_mass hs,h.inv_mass]
  refine t.congr ?_
  filter_upwards [h.ride,h.mass.cd h.width 0] with i a c
  filter_upwards [c.continuousAt.eventually_ne a.mass_pos.ne'] with y n
  rw [neg_sub,sub_mul,one_mul,mul_inv_cancel₀ n]

lemma sheet_skin :
    Cell b l δ (fun q x => (sheet (w q)).skin (S q) x - tt (w q)) p z := by
  have t : Cell b l δ (fun q x =>
      (((sheet (w q)).mass (S q) x)⁻¹ - 1) • tt ((sheet (w q)).w x)) p z := by
    pjet [h.sheet_inv hs,h.patch_tt]
  simp only [sub_smul,one_smul] at t
  exact t

lemma sheet_twist [Gravity.API] [CovarianceAPI] [Calibrated] (hw : AllJetAt b 1 w p) :
    Cell b l (δ/l) (fun q => (sheet (w q)).twist (S q)) p z := by
  refine h.twist_of ((hs.sheet_sublead hw).mono (by ugrow [])) fun i => ?_
  simp only [mul_one]
  refine ((h.sheet_skin hs).pd h.width i).congr (.of_forall (.of_forall fun _ => ?_))
  simp only [pd,fderiv_sub_const]

end RideCell

lemma jet_trig_near {g : Hy (P → ℝ)} (hg : AllJetAt b 1 g p)
    (hd : AllJetAt b δ g p) :
    AllJetAt b δ (fun q => Real.sin (g q)) p ∧
    AllJetAt b δ (fun q => Real.cos (g q) - 1) p := by
  have r (s : ℝ → ℝ) (hs : ∀ x : Hy ℝ, AllJetAt b 1 s x) :
      AllJetAt b δ (fun q => s (g q) - s 0) p := by
    have dif : AllJetAt b δ (fun q => g q - 0) p := by simpa
    simpa only [one_mul] using dif.comp_sub hg .zero fun x _ => hs x
  constructor
  · simpa using r Real.sin fun x => (jet_trig (g := fun y => y) (jet_center b x)).1
  · simpa using r Real.cos fun x => (jet_trig (g := fun y => y) (jet_center b x)).2

namespace RideCell

variable {w : Hy (P → N)} {S : Hy (P → Co)}
  (h : RideCell b l 1 1 (fun q => sheet (w q)) S p z) (hs : Waver b l δ S p z)
include h hs

lemma sheet_play {θ : Hy (P → X → ℝ)}
    (ht : Cell b l 1 θ p z) (hd : Cell b l δ θ p z)
    {g : Hy (P → Fabric)} (hg : Cell b l A g p z) :
    Cell b l (A*δ) (fun q x =>
      (sheet (w q)).play (S q) (θ q) (g q) x - tt (w q) *ᵥ g q x) p z := by
  obtain ⟨sa,ca⟩ := jet_trig_near ht.neg hd.neg
  have wt : Cell b l 1 (fun q _ => tt (w q)) p z := h.patch_tt
  have ws : Cell b l 1 (fun q _ => spin (w q)) p z := h.patch_spin
  have rr : Cell b l δ (fun q x => rot (w q) (-θ q x) - tt (w q)) p z := by
    have e (a : ℝ) (b c : D) : a • b + c - b = (a-1) • b + c := by
      rw [add_sub_right_comm,sub_smul,one_smul]
    simp only [rot,e]
    pjet [sa,ca,wt,ws]
  have eq : Cell b l (A*δ) (fun q x =>
      ((sheet (w q)).mass (S q) x)⁻¹ •
        ((rot (w q) (-θ q x) - tt (w q)) *ᵥ g q x) +
      (((sheet (w q)).mass (S q) x)⁻¹ - 1) • (tt (w q) *ᵥ g q x)) p z := by
    pjet [h.inv_mass,h.sheet_inv hs,rr,wt,hg]
  simp only [sub_mulVec,smul_sub,sub_smul,one_smul,sub_add_sub_cancel] at eq
  exact eq

end RideCell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
