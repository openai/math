module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIDispBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Proof of graph norm calculus

Compare ADS X local and X flat.
Near the cone, the path operator agrees to order zero with
the reduced operator `opPi`. Away from the cone both operators
are elliptic on fields with that support: a direct comparison
with their free versions proves this, even though some symbols
are rough at the axis.

First we establish norm calculations. Symbolic calculus
then controls the commutators with the smooth cone cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Graph

set_option autoImplicit false

noncomputable section

section
open scoped FilterAll Ultra.Auction

open RM Micro Ultra Front

abbrev Op := COp WaveIx WaveIx

/-! ## Spectral ellipticity off cone -/

/-- Either flattened or plain dispersion. -/
def disp : Bool → Sense → ℝ → ℝ → ℝ
  | true => freeDisp
  | false => fun s t n => s.val * t - n

def K (a : ℝ) : ℝ := 1 + 4 * a⁻¹

variable {a : ℝ} {s : Sense} {t n : ℝ}

theorem K_pos (ha : 0 < a) : 0 < K a :=
  add_pos zero_lt_one (mul_pos (by norm_num) (inv_pos.mpr ha))

theorem disp_lo (b) (ha : a < 1) (hn : 0 < n)
    (h : a * n < |s.val * t - n|) :
    a * n < |disp b s t n| ∧ |t| ≤ |disp b s t n| + n := by
  cases b
  · have ht := abs_add_le (s.val * t - n) n
    rw [sub_add_cancel, abs_mul, Sense.abs_val, one_mul, abs_of_pos hn] at ht
    exact ⟨h, ht⟩
  · have g := abs_le_freeDisp (s := s) (t := t) hn.le
    rw [disp]
    refine ⟨?_, g⟩
    rcases le_total |t| (3 * n) with ht | ht
    · rwa [freeDisp_eq ht]
    · linarith only [ht, g, mul_lt_mul_of_pos_right ha hn, hn]

section
variable [Period]

theorem lam_upper (k) : lam k ≤ |tau k.1| + slam k.2 := by
  apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (slam_pos _).le)
  rw [lam_sq, add_sq, sq_abs]
  linarith only [mul_nonneg (abs_nonneg (tau k.1)) (slam_pos k.2).le]

def dispOp (b : Bool) : Op :=
  csp fun s l n => disp b s (tau l) n

open Classical in
def param (b : Bool) (a : ℝ) : Op :=
  csp fun s l n => if coneOK a s l n then 0 else ((disp b s (tau l) n : ℝ) : ℂ)⁻¹

variable [JointAPI]

theorem param_left (b) (ha : 0 < a) (ha' : a < 1) :
    param b a ⊚ dispOp b = 1 - coneCut a := by
  rw [param, dispOp]
  joint_norm
  refine cjoint_congr fun s l n m _ => ?_
  split
  · rw [sub_self, zero_mul]
  · rename_i hc
    have hn := waveFreq_pos n m
    rw [sub_zero, inv_mul_cancel₀]
    exact_mod_cast abs_pos.mp ((mul_pos ha hn).trans (disp_lo b ha' hn (lt_of_not_ge hc)).1)

theorem param_mbd (b) (ha : 0 < a) (ha' : a < 1) :
    MBd 1 (full 1) (param b a) (K a) := by
  rw [param, csp_eq]
  refine mbd_cjoint _ (K_pos ha).le fun q p m ht _ hd hm => ?_
  rw [full_apply, lam_congr ht hd, Real.rpow_one, Wt.one_apply, mul_one]
  split
  · rw [norm_zero, mul_zero]
    exact (K_pos ha).le
  · rename_i hc
    have hn := waveFreq_pos (S3.deg p.1.2) m
    have ⟨h₁, h₂⟩ := disp_lo b ha' hn (lt_of_not_ge hc)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      ← div_eq_mul_inv, div_le_iff₀ ((mul_pos ha hn).trans h₁), K]
    linarith only [lam_upper p.1, h₂, (lt_inv_mul_iff₀ ha).mpr h₁, slam_le_waveFreq hm]

theorem param_left_apply (b) (ha : 0 < a) (ha' : a < 1) {x} (hx : coneCut a x = 0) :
    param b a (dispOp b x) = x := by
  have hr : (param b a).RowFin := by
    rw [param, csp_eq]
    exact rowFin_cjoint _
  rw [← hr.mul_ap, param_left b ha ha', MatOp.sub_ap, MatOp.one_ap, hx, sub_zero]

/-- Ellipticity by perturbation off cone.
The parametrix for the free operator gives
`‖x‖_{H¹} ≤ K ‖D x‖₂ + (1/2)‖x‖_{H¹}`. -/
theorem elliptic {D : Op} (b) (ha : 0 < a) (ha' : a < 1)
    (hD : MBd (full 1) 1 (D - dispOp b) ((K a)⁻¹ * 2⁻¹))
    {x} (hx : Fits (full 1) x) (hc : coneCut a x = 0)
    {A : ℝ} (hy : Ball 1 (D x) A) :
    Ball (full 1) x (2 * K a * A) := by
  have z := hy.sub (hD.ap hx.self)
  rw [MatOp.sub_ap, sub_sub_cancel] at z
  have z' := ((param_mbd b ha ha').ap z).wnorm_le
  rw [param_left_apply b ha ha' hc, mul_add, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (K_pos ha).ne', one_mul] at z'
  exact hx.self.mono (by linarith only [z'])

end

/-! ## General graph norm bounds -/

variable {b : Budget} {D T : Hy Op} {A : Hy ℝ} {x : Hy Wave}

theorem L2_bound (hT : OMB b 1 1 T A) (hx : Ev (Fits 1 x)) :
    wnorm 1 (T x) ≲[b] A * wnorm 1 x :=
  (hT.ap (.of_ball (filter_all _ => (¡hx).self))).norm

section
variable [HPeriod]

theorem fits_l2 (hx : Ev (Fits (full 1) x)) : Ev (Fits 1 x) :=
  filter_all _ => (¡hx).wmono (full.one_le zero_le_one)

theorem graph_self (D : Hy Op) (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    OBall b 1 x (Xgraph D R x) :=
  .of_ball (filter_all _ => (¡(fits_l2 hx)).self.mono (wnorm_le_Xgraph ..))

theorem graph_D (hD : Ev (MMaps (full 1) 1 D))
    (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    OBall b 1 (D x) (Xgraph D R x) :=
  .of_ball (filter_all _ => ((¡hD).ap ¡hx).self.mono (D_le_Xgraph ..))

theorem graph_comm (hD : Ev (MMaps (full 1) 1 D))
    (hT : OMB b 1 1 T A) (h₁ : Ev (MMaps (full 1) (full 1) T))
    (hc : OMB b 1 1 (D ⊚ T - T ⊚ D) A)
    (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    OBall b 1 (D (T x)) (A * Xgraph D R x) := by
  refine ((hc.ap (graph_self D R hx)).add (hT.ap (graph_D hD R hx))).congr ?_
  filter_upwards [hD, hT.maps, h₁, hx] with i hd ht h₁ hi
  rw [MatOp.sub_ap, hd.mul_ap h₁ hi, ht.mul_ap hd hi, sub_add_cancel]

/-- A bounded commutator gives boundedness in the graph norm.
Indeed `D (T x)` is controlled (in L²) by `x` and `D x`. -/
theorem graph_operator (hD : Ev (MMaps (full 1) 1 D))
    (hT : OMB b 1 1 T A) (h₁ : Ev (MMaps (full 1) (full 1) T))
    (hc : OMB b 1 1 (D ⊚ T - T ⊚ D) A)
    (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    Xgraph D R (T x) ≲[b] A * Xgraph D R x := by
  refine .add ?_ (graph_comm hD hT h₁ hc R hx).norm
  refine .trans (.mul (.refl (pathMass R)) (L2_bound hT (fits_l2 hx))) ?_
  refine .trans (.of_ev_eq (.of_forall (mul_left_comm _ _ _))) ?_
  exact .mul .rfl (.of_le (.of_forall (mul_nonneg (pathMass_nonneg _) (wnorm_nonneg ..)))
    (.of_forall (mass_wnorm_le_Xgraph ..)))

theorem X_operator (hD : Ev (MMaps (full 1) 1 D))
    (hT : OMB b 1 1 T A) (h₁ : Ev (MMaps (full 1) (full 1) T))
    (hc : OMB b 1 1 (D ⊚ T - T ⊚ D) A)
    (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    Xr D R (T x) ≲[b] A * Xr D R x :=
  Xr_interpolate_budget D R D R (fun u => T u)
    (.of_forall (fun _ _ _ _ => map_add _ _ _))
    (filter_all _ => fun _ hu => (¡h₁).ap hu)
    (fun _ hu => L2_bound hT (fits_l2 hu))
    (fun _ hu => graph_operator hD hT h₁ hc R hu) hx

theorem dual_operator (hT : Ev (MMaps 1 1 T)) (h₁ : Ev (MMaps (full 1) (full 1) T†))
    (R : Hy ℝ)
    (hX : ∀ u : Hy Wave, Ev (Fits (full 1) u) →
      Xr D R (T† u) ≲[b] A * Xr D R u)
    (hx : Ev (Fits 1 x)) :
    XdualR D R (T x) ≲[b] A * XdualR D R x := by
  apply XdualR_le_unit_budget
  intro u hu hl
  have h : Xr D R (T† u) ≲[b] A :=
    (hX u hu).trans (.mul_right .rfl (.of_le (.of_forall (Xr_nonneg ..)) hl))
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (h.mul .rfl)
  filter_upwards [hT, h₁, hx, hu, fits_l2 hu] with i ht h₁ hi hj hj'
  rw [ht.law' hi (by rwa [inv_one])]
  exact pair_le_Xr _ _ (h₁.ap hj) hi

theorem X_compare {D' : Hy Op} (R : Hy ℝ)
    (h : ∀ y : Hy Wave, Ev (Fits (full 1) y) →
        Xgraph D R y ≲[b] Xgraph D' R y)
    (hx : Ev (Fits (full 1) x)) :
    Xr D R x ≲[b] Xr D' R x := by
  suffices Xr D R x ≲[b] 1 * Xr D' R x by simpa only [one_mul]
  refine Xr_interpolate_budget D' R D R id
    (.of_forall (fun _ _ _ _ => rfl)) (.of_forall (fun _ h => h)) ?_ ?_ hx
  · intros; simp only [one_mul, id_eq]; exact .rfl
  · intro y hy; simpa only [one_mul, id_eq] using h y hy

end

/-! ## Comparison by freeness away from cone -/

section
variable [HPeriod]

/-- Small perturbation of a free operator, with order-zero commutator
with the cone cutoff. -/
structure Free (D : Hy Op) : Prop where
  bound : OMB .base (full 1) 1 D 1
  close : ∃ c, ∀ ε : ℝ, 0 < ε → Ev (MBd (full 1) 1 (D - dispOp c) ε)
  comm {a d : ℝ} (ha : 0 < a) (had : a < d) (hd : d ≤ 0.8) :
    OMB .base 1 1 (D ⊚ coneBump a d - coneBump a d ⊚ D) 1

variable [JointAPI] {d : ℝ}

/-- Control off cone by graph.
First estimate the operator applied to the cutoff field, via the
bounded commutator. Then invoke ellipticity on the complement. -/
theorem Free.off (h : Free D)
    (ha : 0 < a) (had : a < d) (hd : d ≤ 0.8)
    (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    OBall .base (full 1) (x - coneBump a d x) (Xgraph D R x) := by
  have hC : OMB .base 1 1 (coneBump a d) 1 :=
    .of_mbd (.of_forall (by intro _; simpa only [SobWt.zero] using mbd_coneBump_full a d 0))
  have hC₁ : Ev (MMaps (full 1) (full 1) (coneBump a d)) :=
    .of_forall (mbd_coneBump_full _ _ _).maps
  have hb : OBall .base 1 (D (coneBump a d x)) (Xgraph D R x) := by
    simpa only [one_mul] using graph_comm h.bound.maps hC hC₁ (h.comm ha had hd) R hx
  obtain ⟨B, hB, hcost⟩ := ((graph_D h.bound.maps R hx).sub hb)
  obtain ⟨c, hc⟩ := h.close
  refine ⟨2 * K a * B, ?_, (.mul_left (.const _) hcost)⟩
  filter_upwards [hx, hC₁, hB,
      hc _ (mul_pos (inv_pos.mpr (K_pos ha)) (inv_pos.mpr zero_lt_two))]
    with i hi hm hg he
  refine elliptic c ha ((had.trans_le hd).trans (by norm_num)) he
    (hi.sub (hm.ap hi)) ?_ (by rw [map_sub]; exact hg)
  have hz := congrArg MatOp.dag (coneBump_inner had)
  rw [MatOp.dag_mul, dag_coneCut, dag_coneBump] at hz
  rw [map_sub, ← (rowFin_coneCut _).mul_ap, hz, sub_self]

/-- Comparison with another graph if the operators agree to
order zero on the cone. -/
theorem Free.compare {D' : Hy Op} (h : Free D)
    (h' : OMB .base (full 1) 1 D' 1)
    (hs : OMB .base 1 1 ((D' - D) ⊚ coneBump 0.2 0.3) 1)
    (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    Xgraph D' R x ≲[.base] Xgraph D R x := by
  have hdiff : OBall .base 1 ((D' - D) x) (Xgraph D R x) := by
    have hoff := h.off (a := 0.2) (d := 0.3) (by norm_num) (by norm_num) (by norm_num) R hx
    have hz := ((h'.sub h.bound).ap hoff).add (hs.ap (graph_self D R hx))
    simp only [one_mul] at hz
    refine hz.congr ?_
    filter_upwards [(h'.sub h.bound).maps, hx] with i hm hi
    rw [hm.mul_ap (mbd_coneBump_full _ _ _).maps hi, map_sub, sub_add_cancel]
  have hD : OBall .base 1 (D' x) (Xgraph D R x) := by
    simpa only [MatOp.sub_ap, sub_add_cancel] using hdiff.add (graph_D h.bound.maps R hx)
  exact .add (.of_le (.of_forall (mul_nonneg (pathMass_nonneg _) (wnorm_nonneg ..)))
    (.of_forall (mass_wnorm_le_Xgraph ..))) hD.norm

end

/-! ## Identities for the concrete operators -/

section
variable [JointAPI]

theorem shift_tau [HPeriod] : Shift .base 1 1 .F .F senseTau where
  bound s := by
    simp only [Lane.wt_F]
    refine .of_mbd (.of_forall ?_)
    intro _
    joint_norm
    refine mbd_cjoint _ zero_le_one fun q p _ ht _ hd _ => ?_
    rw [full_apply, full_apply, lam_congr ht hd, one_mul, Real.rpow_add (lam_pos _),
      Real.rpow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Sense.abs_val,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_tau_le _).trans (tlam_le_lam _))
      (Real.rpow_nonneg (lam_pos _).le _)

theorem disp_plain [Period] : dispOp false = senseTau - waveOp := by
  rw [dispOp]
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => by rw [disp, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast]

variable [Request] [Design] [Scene] [Kit] [KitBasic]

theorem dag_path : Ev (opPath† = opPath) := by
  filter_upwards [KitBasic.h_dag] with i hi
  rw [opPath, MatOp.dag_sub, hi]
  congr 1
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => by rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

theorem path_match {d} (had : a < d) (hd : d ≤ 0.8) :
    Ev ((opPi - opPath) ⊚ coneBump a d = opB ⊚ coneBump a d) := by
  filter_upwards [KitBasic.pi_cone] with i hi
  have hb := colFin_coneBump a d
  have hc : coneCut 0.8 ⊚ coneBump a d = coneBump a d := by
    rw [← coneBump_outer had, ← hb.mul_assoc, coneCut_mul_coneCut hd]
  rw [MatOp.sub_mul, ← hc, ← hb.mul_assoc, hi, hb.mul_assoc,
    MatOp.add_mul, add_sub_cancel_left]

theorem path_comm_eq {d} (had : a < d) (hd : d ≤ 0.8) :
    Ev (opPath ⊚ coneBump a d - coneBump a d ⊚ opPath =
      opPi ⊚ coneBump a d - coneBump a d ⊚ opPi -
        (opB ⊚ coneBump a d - coneBump a d ⊚ opB)) := by
  filter_upwards [KitBasic.pi_dag, KitBasic.b_dag, dag_path, path_match had hd] with i h g j k
  have k' := congrArg MatOp.dag k
  rw [MatOp.dag_mul, MatOp.dag_sub, h, j, MatOp.dag_mul, dag_coneBump, g] at k'
  rw [← k', ← k, MatOp.sub_mul, MatOp.mul_sub, sub_sub_sub_comm
    (opPi ⊚ coneBump a d) (opPath ⊚ coneBump a d), sub_sub_cancel]

end

variable [Request] [Design] [Scene] [Kit]

/-! ## Commuting a sign-diagonal symbol past the reduction -/

def Diagonal (a : Hy (FSym WaveIx WaveIx)) : Prop :=
  Ev (∀ q ζ, 1 < ‖ζ‖ → ∀ i j : WaveIx, i.1 ≠ j.1 → a q ζ i j = 0)

def Lowers : Prop :=
  ∀ {b : Budget} {A : Hy ℝ} {T : Hy Op} {a},
    Principal b A 0 T a → Diagonal a →
    Rough b A 0 .F .F (opPi ⊚ T - T ⊚ opPi)

-- Commute the paired completions: the order-one principal vanishes,
-- since opPi is scalar on each sign.

theorem lowers [Stage] [KitSym] [Gloss] [KitGloss] [SeamAPI] [PairAPI] [SymbolAPI] :
    Lowers := by
  intro b A T a ht hd
  have p := KitGloss.pi.toPaired.mono_budget b.base_le
  have t := Paired.smooth_ff (k := 2) ht.smooth
  have l := p.mul t
  have r := t.mul p
  simp only [one_mul, add_zero] at l
  simp only [mul_one, zero_add] at r
  let g : Hy (Bool → FSym WaveIx WaveIx) := fun s q ζ =>
    splitSym symPi s q ζ * a q ζ - a q ζ * splitSym symPi s q ζ
  rw [← sub_self (1 : ℝ)]
  refine (l.sub r).lower_ff (by norm_num) (a := g) ?_ ?_
  · intro s
    have h := (KitGloss.pi.principal s).mono_budget b.base_le
    have l := h.mul ht
    have r := ht.mul h
    simp only [one_mul, add_zero] at l
    simp only [mul_one, zero_add] at r
    exact l.sub r
  · filter_upwards [hd] with _ hi
    intro s q _ ζ hz
    refine sub_eq_zero.mpr ?_
    ext i j : 1
    rw [splitSym, symPi, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : i.1 = j.1
    · rw [h, mul_comm]
    · rw [hi q ζ hz _ _ h, zero_mul, mul_zero]

/-! ## The graph calculus -/

variable [RoughAPI]

theorem maps_one (h : Steady b A T) : Ev (MMaps (full 1) (full 1) T) :=
  (h.shift.omb (by norm_num : (1 : ℝ) + 0 ≤ 1)).maps

theorem steady_of_comm (h : Shift b A 0 .F .F T)
    (g : Ev (opPi ⊚ T = T ⊚ opPi)) : Steady b A T :=
  ⟨h, Shift.zero.congr (g.mono fun hi => (sub_eq_zero.mpr hi).symm)⟩

theorem steady_of_sym (hl : Lowers) {a} (h : Principal b A 0 T a)
    (ha : Diagonal a) : Steady b A T :=
  ⟨h.smooth.shift, (hl h ha).shift⟩

theorem steady_scalar [SymbolAPI] (hl : Lowers)
    {f : Hy (ESU → ℂ)} (h : Coeff b A f) : Steady b A (scalarOp f) := by
  refine steady_of_sym hl h.principal_scalarOp (.of_forall fun _ _ _ i j hij => ?_)
  dsimp only
  rw [Matrix.smul_apply, Matrix.one_apply_ne (ne_of_apply_ne _ hij), smul_zero]

theorem steady_mul [KitCost] {U : Hy Op} {B : Hy ℝ}
    (h : Steady b A T) (g : Steady b B U) : Steady b (A * B) (T ⊚ U) := by
  refine ⟨by simpa only [zero_add] using h.shift.mul g.shift, ?_⟩
  have s := (h.comm.mul g.shift).add (h.shift.mul g.comm)
  rw [zero_add] at s
  refine s.congr ?_
  have a := h.shift.ready
  have b := g.shift.ready
  have c := KitCost.pi.shift.ready
  filter_upwards [c.mul_assoc a b, a.mul_assoc c b, a.mul_assoc b c] with _ e f g
  rw [MatOp.sub_mul, MatOp.mul_sub, e, f, g, sub_add_sub_cancel]

variable [KitBasic]

theorem steady_dag (h : Steady b A T) : Steady b A T† := by
  refine ⟨h.shift.dag, h.comm.dag.neg.congr (KitBasic.pi_dag.mono fun hp => ?_)⟩
  rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, hp, neg_sub]

variable [KitCost] [ConeAPI] [JointAPI]

def ConeComm (D : Hy Op) : Prop :=
  ∀ {a d : ℝ}, 0 < a → a < d → d ≤ 0.8 →
    Rough .base 1 0 .F .F (D ⊚ coneBump a d - coneBump a d ⊚ D)

/-- Free estimates and equivalence. -/
structure Compare : Prop where
  shift : Shift .base 1 1 .F .F opPath
  path : Free opPath
  comm : ConeComm opPath
  graph (R : Hy ℝ) {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xgraph opPath R x ≐[.base] Xgraph opPi R x

omit [Request] [Design] [Scene] [Kit] [RoughAPI] [KitBasic] [KitCost] [ConeAPI] [JointAPI] in
theorem diagBump (a d : ℝ) : Diagonal (fun _ => coneDiag a d) :=
  .of_forall fun _ _ _ _ _ hij => Matrix.diagonal_apply_ne _ (ne_of_apply_ne _ hij)

theorem compare [Stage] [Harness.Path] (hl : Lowers) (small : kitSize ≺ 1) : Compare := by
  have B := KitCost.b.mono (by aprice [small] : kitSize ≲[.base] 1)
  have c : ConeComm opPi := fun ha had hd =>
    hl (principal_cone ha had (hd.trans_lt (by norm_num))) (diagBump ..)
  have c' : ConeComm opPath := by
    intro _ _ ha had hd
    have r := rough_cone ha had (hd.trans_lt (by norm_num)) .F .F
    have h := (B.mul r).sub (r.mul B)
    simp only [one_mul, zero_add] at h
    exact ((c ha had hd).sub h).congr ((path_comm_eq had hd).mono fun h => h.symm)
  have free {D : Hy Op} (b) (hs : Shift .base 1 1 .F .F D) (hc : ConeComm D)
      (hd : Shift .base kitSize 1 .F .F (D - dispOp b)) : Free D := by
    refine ⟨hs.omb_one, ⟨b, ?_⟩, fun ha had hd => (hc ha had hd).shift.l2⟩
    intro ε hε
    obtain ⟨v, hv, he⟩ := hd.omb_one
    have : Ev (v ≤ ε) := by aprice [small, he, hε]
    filter_upwards [hv, this] with _ h e using MBd.mono h e
  have p := free true KitCost.pi.shift c KitCost.pi_sub.shift
  have t := Harness.Path.tension
  have hs : Shift .base 1 1 .F .F opPath := shift_tau.sub t.shift
  have q := free false hs c' (t.sub.neg.congr (.of_forall (by
    intro _
    rw [opPath, disp_plain, sub_sub_sub_cancel_left, neg_sub])))
  refine ⟨hs, q, c', fun R x hx => ?_⟩
  have e := B.shift.mul
    (rough_cone (by norm_num : (0:ℝ) < 0.2)
      (by norm_num : (0.2:ℝ) < 0.3) (by norm_num) .F .F).shift
  simp only [one_mul, zero_add] at e
  have g := e.congr ((path_match (by norm_num) (by norm_num)).mono fun h => h.symm)
  have g' := g.neg
  simp only [← MatOp.neg_mul, neg_sub] at g'
  exact ⟨p.compare q.bound g'.l2 R hx, q.compare p.bound g.l2 R hx⟩

omit [RoughAPI] [KitBasic] [ConeAPI] [JointAPI] [KitCost] in
theorem Compare.Xr (c : Compare) (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    Xr opPath R x ≐[.base] Xr opPi R x :=
  ⟨X_compare R (fun _ h => (c.graph R h).1) hx, X_compare R (fun _ h => (c.graph R h).2) hx⟩

omit [KitBasic] [ConeAPI] [JointAPI] in
theorem bound (c : Compare) (h : Steady b A T) (R : Hy ℝ) (hx : Ev (Fits (full 1) x)) :
    Xr opPath R (T x) ≲[b] A * Xr opPath R x := by
  have hy : Ev (Fits (full 1) (T x)) :=
    filter_all _ => (¡(maps_one h)).ap ¡hx
  exact ((c.Xr R hy).1.mono b.base_le).trans ((X_operator
    KitCost.pi.shift.omb_one.maps h.shift.l2 (maps_one h) h.comm.l2 R hx).trans
    (.mul .rfl ((c.Xr R hx).2.mono b.base_le)))

theorem graphAPI [GalaxyAPI] [SymbolAPI] (hl : Lowers) (c : Compare)
    (hr : ∀ r, Shift .base 1 0 .F .F (reflectWave r)) :
    GraphAPI where
  shift_path := c.shift
  graph_equiv := c.graph
  X_equiv R _ hx := c.Xr R hx
  comm_path_cone := c.comm
  graph_off_cone ha had hd _ hx := c.path.off ha had hd 1 hx
  of_principal := steady_of_sym hl
  steady_scalar := steady_scalar hl
  steady_cone ha had hd := steady_of_sym hl (principal_cone ha had hd) (diagBump ..)
  steady_projectTT := steady_of_comm
    ⟨fun s => by
      rw [add_zero]
      exact .of_mbd (.of_forall (mbd_projectTT_full s))⟩ KitBasic.pi_tt
  steady_reflect r := steady_of_comm (hr r) (KitBasic.pi_reflect r)
  steady_film i := steady_scalar hl (coeff_filmFn _ i)
  steady_pane i := steady_scalar hl (coeff_paneFn _ i)
  steady_Wide i := steady_scalar hl (coeff_WideFn _ i)
  dag := steady_dag
  mul := steady_mul
  graph {b _ T} h R x hx := by
    have hy : Ev (Fits (full 1) (T x)) :=
      filter_all _ => (¡(maps_one h)).ap ¡hx
    exact ((c.graph R hy).1.mono b.base_le).trans ((graph_operator
      KitCost.pi.shift.omb_one.maps h.shift.l2 (maps_one h) h.comm.l2 R hx).trans
      (.mul .rfl ((c.graph R hx).2.mono b.base_le)))
  bound h R _ hx := bound c h R hx
  dual h R _ hx := dual_operator h.shift.l2.maps (maps_one (steady_dag h)) R
    (fun _ => bound c (steady_dag h) R) hx

public theorem provide [GalaxyAPI] [SymbolAPI] [Stage] [Harness.Path]
    [KitSym] [Gloss] [KitGloss] [SeamAPI] [PairAPI] [MirrorOK] :
    GraphAPI :=
  graphAPI lowers (compare lowers kitSize_small) fun r => MirrorOK.wave.shift r .F

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Graph.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Graph
