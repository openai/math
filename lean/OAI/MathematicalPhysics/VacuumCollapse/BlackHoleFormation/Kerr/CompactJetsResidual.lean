module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactJetsRaw
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stationary

/-!
# Pointwise estimates: approximate vacuum identities
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open Jet

open SmoothBranching

/-!
## Quadratic identities for curvature jets

The tower at each order is good (satisfies the Bianchi symbol and symmetry)
modulo **universal quadratic expressions** in strictly lower jets with
a gain of two orders. We give this in a separating form: finitely many
linear tests for goodness, and the result of applying each test to the tower
is such an expression.

In fact we can ensure a covariance property of the tests. This means we
can differentiate an identity covariantly to get one at next order. Starting
with Bianchi (an identity with zero RHS) and Ricci commutation (an identity
for an outer-slot curl), this generates enough identities.

We don't have to choose invariant complements, or construct canonical
equivariant projection operators. The infinitesimal action on the target
of each test is arbitrary, as long as the operators involved intertwine
with it.
-/

/-!
### Vacuum identities: Bianchi and Ricci commutation

Using the Cartan vacuum equations in jet form, the physical frame satisfies
the torsion equation, and the first-order curvature jet satisfies the Bianchi
symbol constraint. At every order, the curl (antisymmetrization) of the tower
in its two outer slots is given by the action of the curvature.
-/

lemma C.decode_action (m : LorAlg) (w : Tensor 0) :
    decode (action 0 m w) = infrot m (decode w) :=
  Spin.toTwo_act m (spin w)

namespace Sheet

open C

variable {d : Drum} (s : Sheet d)

lemma project_gamma [UIdx] (y : d.zone.Loc) (i j : Fin 4) :
    P i s.frame.Γ y j = pd i (fun z => pconn (s.h.u z) j) y.val := by
  have h : Zone.Represents s.frame.Γ.run (Phy.gamma ∘ s.h.u) :=
    ⟨fun z => (Phy.gamma_cd (s.phyReg z)).comp z.val (s.valid.cd z.property), fun _ => rfl⟩
  rw [← (h.P i).eq y]
  exact (pd_apply ((h.cd y).differentiableAt (by simp)) j).symm

public theorem frame_valid [CartanAPI] : s.frame.Valid where
  inv := s.frame_inv
  dens _ := rfl
  torsion y := by
    have h : Zone.Represents s.frame.θ.run (Phy.theta ∘ s.h.u) :=
      ⟨fun z => (Phy.theta_cd (s.phyReg z)).comp z.val (s.valid.cd z.property), fun _ => rfl⟩
    rw [← funext fun i => (h.P i).eq y]
    exact Phy.torsionFree (s.valid.vac y.property) (s.phyReg y).omega

variable {n : ℕ}

/-- Covariant differentiation in a coordinate direction. -/
def nabla (i : Fin 4) (t : Jet d.zone (Tensor n)) :=
  P i t + bilin (connAt n i) s.frame.Γ t

lemma nabla_J (i : Fin 4) :
    s.nabla i (s.J n) = bilin (pullAt n i) s.frame.θ (s.J (n+1)) :=
  Jet.ext fun y => (eq_sub_iff_add_eq.mp (s.P_J n i y))

variable [CartanAPI] [UIdx] (y : d.zone.Loc)

theorem decode_J :
    decode (s.J 0 y) = pweyl (s.u y) :=
  Spin.toTwo_ofTwo ((CartanAPI.isWeyl (s.valid.vac y.property)).smul _)

lemma decode_P_J (i : Fin 4) :
    decode (P i (s.J 0) y) = pd i (pweyl ∘ s.h.u) y.val := by
  have h : Zone.Represents (Jet.map decode (s.J 0)).run (pweyl ∘ s.h.u) :=
    ⟨fun z => (Phy.pweyl_cd (s.phyReg z)).comp z.val (s.valid.cd z.property),
      fun z => (s.decode_J z).symm⟩
  rw [(h.P i).eq y, P, P, D_map, run_map]

lemma decode_nabla (i : Fin 4) :
    Spin.toTwo (spin (s.nabla i (s.J 0) y)) = pbw s.h.u y.val i := by
  change decode (P i (s.J 0) y + action 0 (s.frame.Γ y i) (s.J 0 y)) = _
  have u : s.u y = s.h.u y.val := rfl
  have Γ : s.frame.Γ y = pconn (s.h.u y.val) := rfl
  rw [map_add, decode_P_J, decode_action, decode_J, u, Γ, pbw]

theorem bianchi : s.J 1 y ∈ good 0 := by
  change pushJet 0 (s.frame.e y) (fun i => s.nabla i (s.J 0) y) ∈ good 0
  rw [good_zero_iff]
  simp only [row_pushJet, map_sum, map_smul]
  refine Spin.good_of_pull (fun i => spin (s.nabla i (s.J 0) y))
    _ _ (s.frame_inv y) fun i j k => ?_
  rewrite [decode_nabla, decode_nabla, decode_nabla]
  exact CartanAPI.pbianchi (s.valid.vac y.property) (s.phyReg y).omega i j k

theorem curvature (i j : Fin 4) :
    P i s.frame.Γ y j - P j s.frame.Γ y i + (s.frame.Γ y i).br (s.frame.Γ y j) =
      on₂ (decode (s.J 0 y)) ((s.frame.θ y).col i) ((s.frame.θ y).col j) := by
  rw [project_gamma, project_gamma, decode_J]
  exact CartanAPI.pcurvature (s.valid.vac y.property) (s.phyReg y).omega i j

theorem nabla_comm (i j : Fin 4) (t : Jet d.zone (Tensor n)) :
    s.nabla i (s.nabla j t) y - s.nabla j (s.nabla i t) y =
      action n (on₂ (decode (s.J 0 y)) ((s.frame.θ y).col i) ((s.frame.θ y).col j)) (t y) := by
  rw [← curvature]
  have h := P_comm t i j
  unfold P at h
  simp only [nabla, P, D_add, D_bilin, h, run_add, run_bilin, connAt_apply,
    map_add, map_sub, add_apply, sub_apply, action_br]
  abel

/-- Frame components of ∇ᵢ ∂ⱼ. -/
def symbol (i j : Fin 4) : V 4 :=
  (P i s.frame.θ y).col j + lor (s.frame.Γ y i) ((s.frame.θ y).col j)

theorem symbol_flip (i j : Fin 4) : s.symbol y i j = s.symbol y j i :=
  (torsionFree_iff ..).mp (s.frame_valid.torsion y) i j

omit [CartanAPI] in
theorem nabla_nabla_J (i j : Fin 4) :
    s.nabla i (s.nabla j (s.J n)) y =
      evalSlot (s.symbol y i j) (s.J (n+1) y) +
      evalSlot ((s.frame.θ y).col j) (evalSlot ((s.frame.θ y).col i) (s.J (n+2) y)) := by
  rewrite [nabla_J, nabla, P, D_bilin, ← P, ← P]
  simp only [run_add, run_bilin, P_J, pullAt_apply, connAt_apply, map_sub, evalSlot_action,
    symbol, map_add, add_apply]
  abel

theorem ricci_col (n : ℕ) (i j : Fin 4) :
    let u := (s.frame.θ y).col i
    let v := (s.frame.θ y).col j
    evalSlot v (evalSlot u (s.J (n+2) y)) - evalSlot u (evalSlot v (s.J (n+2) y)) =
      action n (on₂ (decode (s.J 0 y)) u v) (s.J n y) := by
  dsimp only
  rw [← nabla_comm, nabla_nabla_J, nabla_nabla_J, symbol_flip, add_sub_add_left_eq_sub]

end Sheet

/-! #### Algebraic form, including equivariance -/

namespace C.Ricci
open scoped SmoothBranching.PolyFamily

variable {n : ℕ}

def curv₂ (w : Tensor 0) : V 4 →L[ℝ] V 4 →L[ℝ] LorAlg :=
  toCB (on₂ (decode w)) (by poly_fam)

lemma curv₂_lin (u v : V 4) : IsLinearMap ℝ (fun w => curv₂ w u v) := by
  have h : IsLinearMap ℝ (fun r : Two LorAlg => on₂ r u v) := by poly_fam
  exact ((h.mk' _).comp decode.toLinearMap).isLinear

def curv : Tensor 0 →L[ℝ] V 4 →L[ℝ] V 4 →L[ℝ] LorAlg :=
  toCL curv₂ (by
    constructor <;> intros
    all_goals refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    · exact (curv₂_lin u v).map_add ..
    · exact (curv₂_lin u v).map_smul ..)

lemma curv_action (m : LorAlg) (w : Tensor 0) (u v : V 4) :
    curv (action 0 m w) u v =
      m.br (curv w u v) - curv w (lor m u) v - curv w u (lor m v) := by
  change on₂ (decode (action 0 m w)) u v = _
  rewrite [decode_action]
  exact on₂_infrot ..

lemma eval_ext {s t : Tensor (n+1)}
    (h : ∀ u, evalSlot u s = evalSlot u t) : s = t :=
  row_ext fun a => by simpa only [evalSlot_e4] using h (e4 a)

lemma col_ext {s t : Tensor (n+1)} {θ e : Mat 4 4}
    (he : θ * e = 1) (h : ∀ i, evalSlot (θ.col i) s = evalSlot (θ.col i) t) : s = t := by
  rw [← push_pullJet he s, ← push_pullJet he t]
  refine congrArg _ (funext fun i => ?_)
  rw [pullJet_apply, pullJet_apply, h]

/-- Antisymmetrize the outer two slots. -/
def curl (n : ℕ) : Tensor (n+2) →L[ℝ] Tensor (n+2) :=
  toCL (fun t => pack fun a => pack fun b => row b (row a t) - row a (row b t)) (by
    constructor <;> intros <;> refine row_ext fun a => row_ext fun b => ?_
    all_goals simp only [row_pack, map_add, map_smul, smul_sub]
    abel)

lemma row_curl (a b : Fin 4) (t : Tensor (n+2)) :
    row b (row a (curl n t)) = row b (row a t) - row a (row b t) := rfl

lemma swap_of_curl_zero {t : Tensor (n+2)} (h : curl n t = 0) : swap t := by
  intro a b
  rw [← sub_eq_zero, ← row_curl, h, map_zero, map_zero]

lemma eval_curl (u v : V 4) (t : Tensor (n+2)) :
    evalSlot v (evalSlot u (curl n t)) = evalSlot v (evalSlot u t) - evalSlot u (evalSlot v t) := by
  have h (a : Fin 4) :
      evalSlot v (row a (curl n t)) = evalSlot v (row a t) - row a (evalSlot v t) := by
    simp only [evalSlot_apply, row_curl, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  simp only [evalSlot_apply u, map_sum, map_smul, h, smul_sub, Finset.sum_sub_distrib]

theorem curl_action (m : LorAlg) (t : Tensor (n+2)) :
    curl n (action _ m t) = action _ m (curl n t) := by
  refine eval_ext fun u => eval_ext fun v => ?_
  simp only [eval_curl, evalSlot_action, map_sub]
  abel

/-- Action of curvature. -/
def bracket (n : ℕ) : Tensor 0 →L[ℝ] Tensor n →L[ℝ] Tensor (n+2) :=
  toCB (fun w t => pack fun a => pack fun b => action n (curv w (e4 a) (e4 b)) t) (by
    constructor <;> intros <;> refine row_ext fun a => row_ext fun b => ?_
    all_goals simp only [row_pack, map_add, map_smul, add_apply, smul_apply])

lemma row_bracket (a b : Fin 4) (w : Tensor 0) (t : Tensor n) :
    row b (row a (bracket n w t)) = action n (curv w (e4 a) (e4 b)) t := rfl

lemma eval_bracket (u v : V 4) (w : Tensor 0) (t : Tensor n) :
    evalSlot v (evalSlot u (bracket n w t)) = action n (curv w u v) t := by
  have h (a : Fin 4) :
      evalSlot v (row a (bracket n w t)) = action n (curv w (e4 a) v) t := by
    rw [← sum_e4 v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, evalSlot_e4, row_bracket]
  rw [← sum_e4 u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, evalSlot_e4, h]

theorem action_bracket (m : LorAlg) (w : Tensor 0) (t : Tensor n) :
    action _ m (bracket n w t) = bracket n (action 0 m w) t + bracket n w (action n m t) := by
  refine eval_ext fun u => eval_ext fun v => ?_
  simp only [evalSlot_action, map_add, map_sub, eval_bracket, curv_action, sub_apply, action_br]
  abel

theorem curl_J {d : Drum} [CartanAPI] (s : Sheet d) (n : ℕ) [UIdx] (y : d.zone.Loc) :
    curl n (s.J (n+2) y) = bracket n (s.J 0 y) (s.J n y) := by
  refine col_ext (s.frame_inv y) fun i => col_ext (s.frame_inv y) fun j => ?_
  rewrite [eval_curl, eval_bracket]
  exact s.ricci_col y n i j

end C.Ricci

/-! ### Quadratic identities -/

namespace C.Q

abbrev Endo (n : ℕ) := Tensor n →L[ℝ] Tensor n
abbrev Rep (n : ℕ) := LorAlg →L[ℝ] Endo n
abbrev Pairing (i k n : ℕ) := Tensor i →L[ℝ] Tensor k →L[ℝ] Tensor n

def Equivariant {i k n : ℕ} (τ : Rep n) (B : Pairing i k n) : Prop :=
  ∀ m u v, τ m (B u v) = B (action i m u) v + B u (action k m v)

/-- A field parametrized by any solution sheet. -/
abbrev Response (n : ℕ) := ∀ (d : Drum), Sheet d → Jet d.zone (Tensor n)

/-- Expressible as a finite sum of equivariant pairings of tower entries,
of the prescribed total order, universally in the sheet. -/
inductive Quad {n : ℕ} (τ : Rep (n+1)) : Response (n+1) → Prop
  | zero : Quad τ (fun _ _ => 0)
  | add {f g} : Quad τ f → Quad τ g → Quad τ (fun d s => f d s + g d s)
  | atom {i k : ℕ} (B : Pairing i k (n+1)) :
      i + k + 1 = n → Equivariant τ B →
      Quad τ (fun _ s => bilin B (s.J i) (s.J k))

def Test {n : ℕ} (L : Endo (n+1)) : Prop :=
  ∃ τ : Rep (n+1), (∀ m t, τ m (L t) = L (action _ m t)) ∧
    Quad τ (fun _ s => Jet.map L (s.J (n+1)))

open Ricci

/-! #### Differentiating expressions -/

variable {i k n : ℕ}

/-- Covariant differentiation of a response. -/
def grad (τ : Rep n) (f : Response n) : Response (n+1) :=
  fun d s => s.frame.cov (E := Tensor n) τ (f d s)

lemma eval_grad (τ : Rep n) (f : Response n) (d : Drum) (s : Sheet d)
    [UIdx] (y : d.zone.Loc) (a : Fin 4) :
    evalSlot ((s.frame.θ y).col a) (grad τ f d s y) =
      P a (f d s) y + τ (s.frame.Γ y a) (f d s y) := by
  rewrite [← pullJet_apply]
  exact congrFun (pull_pushJet (s.frame_inv y)
    (fun a => P a (f d s) y + τ (s.frame.Γ y a) (f d s y))) a

lemma eval_J {d : Drum} (s : Sheet d) [UIdx] (y : d.zone.Loc) (a : Fin 4) :
    evalSlot ((s.frame.θ y).col a) (s.J (n+1) y) =
      P a (s.J n) y + action n (s.frame.Γ y a) (s.J n y) :=
  eval_grad (action n) (fun _ s => s.J n) d s y a

lemma row_step (τ : Rep n) (m : LorAlg) (t : Tensor (n+1)) (a : Fin 4) :
    row a (stepAction τ m t) = τ m (row a t) - evalSlot (lor m (e4 a)) t := rfl

section

variable (B : Pairing i k n)

/-- New outer slot goes into the first argument. -/
def raise : Pairing (i+1) k (n+1) :=
  toCB (fun u v => pack fun a => B (row a u) v) (by
    constructor <;> intros <;> refine row_ext fun a => ?_
    all_goals simp only [row_pack, map_add, map_smul, add_apply, smul_apply])

lemma row_raise (u : Tensor (i+1)) (v : Tensor k) (a : Fin 4) :
    row a (raise B u v) = B (row a u) v := rfl

lemma eval_raise (u : Tensor (i+1)) (v : Tensor k) (x : V 4) :
    evalSlot x (raise B u v) = B (evalSlot x u) v := by
  simp only [evalSlot_apply, row_raise, map_sum, map_smul, sum_apply, smul_apply]

variable {B} {τ : Rep n}

lemma Equivariant.raise (h : Equivariant τ B) :
    Equivariant (stepAction τ) (raise B) := by
  intro m u v
  refine row_ext fun a => ?_
  rw [row_step, map_add, row_raise, h, eval_raise, row_raise, row_action, row_raise,
    map_sub, sub_apply, add_sub_right_comm]

lemma Equivariant.flip (h : Equivariant τ B) : Equivariant τ B.flip := by
  intro m v u
  rw [add_comm]
  exact h m u v

/-- Product rule: the derivative can fall on either argument, and both
resulting pairings are again equivariant. -/
lemma grad_atom (h : Equivariant τ B) :
    grad τ (fun _ s => bilin B (s.J i) (s.J k)) =
    fun _ s => bilin (raise B) (s.J (i+1)) (s.J k) + bilin (raise B.flip) (s.J (k+1)) (s.J i) := by
  funext d s
  refine Jet.ext fun y => col_ext (s.frame_inv y) fun a => ?_
  rewrite [eval_grad, P, D_bilin]
  simp only [run_add, run_bilin, map_add, eval_raise, eval_J, ContinuousLinearMap.flip_apply,
    add_apply, P]
  rewrite [h]
  exact add_add_add_comm ..

end

lemma grad_zero (τ : Rep n) :
    grad τ (fun _ _ => 0) = fun _ _ => 0 := by
  funext d s
  refine Jet.ext fun y => col_ext (s.frame_inv y) fun a => ?_
  rw [eval_grad, P, D_zero, run_zero, run_zero, map_zero, map_zero, add_zero]

lemma grad_add (τ : Rep n) (f g : Response n) :
    grad τ (fun d s => f d s + g d s) = fun d s => grad τ f d s + grad τ g d s := by
  funext d s
  refine Jet.ext fun y => col_ext (s.frame_inv y) fun a => ?_
  rw [run_add, map_add, eval_grad, eval_grad, eval_grad, P, D_add, run_add, run_add, map_add]
  exact add_add_add_comm ..

theorem Quad.grad {τ : Rep (n+1)} {f : Response (n+1)} (h : Quad τ f) :
    Quad (stepAction τ) (grad τ f) := by
  induction h with
  | zero =>
      rw [grad_zero]
      exact .zero
  | add _ _ ih jh =>
      rw [grad_add]
      exact ih.add jh
  | atom B ord equiv =>
      rw [grad_atom equiv]
      exact .add (.atom _ (by omega) equiv.raise) (.atom _ (by omega) equiv.flip.raise)

/-! #### Generating tests -/

theorem bianchi_test [CartanAPI] : Test (badProj 0) := by
  let τ : Rep 1 := (ContinuousLinearMap.compL ℝ _ _ _ (badProj 0)).comp (action 1)
  refine ⟨τ, fun m t => ?_, ?_⟩
  · change badProj 0 (action 1 m (badProj 0 t)) = _
    rw [eq_comm, ← sub_eq_zero, ← map_sub, badProj_eq_zero_iff, ← map_sub]
    exact action_good m (sub_badProj_mem t)
  · have h : (fun (d : Drum) (s : Sheet d) => Jet.map (badProj 0) (s.J 1)) = fun _ _ => 0 :=
      funext fun _ => funext fun s => Jet.ext fun y =>
        badProj_eq_zero_iff.mpr (s.bianchi y)
    rw [h]
    exact .zero

theorem curl_test [CartanAPI] (n : ℕ) : Test (curl n) := by
  refine ⟨action (n+2), fun m t => (curl_action m t).symm, ?_⟩
  have h : (fun (d : Drum) (s : Sheet d) => Jet.map (curl n) (s.J (n+2))) =
      fun _ s => bilin (bracket n) (s.J 0) (s.J n) :=
    funext fun _ => funext fun s => Jet.ext fun y => curl_J s n y
  rw [h]
  exact .atom _ (by omega) action_bracket

/-- Apply a test row-by-row at the next order. -/
def step (L : Endo n) : Endo (n+1) :=
  toCL (fun t => pack fun a => L (row a t)) (by
    constructor <;> intros <;> refine row_ext fun a => ?_
    all_goals simp only [row_pack, map_add, map_smul])

lemma row_test (L : Endo n) (t : Tensor (n+1)) (a : Fin 4) :
    row a (step L t) = L (row a t) := rfl

lemma eval_test (L : Endo n) (t : Tensor (n+1)) (v : V 4) :
    evalSlot v (step L t) = L (evalSlot v t) := by
  simp only [evalSlot_apply, row_test, map_sum, map_smul]

theorem test_step {L : Endo (n+1)} (h : Test L) : Test (step L) := by
  obtain ⟨τ, eqv, q⟩ := h
  refine ⟨stepAction τ, fun m t => row_ext fun a => ?_, ?_⟩
  · rw [row_step, row_test, eqv, eval_test, row_test, row_action, map_sub]
  · have h : (fun (d : Drum) (s : Sheet d) => Jet.map (step L) (s.J (n+2))) =
        grad τ (fun _ s => Jet.map L (s.J (n+1))) := by
      funext d s
      refine Jet.ext fun y => col_ext (s.frame_inv y) fun i => ?_
      rw [run_map, eval_test, eval_J, map_add, eval_grad, run_map, eqv, P, P, D_map, run_map]
    rw [h]
    exact q.grad

/-- A finite family of tests detecting goodness. -/
theorem separating [CartanAPI] (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Endo (n+1)), (∀ i, Test (L i)) ∧
      (∀ t, (∀ i, L i t = 0) → t ∈ good n) := by
  induction n with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => badProj 0, fun _ => bianchi_test,
      fun _ h => badProj_eq_zero_iff.mp (h ())⟩
  | succ n ih =>
    obtain ⟨ι, inst, L, test, det⟩ := ih
    let L' : Option ι → Endo (n+2) := fun x => Option.elim x (curl n) (fun i => step (L i))
    refine ⟨Option ι, inferInstance, L', ?_, fun t h => ?_⟩
    · rintro (_|i)
      · exact curl_test n
      · exact test_step (test i)
    rw [good_succ_iff]
    refine ⟨fun a => det _ fun i => ?_, swap_of_curl_zero (h none)⟩
    have h' : step (L i) t = 0 := h (some i)
    rw [← row_test, h', map_zero]

end C.Q

/-!
## Approximate vacuum identities for the differenced tower

We combine the pointwise prices (including low-order curvature conversion)
with the exact quadratic identities, to verify `JetsOK`. All errors here
are controlled also at derivative level.
-/

namespace C.Price

/-! ### The weighted recurrence -/

section

variable (c : Ctx) (l : Level) [UIdx] (y : c.d.zone.Loc)

/-- Coordinate log derivative. -/
def rho (i : Fin 4) := if i = 0 then c.rate l y else 0

lemma P_factor (i : Fin 4) :
    P i (c.factor l) y = rho c l y i * c.factor l y := by
  unfold Ctx.factor
  rw [P, D_mul, D_const, ← P, mul_zero, add_zero, run_mul, run_mul,
    Drum.P_weight, ← mul_assoc, rho]
  split
  · rfl
  · simp only [zero_mul]

lemma rho_norm (i : Fin 4) : ‖rho c l y i‖ ≤ 1 := by
  unfold rho
  split
  · exact c.rate_norm_le_one l y
  · simp

variable (j : ℕ)

lemma push_rho (t : Tensor j) :
    pushJet j (c.s.frame.e y) (fun i => rho c l y i • t) =
      prepend j (c.wt l y) t := by
  refine row_ext fun a => ?_
  rw [row_pushJet, row_prepend, Finset.sum_eq_single 0]
  · change _ = (c.rate l y * c.s.frame.e y 0 a) • t
    rw [rho, ite_eq_left rfl, ← mul_smul, mul_comm]
  · intro i _ hi
    rw [rho, ite_eq_right hi, zero_smul, smul_zero]
  · simp

lemma P_F (i : Fin 4) :
    P i (c.F l j) y + connAt j i (c.s.frame.Γ y) (c.F l j y) =
      pullAt j i (c.s.frame.θ y) (c.F l (j+1) y) +
      rho c l y i • c.F l j y + c.factor l y • c.rem j i y := by
  unfold Ctx.F Ctx.rem
  rewrite [P, D_smul, ← P, ← P]
  simp only [run_add, run_smul, run_sub, run_bilin, P_factor, mul_smul,
    smul_add, smul_sub, map_smul]
  abel

lemma cov_F :
    c.s.frame.covJet (c.F l j) y =
      c.F l (j+1) y + prepend j (c.wt l y) (c.F l j y) +
      pushJet j (c.s.frame.e y) (fun i => c.factor l y • c.rem j i y) := by
  calc
    _ = pushJet j (c.s.frame.e y)
          (pullJet j (c.s.frame.θ y) (c.F l (j+1) y) +
            (fun i => rho c l y i • c.F l j y) + (fun i => c.factor l y • c.rem j i y)) :=
      congrArg (pushJet j (c.s.frame.e y)) (funext fun i => P_F c l y j i)
    _ = _ := by rw [map_add, map_add, push_pullJet (c.s.frame_inv y), push_rho]

end

lemma stepErr_eq (c : Ctx) (l : Level) (j : ℕ) :
    (c.scene l).stepErr j = bilin (pushJet j) c.s.frame.e
      (Jet.pi fun i => c.factor l • c.rem j i) := by
  refine Jet.ext fun y => ?_
  change c.s.frame.covJet (c.F l j) y - c.F l (j+1) y - prepend j (c.wt l y) (c.F l j y) =
    pushJet j (c.s.frame.e y) (fun i => c.factor l y • c.rem j i y)
  erw [cov_F (c := c) (l := l) (j := j)]
  abel

lemma factor_cap (c : Ctx) (l : Level) (p : Probe c.d.zone) :
    PCap p.x 1 false (c.factor l) (c.factor l p.x) := by
  refine Cap.step Bound.rfl.abs (fun i => cap_zero_iff.mpr
    (Bound.of_abs_le (Ev.of_forall ?_)))
  intro
  change |‖P i (c.factor l) p.x‖| ≤ _
  rw [abs_norm, P_factor, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (rho_norm ..)

def R {z : Zone} (l : Level) (p : Probe z) : Hy ℝ :=
  p.A / l.weight (p.x.val 0)

variable {c : Ctx} {l : Level} {p : Probe c.d.zone} {j : ℕ}

lemma weighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Jet c.d.zone E} (h : PCap p.x 1 true u (c.ε * R l p)) :
    PCap p.x 1 true (c.factor l • u) p.A := by
  refine ((factor_cap c l p).smul h).trans (Bound.of_abs_le (Ev.of_forall ?_))
  intro
  apply le_of_eq
  refine congrArg _ ?_
  change c.factor l p.x * (c.ε * (p.A / l.weight (p.x.val 0))) = p.A
  rw [Ctx.factor_apply, ← mul_assoc, div_mul_cancel₀ _ c.pos.ne',
    mul_div_cancel₀ _ (l.weight_pos p.x.property.1.1).ne']

lemma level_bound (c : Ctx) (l : Level) : (c.scene l).n ≤ c.N := by
  rw [c.scene_n]
  exact l.order_le _

lemma paid [ConversionAPI] (h : c.Tame p.x (R l p)) (hj : j ≤ c.N + 1) :
    Paid c p.x 1 (R l p) (JR c j) :=
  ⟨stationary_Kj h j 1, h.errJ'_cap j 1 (by omega), h.one.errJ'_cap j 1 (by omega)⟩

theorem stepErr_cap [ConversionAPI] (h : c.Tame p.x (R l p)) (hj : j ≤ (c.scene l).n) :
    PCap p.x 1 true ((c.scene l).stepErr j) p.A := by
  have hn := hj.trans (level_bound c l)
  have hm : 1 ≤ c.N - 25 := by have := c.large; omega
  have low := paid (j := j) h (by omega)
  have high := paid (j := j+1) h (by omega)
  have w (i : Fin 4) : PCap p.x 1 true (c.factor l • c.rem j i) p.A :=
    weighted (h.rem (by omega) (h.cost.a.mono hm) low.second low.unit high.second high.unit i)
  rw [stepErr_eq]
  simpa only [one_mul, Bool.false_or] using
    (h.frame.e.mono hm).bilin (pushJet j) (Cap.pi w)

/-! ### Freezing coefficients

To apply a universal tower identity to the K-fields at a point, realize the
whole frozen tower there using a sheet with genuinely constant parameter.
-/

section

variable {d : Drum}

lemma J_of_const (s : Sheet d) (hu : s.u = s.model)
    {q : Hy (V 4)} (hq : s.p = Jet.const _ q) (j : ℕ) : s.J j = s.Kj j := by
  induction j with
  | zero =>
      refine Jet.ext fun y => ?_
      rw [s.J_zero, s.Kj_zero, hu]
  | succ j ih =>
      refine Jet.ext fun y => ?_
      have θ : s.kframe.θ y = s.frame.θ y := by rw [s.kframe_θ, s.frame_θ, hu]
      have Γ : s.kframe.Γ y = s.frame.Γ y := by rw [s.kframe_Γ, s.frame_Γ, hu]
      rw [← push_pullJet (s.frame_inv y) (s.J (j+1) y),
        ← push_pullJet (s.frame_inv y) (s.Kj (j+1) y)]
      refine congrArg _ (funext fun i => ?_)
      change pullAt j i (s.frame.θ y) (s.J (j+1) y) =
        pullAt j i (s.frame.θ y) (s.Kj (j+1) y)
      rw [← eq_sub_iff_add_eq.mp (s.P_J j i y), ih, s.P_Kj, θ, Γ,
        hq, P, D_const, run_zero, map_zero, add_zero, sub_add_cancel]

variable [Model.Solution]

def frozen (d : Drum) (q : V 4) (h : ‖q‖ < 1/100) : Sheet d :=
  Sheet.stationary d q h

lemma J_frozen (q : V 4) (h : ‖q‖ < 1/100) (j : ℕ) :
    (frozen d q h).J j = (frozen d q h).Kj j :=
  J_of_const (frozen d q h) rfl (q := q) rfl j

variable (s : Sheet d) [UIdx]

def freeze (y : d.zone.Loc) : Sheet d :=
  frozen d (s.p y) (s.small y)

lemma J_freeze (y : d.zone.Loc) (j : ℕ) :
    (freeze s y).J j y = s.Kj j y := by
  rewrite [freeze, J_frozen, Sheet.Kj_apply, Sheet.Kj_apply]
  rfl

end

/-! ### Bounding the bad projection

Use any family Z of bounded directions, pricing through one derivative
in these directions.
-/

open Q

variable {ι : Type} {Z : ι → Jet c.d.zone (V 4)} {b : Bool}

section

variable [ConversionAPI]
variable (h : c.Tame p.x (R l p)) (hj : j ≤ c.N)
    (hz : ∀ a, PCap p.x 0 false (Z a) 1)
    (lo : ∀ k < j, Cap Z p.x 1 b (c.F l k) p.A)

include h hj hz lo in
lemma quadratic_cost {i k : ℕ} (B : Pairing i k (j+1)) (ord : i + k + 1 = j) (hik : i ≤ k) :
    Cap Z p.x 1 b (c.factor l • ((JR c i).prod B (JR c k)).δ) p.A := by
  -- Split off the principal term. Soft prices pay the remainder because i is low.
  let u := JR c i
  let v := JR c k
  have low : i + 1 ≤ c.N - 25 := by have := c.large; omega
  have hu : Paid c p.x 1 (R l p) u := paid h (by omega)
  have hv : Paid c p.x 1 (R l p) v := paid h (by omega)
  have hd : PCap p.x 1 true u.δ (c.ε * R l p) := h.errJ_cap i 1 low
  have main : Cap Z p.x 1 b (bilin B u.a₁ (c.F l k)) p.A := by
    have coeff := (hu.close₁ hd (h.one.errJ_cap i 1 low)).left
    simpa only [one_mul, Bool.false_or] using
      (PCap.toCap coeff hz).bilin B (lo k (by omega))
  have rem := weighted (hu.δ_prod hv hd B)

  have split : c.factor l • (u.prod B v).δ =
      c.factor l • ((u.prod B v).δ - bilin B u.a₁ v.δ) +
        bilin B u.a₁ (c.F l k) := by
    have eq : c.F l k = c.factor l • v.δ := rfl
    refine Jet.ext fun y => ?_
    simp only [eq, run_smul, run_add, run_sub, run_bilin, map_smul, smul_sub, sub_add_cancel]
  rw [split]
  exact (rem.toCap hz).of_little.add main

variable [Model.Solution]

/-- Weighted four-way difference. When applied to a quadratic response,
this is itself a field. -/
def four (c : Ctx) (l : Level) {n : ℕ} (f : Response n) [UIdx]
    (y : c.d.zone.Loc) : Tensor n :=
  c.factor l y • ((f _ c.s y - f _ (freeze c.s y) y) -
    (f _ c.s' y - f _ (freeze c.s' y) y))

include h hj hz lo

lemma four_quad {τ : Rep (j+1)} {f : Response (j+1)} (q : Quad τ f) :
    ∃ u : Jet c.d.zone (Tensor (j+1)), Cap Z p.x 1 b u p.A ∧
      ∀ [UIdx] y, u y = four c l f y := by
  induction q with
  | zero =>
      refine ⟨0, Cap.zero, fun y => ?_⟩
      simp only [run_zero, four, sub_self, smul_zero]
  | add _ _ ih jh =>
      obtain ⟨u, hu, eu⟩ := ih
      obtain ⟨v, hv, ev⟩ := jh
      refine ⟨u + v, hu.add hv, fun y => ?_⟩
      simp only [run_add, eu, ev, four, ← smul_add]
      refine congrArg _ ?_
      abel
  | @atom i k B ord _ =>
      refine ⟨c.factor l • ((JR c i).prod B (JR c k)).δ, ?_, fun y => ?_⟩
      · rcases le_total i k with hik | hki
        · exact quadratic_cost h hj hz lo B ord hik
        · exact quadratic_cost h hj hz lo B.flip (by omega) hki
      · simp only [four, run_bilin, J_freeze]
        rfl

lemma test_cap {L : Endo (j+1)} (test : Q.Test L) :
    Cap Z p.x 1 b (Jet.map L (c.F l (j+1))) p.A := by
  obtain ⟨τ, _, q⟩ := test
  obtain ⟨u, cost, eq⟩ := four_quad h hj hz lo q
  have he : Jet.map L (c.F l (j+1)) = u := by
    refine Jet.ext fun y => ?_
    simp only [eq, four, run_map, J_freeze, Ctx.F, run_smul, Ctx.errJ, Sheet.errJ,
      run_sub, map_sub, map_smul]
  rw [he]
  exact cost

end

/-- Linear recovery from tests. -/
lemma recover {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (L : E →ₗ[ℝ] G) (B : E →ₗ[ℝ] E) (h : LinearMap.ker L ≤ LinearMap.ker B) :
    ∃ U : G →ₗ[ℝ] E, ∀ x, B x = U (L x) := by
  let D := (LinearMap.ker L).liftQ B h
  obtain ⟨U, hU⟩ := (D.comp L.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨U, fun x => ?_⟩
  change D ((LinearMap.ker L).mkQ x) = _
  have hx : L x ∈ LinearMap.range L := ⟨x, rfl⟩
  rewrite [← L.quotKerEquivRange_symm_apply_image x hx]
  exact LinearMap.congr_fun hU.symm ⟨L x, hx⟩

variable [CartanAPI] [Model.Solution] [ConversionAPI]

theorem bad_cap (h : c.Tame p.x (R l p)) (hj : j ≤ (c.scene l).n)
    (hz : ∀ a, PCap p.x 0 false (Z a) 1)
    (lo : ∀ k < j, Cap Z p.x 1 b (c.F l k) p.A) :
    Cap Z p.x 1 b ((c.scene l).bad j) p.A := by
  obtain ⟨κ, inst, L, test, det⟩ := separating j
  let M := ContinuousLinearMap.pi L
  obtain ⟨U, eq⟩ := recover M.toLinearMap (badProj j).toLinearMap
    (fun x hx => badProj_eq_zero_iff.mpr (det x (fun i => congrFun (show M x = 0 from hx) i)))
  have id : (c.scene l).bad j = Jet.map U.toContinuousLinearMap
      (Jet.pi fun i => Jet.map (L i) (c.F l (j+1))) :=
    Jet.ext fun y => eq (c.F l (j+1) y)
  rw [id]
  exact Cap.map _ (Cap.pi fun i => test_cap h (hj.trans (level_bound c l)) hz lo (test i))

-- For the bad value cost alone, use an empty family of directions.

public theorem jets_ok (h : c.Tame p.x (p.A / l.weight (p.x.val 0))) : (c.scene l).JetsOK p where
  step hj := (stepErr_cap h hj).val
  jac hj := (stepErr_cap h hj).jac.val
  bad {_ b} hj lo :=
    (bad_cap (b := b) (Z := Empty.elim) h hj (fun i => i.elim)
      (fun k hk => Cap.step (lo k hk) (fun i => i.elim))).val
  D_bad {_ b V} hj hv lo d :=
    ((bad_cap (b := b) (Z := fun _ => V) h hj (fun _ => cap_zero_iff.mpr hv)
      (fun k hk => Cap.step (lo k hk) (fun _ => cap_zero_iff.mpr (d k hk)))).D ()).val

end C.Price

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
