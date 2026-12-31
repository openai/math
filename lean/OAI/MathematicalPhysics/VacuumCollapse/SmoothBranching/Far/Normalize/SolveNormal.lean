module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymAPI
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize.SolveScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Far-strip solver

Construction of `SolveAPI` and `UpAPI` (variant of CLK W2/W5).

* Cutoff argument for extending data.
* A solver that permits including a linear solution in the expansion.
* Cone uniqueness. Apply the solver a posteriori.
* Assembly providers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped RealArith

open Set PDE Stable Est Filter Asymptotics
open scoped ContDiff Topology FastInstances FastInstances.Normed

attribute [local irreducible] jnorm

variable {ι : Type} [Fintype ι]

/-! ## Extending data -/

variable {k : ℕ}

lemma product {s} {f g : V 4 → ℝ} {A B}
    (h : CBall k s f A) (d : CBall k s g B) :
    CBall k s (f*g) (2^k * A * B) :=
  ⟨mul_nonneg (mul_nonneg (by positivity) h.nonneg) d.nonneg,
    fun y hy => (h.contDiffAt y hy).mul (d.contDiffAt y hy),
    fun y hy => (jnorm_mul (h.contDiffAt y hy) (d.contDiffAt y hy)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound y hy) (by positivity)) (d.bound y hy)
        (jnorm_nonneg ..) (mul_nonneg (by positivity) h.nonneg))⟩

structure Cut (k : ℕ) (s t : Set (V 4)) where
  f : V 4 → ℝ
  r : ℝ
  b : CBall k univ f r
  yes : ∀ y ∈ s, ∀ᶠ x in 𝓝 y, f x = 1
  no : ∀ y, y ∉ t → ∀ᶠ x in 𝓝 y, f x = 0

namespace Cut

variable {s t s' t' : Set (V 4)}

def inter (c : Cut k s t) (d : Cut k s' t') : Cut k (s ∩ s') (t ∩ t') :=
  ⟨_,_,product c.b d.b, fun y h =>
      ((c.yes y h.1).and (d.yes y h.2)).mono fun x e => by rw [Pi.mul_apply,e.1,e.2,one_mul],
    fun y h => by
      by_cases g : y ∈ t
      · exact (d.no y (fun p => h ⟨g,p⟩)).mono fun x e => by rw [Pi.mul_apply,e,mul_zero]
      exact (c.no y g).mono fun x e => by rw [Pi.mul_apply,e,zero_mul]⟩

def mono (c : Cut k s t) (h : s' ⊆ s) (g : t ⊆ t') : Cut k s' t' :=
  ⟨_,_,c.b, fun _ e => c.yes _ (h e), fun _ e => c.no _ (fun h => e (g h))⟩

lemma halfspace (k) (L : V 4 →L[ℝ] ℝ) {a b} (h : a < b) :
    Nonempty (Cut k {y | L y ≤ a} {y | L y < b}) := by
  obtain ⟨v,av,vb⟩ := exists_between h
  obtain ⟨u,au,uv⟩ := exists_between av
  let f x := Real.smoothTransition ((v - x)/(v-u))
  have cd : ContDiff ℝ k f :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have left x (hx : x < u) : ∀ᶠ y in 𝓝 x, f y = 1 :=
    (eventually_lt_nhds hx).mono fun y hy =>
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr uv)).mpr (by rarith [hy]))
  have right x (hx : v < x) : ∀ᶠ y in 𝓝 x, f y = 0 :=
    (eventually_gt_nhds hx).mono fun y hy =>
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_nonneg.mpr uv.le))
  obtain ⟨r,c⟩ := exists_cBall (isCompact_Icc (a := u) (b := v)) (fun _ _ => cd.contDiffAt)
  have d : CBall k univ f (max r 1) := by
    refine ⟨zero_le_one.trans (le_max_right ..), fun _ _ => cd.contDiffAt, fun x _ => ?_⟩
    rcases lt_or_ge x u with g|g
    · rw [jnorm_congr (f := f) (g := fun _ => 1) (left x g), jnorm_const, norm_one]
      exact le_max_right ..
    rcases lt_or_ge v x with l|l
    · rw [jnorm_congr (f := f) (g := fun _ => 0) (right x l), jnorm_const, norm_zero]
      exact zero_le_one.trans (le_max_right ..)
    exact (c.bound _ ⟨g,l⟩).trans (le_max_left ..)
  exact ⟨⟨_,_,d.comp_clm L,
    fun y hy => L.continuous.continuousAt.eventually (left _ (hy.trans_lt au)),
    fun y hy => L.continuous.continuousAt.eventually (right _ (vb.trans_le (le_of_not_gt hy)))⟩⟩

lemma coord (k i) {a b : ℝ} (h : a < b) :
    Nonempty (Cut k {y | |y i| < a} {y | |y i| < b}) := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  obtain ⟨c⟩ := halfspace k L h
  obtain ⟨d⟩ := halfspace k (-L) h
  refine ⟨(c.inter d).mono (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨l,r⟩ := abs_lt.mp (show |y i| < a from hy)
    exact ⟨r.le,(neg_lt.mp l).le⟩
  · exact show |y i| < b from abs_lt.mpr ⟨neg_lt.mp hy.2,hy.1⟩

lemma angular (k) :
    Nonempty (Cut k {y | ‖sp (sp y)‖ < 7} {y | ‖sp (sp y)‖ < 8}) := by
  have box {r : ℝ} (g : 0 < r) :
      {y : V 4 | ‖sp (sp y)‖ < r} = {y | |y 2| < r} ∩ {y | |y 3| < r} := by
    ext y
    rw [mem_ofPred, pi_norm_lt_iff g, Fin.forall_fin_two]
    rfl
  obtain ⟨c⟩ := coord k 2 (show (7 : ℝ) < 8 by rarith)
  obtain ⟨d⟩ := coord k 3 (show (7 : ℝ) < 8 by rarith)
  rw [box (by rarith), box (by rarith)]
  exact ⟨c.inter d⟩

lemma multiply (c : Cut k s t) {f : V 4 → ℝ} {A} {u : Set (V 4)}
    (h : CBall k (u ∩ t) f A) : CBall k u (c.f * f) (2^k * c.r * A) := by
  have d := product (c.b.restrict (subset_univ _)) h
  refine CBall.of_singleton d.nonneg fun y hy => ?_
  by_cases g : y ∈ t
  · exact d.singleton ⟨hy,g⟩
  refine (CBall.zero.mono d.nonneg).congr_nhds ?_
  rintro _ rfl
  exact (c.no _ g).mono fun x e => by rw [Pi.mul_apply,e,zero_mul]; rfl

def extend (c : Cut k s t) (w f : V 4 → ℝ) := c.f * (w⁻¹ * f)

lemma extend_eq (c : Cut k s t) {w : V 4 → ℝ} (wp : ∀ y, 0 < w y)
    {y} (h : c.f y = 1) (f) : w y * c.extend w f y = f y := by
  rw [extend,Pi.mul_apply,h,one_mul,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left₀ (wp y).ne']

def loss (c : Cut k s t) (w : V 4 → ℝ) := 2^k * c.r * (2^k * jnorm k w⁻¹ 0)

lemma bound (c : Cut k s t) {w : V 4 → ℝ} (wp : ∀ y, 0 < w y) (wc : ContDiff ℝ k w)
    (wa : ∀ x y, w (x+y) = w x * w y)
    {f : V 4 → ℝ} {A} (a : 0 ≤ A) {u : Set (V 4)}
    (h : ∀ y ∈ u, y ∈ t → CBall k {y} f (A * w y)) :
    CBall k u (c.extend w f) (c.loss w * A) := by
  have nn := jnorm_nonneg k w⁻¹ 0
  rw [loss,mul_assoc]
  refine c.multiply (CBall.of_singleton (by positivity) fun y hy => ?_)
  have cd : ContDiff ℝ k w⁻¹ := wc.inv (fun y => (wp y).ne')
  have b : CBall k {y} w⁻¹ (jnorm k w⁻¹ y) :=
    ⟨jnorm_nonneg ..,fun _ _ => cd.contDiffAt,by rintro _ rfl; exact le_rfl⟩
  refine (product b (h y hy.1 hy.2)).mono ?_
  rw [jnorm_char cd (fun x y => by simp only [Pi.inv_apply,wa,mul_inv]), Pi.inv_apply,
      norm_inv, Real.norm_of_nonneg (wp y).le]
  rarith [mul_inv_cancel₀ (wp y).ne' * (2^k * jnorm k w⁻¹ 0 * A)]

open Cfg

/-- Extend a field in slots (along with its angular derivatives),
normalizing by a scalar times an exponential weight. -/
lemma slot (c : Cut k s t) {v : ι → V 4 → ℝ} (vp : ∀ i y, 0 < v i y)
    (vc : ∀ i, ContDiff ℝ k (v i)) (va : ∀ i x y, v i (x+y) = v i x * v i y)
    {C} (hc : 0 ≤ C) :
    ∃ B > 0, ∀ {s' t'} (d : Cut k s' t'), d.r = c.r → ∀ {σ} (f : V 4 → E ι), 0 < σ →
      (∀ y ∈ t', ∀ i, CBall (k+1) {y} (fun x => f x i) (C * σ * v i y)) →
      ∃ g : V 4 → Slot ι, CBall k univ g B ∧ ∀ y ∈ t', d.f y = 1 →
        (∀ i, σ * v i y * (g y).1 i = f y i) ∧
        (∀ a i, σ * v i y * (g y).2 a i = angs f y a i) := by
  obtain ⟨B,hB,h⟩ : ∃ B > 0, ∀ i, c.loss (v i) * C ≤ B :=
    unify fun _ => ⟨max 1 _,lt_max_of_lt_left one_pos,fun _ h => (le_max_right ..).trans h⟩
  refine ⟨max B B,lt_max_of_lt_left hB,?_⟩
  intro _ t' d e σ f hσ hf
  let lift (F : ι → V 4 → ℝ) y i := σ⁻¹ * d.extend (v i) (F i) y
  have b (F) (g : ∀ y ∈ t', ∀ i, CBall k {y} (F i) (C * σ * v i y)) :
      CBall k univ (lift F) B := by
    refine CBall.pi' hB.le fun i => ((d.bound (vp i) (vc i) (va i) (mul_nonneg hc hσ.le)
      (fun y _ hy => g y hy i)).smul σ⁻¹).mono ?_
    rw [show d.loss (v i) = c.loss (v i) by rw [loss, e]; rfl,
        abs_of_pos (inv_pos.mpr hσ)]
    rarith [inv_mul_cancel₀ hσ.ne' * (c.loss (v i) * C), h i]
  let F i y := f y i
  refine ⟨_, (b F (fun y hy i => (hf y hy i).lower k.le_succ)).prodMk
    (CBall.pi fun a : Fin 2 => b (fun i => pd a.succ.succ (F i))
      (fun y hy i => (hf y hy i).pd _)), ?_⟩
  intro y hy g
  have df : DifferentiableAt ℝ f y := differentiableAt_pi.mpr fun i =>
    ((hf y hy i).contDiffAt y rfl).differentiableAt (by simp)
  have l f i : σ * v i y * lift f y i = f i y := by
    rw [← d.extend_eq (vp i) g (f i)]
    unfold lift
    rarith [mul_inv_cancel₀ hσ.ne' * (v i y * d.extend (v i) (f i) y)]
  exact ⟨l F,fun a i => (l (fun i => pd a.succ.succ (F i)) i).trans (pd_apply df i)⟩

end Cut

namespace Cfg

def core (a T) := strip a T ∩ {y | ‖sp (sp y)‖ < 7}

def domain (b T : ℝ) := {y : V 4 | b < y 0 ∧ y 1 < T ∧ ‖sp (sp y)‖ < 8}

lemma room {b a T' T} (hb : b < a) (ht : T' < T) {y} (hy : y ∈ core a T') :
    ∀ᶠ x in 𝓝 y, x ∈ domain b T := by
  have o : IsOpen (domain b T) :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      ((isOpen_lt (continuous_apply _) continuous_const).inter
        (isOpen_lt (continuous_sp.comp continuous_sp).norm continuous_const))
  exact o.eventually_mem ⟨hb.trans_le hy.1.1,hy.1.2.trans ht,hy.2.trans (by rarith)⟩

lemma cutoff (k) {b a T' T} (hb : b < a) (ht : T' < T) :
    Nonempty (Cut k (core a T') (domain b T)) := by
  obtain ⟨c⟩ := Cut.halfspace k (-ContinuousLinearMap.proj 0) (neg_lt_neg hb)
  obtain ⟨d⟩ := Cut.halfspace k (ContinuousLinearMap.proj 1) ht
  obtain ⟨g⟩ := Cut.angular k
  exact ⟨(c.inter (d.inter g)).mono (fun _ h => ⟨neg_le_neg h.1.1,h.1.2.le,h.2⟩)
    (fun _ h => ⟨neg_lt_neg_iff.mp h.1,h.2⟩)⟩

lemma move {b a T' T} (c : Cut k (core a T') (domain b T)) (S : ℝ) :
    ∃ d : Cut k (core a (T'+S)) (domain b (T+S)), d.r = c.r := by
  let v : V 4 := tx 0 (tx (-S) 0)
  have v0 (y : V 4) : (y+v) 0 = y 0 := add_zero _
  have v1 (y : V 4) : (y+v) 1 = y 1 + -S := rfl
  have v2 (y : V 4) : sp (sp (y+v)) = sp (sp y) := funext fun _ => add_zero _
  have t : Continuous (· + v) := continuous_id.add continuous_const
  refine ⟨⟨_,_,c.b.comp_add_right v,fun y h => t.continuousAt.eventually (c.yes _ ?_),
    fun y h => t.continuousAt.eventually (c.no _ ?_)⟩,rfl⟩
  · simp only [core,strip,mem_inter_iff,mem_ofPred,v0,v1,v2]
    exact ⟨⟨h.1.1,by rarith [h.1.2]⟩,h.2⟩
  · simp only [domain,mem_ofPred,v0,v1,v2]
    exact fun g => h ⟨g.1,by rarith [g.2.1],g.2.2⟩

variable (P : Cfg ι)

lemma extend_root (k) {T' T} (ht : T' < T) :
    ∃ W r, CBall k univ W r ∧ ∀ y : V 4, y 1 < T' → W =ᶠ[𝓝 y] P.root := by
  obtain ⟨c⟩ := Cut.halfspace k (ContinuousLinearMap.proj 1) ht
  refine ⟨c.f * P.root,_, c.multiply (A := P.tau T * jnorm k P.root 0) ?_,
    fun y hy => (c.yes y hy.le).mono fun x e => by rw [Pi.mul_apply,e,one_mul]⟩
  refine ⟨mul_nonneg (Real.exp_pos _).le (jnorm_nonneg ..),fun _ _ => P.cdroot.contDiffAt,
    fun y hy => ?_⟩
  rw [jnorm_char P.cdroot P.root_add, Real.norm_of_nonneg (P.root_pos y).le]
  have l : y 1 < T := hy.2
  exact mul_le_mul_of_nonneg_right (P.tau_mono l.le) (jnorm_nonneg ..)

structure Data (k : ℕ) (b a T C δ : ℝ) (X L Xg : V 4 → E ι) : Prop where
  bulk : ∀ y ∈ domain b T, let z := fromLog y
    ContDiffAt ℝ (↑(k+1 : ℕ)) X z ∧ ContDiffAt ℝ (↑(k+1 : ℕ)) L z ∧
    P.At X z ∧ P.Lin X L z ∧
    ∀ i, cnorm (k+1) (fun x => X x i) z ≤ C * rho y ^ P.r i ∧
      cnorm (k+1) (fun x => L x i) z ≤ δ * (P.root y ^ 13 * rho y ^ P.tier i)
  gate : ∀ y ∈ domain b T, y 0 = a → let z := fromLog y
    ContDiffAt ℝ (↑(k+1 : ℕ)) Xg z ∧
    ∀ i, cnorm (k+1) (fun x => Xg x i - (X x i + L x i)) z ≤ δ * P.w y

lemma ball {f : V 4 → E ι} {y A}
    (c : ContDiffAt ℝ k f (fromLog y)) (i)
    (h : cnorm k (fun x => f x i) (fromLog y) ≤ A) :
    CBall k {y} (fun x => f (fromLog x) i) A := by
  rw [cnorm_fromLog] at h
  refine ⟨(jnorm_nonneg ..).trans h, ?_, by rintro _ rfl; exact h⟩
  rintro _ rfl
  exact contDiffAt_pi.mp (c.comp _ contDiff_fromLog.contDiffAt) i

structure Fit (a T S δ : ℝ) (X L Xg : V 4 → E ι)
    (p : V 4 → Param ι) (d : V 3 → E ι) : Prop where
  weight : ∀ y ∈ strip a T, (fun x => (p x).1) =ᶠ[𝓝 y] P.root
  base : ∀ y ∈ core a (T+S), ∀ᶠ x in 𝓝 y,
    P.Match (X ∘ fromLog) (L ∘ fromLog) δ (p x) x
  ini : ∀ y ∈ core a (T+S), y 0 = a →
    P.w y • d (sp y) = Xg (fromLog y) - (X+L) (fromLog y)

lemma extend (k) {b a T' T C} (hb : b < a) (ht : T' < T) (hc : 0 ≤ C) :
    ∃ B > 0, ∃ H ≥ 1, ∀ {δ S X L Xg}, 0 < δ → S ≤ 0 →
      P.Data k b a (T+S) C δ X L Xg →
      ∃ p d, CBall k univ p B ∧ CBall k univ d (H*δ) ∧ P.Fit a T' S δ X L Xg p d := by
  obtain ⟨c⟩ := cutoff k hb ht
  obtain ⟨W,r,bw,ew⟩ := P.extend_root k ht
  have ra (j : ℕ) x y : rho (x+y)^j = rho x^j * rho y^j := by
    simp only [rho,Pi.add_apply,decay_add,mul_pow]
  obtain ⟨B,hB,xb⟩ := c.slot (v := fun i y => rho y ^ P.r i)
    (fun _ _ => pow_pos (rho_pos _) _) (fun _ => rho_cd.pow _) (fun _ => ra _) hc
  obtain ⟨D,_,lb⟩ := c.slot (v := fun i y => P.root y ^ 13 * rho y ^ P.tier i)
    (fun _ _ => mul_pos (pow_pos (P.root_pos _) _) (pow_pos (rho_pos _) _))
    (fun _ => (P.cdroot.pow _).mul (rho_cd.pow _))
    (fun i x y => by rw [P.root_add, mul_pow, ra]; rarith) zero_le_one
  let H := max 1 (c.loss P.w)
  refine ⟨max r (max B D),lt_max_of_lt_right (lt_max_of_lt_left hB),H,le_max_left ..,?_⟩
  intro δ S X L Xg d0 hs h
  obtain ⟨d,e⟩ := move c S
  obtain ⟨g,bg,hg⟩ := xb d e (X ∘ fromLog) one_pos (fun y hy i => by
    rw [mul_one]
    exact ball (h.bulk y hy).1 i ((h.bulk y hy).2.2.2.2 i).1)
  obtain ⟨f,bf,hf⟩ := lb d e (L ∘ fromLog) d0 (fun y hy i => by
    rw [one_mul]
    exact ball (h.bulk y hy).2.1 i ((h.bulk y hy).2.2.2.2 i).2)
  let R := Xg - (X+L)
  let I y i := d.extend P.w (fun x => R (fromLog x) i) y
  have bi : CBall k (slab {a}) I (H * δ) := by
    have hH : d.loss P.w ≤ H :=
      (show d.loss P.w = c.loss P.w by rw [Cut.loss,e]; rfl).le.trans (le_max_right ..)
    refine CBall.pi' (mul_nonneg (zero_le_one.trans (le_max_left ..)) d0.le) fun i =>
      (d.bound P.w_pos P.cdw P.w_add d0.le ?_).mono (mul_le_mul_of_nonneg_right hH d0.le)
    intro y hy dy
    obtain ⟨cd,b⟩ := h.gate y dy hy
    exact (ball (f := R) (cd.sub ((h.bulk y dy).1.add (h.bulk y dy).2.1)) i (b i)).lower k.le_succ
  refine ⟨_,slice I a,bw.prodMk (bg.prodMk bf),bi.slice rfl,⟨fun y hy => ew y hy.2,?_,?_⟩⟩
  · intro y hy
    filter_upwards [room hb (by rarith [ht] : T'+S<T+S) hy, d.yes y hy,
      ew y (by rarith [hy.1.2,hs])] with x hx e w
    obtain ⟨v,dv⟩ := hg x hx e
    obtain ⟨l,dl⟩ := hf x hx e
    simp only [one_mul] at v dv
    refine ⟨w,funext v,funext fun j => funext (dv j),?_,?_⟩
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul, dir, scale]
      rarith [l i]
    · intro j
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, dd, scale]
      rarith [dl j i]
  · intro y hy e
    have q : tx a (sp y) = y := e ▸ tx_sp y
    rw [slice,q]
    exact funext fun i => d.extend_eq P.w_pos (d.yes y hy).self_of_nhds _

/-! ## The solver -/

lemma cnorm_rebuild (m : ℕ) (y X u) (h : ContDiffAt ℝ m u y) (i) :
    cnorm m (fun x => P.rebuild X u x i - X x i) (fromLog y) ≤
      2^m * (P.w y * jnorm m P.w 0) * jnorm m (fun x => u x i) y := by
  rw [cnorm_fromLog]
  have e : (fun x => P.rebuild X u x i - X x i) ∘ fromLog = P.w * fun x => u x i := by
    funext x
    simp [rebuild,addBack,toLog_fromLog]
  rw [e]
  refine (jnorm_mul P.cdw.contDiffAt (contDiffAt_pi.mp h i)).trans ?_
  rw [jnorm_char P.cdw P.w_add, Real.norm_of_nonneg (P.w_pos y).le]

lemma eventual_fromLog {y : V 4} {p : V 4 → Prop} (h : ∀ᶠ x in 𝓝 y, p (fromLog x)) :
    ∀ᶠ x in 𝓝 (fromLog y), p x := by
  have g := fromLog_pos y
  have t : Tendsto toLog (𝓝 (fromLog y)) (𝓝 y) := by
    simpa only [ContinuousAt,toLog_fromLog] using
      (contDiffAt_toLog (k := 0) g).continuousAt
  filter_upwards [t.eventually h,
    (continuous_apply _).continuousAt.eventually (eventually_gt_nhds g)]
    with x hx g
  simpa only [fromLog_toLog g] using hx

/-- Solve given a reference X and a linearizing field V, both
controlled. Allows data on an arbitrarily short tail (S the shift
of T); this shift can be chosen after δ. -/
lemma solve_lip [SymAPI] (m) (hm : 12 ≤ m) {b a T' T C}
    (hb : b < a) (ht : T' < T) (hc : 0 ≤ C) :
    ∃ J > 0, ∀ δ > 0, J * δ ≤ 1 → ∀ ε, J * δ ≤ ε → ∀ {S}, S ≤ 0 →
      ∀ {X V Xg}, P.Data (m+11) b a (T+S) C δ X V Xg →
      ∃ X', ∀ y ∈ core a (T'+S),
        ContDiffAt ℝ m X' (fromLog y) ∧ (∀ᶠ z in 𝓝 (fromLog y), P.At X' z) ∧
        (y 0 = a → X' (fromLog y) = Xg (fromLog y)) ∧
        ∀ i, cnorm m (fun z => X' z i - (X+V) z i) (fromLog y) ≤
          ε * P.w y * rho y ^ P.tier i := by
  obtain ⟨B, hB, L, hL, ext⟩ := P.extend (m+11) hb ht hc
  obtain ⟨K, hK, sharp⟩ := P.sharpen m a T' B
  obtain ⟨D', _, s, hs, sol⟩ := P.stable (m+1) (by omega) a hB
  let D := max 1 D'
  obtain ⟨J, j0, j1, j2, j3⟩ : ∃ J > 0, L / s ≤ J ∧ D * L ≤ J ∧
      2^m * jnorm m P.w 0 * K * (D*L) ≤ J :=
    Eventually.exists (f := atTop) (Eventually.and (eventually_gt_atTop _)
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))))
  refine ⟨J, j0, fun δ d0 j ε je => ?_⟩
  rw [div_le_iff₀ hs] at j1
  have d1 : L * δ ≤ s := by rarith [j1 * d0, j * hs]
  have d2 : D * (L*δ) ≤ 1 := by rarith [j2 * d0, j]
  have d3 : 2^m * jnorm m P.w 0 * K * (D * (L*δ)) ≤ ε := by rarith [j3 * d0, je]
  intro S hS X V Xg h
  obtain ⟨p,d,bp,bd,g⟩ := ext d0 hS h
  have l : δ ≤ L * δ := le_mul_of_one_le_left d0.le hL
  have n : ‖δ‖ ≤ L * δ := (Real.norm_of_nonneg d0.le).le.trans l
  obtain ⟨u,bu,init,eu⟩ := sol (d0.trans_le l) d1 n bp bd
  have dD : L * δ ≤ D * (L * δ) :=
    le_mul_of_one_le_left (d0.le.trans l) (le_max_left ..)
  have sub : strip a T' ⊆ slab (Ioi (a-1)) := fun _ hy => (sub_lt_self a one_pos).trans_le hy.1
  have eqn y (hy : y ∈ strip a T') : ∀ᶠ x in 𝓝 y, P.EqAt δ p u x :=
    ((isOpen_slab isOpen_Ioi).eventually_mem (sub hy)).mono fun x hx => eu x hx
  let R : P.Run m a T' B := ⟨δ,p,u,_,d0.trans_le (l.trans dD),n.trans dD,d2,
    (bp.restrict (subset_univ _)).lower (by omega),
    (bu.restrict sub).mono (mul_le_mul_of_nonneg_right (le_max_right ..) (d0.le.trans l)),
    g.weight,eqn⟩
  refine ⟨P.rebuild (X+V) u, fun y hy => ?_⟩
  have ys : y ∈ strip a T' := ⟨hy.1.1,by rarith [hS,hy.1.2]⟩
  have cu := (bu.lower m.le_succ).contDiffAt y (sub ys)
  have o := room hb (by rarith [ht] : T'+S<T+S) hy
  obtain ⟨x,l,-⟩ := h.bulk y o.self_of_nhds
  refine ⟨P.rebuild_cd (X := X+V) ((x.add l).of_le (Nat.cast_le.mpr (by omega))) cu, ?_,?_,?_⟩
  · apply eventual_fromLog
    filter_upwards [o,cu.eventually (by simp),eqn y ys,g.base y hy]
      with z hz cuz ez bz
    obtain ⟨x,v,gx,gv,-⟩ := h.bulk z hz
    exact P.transfer (x.of_le (by simp)) (v.of_le (by simp))
      (cuz.of_le (by exact_mod_cast (show 1 ≤ m by omega))) bz gx gv ez
  · intro e
    have uy : u y = d (sp y) := by rw [← init, slice, show tx a (sp y) = y from e ▸ tx_sp y]
    change (P.rebuild (X+V) u ∘ fromLog) y = _
    rw [P.rebuild_fromLog,addBack,uy,g.ini y hy e,Function.comp_apply,add_sub_cancel]
  · intro i
    have k : jnorm m (fun x => u x i) y ≤ K * (rho y ^ P.tier i * (D * (L*δ))) :=
      sharp R i y ys
    refine (P.cnorm_rebuild m y (X+V) u cu i).trans ?_
    rarith [d3 * P.w_pos y * pow_pos (rho_pos y) (P.tier i),
      k * P.w_pos y * pow_pos (by rarith : (0:ℝ)<2) m * jnorm_nonneg m P.w 0]

theorem solve [SymAPI] (m) (hm : 12 ≤ m) {b a T' T C ε}
    (hb : b < a) (ht : T' < T) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ δ > 0, ∀ {S}, S ≤ 0 → ∀ {X V Xg}, P.Data (m+11) b a (T+S) C δ X V Xg →
      ∃ X', ∀ y ∈ core a (T'+S),
        ContDiffAt ℝ m X' (fromLog y) ∧ (∀ᶠ z in 𝓝 (fromLog y), P.At X' z) ∧
        (y 0 = a → X' (fromLog y) = Xg (fromLog y)) ∧
        ∀ i, cnorm m (fun z => X' z i - (X+V) z i) (fromLog y) ≤
          ε * P.w y * rho y ^ P.tier i := by
  obtain ⟨J,j,g⟩ := P.solve_lip m hm hb ht hc
  have d : 0 < min 1 ε / J := by positivity
  have e : J * (min 1 ε / J) = min 1 ε := by field_simp
  exact ⟨_,d,@g _ d (e.trans_le (min_le_left ..)) ε (e.trans_le (min_le_right ..))⟩

end Cfg

lemma s_anti {G G' : ℝ} (g : 0 < G) (h : G < G') : Y2s G' < Y2s G := by
  unfold Y2s
  rarith [Real.log_lt_log g h]

lemma Y_small {G : ℝ} (g : 0 < G) {y : V 4} (h : Y2s G < y 0) :
    fromLog y 0 < G := by
  have p : s2Y (y 0) < s2Y (Y2s G) := Real.exp_lt_exp.mpr (by rarith [h])
  rwa [fromLog_zero, ← s2Y_Y2s g]

public theorem makeSolveAPI [SymAPI] : SolveAPI := by
  constructor
  intro ι f d P0 hp m hm G G' T T' C ε hG hg ht he
  let P : Cfg ι := ⟨P0,d,hp⟩
  obtain ⟨δ,d0,sol⟩ := P.solve m hm (s_anti hG hg) ht (le_max_left 0 C) he
  refine ⟨δ,d0,fun X Xg hx hi => ?_⟩
  have ref y (hy : y ∈ Cfg.domain (Y2s G') T) :=
    hx (fromLog y) (fromLog_pos y) (Y_small (hG.trans hg) hy.1) hy.2.1
      (by rw [sp_fromLog]; exact hy.2.2)
  have sol := @sol 0 le_rfl X 0 Xg
  simp only [add_zero] at sol
  have data : P.Data (m+11) (Y2s G') (Y2s G) T (max 0 C) δ X 0 Xg := by
    constructor
    · intro y hy
      obtain ⟨x,e,b⟩ := ref y hy
      refine ⟨x,contDiffAt_const,e,?_,fun i => ⟨?_,?_⟩⟩
      · simp only [Profile.Lin,pd_zero,Pi.zero_apply,smul_zero,add_zero]
        exact hasDerivAt_const _ _
      · specialize b i
        rw [Cfg.decay_eq] at b
        exact b.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_pos (rho_pos y) _).le)
      · rw [cnorm_fromLog]
        change jnorm _ (fun _ => (0 : ℝ)) y ≤ _
        rw [jnorm_const,norm_zero]
        exact (mul_pos d0 (mul_pos (pow_pos (P.root_pos y) _) (pow_pos (rho_pos y) _))).le
    · intro y hy e
      obtain ⟨cd,b⟩ := hi (fromLog y)
        (by rw [fromLog_zero,e,s2Y_Y2s hG]) hy.2.1 (by rw [sp_fromLog]; exact hy.2.2)
      simp only [Pi.zero_apply,add_zero]
      exact ⟨cd,b⟩
  obtain ⟨X',u⟩ := sol data
  refine ⟨X',fun z h0 hz zt zv => ?_⟩
  have core : toLog z ∈ Cfg.core (Y2s G) T' := by
    refine ⟨⟨?_,zt⟩,by rw [mem_ofPred,sp_toLog]; exact zv⟩
    rw [toLog_zero]
    rcases hz.eq_or_lt with e|l
    · rw [e]
    exact (s_anti h0 l).le
  specialize u _ core
  rw [fromLog_toLog h0] at u
  exact ⟨u.1,u.2.1,fun e => u.2.2.1 (congrArg Y2s e),u.2.2.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Normalize.makeSolveAPI

/-! ## Logarithmic equation: uniqueness across positive surfaces -/

namespace Cfg
open SmoothBranching.Extensions

variable (P : Cfg ι)

attribute [local irreducible] mat B

def principal (i : Fin 4) (z : V 4 × E ι) : E ι →L[ℝ] E ι :=
  Fin.cases (ContinuousLinearMap.id ℝ (E ι)) (fun a => -P.mat a (rho z.1,z.2)) i

lemma principal_sym (i z) : IsSym P.B (P.principal i z) := by
  refine Fin.cases (fun _ _ => rfl) (fun a => ?_) i
  rw [principal,Fin.cases_succ]
  intro v w
  simp [P.sym _ _ v w]

lemma principal_cd (i) : ContDiff ℝ ∞ (P.principal i) := by
  refine Fin.cases contDiff_const (fun a => ?_) i
  unfold principal
  simp_rw [Fin.cases_succ]
  exact ((P.mat_cd a).comp ((rho_cd.comp contDiff_fst).prodMk contDiff_snd)).neg

lemma principal_eq {X y} (h : P.LogAt X y) :
    ∑ i, P.principal i (y,X y) (pd i X y) = P.src (rho y) (X y) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  funext i
  simp only [principal,Fin.cases_zero,Fin.cases_succ,
    ContinuousLinearMap.id_apply,neg_apply,
    Pi.add_apply,Finset.sum_apply,Pi.neg_apply,mat0,mat_succ,Finset.sum_neg_distrib]
  rw [show (0 : Fin 3).succ = 1 from rfl]
  rarith [h i]

lemma energy : IsEnergy P.B :=
  ⟨P.symm, fun v h => (pow_pos (norm_pos_iff.mpr h) 2).trans_le (P.coercive v)⟩

def Positive (H : V 4 → ℝ) (y : V 4) (X : E ι) : Prop :=
  ∀ v, v ≠ 0 → 0 < ∑ i, pd i H y * P.B (P.principal i (y,X) v) v

def Solution (u : V 4 → E ι) (y : V 4) : Prop :=
  ContDiffAt ℝ 1 u y ∧ ∀ᶠ x in 𝓝 y, P.LogAt u x

lemma germ {H y u v} (hc : ContDiff ℝ 1 H)
    (hu : P.Solution u y) (hv : P.Solution v y)
    (hp : P.Positive H y (u y))
    (e : ∀ᶠ x in 𝓝 y, H x = H y → u x = v x) : u =ᶠ[𝓝 y] v :=
  sym_unique_germ_of_energy (A := P.principal)
    (F := fun z => P.src (rho z.1) z.2) (B := fun _ => P.B)
    hc.contDiffAt hu.1 hv.1
    (fun i => (P.principal_cd i).contDiffAt.of_le (by simp))
    ((P.good.smooth_src.comp
      ((rho_cd.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.of_le (by simp))
    contDiffAt_const (.of_forall fun _ => ⟨P.energy, fun i => P.principal_sym i _⟩) hp
    (hu.2.mono fun _ h => P.principal_eq h)
    (hv.2.mono fun _ h => P.principal_eq h) e

lemma positive_start (y X) : P.Positive (fun x => x 0) y X := by
  intro v h
  rw [Fin.sum_univ_succ]
  simpa [pd_proj, principal, Ne.symm (Fin.succ_ne_zero _)] using P.energy.2 v h

def flux (v : E ι) := P.B (diag P.speed v) v

lemma flux_limits (v) : 0 ≤ P.flux v ∧ P.flux v ≤ 2 * P.B v v := by
  rw [flux,P.B_apply,P.B_apply,Finset.mul_sum]
  have b i := zero_le_one.trans (P.bw_ge i)
  have e i : diag P.speed v i = P.speed i * v i := rfl
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [e]
    rarith [b i * sq_nonneg (v i) * (P.speed_bounds i).1]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [e]
    rarith [b i * sq_nonneg (v i) * (P.speed_bounds i).2]

lemma principal_t (z v) :
    P.B (P.principal (Fin.succ 0) z v) v = P.flux v := by
  have h : P.principal (Fin.succ 0) z v = diag P.speed v := by
    funext i
    rw [principal,Fin.cases_succ,neg_apply,Pi.neg_apply,mat0,neg_mul,neg_neg]
    rfl
  rw [h,flux]

lemma principal_angle (a : Fin 2) (y X v) :
    P.B (P.principal a.succ.succ (y,X) v) v =
      ((1 - rho y ^ 8) * X (P.bIx a)) * P.flux v -
      rho y ^ 8 * P.B (P.mat a.succ (1,X) v) v := by
  have h : P.principal a.succ.succ (y,X) v =
      ((1 - rho y ^ 8) * X (P.bIx a)) • diag P.speed v -
      rho y ^ 8 • P.mat a.succ (1,X) v := by
    funext i
    simp only [principal,Fin.cases_succ,neg_apply,Pi.neg_apply,mat_succ,ang,one_pow,
      Pi.sub_apply, Pi.smul_apply,smul_eq_mul, show diag P.speed v i = P.speed i * v i from rfl]
    rarith
  simp [h,flux]

lemma mat_bound (C : ℝ) :
    ∃ D > 0, ∀ a : Fin 2, ∀ X, ‖X‖ ≤ C → ∀ v,
      |P.B (P.mat a.succ (1,X) v) v| ≤ D * P.B v v := by
  refine unify fun a => ?_
  have h : Continuous (fun X => P.B.comp (P.mat a.succ (1,X))) :=
    continuous_const.clm_comp ((P.mat_cd _).continuous.comp (continuous_const.prodMk continuous_id))
  have u : Continuous (fun X => ‖P.B.comp (P.mat a.succ (1,X))‖) :=
    Continuous.norm (f := fun X => P.B.comp (P.mat a.succ (1,X))) h
  obtain ⟨M,m⟩ := ((isCompact_closedBall (0:E ι) C).image u).bddAbove
  refine ⟨max 1 M,lt_max_of_lt_left one_pos,fun D d X hx v => ?_⟩
  refine ((P.B.comp (P.mat a.succ (1,X))).le_opNorm₂ v v).trans ?_
  obtain ⟨d1,d2⟩ := max_le_iff.mp d
  rw [mul_assoc, ← sq]
  exact mul_le_mul ((m (mem_image_of_mem _ (by simpa using hx))).trans d2)
    (P.coercive v) (sq_nonneg _) (zero_le_one.trans d1)

def Tame (C : ℝ) (y : V 4) (X : E ι) : Prop :=
  ‖X‖ ≤ C ∧ ∀ a, |X (P.bIx a)| ≤ C * (rho y + P.root y)

lemma speeds {C : ℝ} (hc : 0 ≤ C) :
    ∃ M > 0, ∀ H y X, rho y ≤ 1 → P.Tame C y X → ∀ δ > 0,
      3 * δ + M * rho y ≤ pd 0 H y →
      M * P.root y - δ ≤ pd 1 H y →
      (∀ a : Fin 2, |pd a.succ.succ H y| ≤ 2) →
      P.Positive H y X := by
  obtain ⟨D,hD,b⟩ := P.mat_bound C
  refine ⟨8*C+4*D,by positivity, ?_⟩
  intro H y X r1 hx δ hδ hs ht ha v hv
  have e := P.energy.2 v hv
  obtain ⟨f,g⟩ := P.flux_limits v
  have r := rho_pos y
  have p : rho y ^ 8 ≤ rho y := pow_le_of_le_one r.le r1 (by decide)
  have h (a : Fin 2) :
      -(2 * (C * (rho y + P.root y) * P.flux v + rho y * (D * P.B v v))) ≤
      pd a.succ.succ H y * P.B (P.principal a.succ.succ (y,X) v) v := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    refine mul_le_mul (ha a) ?_ (abs_nonneg _) (by rarith)
    rw [P.principal_angle]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_of_nonneg f,
          abs_of_nonneg (sub_nonneg.mpr (p.trans r1))]
      rarith [hx.2 a * f, pow_pos r 8 * abs_nonneg (X (P.bIx a)) * f]
    · rw [abs_mul,abs_of_pos (pow_pos r 8)]
      exact mul_le_mul p (b a X hx.1 v) (abs_nonneg _) r.le
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,P.principal_t,
    show P.principal 0 (y,X) v = v from rfl,
    show (0 : Fin 3).succ = 1 from rfl, Fin.sum_univ_two]
  have t := P.root_pos y
  rarith [h 0,h 1,hs * e,ht * f,hδ * g,hδ * e,hc * r * g,hc * t * f,hD * t * f]

/-! ## Proper cones for uniqueness -/

def aperture (q y : V 4) := ∑ a : Fin 2, (y a.succ.succ - q a.succ.succ)^2

def clock (a T M K δ : ℝ) (q y : V 4) :=
  aperture q y +
    (8*M * (decay a - rho y) +
      48*K * P.root y +
      δ * (3 * (y 0 - a) + (T - y 1)))

lemma clock_cd (a T M K δ q) : ContDiff ℝ 1 (P.clock a T M K δ q) := by
  have h (i : Fin 4) : ContDiff ℝ 1 (fun y : V 4 => y i) := contDiff_apply ..
  exact (ContDiff.sum fun _ _ => ((h _).sub contDiff_const).pow _).add
    (((contDiff_const.mul (contDiff_const.sub rho_cd)).add
      (contDiff_const.mul P.cdroot)).add
        (contDiff_const.mul ((contDiff_const.mul ((h _).sub contDiff_const)).add
          (contDiff_const.sub (h _)))))

lemma clock_pd (a T M K δ q y) (i) :
    pd i (P.clock a T M K δ q) y =
      (if 0 = i then 3 * δ + M * rho y else 0) +
      (if 1 = i then K * rate P.d * P.root y - δ else 0) +
      ∑ j : Fin 2, if j.succ.succ = i then 2 * (y j.succ.succ - q j.succ.succ) else 0 := by
  let l (i : Fin 4) : V 4 →L[ℝ] ℝ := .proj i
  have d i : HasFDerivAt (fun y => y i) (l i) y := (l i).hasFDerivAt
  have e : HasFDerivAt rho ((-rho y / 8) • l 0) y :=
    (decay_deriv _).comp_hasFDerivAt y (d 0)
  have ap := HasFDerivAt.fun_sum (u := Finset.univ) (fun (j : Fin 2) _ =>
    ((d j.succ.succ).sub_const (q j.succ.succ)).pow 2)
  refine ((ap.add ((((e.const_sub (decay a)).const_mul (8*M)).add
    ((P.droot y).hasFDerivAt.const_mul (48*K))).add
    (((((d 0).sub_const a).const_mul 3).add ((d 1).const_sub T)).const_mul δ))).pd
    (i := i)).trans ?_
  simp [l,P.root_deriv,Pi.single_apply]
  rw [add_comm]
  congr 1
  split_ifs <;> rarith

/-- A compact backward region when H is the clock with suitable
parameters. -/
def sector (H : V 4 → ℝ) (a T : ℝ) :=
  {y | a ≤ y 0 ∧ y 1 ≤ T ∧ H y ≤ 1}

lemma sector_facts {a T M K δ : ℝ} (hm : 0 < M) (hk : 0 < K) (hd : 0 < δ)
    (top : 1 < 48 * K * P.tau T)
    (q : V 4) (hq : ‖sp (sp q)‖ < 6) :
    let H := P.clock a T M K δ q
    IsCompact (sector H a T) ∧ ∀ y ∈ sector H a T,
      y ∈ core a T ∧
      pd 0 H y = 3 * δ + M * rho y ∧
      pd 1 H y = K * rate P.d * P.root y - δ ∧
      ∀ j : Fin 2, |pd j.succ.succ H y| ≤ 2 := by
  intro H
  have nn y : 0 ≤ aperture q y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b y (hy : y ∈ sector H a T) :
      y 1 < T ∧ δ * (3 * (y 0 - a) + (T - y 1)) ≤ 1 ∧ ‖sp (sp y) - sp (sp q)‖ ≤ 1 := by
    obtain ⟨s,t,h⟩ := hy
    unfold H clock at h
    have g : rho y ≤ decay a := decay_anti s
    have ap : aperture q y ≤ 1 :=
      by rarith [h, hm * g, hk * P.root_pos y, hd * s, hd * t]
    refine ⟨t.lt_of_ne ?_, ?_, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
    · intro e
      rw [root,e] at h
      rarith [h,nn y,hm * g,hd * s,top]
    · rarith [h,nn y,hm * g,hk * P.root_pos y]
    · rw [Real.norm_eq_abs]
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow]
      exact le_trans (Finset.single_le_sum
        (f := fun i : Fin 2 => (y i.succ.succ - q i.succ.succ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) ap
  have r y (hy : y ∈ sector H a T) : ‖sp (sp y)‖ < 7 := by
    rarith [(b y hy).2.2,hq,norm_le_norm_sub_add (sp (sp y)) (sp (sp q))]
  constructor
  · refine (isCompact_closedBall (0:V 4) (|a| + |T| + δ⁻¹ + 7)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_apply _)).inter
        ((isClosed_le (continuous_apply _) continuous_const).inter
          (isClosed_le (P.clock_cd ..).continuous continuous_const))) ?_
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    have g : 3 * (y 0 - a) + (T - y 1) ≤ δ⁻¹ := by
      rw [← one_div,le_div_iff₀ hd,mul_comm]; exact (b y hy).2.1
    intro i
    have a0 := abs_le.mp (le_refl |a|)
    have t0 := abs_le.mp (le_refl |T|)
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
    · rw [Real.norm_eq_abs,abs_le]
      constructor <;> rarith [g,hy.1,hy.2.1,a0.1,a0.2,t0.1,t0.2]
    · change ‖y 1‖ ≤ _
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> rarith [g,hy.1,hy.2.1,a0.1,a0.2,t0.1,t0.2]
    · exact (norm_le_pi_norm (sp (sp y)) j).trans ((r y hy).le.trans
        (le_add_of_nonneg_left (by positivity)))
  · intro y hy
    refine ⟨⟨⟨hy.1,(b y hy).1⟩,r y hy⟩, ?_, ?_, fun j => ?_⟩
    · simp [H,P.clock_pd]
    · simp [H,P.clock_pd]
    · have g := (norm_le_pi_norm _ j).trans (b y hy).2.2
      change |y j.succ.succ - q j.succ.succ| ≤ 1 at g
      have j0 : 0 ≠ j.succ.succ := Ne.symm (Fin.succ_ne_zero _)
      have j1 : ∀ k : Fin 2, 1 ≠ k.succ.succ := by decide
      simp only [H,P.clock_pd,ite_eq_right j0,ite_eq_right (j1 j),zero_add,Fin.succ_inj,
        Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,abs_mul]
      rw [abs_of_pos (by rarith : (0:ℝ)<2)]
      rarith [g]

/-- Propagate equality through a sector by uniqueness at clock
level surfaces. -/
lemma fill {l : ℝ} {H : V 4 → ℝ} {a T : ℝ} {u v : V 4 → E ι}
    (hu : ∀ y ∈ core a T, P.Solution u y ∧ P.Solution v y ∧ (l < y 1 → y 0 = a → u y = v y))
    (hc : ContDiff ℝ 1 H) (hk : IsCompact (sector H a T))
    (hp : ∀ y ∈ sector H a T, l < y 1 ∧ y ∈ core a T ∧ 0 < pd 0 H y ∧ P.Positive H y (u y)) :
    ∀ y ∈ sector H a T, u =ᶠ[𝓝 y] v := by
  intro q hq
  by_contra e
  have c : IsClosed {y | ¬ u =ᶠ[𝓝 y] v} := isOpen_setOfPred_eventually_nhds.isClosed_compl
  obtain ⟨x,⟨xs,bad⟩,m⟩ := (hk.inter_right c).exists_isMinOn ⟨q,hq,e⟩ hc.continuous.continuousOn
  obtain ⟨xl,xc,-,px⟩ := hp x xs
  obtain ⟨ux,vx,-⟩ := hu x xc
  have t := (continuous_apply _).continuousAt.eventually (eventually_lt_nhds xc.1.2)
  rcases xs.1.eq_or_lt with e|l
  · refine bad (P.germ (contDiff_apply ..) ux vx (P.positive_start _ _) ?_)
    have b : ∀ᶠ y in 𝓝 x, ‖sp (sp y)‖ < 7 :=
      (continuous_sp.comp continuous_sp).norm.continuousAt.eventually
        (eventually_lt_nhds (show ‖sp (sp x)‖ < 7 from xc.2))
    filter_upwards [t,b,(continuous_apply _).continuousAt.eventually (eventually_gt_nhds xl)]
      with y ty by' ly ey
    have eq := ey.trans e.symm
    exact (hu y ⟨⟨eq.ge,ty⟩,by'⟩).2.2 ly eq
  refine bad (P.germ hc ux vx px ?_)
  filter_upwards [t,(continuous_apply _).continuousAt.eventually (eventually_gt_nhds l)]
    with y ty sy ey
  obtain ⟨-,yc,d,-⟩ := hp y ⟨sy.le,ty.le,ey.le.trans xs.2.2⟩
  have lo : ∃ᶠ z in 𝓝 y, H z < H y := by
    intro e
    have b : IsLocalMin H y := e.mono (fun _ h => le_of_not_gt h)
    rw [pd,b.fderiv_eq_zero] at d
    exact lt_irrefl _ d
  obtain ⟨uy,vy,-⟩ := hu y yc
  refine tendsto_nhds_unique_of_frequently_eq uy.1.continuousAt vy.1.continuousAt (lo.mp ?_)
  filter_upwards [(continuous_apply _).continuousAt.eventually (eventually_lt_nhds ty),
    (continuous_apply _).continuousAt.eventually (eventually_gt_nhds sy)] with z tz sz lt
  have h : u =ᶠ[𝓝 z] v := by
    by_contra e
    have lz := lt.trans_le ey.le
    exact lz.not_ge (m ⟨⟨sz.le,tz.le,lz.le.trans xs.2.2⟩,e⟩)
  exact h.self_of_nhds

lemma gate : Tendsto (fun G => decay (Y2s G)) (𝓝[>] 0) (𝓝 0) := by
  simp only [decay,Y2s,neg_div,neg_neg]
  exact Real.tendsto_exp_atBot.comp
    ((Real.tendsto_log_nhdsGT_zero.atBot_div_const (by rarith)).atBot_div_const (by rarith))

lemma tail {ε : ℝ} (h : 0 < ε) : ∃ b, ∀ t ≤ b, P.tau t ≤ ε := by
  have l : Tendsto P.tau atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atBot (one_pos.trans_le (rate_ge P.d))).atBot_div_const (by rarith))
  exact eventually_atBot.mp (l.eventually_le_const h)

def Unique (C a : ℝ) : Prop :=
  ∀ {u v T},
    (∀ y ∈ core a T, P.Tame C y (u y)) →
    (∀ y ∈ core a T, P.Solution u y ∧ P.Solution v y ∧ (y 0 = a → u y = v y)) →
    ∃ b ≤ T, ∀ y : V 4, a ≤ y 0 → y 1 < b → ‖sp (sp y)‖ < 6 → u =ᶠ[𝓝 y] v

def cap (q : V 4) := q 1 + 384
def foot (a : ℝ) (q : V 4) := q 1 - 6 * (q 0 - a) - 384

/-- Domain of dependence: need the gate between `foot` and `cap`. -/
lemma dependence {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ G in 𝓝[>] 0, ∃ B, ∀ q : V 4, let a := Y2s G
      a ≤ q 0 → cap q ≤ B → ‖sp (sp q)‖ < 6 →
      ∀ u v, (∀ y ∈ core a (cap q),
        P.Tame C y (u y) ∧ P.Solution u y ∧ P.Solution v y ∧
        (foot a q < y 1 → y 0 = a → u y = v y)) →
          u =ᶠ[𝓝 q] v := by
  obtain ⟨M, hm, h⟩ := P.speeds hc
  obtain ⟨B, hB⟩ := P.tail (show 0 < 2/(48*M) by positivity)
  filter_upwards [gate.eventually_le_const one_pos, gate.eventually_le_const
    (show 0 < 1/(32*M) by positivity)] with G r s
  refine ⟨B, ?_⟩
  intro q a sq tq aq u v sol
  have bt := (le_div_iff₀ (by positivity)).mp (hB _ tq)
  have t : 0 < P.tau (cap q) := Real.exp_pos _
  obtain ⟨K, hK⟩ : ∃ K, K * (48 * P.tau (cap q)) = 2 :=
    ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have top : 1 < 48 * K * P.tau (cap q) := by rarith [hK]
  have k : M ≤ K := le_of_mul_le_mul_right (by rarith [bt, hK]) t
  have hk := hm.trans_le k
  have cp : q 1 < cap q := by unfold cap; rarith
  obtain ⟨δ, hd, d⟩ : ∃ δ > 0, δ * (3 * (q 0 - a) + (cap q - q 1)) = 1/2 :=
    have p : 0 < 3 * (q 0 - a) + (cap q - q 1) := by rarith [sq, cp]
    ⟨_, div_pos (by rarith) p, div_mul_cancel₀ _ p.ne'⟩
  obtain ⟨compact, j⟩ := P.sector_facts (a := a) hm hk hd top q aq
  refine P.fill (fun y hy => (sol y hy).2) (P.clock_cd ..) compact (fun y hy => ?_)
    q ⟨sq, cp.le, ?_⟩
  · obtain ⟨yc, hs, ht, ha⟩ := j y hy
    refine ⟨?_, yc, hs.symm ▸ (by have := rho_pos y; positivity),
      h _ _ _ ((decay_anti hy.1).trans r) (sol y yc).1 δ hd hs.ge ?_ ha⟩
    · have l := hy.2.2
      have dcy : rho y ≤ decay a := decay_anti hy.1
      have ap : 0 ≤ aperture q y := by unfold aperture; positivity
      rw [clock] at l
      unfold foot
      apply lt_of_mul_lt_mul_left _ hd.le
      unfold cap at l d
      rarith [ap, l, d, hy.1 * hd, dcy * hm, hk * P.root_pos y]
    · rarith [ht, k * P.root_pos y, hk * rate_ge P.d * P.root_pos y]
  · have s : decay a * (32*M) ≤ 1 := (le_div_iff₀ (by positivity)).mp s
    have r : P.root q * 8 ≤ P.tau (cap q) := by
      rw [root, tau, tau, cap, mul_add, add_div, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (le_trans (by rarith [rate_ge P.d])
        (Real.add_one_le_exp _)) (Real.exp_pos _).le
    rw [clock, show aperture q q = 0 by simp [aperture]]
    rarith [s, hK, r * hk, d, hm * rho_pos q]

lemma uniqueness {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ G in 𝓝[>] 0, P.Unique C (Y2s G) := by
  filter_upwards [P.dependence hc] with G g
  obtain ⟨B,h⟩ := g
  intro u v T tame sol
  refine ⟨min T B - 384, by rarith [min_le_left T B], fun q sq tq aq => ?_⟩
  have c : cap q < min T B := lt_sub_iff_add_lt.mp tq
  refine h q sq (c.le.trans (min_le_right ..)) aq u v (fun y hy => ?_)
  have h' : y ∈ core (Y2s G) T :=
    ⟨⟨hy.1.1, hy.1.2.trans (c.trans_le (min_le_left ..))⟩, hy.2⟩
  obtain ⟨a,b,d⟩ := sol y h'
  exact ⟨tame y h',a,b,fun _ => d⟩

/-! ## Completion on tail -/

lemma solution {X y}
    (h : ContDiffAt ℝ 1 X (fromLog y)) (e : ∀ᶠ x in 𝓝 (fromLog y), P.At X x) :
    P.Solution (X ∘ fromLog) y := by
  have c : ContDiffAt ℝ 1 fromLog y := contDiff_fromLog.contDiffAt
  refine ⟨h.comp _ c, ?_⟩
  filter_upwards [c.continuousAt.eventually (e.and (h.eventually (by simp)))] with z hz
  exact (P.log_iff (hz.2.differentiableAt one_ne_zero)).mpr hz.1

lemma tame {X L V : SmoothBranching.V 4 → E ι} {k m y} {C : ℝ} (hc : 0 ≤ C)
    (hr : rho y ≤ 1) (ht : P.root y ≤ 1)
    (h : ∀ i, cnorm k (fun z => X z i) (fromLog y) ≤ C * rho y ^ P.r i ∧
      cnorm k (fun z => L z i) (fromLog y) ≤ P.root y ^ 14 * rho y ^ P.tier i)
    (e : ∀ i, cnorm m (fun z => V z i - (X+L) z i) (fromLog y) ≤
      1 * P.w y * rho y ^ P.tier i) :
    P.Tame (C+2) y (V (fromLog y)) := by
  have p := fromLog_pos y
  have t := P.root_pos y
  have r := rho_pos y
  have u i : |V (fromLog y) i| ≤ C * rho y ^ P.r i + 2 * P.root y := by
    have g : ∀ j : ℕ, j ≠ 0 → P.root y ^ j * rho y ^ P.tier i ≤ P.root y := fun _ j =>
      (mul_le_of_le_one_right (pow_pos t _).le (pow_le_one₀ r.le hr)).trans
        (pow_le_of_le_one t.le ht j)
    have x := (norm_le_cnorm _ _ p).trans (h i).1
    have l := (norm_le_cnorm _ _ p).trans ((h i).2.trans (g _ (by decide)))
    have v := (norm_le_cnorm _ _ p).trans (e i)
    simp only [Real.norm_eq_abs,Pi.add_apply,one_mul, ← P.root_pow] at x l v
    rw [abs_le]
    exact ⟨by rarith [(abs_le.mp x).1,(abs_le.mp l).1,(abs_le.mp v).1,g 24 (by decide)],
      by rarith [(abs_le.mp x).2,(abs_le.mp l).2,(abs_le.mp v).2,g 24 (by decide)]⟩
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => (u i).trans ?_), fun a => ?_⟩
  · rarith [hc * pow_le_one₀ (n := P.r i) r.le hr,ht]
  · have l := Nat.ne_of_gt (P.good.shift_r a)
    rarith [u (P.bIx a), hc * t, r, hc * pow_le_of_le_one r.le hr l]

lemma root_tail (d : P.d = true) (y) :
    Real.exp (7 * fromLog y 1 / 8) = P.root y ^ 14 := by
  rw [root,tau,d, ← Real.exp_nat_mul]
  change Real.exp (7 * y 1 / 8) = Real.exp (_ * (3 * y 1 / 48))
  congr 1
  push_cast
  rarith

theorem reach [SymAPI] (d : P.d = true) (C : ℝ) :
    ∀ᶠ G in 𝓝[>] 0, P.Reach C G := by
  let D := max 0 C
  have hd : 0 ≤ D := le_max_left ..
  filter_upwards [self_mem_nhdsWithin,gate.eventually_le_const one_pos,
    P.uniqueness (C := D + 2) (by positivity)] with G g r unique
  change 0 < G at g
  intro m hm G' T hg X U L ref sol ini
  obtain ⟨δ,d0,solve⟩ := P.solve m hm (s_anti g hg) (sub_lt_self T one_pos) hd one_pos
  obtain ⟨b,ib⟩ := ini δ d0
  obtain ⟨t,ht⟩ := P.tail (lt_min one_pos d0)
  let S := min 0 (min b t - T)
  have s : S ≤ 0 := min_le_left ..
  have st : T+S ≤ min b t := by rarith [show S ≤ min b t - T from min_le_right ..]
  have rt {y : V 4} (h : y 1 < T+S) : P.root y ≤ 1 ∧ P.root y ≤ δ :=
    le_min_iff.mp (ht (y 1) (h.le.trans (st.trans (min_le_right ..))))
  have bulk y (hy : y ∈ domain (Y2s G') (T+S)) :=
    ref (fromLog y) (fromLog_pos y) (Y_small (g.trans hg) hy.1)
      (show y 1 < T by rarith [hy.2.1,s]) (by rw [sp_fromLog]; exact hy.2.2)
  simp only [decay_eq,P.root_tail d] at bulk
  have bx y hy i := ((bulk y hy).2.2.2.2 i).1.trans (mul_le_mul_of_nonneg_right
    (show C ≤ D from le_max_right ..) (pow_pos (rho_pos y) _).le)
  have data : P.Data (m+11) (Y2s G') (Y2s G) (T+S) D δ U L X := by
    constructor
    · intro y hy
      obtain ⟨x,l,ex,el,b⟩ := bulk y hy
      refine ⟨x,l,ex,el,fun i => ⟨bx y hy i,(b i).2.trans ?_⟩⟩
      rarith [(rt hy.2.1).2 * pow_pos (P.root_pos y) 13 * pow_pos (rho_pos y) (P.tier i)]
    · intro y hy e
      obtain ⟨c,b⟩ := ib (fromLog y) (by rw [fromLog_zero,e,s2Y_Y2s g])
        (hy.2.1.trans_le (st.trans (min_le_left ..))) (by rw [sp_fromLog]; exact hy.2.2)
      refine ⟨c, fun i => ?_⟩
      rw [w,d]
      simp_rw [← sub_sub]
      exact b i
  obtain ⟨W,h⟩ := solve s data
  let A := core (Y2s G) (T-1+S)
  have tame y (hy : y ∈ A) : P.Tame (D+2) y ((W ∘ fromLog) y) := by
    have yd := (room (s_anti g hg) (show T-1+S<T+S by rarith) hy).self_of_nhds
    exact P.tame hd ((decay_anti hy.1.1).trans r) (rt yd.2.1).1
      (fun i => ⟨bx _ yd i,((bulk _ yd).2.2.2.2 i).2⟩) (h y hy).2.2.2
  have both y (hy : y ∈ A) : P.Solution (W ∘ fromLog) y ∧ P.Solution (X ∘ fromLog) y ∧
      (y 0 = Y2s G → (W ∘ fromLog) y = (X ∘ fromLog) y) := by
    have g' : fromLog y 0 ≤ G := by
      rcases hy.1.1.eq_or_lt with e|l
      · rw [fromLog_zero,← e,s2Y_Y2s g]
      · exact (Y_small g l).le
    have x := sol _ (fromLog_pos y) g' (show y 1 < T by rarith [hy.1.2,s])
      (by rw [sp_fromLog]; exact hy.2.trans (by rarith))
    obtain ⟨c,e,j,-⟩ := h y hy
    exact ⟨P.solution (c.of_le (by exact_mod_cast (show 1 ≤ m by omega))) e,
      P.solution x.1 x.2,j⟩
  obtain ⟨u,ut,eq⟩ := unique tame both
  refine ⟨1,u,fun z p l v a => ?_⟩
  have m0 : Y2s G ≤ toLog z 0 := by
    rw [toLog_zero]
    rcases l.eq_or_lt with e|l'
    · rw [e]
    exact (s_anti p l').le
  have m1 : ‖sp (sp (toLog z))‖ < 6 := by rwa [sp_toLog]
  have near : X =ᶠ[𝓝 z] W := by
    rw [← fromLog_toLog p]
    exact eventual_fromLog (eq _ m0 v m1).symm
  obtain ⟨c,-,-,est⟩ := h _ ⟨⟨m0,v.trans_le ut⟩,m1.trans (by rarith)⟩
  rw [fromLog_toLog p] at c est
  simp only [w,d] at est
  refine ⟨c.congr_of_eventuallyEq near, fun i => le_trans (cnorm_congr p ?_).le (est i)⟩
  filter_upwards [near] with y hy
  rw [hy,sub_sub]
  rfl

end Cfg

public theorem makeUpAPI [SymAPI] : UpAPI :=
  ⟨fun P h => Cfg.reach ⟨P,true,h⟩ rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Normalize.makeUpAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize
