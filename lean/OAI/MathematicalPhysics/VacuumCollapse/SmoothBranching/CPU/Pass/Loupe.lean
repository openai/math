module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Fade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.NegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# The local jet calculation

Slotwise analytic estimates for the passage kernel. Ci3–4.

* `Thread`: jet bound through a chosen range. `Silk`: sharp range
  and optionally also the deep range, in a way that's stable even
  under taking derivatives with no book-keeping loss.
* `Lens`: point data for a roll. Silk conditions on the parameters
  and local factors at this point. Hessian computation, Taylor
  estimates giving the crucial savings for the cubic remainder.
* `Peek`, `Peer`: zoomed-coordinate tests applied to this setting.
  Enables upgrading the Taylor calculation (and similarly the
  small residual longitudinal phase, the fringe) from a value
  estimate to what we need for jet estimates. The interpolation
  uses particularly small neighborhoods (`Speck`).
* `Loupe`, `Lens`: outputs for the Wick expansion, given also the
  size prices and subproduct control. `grain`, `clear`, `setUp`.
* `Register`, `Copy`: for comparison across tilts or clean/actual.
  Accuracy even for the Wick expansion needed at the marks; a
  `Copy` only has to match **values** around the stationary box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY

variable [Scale]

/-! ## A thread calculus

For the kernel estimates we use two differentiability ranges. It is
convenient that we can take the lower one, too, through a full level
(above e.g. `A`, the ink depth and ReaderLvl). This means that in
interpolating away a very large derivative cost we needn't keep track
of the orders used: we can recover up to *any* small degradation
standard at that level.
-/

def lace : ℕ := 1416

/-- Bounded choice of level. -/
structure Tier where
  lv : ℕ
  lo : lace ≤ lv
  hi : lv ≤ YY

def fine : Tier := ⟨lace,le_rfl,by decide⟩
def full : Tier := ⟨YY,by decide,le_rfl⟩

/-- The sharp range, and optionally the full range with some differentiation
cost. -/
inductive Through (deep : Prop) : Tier → ℝ → Prop
  | sharp : Through deep fine 0
  | high (h : deep) {p : ℝ} (lo : 3*penFee < p) (hi : p ≤ fee) : Through deep full p

omit [Scale] in
lemma Through.nn {d : Prop} {t : Tier} {p : ℝ} (h : Through d t p) : 0 ≤ p := by
  cases h
  · exact le_rfl
  · exact le_trans (by unfold penFee b0; positivity) (le_of_lt ‹3*penFee < p›)

omit [Scale] in
lemma Through.le {d : Prop} {t : Tier} {p : ℝ} (h : Through d t p) : p ≤ fee := by
  cases h
  · unfold fee b0; positivity
  · assumption

section
variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def Thread (t : Tier) (p : ℝ) (a : Hy ℝ) (f : Hy (X → Y)) (x : Hy X) : Prop :=
  ∀ k : Hy ℕ, Std t.lv k → Jet k p a f x

def Silk (deep : Prop) (f : Hy (X → Y)) (x : Hy X) : Prop :=
  ∀ t p, Through deep t p → Thread t p 0 f x

variable {f g : Hy (X → Y)} {x : Hy X}
    {t : Tier} {p q : ℝ} {a b : Hy ℝ}

namespace Thread

lemma val (h : Thread t p a f x) : Cost a (f x) := (h _ (.const 0)).val

lemma congr (h : Thread t p a f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Thread t p a g x :=
  fun k hk => (h k hk).congr e

lemma cost (h : Thread t p a f x) (e : Ev (a = b)) : Thread t p b f x :=
  fun k hk => (h k hk).congr_cost e

variable [Fact Scale.Ok]

lemma mono (h : Thread t p a f x) (e : Ev (b ≤ a)) : Thread t p b f x :=
  fun k hk => (h k hk).mono_cost e

lemma const {c : Hy Y} (h : Cost a c) : Thread t p a (fun _ => c) x :=
  fun _ _ => .const h

lemma zero : Thread t p a (fun _ => (0:Y)) x := .const .zero

lemma add (h : Thread t p a f x) (g' : Thread t p a g x) :
    Thread t p a (fun x => f x + g x) x :=
  fun k hk => (h k hk).add (g' k hk)

protected lemma sub (h : Thread t p a f x) (g' : Thread t p a g x) :
    Thread t p a (fun x => f x - g x) x :=
  fun k hk => (h k hk).sub (g' k hk)

lemma center (h : Thread t p a f x) : Thread t p a (fun z => f z - f x) x :=
  h.sub (.const h.val)

lemma prod {g : Hy (X → Z)} (h : Thread t p a f x) (g' : Thread t p a g x) :
    Thread t p a (fun x => (f x, g x)) x :=
  fun k hk => (h k hk).prodMk (g' k hk)

lemma map (h : Thread t p a f x) (L : Y →L[ℝ] Z) :
    Thread t p a (fun x => L (f x)) x :=
  fun k hk => (h k hk).map L

lemma bilin {g : Hy (X → Z)} (h : Thread t p a f x) (L : Y →L[ℝ] Z →L[ℝ] V)
    (g' : Thread t p b g x) : Thread t p (a+b) (fun x => L (f x) (g x)) x :=
  fun k hk => (h k hk).bilinear L (g' k hk) (hk.mono t.hi)

lemma left {g : Hy (X → Z)} (h : Thread t p 0 f x) (L : Y →L[ℝ] Z →L[ℝ] V)
    (g' : Thread t p b g x) : Thread t p b (fun x => L (f x) (g x)) x :=
  (h.bilin L g').cost (.of_forall (zero_add _))

lemma scale {f : Hy (X → ℝ)} (h : Thread t p a f x) (g' : Thread t p 0 g x) :
    Thread t p a (fun x => f x • g x) x :=
  (h.bilin (ContinuousLinearMap.lsmul ℝ ℝ) g').cost (.of_forall (add_zero _))

lemma apply {f : Hy (X → Y →L[ℝ] Z)} (h : Thread t p 0 f x) (g' : Thread t p b g x) :
    Thread t p b (fun x => f x (g x)) x := h.left (.id _ _) g'

lemma comp_centered {g : Hy (Y → Z)} (h : Thread t q a g (f x))
    (hf : Thread t p q (fun z => f z - f x) x) :
    Thread t p a (fun z => g (f z)) x :=
  fun k hk => (h k hk).comp_centered (hf k hk) (hk.mono t.hi)

lemma comp {g : Hy (Y → Z)} (h : Thread t q a g (f x)) (hf : Thread t p q f x) :
    Thread t p a (fun z => g (f z)) x :=
  h.comp_centered hf.center

lemma id (h : Cost p x) : Thread t p p (fun z => z) x := fun _ _ => .id h
lemma id_sub : Thread t p p (fun z => z - x) x := fun _ _ => .id_sub

lemma fst {f : Hy (X → Y × Z)} (h : Thread t p a f x) :
    Thread t p a (fun z => (f z).1) x := h.map (.fst ..)

lemma snd {f : Hy (X → Y × Z)} (h : Thread t p a f x) :
    Thread t p a (fun z => (f z).2) x := h.map (.snd ..)

omit [Fact Scale.Ok] in
protected lemma fderiv (h : Thread t p p f x) :
    Thread t p 0 (fderiv ℝ f) x :=
  fun _ hk => (h _ (hk.map (·+1))).fderiv.congr_cost (.of_forall (sub_self _))

end Thread

namespace Silk

variable {d : Prop}

lemma thread (h : Silk d f x) (r : Through d t p) : Thread t p 0 f x := h _ _ r
lemma sharp (h : Silk d f x) : Thread fine 0 0 f x := h.thread .sharp
lemma val (h : Silk d f x) : Cost 0 (f x) := h.sharp.val

lemma congr (h : Silk d f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Silk d g x :=
  fun _ _ r => (h.thread r).congr e

variable [Fact Scale.Ok]

lemma const {c : Hy Y} (h : Cost 0 c) : Silk d (fun _ => c) x :=
  fun _ _ _ => .const h

lemma zero : Silk d (fun _ => (0:Y)) x := .const .zero

lemma add (h : Silk d f x) (g' : Silk d g x) : Silk d (fun x => f x + g x) x :=
  fun _ _ r => (h.thread r).add (g'.thread r)

protected lemma sub (h : Silk d f x) (g' : Silk d g x) : Silk d (fun x => f x - g x) x :=
  fun _ _ r => (h.thread r).sub (g'.thread r)

lemma prod {g : Hy (X → Z)} (h : Silk d f x) (g' : Silk d g x) :
    Silk d (fun x => (f x,g x)) x := fun _ _ r => (h.thread r).prod (g'.thread r)

lemma map (h : Silk d f x) (L : Y →L[ℝ] Z) : Silk d (fun x => L (f x)) x :=
  fun _ _ r => (h.thread r).map L

lemma fst {f : Hy (X → Y × Z)} (h : Silk d f x) : Silk d (fun x => (f x).1) x := h.map (.fst ..)

lemma snd {f : Hy (X → Y × Z)} (h : Silk d f x) : Silk d (fun x => (f x).2) x := h.map (.snd ..)

lemma bilin {g : Hy (X → Z)} (h : Silk d f x) (L : Y →L[ℝ] Z →L[ℝ] V) (g' : Silk d g x) :
    Silk d (fun x => L (f x) (g x)) x := fun _ _ r => (h.thread r).left L (g'.thread r)

lemma smul {f : Hy (X → ℝ)} (h : Silk d f x) (g' : Silk d g x) :
    Silk d (fun x => f x • g x) x := h.bilin (.lsmul ℝ ℝ) g'

lemma mul {f g : Hy (X → ℝ)} (h : Silk d f x) (g' : Silk d g x) :
    Silk d (fun x => f x * g x) x := h.smul g'

lemma center (h : Silk d f x) : Silk d (fun z => f z - f x) x := h.sub (.const h.val)

lemma boost (h : Silk d f x) (r : Through d t p) (hv : Cost p (f x)) :
    Thread t p p f x := by
  have nn := r.nn
  cases r with
  | sharp => exact h.sharp
  | high deep lo hi =>
    obtain ⟨q,l,u⟩ := exists_between lo
    obtain ⟨N,hN⟩ := exists_nat_gt (p / (p-q))
    intro k hk
    have a := h.thread (.high deep l (u.le.trans hi)) k hk
    refine ⟨a.cd,fun j hj => ?_⟩
    by_cases low : Ev (j ≤ N)
    · by_cases zero : Ev (j = 0)
      · refine .trans (.of_ev_eq ?_) (.trans hv.bound (.of_ev_eq ?_)) <;>
          filter_upwards [zero] with _ hz <;> rw [hz] <;> simp
      refine (h.sharp _ (.const N)).iter low |>.trans (scaleOk.rpow_le ?_)
      filter_upwards [ev_not.mpr zero] with _ nz
      simpa using (le_mul_of_one_le_left nn
        (show 1 ≤ (j:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz))
    · refine (a.iter hj).trans (scaleOk.rpow_le ?_)
      filter_upwards [ev_not.mpr low] with _ large
      have e := (div_lt_iff₀ (sub_pos.mpr u)).mp
        (lt_trans hN (Nat.cast_lt.mpr (lt_of_not_ge large)))
      linarith only [e]

lemma thrust (h : Silk d f x) (r : Through d t p) :
    Thread t p p (fun z => f z - f x) x :=
  h.center.boost r (by simpa only [sub_self] using (Cost.zero (E := Y)))

protected lemma fderiv (h : Silk d f x) : Silk d (fderiv ℝ f) x := by
  intro t p r
  exact (h.thrust r).fderiv.congr (.of_forall (.of_forall (fun _ => (fderiv_sub_const ..).symm)))

lemma comp_centered {g : Hy (Y → Z)} (h : Silk d g (f x))
    (hf : Silk d (fun z => f z - f x) x) :
    Silk d (fun z => g (f z)) x :=
  fun _ _ r => (h.thread r).comp_centered
    (hf.boost r (.diff_of_eq (.of_forall rfl)))

lemma comp {g : Hy (Y → Z)} (h : Silk d g (f x)) (hf : Silk d f x) :
    Silk d (fun z => g (f z)) x := h.comp_centered hf.center

lemma id_sub : Silk d (fun z => z - x) x :=
  fun _ _ r => Thread.id_sub.mono (.of_forall r.nn)

lemma id (h : Cost 0 x) : Silk d (fun z => z) x :=
  (id_sub.add (.const h)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma typed (h : Typed 0 0 f x) : Silk d f x :=
  fun t _ r k hk => (h k (hk.mono t.hi)).mono_p (.of_forall r.nn)

lemma smooth {P : Hy (X → Prop)} (w : Warm P x) (s : Std YY f)
    (h : Ev (∀ x, P x → ContDiffAt ℝ ∞ f x)) : Silk d f x :=
  typed (w.typed s h)

/-- For smooth functions of a warm value. -/
lemma act {g : Y → Z} {P : Y → Prop} (h : Silk d f x)
    (w : Warm P (f x)) (s : ∀ y, P y → ContDiffAt ℝ ∞ g y) :
    Silk d (fun x => g (f x)) x :=
  (smooth w (.const _) (.of_forall s)).comp h

end Silk
end

/-- Closeness on a genuinely infinitesimal (vs. subpower) scale. -/
def Speck {X : Type} [NormedAddCommGroup X] (x y : Hy X) : Prop :=
  ‖y - x‖ ≺[sub] 1

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {x y z : Hy X} {a : Hy ℝ}

namespace Speck
open scoped Ultra.Grow

lemma tiny (h : Speck x y) : ‖y - x‖ ≺[sub] 1 := h

lemma refl (x : Hy X) : Speck x x := by
  simp only [Speck, sub_self, norm_zero]; ugrow []

lemma symm (h : Speck x y) : Speck y x := by simpa only [Speck, norm_sub_rev] using h

lemma trans (h : Speck x y) (j : Speck y z) : Speck x z := by
  have e : Ev (‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  unfold Speck
  ugrow [e,h.tiny,j.tiny]

lemma mic (h : Speck x y) : Mic 0 x y :=
  Mic.of_zero (fun g => h (g.mono level_le_sub))

lemma perturb (h : Speck x y) (c : Cost 0 x) : Cost 0 y :=
  c.of_diff (.of_one h.tiny.bound)

lemma smaller {u v : Hy Y} (h : Speck x y) (e : ‖v-u‖ ≲[sub] ‖y-x‖) : Speck u v :=
  fun g => h (g.trans e)

lemma fst {x y : Hy (X × Y)} (h : Speck x y) : Speck x.1 y.1 :=
  h.smaller (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (y-x))))

lemma snd {x y : Hy (X × Y)} (h : Speck x y) : Speck x.2 y.2 :=
  h.smaller (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_snd_le (y-x))))

variable [Fact Scale.Ok]

lemma of_cost (h : Cost a (y-x)) (s : Std YY a) (p : Ev (0 < a)) : Speck x y :=
  fun g => scaleOk.strict_rpow s p (g.trans h.bound)

lemma eventually {P : Hy (X → Prop)}
    (h : ∀ y : Hy X, Speck x y → Ev (P y)) : Ev (∀ᶠ y in 𝓝 x, P y) :=
  Mic.eventually fun y m => h y (.of_cost m.bound (.const 1) (.of_forall one_pos))

lemma mic_pos (h : Speck x y) :
    ∃ a : Hy ℝ, Std YY a ∧ Ev (0 < a) ∧ Mic a x y := by
  obtain ⟨a,s,p,b⟩ := (scaleOk.strict_iff (a := 0)).mp (by simpa using h.tiny)
  simp only [zero_add, abs_norm] at b
  exact ⟨a,s,p,h.mic.tiny,.of_le (.of_forall (norm_nonneg _)) (b.mono le_of_lt)⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] {f : Hy (X → Y)}

lemma lip (h : Speck x y)
    (hf : ∀ z : Hy X, Speck x z → Thread fine 0 0 f z) :
    ‖f y - f x‖ ≲[sub] ‖y - x‖ := by
  obtain ⟨a,s,p,m⟩ := h.mic_pos
  simpa using m.mean_value (fun z mz =>
    have d := hf z (.of_cost mz.bound s p)
    ⟨(d _ (.const 1)).cd.mono (·.differentiableAt (by simp)),d.fderiv.val.bound_one⟩)

lemma change (h : Speck x y) (c : Cost a (y-x))
    (hf : ∀ z : Hy X, Speck x z → Thread fine 0 0 f z) :
    Cost a (f y - f x) := (h.lip hf).trans c.bound

end Speck

namespace Thread

variable [Fact Scale.Ok] [NormedSpace ℝ X] [NormedSpace ℝ Y] {f : Hy (X → Y)} {b c : Hy ℝ} {t : Tier}

omit [Scale] [Fact Scale.Ok] in
private lemma rates (a b c : ℝ) (h : c < b) (j : ℕ) :
    ∃ v : ℝ × ℕ, 0 < v.1 ∧ j ≤ v.2 ∧ b - v.2*v.1 ≤ a ∧ c ≤ b - j*v.1 := by
  let p := (b-c) / (j+1)
  have q : (0:ℝ) < j+1 := by positivity
  have hp : 0 < p := div_pos (sub_pos.mpr h) q
  obtain ⟨k,hk⟩ := exists_nat_gt (max (j:ℝ) ((b-a)/p))
  exact ⟨(p,k),hp,Nat.cast_le.mp (max_lt_iff.mp hk).1.le,
    sub_le_comm.mp ((div_lt_iff₀ hp).mp (max_lt_iff.mp hk).2).le,
    le_sub_comm.mp (by linarith only [hp, show p * (j+1) = b-c from div_mul_cancel₀ _ q.ne'])⟩

/-- Trade a value gain for a slightly smaller through-level jet gain. -/
lemma improve (h : ∀ y : Hy X, Speck x y → Thread t 0 a f y ∧ Cost b (f y))
    (sa : Std t.lv a) (sb : Std t.lv b) (sc : Std t.lv c) (e : Ev (c < b)) :
    Thread t 0 c f x := by
  intro j hj
  let P : Hy (ℝ × ℕ → Prop) := fun v =>
    0 < v.1 ∧ j ≤ v.2 ∧ b - v.2*v.1 ≤ a ∧ c ≤ b - j*v.1
  have sp : Std t.lv P := by unfold P; ustd [sa,sb,sc,hj]
  obtain ⟨v,s,r⟩ := sp.ev_exists.mp (e.mono fun e => rates _ _ _ e _)
  unfold P at r
  have s1 := (s.map Prod.fst).mono t.hi
  have s2 := s.map Prod.snd
  obtain ⟨p,r⟩ := ev_and.mp r
  have d := jet_interp (s2.mono t.hi) (p.mono le_of_lt)
    (fun y m => (h y (.of_cost m.bound s1 p)).1 _ s2)
    (fun y m => (h y (.of_cost m.bound s1 p)).2.bound)
    (by simpa using (r.mono fun h => h.2.1))
  refine (d.of_le (r.mono And.left)).mono_each ?_
  filter_upwards [r,p] with _ r p i hi
  simpa using r.2.2.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p.le) b)

omit [Fact Scale.Ok] in
lemma cd (h : Thread t 0 a f x) (k : ℕ) : Ev (ContDiffAt ℝ k f x) := (h k (.const _)).cd

omit [Fact Scale.Ok] in
lemma diff (h : Thread t 0 a f x) : Ev (DifferentiableAt ℝ f x) :=
  (h.cd 1).mono (·.differentiableAt (by simp))

end Thread

/-! ### Partial derivatives -/

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] {Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Silk

variable [Fact Scale.Ok] {d : Prop} {g : Hy (X × Y → Z)} {p : Hy Y}

lemma restrict (h : Silk d g (x,p)) : Silk d (fun y => g (x,y)) p :=
  h.comp_centered ((Silk.zero.prod Silk.id_sub).congr (.of_forall (.of_forall
    (fun _ => Prod.ext (sub_self _) rfl))))

lemma sndDeriv (h : Silk d g (x,p)) :
    Silk d (fun v => fderiv ℝ (fun y => g (v.1,y)) v.2) (x,p) := by
  let L : Y →L[ℝ] X × Y := .inr _ _ _
  refine (h.fderiv.map ((ContinuousLinearMap.compL ℝ Y (X × Y) Z).flip L)).congr ?_
  refine (h.sharp.cd 1).mono fun h => (h.eventually (by simp)).mono fun v hv =>
    ((hv.differentiableAt (by simp)).hasFDerivAt.comp v.2
      ((hasFDerivAt_const v.1 v.2).prodMk (hasFDerivAt_id v.2))).fderiv

end Silk
end

namespace Negative

omit [Scale] in
lemma cloud_eq (f : Patch → ℝ) (x v : Patch) :
    cloud f x v = f (x+v) - (f x + fderiv ℝ f x v +
      (2:ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x v v) := by
  rw [cloud, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, div_eq_inv_mul]

open SmoothBranching.Taylor

omit [Scale] in
private lemma cloud_le {f : Patch → ℝ} {x v : Patch}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (↑(3:ℕ)) f (x + t • v)) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ‖cloud f x v‖ ≤
      ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ * ‖v‖ ^ 3 / (Nat.factorial 3 : ℝ) := by
  obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (f := fun t => ‖iteratedFDeriv ℝ 3 f (x + t • v)‖)
    (fun t ht => (((h t ht).continuousAt_iteratedFDeriv le_rfl).comp' (f := fun t : ℝ => x + t • v)
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).norm.continuousWithinAt)
  have d : ContDiffAt ℝ (↑(3:ℕ)) (fun y => f (x + y)) 0 :=
    ContDiffAt.comp 0 (by simpa using h 0 (by simp)) (contDiffAt_const.add contDiffAt_id)
  have e := norm_remainder_le (n := 2) h (fun _ u => m u)
  rw [← cut_translate, cut_succ, cut_succ, cut_zero] at e
  rw [piece_diagonal (n := 1) (d.of_le (by norm_num)),
    piece_diagonal (n := 2) (d.of_le (by norm_num)),
    iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left] at e
  exact ⟨t,ht,by simpa [Nat.factorial,cloud,div_eq_inv_mul] using e⟩

variable [Fact Scale.Ok]

lemma cloud_cost {f : Hy (Patch → ℝ)} {x v : Hy Patch} {a : Hy ℝ}
    (cv : Cost a v) (sa : Std YY a) (pa : Ev (0 < a))
    (h : ∀ y : Hy Patch, Speck x y → Thread fine 0 0 f y) :
    Cost (a*3) (cloud f x v) := by
  have near (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0:ℝ) 1)) : Speck x (x+t • v) :=
    have ct : Cost 0 t := .of_real_one (.of_le ht.left ht.right)
    .of_cost (by simpa using ct.smul_left cv) sa pa
  have d : Ev (∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (↑(3:ℕ)) f (x + t • v)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h _ (near _ ht)).cd 3
  obtain ⟨t,w⟩ := ev_exists.mp (d.mono fun d => cloud_le d)
  have c : Cost 0 ‖iteratedFDeriv ℝ 3 f (x+t • v)‖ := .of_real (by
    simpa using ((h _ (near _ w.left)) _ (.const 3)).iter (.of_forall le_rfl))
  simp only [div_eq_mul_inv] at w
  exact ((c.mul_left (by simpa using cv.norm.pow (.const 3))).mul_right
    (.const _)).of_le w.right

end Negative

namespace Roll

section
variable {n : ℕ} (D : Roll n)

def flare (i : ℕ) (x : W × Patch) := D.N.flare x.1 i x.2
def load (A : Cast) (i : ℕ) (x : W × Patch) := D.slot x.1 A i x.2
def u (z : W) := D.center z .u

def first (i : ℕ) (z : W) := fderiv ℝ (D.N.flare z i) (D.p z i)
def second (i : ℕ) (z : W) := fderiv ℝ (fderiv ℝ (D.N.flare z i)) (D.p z i)

def cord (i : ℕ) (a : Ix n) := focusP i (Pi.single a 1)

omit [Scale] in
lemma hess {z : W} (hf : D.reel.Focused z) (a b : Ix n) :
    D.reel.H z a b = ∑ i ∈ Finset.range (n+1),
      D.second i z (cord i b) (cord i a) := by
  have hc : ∀ i ≤ n, ContDiffAt ℝ (↑(2:ℕ)) (D.N.flare z i)
      (focusP i (D.center z)) := hf.smooth
  have e := Negative.jet_phase hc ![Pi.single b 1, Pi.single a 1]
  rw [Negative.phase_hess (Negative.cd_phase hc)] at e
  simp [iteratedFDeriv_two_apply] at e
  exact e

end

/-! ## Slots at one setting -/

variable {n : Hy ℕ} {D : Family (Roll n)} {deep : Prop} {z : Hy W} {i : Hy ℕ}

/-- Stationary action, phase geometry and amplitudes in local coordinates. -/
structure Lens (deep : Prop) (D : Family (Roll n)) (z : Hy W) : Prop where
  here : Cost 0 z
  contact : Negative.Contact D.N D.δ z (D.center z)
  length : ↑(n+1 : ℕ) ≲[yc] L
  ask : D.ask ≲[sub] 1
  freq : ∃ e : Hy ℝ, Std YY e ∧ ExactCost (-e) D.K ∧ Ev (b/10 ≤ e) ∧ Ev (e ≤ 1)
  p {i : Hy ℕ} : Ev (i ≤ n) → Silk deep (fun z => D.p z i) z
  u : Silk deep D.u z
  limited {i : Hy ℕ} : Ev (i ≤ n) → Lim ‖D.light z i‖
  light {i : Hy ℕ} : Ev (i ≤ n) → Silk deep (fun z => D.light z i) z
  flare {i : Hy ℕ} : Ev (i ≤ n) → ∀ {x : Hy Patch}, Speck (D.p z i) x →
    Silk deep (D.flare i) (z,x)
  load {i : Hy ℕ} : Ev (i ≤ n) → ∀ {x : Hy Patch}, Speck (D.p z i) x →
    Silk deep (D.load D.cast i) (z,x)
  flash {i : Hy ℕ} : Ev (i ≤ n) → ∀ {x : Hy Patch}, Speck (D.p z i) x →
    Silk deep (D.load D.flash i) (z,x)

lemma cord_cost (a : Family (Ix n)) : Cost 0 (cord i a) :=
  (Cost.const 1).of_le (.of_forall ((focusP_le _ _).trans (by simp [Pi.norm_single])))

namespace Lens

variable (h : Lens deep D z)
include h

variable [Fact Scale.Ok]

lemma length_sub : ↑(n+1 : ℕ) ≲[sub] 1 :=
  (h.length.mono level_le_sub).trans scaleOk.L_sub.1

lemma focus : Ev (D.reel.Focused z) := by
  have s : Ev (∀ i ≤ n, ContDiffAt ℝ (↑(2:ℕ)) (D.N.flare z i) (D.p z i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (h.flare hi (.refl _)).restrict.sharp.cd 2
  exact filter_all _ => ⟨¡h.contact.grad,¡s⟩

lemma first (e : Ev (i ≤ n)) : Silk deep (D.first i) z :=
  (h.flare e (.refl _)).sndDeriv.comp (f := fun z => (z,D.p z i))
    ((Silk.id h.here).prod (h.p e))

lemma second (e : Ev (i ≤ n)) : Silk deep (D.second i) z :=
  (h.flare e (.refl _)).sndDeriv.sndDeriv.comp (f := fun z => (z,D.p z i))
    ((Silk.id h.here).prod (h.p e))

lemma exp (e : Ev (i ≤ n)) : Silk deep (fun z => Real.exp (-D.light z i)) z :=
  (h.light e).act (g := fun x => Real.exp (-x))
    (Warm.of_lim (h.limited e))
    (fun _ _ => contDiffAt_id.neg.exp)

private lemma hess_sum (a b : Family (Ix n)) :
    Silk deep (fun z => ∑ i ∈ Finset.range (n+1),
      D.second i z (cord i b) (cord i a)) z := by
  intro t p r k hk
  refine (Jet.sum (a := 0) (b := 0) (fun i hi => ?_)
    (by simpa using h.length_sub)).congr_cost (.of_forall (zero_add _))
  exact ((((h.second (hi.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h))).thread r).apply
    (.const (cord_cost _))).apply (.const (cord_cost _))) k hk

lemma safe : Safe sub (D.reel.H z) := by
  refine ⟨?_, ev_and.mpr ⟨h.contact.symm,h.contact.det⟩,
    fun a b => ((h.hess_sum a b).val.of_eq (h.focus.mono fun e => D.hess e _ _)).bound_one,
    .of_norm h.contact.inv⟩
  simp only [card_ix]
  exact Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (.of_forall (show _ ≤ 6 * (↑(n+1 : ℕ):ℝ) by push_cast; linarith)))
    (.mul_left (.const _) h.length_sub)

omit [Fact Scale.Ok] in
lemma K_pos : Ev (0 < D.K) := by
  obtain ⟨_,_,b,_⟩ := h.freq
  exact b.pos

lemma K : Cost (-1) D.K := by
  obtain ⟨_,_,k,_,u⟩ := h.freq
  exact k.cost.mono (u.mono neg_le_neg)

lemma R : Cost fee D.reel.R := by
  obtain ⟨_,_,k,l,_⟩ := h.freq
  refine (k.rpow (.const (-0.4))).cost.mono ?_
  filter_upwards [l] with _ l
  unfold b at l
  unfold fee b0
  linarith only [l]

lemma fast : D.reel.gain⁻¹ ≲[sub] hh ^ (2 * Reel.decay) := by
  obtain ⟨_,_,k,l,_⟩ := h.freq
  refine ((k.mul ((k.rpow (.const (-0.4))).pow (.const 2))).inv.cost.mono ?_).real
  filter_upwards [l] with _ l
  push_cast
  unfold b at l
  unfold Reel.decay b
  linarith only [l]

lemma gain : D.reel.gain⁻¹ ≲[sub] 1 :=
  (Cost.of_real h.fast).mono (by upar) |>.real_one

lemma swirl (e : Ev (i ≤ n)) {x : Hy Patch} (cx : Cost 0 x) :
    Cost fee (D.reel.swirl z i x) := by
  obtain ⟨w,s,k,l,_⟩ := h.freq
  have r := k.rpow (.const (-0.4))
  have p : Ev (0 < -w * -0.4) := by
    filter_upwards [l] with _ l
    unfold b at l
    linarith only [l]
  have c := Negative.cloud_cost (r.cost.smul_right cx) (s.map fun w => -w* -0.4) p
    (f := D.N.flare z i) (fun _ sp => (h.flare e sp).restrict.sharp)
  refine (k.cost.mul c).mono ?_
  filter_upwards [l] with _ l
  unfold b at l; unfold fee b0
  linarith only [l]

omit [Fact Scale.Ok] in
lemma fringe_eq : Ev (D.reel.fringe z = D.K * (z .q * (D.u z - (z .v + D.δ)))) := by
  filter_upwards [h.contact.phase] with _ e
  change D.K * (D.N.phase z (D.center z) - _) = _
  rw [e,mul_sub (z .q)]
  rfl

omit [Fact Scale.Ok] in
lemma letter (a : Arg) : Cost 0 (z a) :=
  h.here.of_norm_le (.of_forall (norm_le_pi_norm _ _))

lemma fringe : Cost overshoot (D.reel.fringe z) :=
  ((h.K.mul ((h.letter _).mul_left (.of_real h.contact.label))).mono (.of_forall
    (by intro _; linarith only))).of_eq h.fringe_eq

lemma atP {x : Hy Patch} (cx : Cost 0 x) :
    Cost fee (D.reel.atP z i x - D.p z i) :=
  (h.R.smul_right cx).of_eq (.of_forall (add_sub_cancel_left ..))

lemma speck {x : Hy Patch} (cx : Cost 0 x) :
    Speck (D.p z i) (D.reel.atP z i x) :=
  Speck.of_cost (h.atP cx) (.const _) (by upar)

end Lens

lemma cis_cost (x : Hy ℝ) : Cost 0 (cis x) :=
  (Cost.const 1).of_le (.of_forall (norm_cis _).le)

lemma cis_diff {x y a : Hy ℝ} (h : Cost a (x-y)) : Cost a (cis x - cis y) :=
  h.of_norm_le (.of_forall (norm_cis_sub_le ..))

lemma smul_cost_diff {K V : Type} [NormedField K]
    [NormedAddCommGroup V] [NormedSpace K V]
    {x y : Hy K} {u v : Hy V} {a : Hy ℝ}
    (hx : Cost 0 x) (hv : Cost 0 v)
    (c : Cost a (x-y)) (d : Cost a (u-v)) : Cost a (x • u - y • v) :=
  Cost.tri
    ((hx.smul_left d).congr (.of_forall (smul_sub ..)))
    ((c.smul_right hv).congr (.of_forall (sub_smul ..)))

variable [Fact Scale.Ok]

lemma Lens.shade (h : Lens deep D z) (e : Ev (i ≤ n)) (x : Hy Patch) :
    Cost 0 (D.reel.shade z i x) :=
  (cis_cost _).mul_left (h.exp e).val.ofReal

lemma Lens.tile_diff (h : Lens deep D z) (e : Ev (i ≤ n)) {x : Hy Patch} (cx : Cost 0 x) :
    Cost fee (D.reel.tile z i x - D.reel.tile z i 0) := by
  have exp := (h.exp e).val.ofReal
  have d := (cis_diff (x := _) (y := 0)
    ((h.swirl e cx).of_eq (.of_forall (sub_zero _)))).mul_right exp
  simp only [cis_zero,sub_mul,one_mul] at d
  simp only [Reel.tile, Reel.shade_zero,Reel.atP_zero]
  exact smul_cost_diff (h.shade e x) (h.load e (.refl _)).val d
    ((h.speck cx).change (h.atP cx) (fun _ s => (h.load e s).restrict.sharp))

/-! ## Following a jet into the reel -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : Tier} {r : ℝ} {w : Hy (X → W)} {x : Hy X}

/-- A scaled joint test on the slot and external variables. -/
structure Peek (deep : Prop) (t : Tier) (r : ℝ) (D : Family (Roll n))
    (w : Hy (X → W)) (x : Hy X) : Prop where
  range : Through deep t r
  lens : Lens deep D (w x)
  drive : Thread t 0 r (fun y => w y - w x) x

namespace Peek

variable (g : Peek deep t r D w x)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
include g

lemma take {f : Hy (W → Y)} (h : Silk deep f (w x)) :
    Thread t 0 0 (fun y => f (w y)) x :=
  (h.thread g.range).comp_centered g.drive

lemma center (e : Ev (i ≤ n)) :
    Thread t 0 r (fun y => D.p (w y) i - D.p (w x) i) x :=
  ((g.lens.p e).thrust g.range).comp_centered (f := w) g.drive

lemma light (e : Ev (i ≤ n)) : Thread t 0 0 (fun y => D.light (w y) i) x :=
  g.take (g.lens.light e)

variable {v : Hy (X → Patch)}

lemma shift (hv : Thread t 0 0 v x) :
    Thread t 0 r (fun y => D.reel.R • v y) x :=
  (Thread.const (g.lens.R.mono (.of_forall g.range.le))).scale hv

lemma probe (e : Ev (i ≤ n)) (hv : Thread t 0 0 v x)
    {f : Hy (W × Patch → Y)} (hf : ∀ p : Hy Patch, Speck (D.p (w x) i) p → Silk deep f (w x,p)) :
    Thread t 0 0 (fun y => f (w y,D.reel.atP (w y) i (v y))) x :=
  ((hf _ (g.lens.speck hv.val)).thread g.range).comp_centered
    (f := fun y => (w y,D.reel.atP (w y) i (v y)))
    (g.drive.prod (((g.center e).add (g.shift hv).center).congr
      (.of_forall (.of_forall fun _ => add_sub_add_comm ..))))

lemma swirl (e : Ev (i ≤ n)) (hv : Thread t 0 0 v x) :
    Thread t 0 (-1) (fun y => D.reel.swirl (w y) i (v y)) x := by
  have a := g.probe e hv (fun _ => g.lens.flare e)
  have b := ((g.lens.flare e (.refl _)).thread g.range).comp_centered
    (f := fun y => (w y,D.p (w y) i)) (g.drive.prod (g.center e))
  have s := (g.shift hv).mono (.of_forall g.range.nn)
  have d := (g.take (g.lens.first e)).apply s
  have q := ((g.take (g.lens.second e)).apply s).apply s
  simp only [Reel.swirl, Negative.cloud_eq]
  exact (Thread.const g.lens.K).scale
    (a.sub ((b.add d).add ((Thread.const (.const _)).scale q)))

end Peek

/-- Joint test on a speck neighborhood, for interpolating. -/
def Peer (deep : Prop) (t : Tier) (r : ℝ) (D : Family (Roll n))
    (w : Hy (X → W)) (x : Hy X) : Prop :=
  ∀ y : Hy X, Speck x y → Peek deep t r D w y

namespace Peer

variable (g : Peer deep t r D w x)
include g

omit [Fact Scale.Ok] in
lemma peek : Peek deep t r D w x := g _ (.refl _)

lemma H (a b : Family (Ix n)) :
    Thread t 0 0 (fun y => D.reel.H (w y) a b) x :=
  (g.peek.take (g.peek.lens.hess_sum a b)).congr (Speck.eventually fun y s =>
    (g y s).lens.focus.mono (fun h => D.hess h a b))

lemma fringe : Thread t 0 0 (fun y => D.reel.fringe (w y)) x := by
  have h := g.peek.lens
  have v := (Cost.of_real h.contact.label).mono (b := 0) (by upar)
  have u := h.u.val
  have c : Cost 0 D.δ :=
    ((u.sub v).sub (h.letter .v)).of_eq (.of_forall (by intro _; unfold Roll.u; abel))
  have sh : Std lace overshoot := by upar
  refine (Thread.improve
    (f := fun y => D.K * (w y .q * (D.u (w y) - (w y .v + D.δ))))
    (fun y s => ?_) (.const (-1)) (sh.mono t.lo) (.const 0)
    (by upar)).congr (Speck.eventually fun y s => (g y s).lens.fringe_eq)
  have p := g y s
  have letter (a : Arg) : Thread t 0 0 (fun y => w y a) y :=
    (p.take (Silk.id p.lens.here)).map (.proj a)
  exact ⟨(Thread.const h.K).scale ((letter _).scale
    ((p.take p.lens.u).sub ((letter _).add (.const c)))), p.lens.fringe.congr p.lens.fringe_eq⟩

end Peer

end

end Roll

namespace Thread

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t : Tier} {x : Hy X} {k : Hy ℕ}

lemma atOne {f : Hy (X → Y)} (h : Thread t 0 0 f x) (s : Std t.lv k) :
    JetAt sub k 1 f x := by
  simpa using Jet.zero_iff.mp (h k s)

lemma cis {f : Hy (X → ℝ)} (h : Thread t 0 0 f x) :
    Thread t 0 0 (fun y => cis (f y)) x := by
  intro k s
  rw [Jet.zero_iff]
  simpa using cloud_cis (s.mono t.hi) (h.atOne s)

lemma atLimited [Fact Scale.Ok] {f : Hy (X → Y)} {a : Hy ℝ}
    (h : Thread t 0 a f x) (s : Std t.lv k)
    (sa : Std YY a) (pa : Ev (0 < a)) :
    JetAt yc k 1 f x := by
  have j := Jet.zero_iff.mp (h k s)
  exact ⟨j.cd,show jnorm k f x ≲[yc] 1 from
    (show jnorm k f x ≺[yc] 1 from fun g =>
      scaleOk.strict_rpow sa pa ((g.mono level_le_sub).trans j.bound)).bound⟩

end Thread

namespace Roll

variable [Fact Scale.Ok] {n : Hy ℕ} {D : Family (Roll n)} {deep : Prop}
    {z : Hy W} {i : Hy ℕ} {r : ℝ} {t : Tier}

namespace Peer

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : Hy (X → W)} {x : Hy X} {v : Hy (X → Patch)}
    (g : Peer deep t r D w x) (e : Ev (i ≤ n))
    (hv : ∀ y : Hy X, Speck x y → Thread t 0 0 v y)

include g e hv

lemma swirl : Thread t 0 0 (fun y => D.reel.swirl (w y) i (v y)) x :=
  .improve (fun y s => ⟨(g y s).swirl e (hv y s),
    (g y s).lens.swirl e (hv y s).val⟩) (.const _) (.const _) (.const _) (by upar)

lemma shade : Thread t 0 0 (fun y => D.reel.shade (w y) i (v y)) x :=
  (g.swirl e hv).cis.left (.mul ℝ ℂ)
    ((g.peek.take (g.peek.lens.exp e)).map Complex.ofRealCLM)

lemma tile : Thread t 0 0 (fun y => D.reel.tile (w y) i (v y)) x :=
  (g.shade e hv).left (.lsmul ℝ ℂ)
    (g.peek.probe e (hv x (.refl _)) (fun _ => g.peek.lens.load e))

lemma tilt : Thread t 0 0 (fun y => D.reel.tilt (w y) i (v y)) x :=
  (g.shade e hv).left (.lsmul ℝ ℂ)
    (g.peek.probe e (hv x (.refl _)) (fun _ => g.peek.lens.flash e))

end Peer

namespace Lens

variable (h : Lens deep D z)
include h

private lemma peer_const (j : Through deep t r) (x : Hy Patch) :
    Peer deep t r D (fun _ => z) x :=
  fun _ _ => ⟨j,h,Thread.const (.diff_of_eq (.of_forall rfl))⟩

lemma tile (j : Through deep t r) (e : Ev (i ≤ n)) {x : Hy Patch} (c : Cost 0 x) :
    Thread t 0 0 (D.reel.tile z i) x :=
  (h.peer_const j x).tile e (fun _ s => Thread.id (s.perturb c))

lemma tilt (j : Through deep t r) (e : Ev (i ≤ n)) {x : Hy Patch} (c : Cost 0 x) :
    Thread t 0 0 (D.reel.tilt z i) x :=
  (h.peer_const j x).tilt e (fun _ s => Thread.id (s.perturb c))

lemma balanced (a : ‖D.reel.aura z‖ ≲[sub] 1)
    (b : Held n (fun i => D.leading z D.cast i)) :
    Reel.Balanced D.reel z :=
  ⟨h.length_sub,h.ask,h.safe,a,by simpa only [tile_zero]⟩

omit h [Scale] [Fact Scale.Ok] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Through.all (d : deep) : Through deep full fee :=
  .high d (by norm_num [penFee,fee,b0]) le_rfl

lemma setUp (d : deep) (act : Ev (D.reel.ray z = 0)) (b : Reel.Balanced D.reel z)
    (f : ∀ i : Hy ℕ, Ev (i ≤ n) → ‖D.leading z D.cast i‖ ≲[yc] 1) :
    Reel.SetUp D.reel z := by
  refine ⟨h.length,h.K_pos,h.K_pos.mono (fun hp => Real.rpow_pos_of_pos hp _),
    h.focus,act,h.safe,b.aura,?_⟩
  intro k sk i hi x hx
  have c : Cost 0 x := (Cost.const 1).of_le hx
  have e {x} := h.tile (.all d) hi (x := x)
  have v : Thread full 0 (fee/2)
      (fun p => D.reel.tile z i p - D.reel.tile z i 0) x :=
    .improve (fun p sp =>
      ⟨(e (sp.perturb c)).sub (.const (e .zero).val), h.tile_diff hi (sp.perturb c)⟩)
      (.const _) (.const _) (.const _) (by upar)
  have val : ‖D.reel.tile z i 0‖ ≲[yc] 1 := by simpa only [tile_zero] using f i hi
  exact ((v.atLimited sk (.const _) (by upar)).add (.const val)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

end Lens

def Loupe (deep : Prop) (D : Family (Roll n)) (z : Hy W) : Prop :=
  ∀ w : Hy W, Speck z w → Lens deep D w

namespace Loupe

variable (h : Loupe deep D z)
include h

omit [Fact Scale.Ok] in
lemma lens : Lens deep D z := h _ (.refl _)

private lemma peek {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : Through deep t r) (L : X →L[ℝ] W) :
    Peer deep t r D (fun x : X => zoom z (hh ^ r) (L x)) 0 := by
  intro y s
  have c : Cost 0 y := s.perturb .zero
  have scale : hh ^ r ≲[sub] 1 :=
    ((ExactCost.base _).cost.mono (.of_forall j.nn)).real_one
  refine ⟨j,h _ ?_,?_⟩
  · refine s.smaller ?_
    simp only [zoom, add_sub_cancel_left,norm_smul,sub_zero]
    exact Budget.Bound.mul_left scale.abs (.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (L.le_opNorm _))) (.mul_left (.const _) .rfl))
  · simp only [zoom, add_sub_add_left_eq_sub]
    exact ((Thread.const (ExactCost.base _).cost).scale ((Thread.id c).map L)).center

lemma grain (b : Reel.Balanced D.reel z) (j : Through deep t r) {k : Hy ℕ} (s : Std t.lv k) :
    Reel.Grain D.reel z (hh ^ r) k := by
  have w := h.peek j (.id _ _)
  have g := h.peek j (.fst ℝ W Patch)
  have v (x : Hy (W × Patch)) (sx : Speck 0 x) : Thread t 0 0 Prod.snd x :=
    (Thread.id (sx.perturb .zero)).snd
  exact ⟨b,s.mono t.hi, fun hi => (w.peek.light hi).atOne s, fun _ _ => (w.H _ _).atOne s,
    w.fringe.atOne s, fun hi => (g.tile hi v).atOne s, fun hi => (g.tilt hi v).atOne s⟩

lemma sharp (b : Reel.Balanced D.reel z) :
    Reel.Grain D.reel z 1 (giant 1413) := by
  simpa using h.grain b .sharp (show Std lace (giant 1413) by upar)

lemma clear (d : deep) (b : Reel.Balanced D.reel z) :
    Reel.Clear D.reel z :=
  ⟨h.lens.fast,h.sharp b,fun _ s => h.grain b (.all d) s⟩

end Loupe

/-! ## Comparing two rolls -/

omit [Fact Scale.Ok] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Silk.low {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Hy (X → Y)} {x : Hy X}
    (h : Silk deep f x) : Silk False f x := by
  intro _ _ j
  cases j
  · exact h.sharp
  · contradiction

omit [Fact Scale.Ok] in
lemma Lens.low (h : Lens deep D z) : Lens False D z := {
  h with
  p := fun e => (h.p e).low
  u := h.u.low
  light := fun e => (h.light e).low
  flare := fun e _ s => (h.flare e s).low
  load := fun e _ s => (h.load e s).low
  flash := fun e _ s => (h.flash e s).low
}

def pad {n : ℕ} (D : Roll n) (z : W) (i : ℕ) (v : Patch) :=
  D.N.flare z i (D.p z i + v)

lemma Lens.pad (h : Lens deep D z) (e : Ev (i ≤ n)) {v : Hy Patch} (s : Speck 0 v) :
    Thread fine 0 0 (D.pad z i) v := by
  have p := h.p e
  have s' : Speck (D.p z i) (D.p z i + v) := by simpa [Speck] using s
  exact ((h.flare e s').restrict.comp
    (f := fun v => D.p z i + v)
    ((Silk.const p.val).add (Silk.id (s.perturb .zero)))).sharp

omit [Fact Scale.Ok] in
lemma fade_eval {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Hy (X →L[ℝ] Y)} {x : Hy X} {d : Hy ℝ}
    (h : Cost d (f - g)) (c : Cost 0 x) :
    Cost d (f x - g x) :=
  (h.norm.mul_right c.norm).of_le (.of_forall ((f-g).le_opNorm _))

omit [Fact Scale.Ok] in
lemma thread_d {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Hy (X → Y)} {x : Hy X} {d : Hy ℝ}
    (a : Thread t 0 0 f x) (b : Thread t 0 0 g x)
    (h : Thread t 0 d (fun y => f y - g y) x) :
    Thread t 0 d (fun y => fderiv ℝ f y - fderiv ℝ g y) x := by
  intro k s
  refine ((h _ (s.map (·+1))).fderiv.congr_cost (.of_forall (sub_zero _))).congr ?_
  filter_upwards [a.cd 1,b.cd 1] with _ af bg
  filter_upwards [af.eventually (by simp),bg.eventually (by simp)] with y f g
  exact (fderiv_fun_sub (f.differentiableAt (by simp)) (g.differentiableAt (by simp))).symm

/-- Geometry comparison in coordinates aligned by the centers. -/
structure Register (d : Hy ℝ) (D E : Family (Roll n)) (z : Hy W) : Prop where
  l : Lens False D z
  r : Lens False E z
  std : Std lace d
  pos : Ev (0 < d)
  K : Ev (D.K = E.K)
  ask : Ev (D.ask = E.ask)
  delta : Ev (D.δ = E.δ)
  u : Cost d (D.u z - E.u z)
  light {i : Hy ℕ} : Ev (i ≤ n) → Cost d (D.light z i - E.light z i)
  flare {i : Hy ℕ} : Ev (i ≤ n) → ∀ {v : Hy Patch}, Speck 0 v →
    Cost d (D.pad z i v - E.pad z i v)

variable {E : Family (Roll n)} {d : Hy ℝ}

namespace Register

variable (g : Register d D E z)
include g

omit [Fact Scale.Ok] in
lemma R : Ev (D.reel.R = E.reel.R) :=
  g.K.mono (congrArg (fun K => K ^ (-0.4:ℝ)))

omit [Fact Scale.Ok] in
lemma lt : Ev (0.9*d < d) := g.pos.mono (fun h => by linarith only [h])

lemma tiny : hh ^ d ≺[sub] 1 :=
  scaleOk.strict_rpow (g.std.mono (by decide)) g.pos

lemma small : hh ^ (0.9*d) ≺[sub] 1 :=
  scaleOk.strict_rpow ((g.std.mono (by decide)).map (0.9 * ·))
    (g.pos.mono (fun h => by positivity))

lemma exp (e : Ev (i ≤ n)) :
    Cost d (Real.exp (-D.light z i) - Real.exp (-E.light z i)) := by
  unfold Cost
  simp only [← Complex.norm_real, Complex.ofReal_sub,Complex.ofReal_exp]
  refine cloud_exp_diff g.tiny ?_ ?_
  · simp only [← Complex.ofReal_exp,Complex.norm_real]
    exact (g.r.exp e).val.bound_one
  · simpa [sub_eq_add_neg,add_comm] using (g.light e).neg.ofReal.bound

lemma jet (e : Ev (i ≤ n)) :
    Cost (0.9*d) (D.first i z - E.first i z) ∧
    Cost (0.9*d) (D.second i z - E.second i z) := by
  have q := Thread.improve (x := 0)
    (fun _ s => ⟨(g.l.pad e s).sub (g.r.pad e s),g.flare e s⟩)
    (.const _) g.std (g.std.map (0.9*·)) g.lt
  have a := g.l.pad e (.refl _)
  have b := g.r.pad e (.refl _)
  have u := thread_d a b q
  have w := And.intro u.val (thread_d a.fderiv b.fderiv u).val
  unfold pad at w
  have sh (f : Patch → ℝ) (x : Patch) :
      fderiv ℝ (fun v => f (x+v)) = fun v => fderiv ℝ f (x+v) :=
    funext fun _ => fderiv_comp_add_left _
  simpa only [sh, fderiv_comp_add_left, add_zero] using! w

lemma glint {a : Hy ℝ} (le : Ev (a ≤ 0.9*d)) :
    Reel.Glint D.reel E.reel z (hh ^ a) := by
  refine ⟨(Cost.diff_of_eq g.ask).real,
    fun i e => ((g.light e).mono (filter_all _ => (¡le).trans (¡g.lt).le)).real,
    fun b c => ?_⟩
  let v (F : Family (Roll n)) : Hy (ℕ → ℝ) :=
    fun i => F.second i z (cord i c) (cord i b)
  have w : Cost (0.9*d) (∑ i ∈ Finset.range (n+1), (v D i - v E i)) :=
    Cost.sum_card (.of_real_one (by simpa using g.l.length_sub)) (fun i hi =>
      fade_eval (fade_eval
        (g.jet (hi.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h))).2 (cord_cost _))
        (cord_cost _))
  refine ((w.mono le).of_eq ?_).bound
  filter_upwards [g.l.focus,g.r.focus] with _ l r
  rw [Matrix.sub_apply,D.hess l,E.hess r,Finset.sum_sub_distrib]

lemma aura (b : Reel.Balanced E.reel z) :
    Cost (0.9*d) (D.reel.aura z - E.reel.aura z) :=
  (g.glint (.of_forall le_rfl)).aura g.l.safe b g.small

lemma aura_bound (b : Reel.Balanced E.reel z) : ‖D.reel.aura z‖ ≲[sub] 1 :=
  ((Cost.of_one b.aura).of_diff ((g.aura b).mono
    (g.pos.mono fun e => by positivity))).bound_one

lemma fringe : Cost (-1+d) (D.reel.fringe z - E.reel.fringe z) := by
  refine (g.l.K.mul ((g.l.letter .q).mul_left g.u)).of_eq ?_
  filter_upwards [g.K,g.delta,g.l.fringe_eq,g.r.fringe_eq] with _ k δ f h
  rw [f,h,k,δ,← mul_sub,← mul_sub,sub_sub_sub_cancel_right]

private lemma cloud (e : Ev (i ≤ n)) {v : Hy Patch} (s : Speck 0 v) :
    Cost (0.9*d) (Negative.cloud (D.N.flare z i) (D.p z i) v -
      Negative.cloud (E.N.flare z i) (E.p z i) v) := by
  have cv := s.perturb .zero
  have f := (g.flare e s).mono (g.lt.mono le_of_lt)
  have h := (g.flare e (.refl 0)).mono (g.lt.mono le_of_lt)
  have b := h.add (fade_eval (g.jet e).1 cv)
  refine (f.sub (b.add ((Cost.const (2:ℝ)⁻¹).mul_left
    (fade_eval (fade_eval (g.jet e).2 cv) cv)))).of_eq (.of_forall ?_)
  intro
  rw [Negative.cloud_eq,Negative.cloud_eq,sub_sub_sub_comm,add_sub_add_comm,
    add_sub_add_comm,← mul_sub]
  simp only [pad,add_zero]
  rfl

lemma swirl (e : Ev (i ≤ n)) {x : Hy Patch} (c : Cost 0 x) :
    Cost (-1+0.9*d) (D.reel.swirl z i x - E.reel.swirl z i x) := by
  have s : Speck 0 (D.reel.R • x) :=
    Speck.of_cost ((g.l.R.smul_right c).of_eq (.of_forall (sub_zero _)))
      (.const _) (by upar)
  refine (g.l.K.mul (g.cloud e s)).of_eq ?_
  have k : Ev (D.reel.K = E.reel.K) := g.K
  filter_upwards [k,g.R] with _ k r
  rw [Reel.swirl,Reel.swirl,← k,← r,← mul_sub]
  rfl

lemma shade (e : Ev (i ≤ n)) {x : Hy Patch} (c : Cost 0 x) :
    Cost (-1+0.9*d) (D.reel.shade z i x - E.reel.shade z i x) :=
  (cis_cost _).mul_diff (g.r.exp e).val.ofReal (cis_diff (g.swirl e c))
    (by simpa only [Complex.ofReal_sub] using! ((g.exp e).mono
      (g.pos.mono fun h => by linarith only [h])).ofReal)

end Register

/-- Slotwise accuracy needed at a wire. Only **value** comparisons,
at the positions reached by the little stationary phase box. -/
structure Copy (D E : Family (Roll n)) (z : Hy W) : Prop extends Register (3*A) D E z where
  actual : Ev (D.reel.ray z = 0)
  flash {i : Hy ℕ} : Ev (i ≤ n) → ∀ {x : Hy Patch}, Speck 0 x →
    Cost (0.999*A) (E.slot z E.flash i (E.reel.atP z i x))
  slot {i : Hy ℕ} : Ev (i ≤ n) → ∀ {x : Hy Patch}, Speck 0 x →
    Cost (1.997*A)
      (D.slot z D.cast i (D.reel.atP z i x) -
        (E.slot z E.cast i (E.reel.atP z i x) +
          E.slot z E.flash i (E.reel.atP z i x)))

namespace Copy

variable (g : Copy D E z)
include g

lemma tile (e : Ev (i ≤ n)) {x : Hy Patch} (s : Speck 0 x) :
    Cost (1.997*A) (D.reel.tile z i x - E.reel.tile z i x - E.reel.tilt z i x) := by
  have c := s.perturb .zero
  have u := g.r.speck (i := i) c
  simp only [sub_sub, Reel.tile, Reel.tilt, ← smul_add]
  exact smul_cost_diff (g.l.shade e x)
    ((g.r.load e u).val.add (g.r.flash e u).val)
    ((g.shade e c).mono (by upar))
    (g.slot e s)

open Reel (quality)

private lemma twin :
    Reel.Twin D.reel E.reel z (giant 1413) (hh ^ (0.998*(A:ℝ))) (hh ^ quality) := by
  refine ⟨g.glint (by unfold quality; upar),
    scaleOk.strict_rpow (by unfold quality; upar) (by unfold quality; upar),
    ?_,scaleOk.rpow_le (by unfold quality; upar),
    ?_,g.actual,(g.fringe.mono (by unfold quality; upar)).real,?_,?_⟩
  · exact ((ExactCost.base _).cost.mul (ExactCost.base _).cost |>.mono
      (by unfold quality; upar)).real
  · have k : Ev (D.reel.K = E.reel.K) := g.K
    filter_upwards [k,g.R] with _ k r
    rw [Reel.gain, Reel.gain,k,r]
  · intro i e
    exact Jet.zero_iff.mp (Thread.improve
      (fun y s => ⟨g.r.tilt .sharp e (s.perturb .zero),
        (g.r.shade e y).smul_left (g.flash e s)⟩)
      (.const _) (by upar) (by upar) (by upar) _ (by upar))
  · intro i e
    exact Jet.zero_iff.mp (Thread.improve
      (fun y s =>
        have c := s.perturb .zero
        ⟨((g.l.tile .sharp e c).sub (g.r.tile .sharp e c)).sub (g.r.tilt .sharp e c),g.tile e s⟩)
      (.const _) (by upar) (by unfold quality; upar) (by unfold quality; upar) _ (by upar))

lemma plate (l : Reel.Grain D.reel z 1 (giant 1413))
    (r : Reel.Grain E.reel z 1 (giant 1413)) :
    Cost quality (D.reel.plate z - E.reel.plate z) :=
  g.twin.rubs l r g.l.gain (by upar)

end Copy

end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
