module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Jet matching by Weyl's equation

For the main equator probes of ADS.
Two stationary vacuum fields in aligned Weyl coordinates: to
match a jet, it's enough to match shape data along the equator
and the value of the conformal factor there. We use equator
symmetry.

We work in the local-calculus interface of `Orbit`. Jets merely
express *equality* of derivatives; no series constructions are
needed for this part. The main theorem for use in K is
`Weyl.Screen.join`.

Why port this local argument to K? We can require *exact*
transmission of a finite amount of equatorial data, and only need
the price bookkeeping for that much data. In particular though
the polynomial test can be very sensitive, we need not check
conditioning of a Weyl jet determination in the prices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Cal Matrix Filter

variable {F : Type}
  {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable [Spots F F]

/-- First letter is the innermost derivative. -/
def word : List ι → ((ι → F) → F) → (ι → F) → F
  | [], f => f
  | i::w, f => word w (D i f)

/-- Same jet to order n. -/
structure JoinAt (n : ℕ) (x : ι → F) (f g : (ι → F) → F) : Prop where
  left : nice f x
  right : nice g x
  words (w : List ι) (hw : w.length ≤ n) : word w f x = word w g x

abbrev JoinMat {α β : Type} (n : ℕ) (x : ι → F)
    (f g : (ι → F) → Matrix α β F) : Prop :=
  ∀ i j, JoinAt n x (fun y => f y i j) (fun y => g y i j)

namespace JoinAt

variable {n : ℕ} {x : ι → F} {f g h k : (ι → F) → F}

lemma value (p : JoinAt n x f g) : f x = g x :=
  p.words [] (Nat.zero_le _)

lemma mono (p : JoinAt n x f g) {m : ℕ} (hm : m ≤ n) : JoinAt m x f g :=
  ⟨p.left, p.right, fun w hw => p.words w (hw.trans hm)⟩

lemma less (p : JoinAt (n+1) x f g) : JoinAt n x f g :=
  p.mono (Nat.le_succ n)

lemma refl (hf : nice f x) : JoinAt n x f f := ⟨hf, hf, fun _ _ => rfl⟩

lemma symm (p : JoinAt n x f g) : JoinAt n x g f :=
  ⟨p.right, p.left, fun w hw => (p.words w hw).symm⟩

lemma trans (p : JoinAt n x f g) (q : JoinAt n x g h) : JoinAt n x f h :=
  ⟨p.left, q.right, fun w hw => (p.words w hw).trans (q.words w hw)⟩

lemma order_zero (hf : nice f x) (hg : nice g x) (v : f x = g x) : JoinAt 0 x f g := by
  refine ⟨hf, hg, ?_⟩
  rintro (_|_) hw
  · exact v
  · simp at hw

lemma succ (p : JoinAt n x f g) (d : ∀ i, JoinAt n x (D i f) (D i g)) :
    JoinAt (n+1) x f g := by
  refine ⟨p.left, p.right, ?_⟩
  rintro (_|⟨i, w⟩) hw
  · exact p.value
  · exact (d i).words w (Nat.le_of_succ_le_succ hw)

end JoinAt
end

variable [Field F] [Streets F] [Spots F F] [Laws F F]

namespace JoinAt

variable {n : ℕ} {x : ι → F} {f g h k : (ι → F) → F}

lemma diff (p : JoinAt (n+1) x f g) (i : ι) : JoinAt n x (D i f) (D i g) :=
  ⟨p.left.diff i, p.right.diff i, fun w hw => p.words (i::w) (Nat.succ_le_succ hw)⟩

lemma const (c : F) : JoinAt n x (fun _ => c) (fun _ => c) := .refl (nice_const _)

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

lemma of_eventually (hf : nice f x) (e : f =ᶠ[hood x] g) : JoinAt n x f g := by
  induction n generalizing f g with
  | zero =>
    exact .order_zero hf (hf.congr e) (hood_self e)
  | succ _ ih =>
    refine (ih hf e).succ (fun i => ih (hf.diff i) ?_)
    filter_upwards [hf.eventually, hood_hood e] with _ h h'
    exact D_congr h h' i

lemma congr (p : JoinAt n x f g) (hf : f =ᶠ[hood x] h) (hg : g =ᶠ[hood x] k) :
    JoinAt n x h k :=
  (of_eventually p.left hf).symm.trans (p.trans (of_eventually p.right hg))

lemma add (p : JoinAt n x f g) (q : JoinAt n x h k) :
    JoinAt n x (fun y => f y + h y) (fun y => g y + k y) := by
  induction n generalizing f g h k with
  | zero =>
    exact .order_zero (p.left.add q.left) (p.right.add q.right)
      (congrArg₂ _ p.value q.value)
  | succ _ ih =>
    exact (ih p.less q.less).succ fun i => (ih (p.diff i) (q.diff i)).congr
      ((p.left.eventually.and q.left.eventually).mono fun _ h => (D_add h.1 h.2 i).symm)
      ((p.right.eventually.and q.right.eventually).mono fun _ h => (D_add h.1 h.2 i).symm)

lemma mul (p : JoinAt n x f g) (q : JoinAt n x h k) :
    JoinAt n x (fun y => f y * h y) (fun y => g y * k y) := by
  induction n generalizing f g h k with
  | zero =>
    exact .order_zero (p.left.mul q.left) (p.right.mul q.right)
      (congrArg₂ _ p.value q.value)
  | succ _ ih =>
    exact (ih p.less q.less).succ fun i =>
      ((ih (p.diff i) q.less).add (ih p.less (q.diff i))).congr
        ((p.left.eventually.and q.left.eventually).mono fun _ h => (D_mul h.1 h.2 i).symm)
        ((p.right.eventually.and q.right.eventually).mono fun _ h => (D_mul h.1 h.2 i).symm)

lemma neg (p : JoinAt n x f g) : JoinAt n x (fun y => -f y) (fun y => -g y) := by
  simpa only [neg_one_mul] using (JoinAt.const (-1)).mul p

lemma sub (p : JoinAt n x f g) (q : JoinAt n x h k) :
    JoinAt n x (fun y => f y - h y) (fun y => g y - k y) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

lemma sum {α : Type} (s : Finset α) {f g : α → (ι → F) → F}
    (p : ∀ i, JoinAt n x (f i) (g i)) :
    JoinAt n x (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (p i).add ih

lemma comp {κ : Type} [Fintype κ] [DecidableEq κ]
    {a b : (ι → F) → κ → F} {f g : (κ → F) → F}
    (p : JoinAt n (a x) f g)
    (q : ∀ i, JoinAt n x (fun y => a y i) (fun y => b y i)) :
    JoinAt n x (fun y => f (a y)) (fun y => g (b y)) := by
  have e : a x = b x := funext fun i => (q i).value
  have ha : niceV a x := fun i => (q i).left
  have hb : niceV b x := fun i => (q i).right
  induction n generalizing f g with
  | zero =>
    exact .order_zero (p.left.comp ha)
      (Laws.comp (e ▸ p.right) hb) (p.value.trans (congrArg g e))
  | succ _ ih =>
    refine (ih p.less (fun i => (q i).less)).succ fun i => ?_
    refine (sum Finset.univ (fun j => ((q j).diff i).mul
      (ih (p.diff j) (fun k => (q k).less)))).congr ?_ ?_
    · filter_upwards [tendsto_hood ha p.left.eventually, ha.eventually] with _ h hd
      exact (D_comp h hd i).symm
    · have hg : nice g (b x) := e ▸ p.right
      filter_upwards [tendsto_hood hb hg.eventually, hb.eventually] with _ h hd
      exact (D_comp h hd i).symm

lemma inv (p : JoinAt n x f g) (ne : f x ≠ 0) :
    JoinAt n x (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) :=
  JoinAt.comp (κ := Unit) (a := fun y _ => f y) (b := fun y _ => g y)
    (JoinAt.refl ((nice_proj ()).inv ne)) (fun _ => p)

lemma around {w : List ι} (hf : nice f x) (e : f =ᶠ[hood x] g) :
    word w f x = word w g x :=
  (of_eventually hf e).words w le_rfl

lemma perm (hf : nice f x) {u v : List ι} (e : u.Perm v) :
    word u f x = word v f x := by
  induction e generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (hf.diff i)
  | swap i j w =>
    exact around ((hf.diff j).diff i) (hf.eventually.mono fun _ h => D_comm h i j)
  | trans _ _ ih jh => exact (ih hf).trans (jh hf)

lemma word_add (w : List ι) (hf : nice f x) (hg : nice g x) :
    word w (fun y => f y + g y) x = word w f x + word w g x := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    simp only [word]
    exact Eq.trans (around (g := fun y => D i f y + D i g y) ((hf.add hg).diff i)
      ((hf.eventually.and hg.eventually).mono fun _ h => D_add h.1 h.2 i))
      (ih (hf.diff i) (hg.diff i))

/-- If two functions have matching Laplacians to order n−2, then
only have to test order-n matching on words with at most one `j`. -/
lemma harmonic {i j : ι} (ne : i ≠ j) (hf : nice f x) (hg : nice g x)
    (plane : ∀ w : List ι, w.length ≤ n → w.count j ≤ 1 → word w f x = word w g x)
    (lap : ∀ m, m+2 ≤ n → JoinAt m x
      (fun y => D i (D i f) y + D j (D j f) y)
      (fun y => D i (D i g) y + D j (D j g) y)) :
    JoinAt n x f g := by
  refine ⟨hf, hg, fun w hw => ?_⟩
  induction hb : w.count j using Nat.strong_induction_on generalizing w with
  | h b ih =>
    by_cases h : w.count j ≤ 1
    · exact plane w hw h
    obtain ⟨u, hu⟩ : ∃ u, w.Perm (j :: j :: u) := by
      have p := List.perm_cons_erase (List.count_pos_iff.mp (by omega : 0 < w.count j))
      have hc := p.count_eq j
      rw [List.count_cons_self] at hc
      exact ⟨_, p.trans ((List.perm_cons_erase (List.count_pos_iff.mp
        (by omega : 0 < (w.erase j).count j))).cons j)⟩
    rw [perm hf hu, perm hg hu]
    rw [hu.length_eq] at hw
    have iw : word (i::i::u) f x = word (i::i::u) g x := by
      rw [hu.count_eq, List.count_cons_self, List.count_cons_self] at hb
      exact ih _ (by rw [List.count_cons_of_ne ne, List.count_cons_of_ne ne]; omega) _ hw rfl
    have d := (lap u.length hw).words u le_rfl
    rw [word_add u ((hf.diff i).diff i) ((hf.diff j).diff j),
      word_add u ((hg.diff i).diff i) ((hg.diff j).diff j)] at d
    simp only [word] at iw
    rw [iw] at d
    exact add_left_cancel d

lemma planar {i j : ι} (hf : nice f x) (hg : nice g x)
    (other : ∀ a, a ≠ i → a ≠ j → D a f =ᶠ[hood x] D a g)
    (val : ∀ k, k ≤ n →
      word (List.replicate k i) f x = word (List.replicate k i) g x)
    (der : ∀ k, k+1 ≤ n →
      word (List.replicate k i) (D j f) x = word (List.replicate k i) (D j g) x)
    (w : List ι) (l : w.length ≤ n) (few : w.count j ≤ 1) :
    word w f x = word w g x := by
  by_cases h : ∃ a ∈ w, a ≠ i ∧ a ≠ j
  · obtain ⟨a, m, h, h'⟩ := h
    rw [perm hf (List.perm_cons_erase m), perm hg (List.perm_cons_erase m)]
    simp only [word]
    exact around (hf.diff a) (other a h h')
  push Not at h
  have rep (u : List ι) (hu : u ⊆ w) (hj : j ∉ u) : u = List.replicate u.length i :=
    List.eq_replicate_iff.mpr ⟨rfl, fun a ha =>
      by_contra fun hi => hj ((h a (hu ha) hi) ▸ ha)⟩
  by_cases m : j ∈ w
  · let p := List.perm_cons_erase m
    rw [p.count_eq, List.count_cons_self] at few
    rw [perm hf p, perm hg p,
      rep _ (List.erase_subset ..) (fun hh => by have := List.count_pos_iff.mpr hh; omega)]
    exact der _ (p.length_eq.symm.le.trans l)
  · rw [rep w (fun _ h => h) m]
    exact val _ l

end JoinAt

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

lemma JoinMat.mul {α β γ : Type} [Fintype β] {n : ℕ} {x : ι → F}
    {f g : (ι → F) → Matrix α β F} {h k : (ι → F) → Matrix β γ F}
    (p : JoinMat n x f g) (q : JoinMat n x h k) :
    JoinMat n x (fun y => f y * h y) (fun y => g y * k y) :=
  fun i j => JoinAt.sum Finset.univ fun l => (p i l).mul (q l j)

lemma JoinMat.trace {α : Type} [Fintype α] {n : ℕ} {x : ι → F}
    {f g : (ι → F) → Matrix α α F} (p : JoinMat n x f g) :
    JoinAt n x (fun y => (f y).trace) (fun y => (g y).trace) :=
  JoinAt.sum Finset.univ fun i => p i i

/-! ## Weyl system -/
open Ell.Orbit

abbrev baseScale (g : MetricField F) (x) := base (g x) 0 0
abbrev shapeQ (g : MetricField F) (x) := shape (g x)

structure Weyl (g : MetricField F) (x : Pt F) : Prop where
  positive : 0 < x 2
  shape : niceM (shapeQ g) x
  normal : ∀ᶠ y in hood x, (shapeQ g y).det = -1
  symmetric : ∀ᶠ y in hood x, shapeQ g y 1 0 = shapeQ g y 0 1
  axis : shapeQ g x 1 1 ≠ 0
  eqn : ∀ᶠ y in hood x, WeylEquation g y
  base : nice (baseScale g) x
  base_pos : 0 < baseScale g x
  stationary (a : Fin 4) (ha : a ≠ 2) (ha' : a ≠ 3) :
    ∀ᶠ y in hood x, D a (baseScale g) y = 0

namespace Weyl

variable {g h : MetricField F} {x : Pt F} {n : ℕ}

private lemma inverse_shape (a : Weyl g x) (b : Weyl h x)
    (q : JoinMat n x (shapeQ g) (shapeQ h)) :
    JoinMat n x (fun y => (shapeQ g y)⁻¹) (fun y => (shapeQ h y)⁻¹) := by
  have adj : JoinMat n x (fun y => (shapeQ g y).adjugate) (fun y => (shapeQ h y).adjugate) := by
    intro i j
    simp only [adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact q 1 1
    · exact (q 0 1).neg
    · exact (q 1 0).neg
    · exact q 0 0
  intro i j
  refine ((JoinAt.const (Ring.inverse (-1 : F))).mul (adj i j)).congr
    (a.normal.mono fun y e => ?_) (b.normal.mono fun y e => ?_)
  all_goals dsimp only; rw [Matrix.inv_def, e]; rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
private lemma dshape (q : JoinMat (n+1) x (shapeQ g) (shapeQ h)) (i) :
    JoinMat n x (fun y => diff (shapeQ g) y i) (fun y => diff (shapeQ h) y i) :=
  fun r s => (q r s).diff _

private lemma current (a : Weyl g x) (b : Weyl h x)
    (q : JoinMat (n+1) x (shapeQ g) (shapeQ h)) (i) :
    JoinMat n x (fun y => shapeCurrent g y i) (fun y => shapeCurrent h y i) :=
  (a.inverse_shape b (fun r s => (q r s).less)).mul (dshape q i)

private lemma laplace (a : Weyl g x) (b : Weyl h x)
    (q : JoinMat (n+1) x (shapeQ g) (shapeQ h)) (r s : Fin 2) :
    let lap (j : MetricField F) := fun y =>
      let f := fun z => shapeQ j z r s
      D 2 (D 2 f) y + D 3 (D 3 f) y
    JoinAt n x (lap g) (lap h) := by
  intro lap
  have e (j : MetricField F) {y : Pt F} (hy : WeylEquation j y) :
      ((diff (shapeQ j) y 0 * shapeCurrent j y 0) r s +
        (diff (shapeQ j) y 1 * shapeCurrent j y 1) r s) -
        (y 2)⁻¹ * diff (shapeQ j) y 0 r s = lap j y := by
    have t := hy.shape_eq
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at t
    exact sub_eq_of_eq_add (congrArg (fun m => m r s) t.symm)
  have c (i) := (dshape q i).mul (a.current b q i) r s
  have i : nice (fun y => (y 2)⁻¹) x := (nice_proj _).inv a.positive.ne'
  exact (((c 0).add (c 1)).sub ((JoinAt.refl i).mul (dshape q 0 r s))).congr
    (a.eqn.mono fun _ => e g) (b.eqn.mono fun _ => e h)

omit [IsStrictOrderedRing F] [City F] in
private lemma recover (a : Weyl g x) :
    ∀ᶠ y in hood x, (shapeQ g y 0 1 * shapeQ g y 0 1 - 1) * (shapeQ g y 1 1)⁻¹ =
      shapeQ g y 0 0 := by
  filter_upwards [a.normal, a.symmetric, (a.shape 1 1).eventually_ne a.axis] with y hn hs hu
  rw [Matrix.det_fin_two, hs] at hn
  rw [←div_eq_mul_inv]
  exact (div_eq_iff hu).mpr ((sub_eq_iff_eq_add.mp hn).trans (neg_add_eq_sub ..)).symm

theorem join_shape (a : Weyl g x) (b : Weyl h x)
    (plane : ∀ r (w : List (Fin 4)), w.length ≤ n → w.count 3 ≤ 1 →
      word w (fun z => shapeQ g z r 1) x =
      word w (fun z => shapeQ h z r 1) x) :
    JoinMat n x (shapeQ g) (shapeQ h) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have q (r) := JoinAt.harmonic (by decide : (2 : Fin 4) ≠ 3)
      (a.shape r 1) (b.shape r 1) (plane r)
      (fun m hm => a.laplace b (ih _ hm (fun i w hw => plane i w (by omega))) r 1)
    intro r s
    fin_cases r <;> fin_cases s
    · exact ((((q 0).mul (q 0)).sub (.const 1)).mul
        ((q 1).inv a.axis)).congr a.recover b.recover
    · exact q 0
    · exact (q 0).congr (a.symmetric.mono fun _ => Eq.symm)
        (b.symmetric.mono fun _ => Eq.symm)
    · exact q 1

theorem join_base (a : Weyl g x) (b : Weyl h x)
    (value : baseScale g x = baseScale h x)
    (q : JoinMat n x (shapeQ g) (shapeQ h)) :
    JoinAt n x (baseScale g) (baseScale h) := by
  induction n with
  | zero => exact .order_zero a.base b.base value
  | succ n ih =>
    have stress (i j : Fin 2) : JoinAt n x
        (fun y => shapeStress g y i j) (fun y => shapeStress h y i j) :=
      ((a.current b q i).mul (a.current b q j)).trace
    have den := (JoinAt.const (2 : F)).mul (ih (fun i j => (q i j).less))
    refine (ih (fun i j => (q i j).less)).succ (fun i => ?_)
    have ha := a.eqn.and (a.base.eventually_ne a.base_pos.ne')
    have hb := b.eqn.and (b.base.eventually_ne b.base_pos.ne')
    by_cases i2 : i = 2
    · subst i
      have c : nice (fun y => -1 / (4 * y 2)) x :=
        (nice_const _).div ((nice_const 4).mul (nice_proj 2))
          (mul_ne_zero (by norm_num) a.positive.ne')
      have d : nice (fun y => y 2 / 8) x :=
        (nice_proj 2).div (nice_const _) (by norm_num)
      exact (((JoinAt.refl c).add ((JoinAt.refl d).mul
        ((stress 0 0).sub (stress 1 1)))).mul den).congr
        (ha.mono fun _ w =>
          ((div_eq_iff (mul_ne_zero (by norm_num : (2 : F) ≠ 0) w.2)).mp w.1.conformal₂).symm)
        (hb.mono fun _ w =>
          ((div_eq_iff (mul_ne_zero (by norm_num : (2 : F) ≠ 0) w.2)).mp w.1.conformal₂).symm)
    by_cases i3 : i = 3
    · subst i
      have d : nice (fun y => y 2 / 4) x :=
        (nice_proj 2).div (nice_const _) (by norm_num)
      exact (((JoinAt.refl d).mul (stress 0 1)).mul den).congr
        (ha.mono fun _ w =>
          ((div_eq_iff (mul_ne_zero (by norm_num : (2 : F) ≠ 0) w.2)).mp w.1.conformal₃).symm)
        (hb.mono fun _ w =>
          ((div_eq_iff (mul_ne_zero (by norm_num : (2 : F) ≠ 0) w.2)).mp w.1.conformal₃).symm)
    exact (JoinAt.const (0 : F)).congr
      ((a.stationary i i2 i3).mono fun _ t => t.symm)
      ((b.stationary i i2 i3).mono fun _ t => t.symm)

end Weyl

end

section

open ZoomCalc Cal Filter Ell.Orbit
open scoped Matrix

variable [Zoom]

/-! ## Zoom field tools and the final matching criterion -/

lemma JoinMat.diagonal [ZoomTheory] {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : ι → K} {f g h k : (ι → K) → KMat 2 2} {n : ℕ}
    (a : JoinMat n x f g) (b : JoinMat n x h k) :
    JoinMat n x (fun y => diag2 (f y) (h y)) (fun y => diag2 (g y) (k y)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact a 0 0
  · exact a 0 1
  · exact .const 0
  · exact .const 0
  · exact a 1 0
  · exact a 1 1
  · exact .const 0
  · exact .const 0
  · exact .const 0
  · exact .const 0
  · exact b 0 0
  · exact b 0 1
  · exact .const 0
  · exact .const 0
  · exact b 1 0
  · exact b 1 1

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → K}
  {f g : (ι → K) → K} {n : ℕ}

/-- From contact to equality of jets read by a determinant test. -/
lemma JoinAt.iter [ZoomTheory] (p : JoinAt n x f g) (u : Fin n → ι) :
    iterZ n f x (fun j => Pi.single (u j) 1) =
    iterZ n g x (fun j => Pi.single (u j) 1) := by
  induction n generalizing f g with
  | zero => simpa using p.value
  | succ n ih =>
    rw [iterZ_succ', iterZ_succ']
    exact ih (p.diff (u (Fin.last n))) (fun i => u i.castSucc)

/-- And back. -/
lemma JoinAt.of_iter [ZoomTheory] (hf : nice f x) (hg : nice g x)
    (jets : ∀ k, k ≤ n → ∀ u : Fin k → ι,
      iterZ k f x (fun j => Pi.single (u j) 1) =
      iterZ k g x (fun j => Pi.single (u j) 1)) :
    JoinAt n x f g := by
  induction n generalizing f g with
  | zero =>
    exact .order_zero hf hg (by simpa using jets 0 le_rfl Fin.elim0)
  | succ n ih =>
    refine (ih hf hg (fun k hk => jets _ (by omega))).succ
      (fun i => ih (hf.diff i) (hg.diff i) (fun k hk u => ?_))
    have z := jets (k+1) (by omega) (Fin.snoc u i)
    rw [iterZ_succ', iterZ_succ'] at z
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at z
    exact z

lemma replicate_eq (i : ι) :
    word (List.replicate n i) f x = iterZ n f x (fun _ => Pi.single i 1) := by
  induction n generalizing f with
  | zero => rw [iterZ_zero]; rfl
  | succ _ ih => rw [List.replicate_succ, word, ih, iterZ_succ']; rfl

variable [ArcTheory]

lemma replicate_scaled {c : K} (hc : c ≠ 0) (i : ι)
    (hf : nice f x) (hg : nice g x)
    (e : coeffZ (fun t => f (x + t • c • Pi.single i 1)) n =
      coeffZ (fun t => g (x + t • c • Pi.single i 1)) n) :
    word (List.replicate n i) f x = word (List.replicate n i) g x := by
  rw [coeffZ_line, coeffZ_line,
    (nice_zoom.mp hf).iterZ_dir_const_smul,
    (nice_zoom.mp hg).iterZ_dir_const_smul] at e
  have fac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [replicate_eq, replicate_eq]
  exact mul_left_cancel₀ (pow_ne_zero n hc)
    (mul_left_cancel₀ (inv_ne_zero fac) e)

lemma even_normal (hf : nice f x) (i : ι)
    (h : ∀ᶠ t : K in nhdsZ 0,
      f (x + t • Pi.single i 1) = f (x - t • Pi.single i 1)) :
    D i f x = 0 := by
  have e : coeffZ (fun t => f (x + t • Pi.single i 1)) 1 =
      coeffZ (fun t => f (x + t • (-1 : K) • Pi.single i 1)) 1 :=
    coeffZ_congr (by simpa only [EventuallyEq, neg_one_smul, smul_neg, sub_eq_add_neg] using h) 1
  rw [coeffZ_line, coeffZ_line, (nice_zoom.mp hf).iterZ_dir_const_smul] at e
  have z : D i f x = - D i f x := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
      neg_one_smul, iterZ_one, D_zoom] using e
  exact eq_zero_of_neg_eq z.symm

lemma even_word [ZoomTheory] (hf : nice f x) {i j : ι} (xj : x j = 0) (ne : i ≠ j)
    (h : ∀ᶠ y in hood x, y j = 0 → ∀ᶠ t : K in nhdsZ 0,
      f (y + t • Pi.single j 1) = f (y - t • Pi.single j 1)) :
    word (List.replicate n i) (D j f) x = word (List.replicate n i) (fun _ => 0) x := by
  refine replicate_scaled one_ne_zero i (hf.diff j) (nice_const _) (coeffZ_congr ?_ _)
  filter_upwards [(limZ_line x ((1 : K) • Pi.single i 1)).tendsto.eventually (h.and hf.eventually)]
    with t ht
  exact even_normal ht.2 j (ht.1 (by simp [xj, ne.symm]))

end

section
open ZoomCalc Cal Filter Ell.Orbit

variable [Zoom] {g h : MetricField K} {x : Pt K}

/-- A Weyl metric centered on the equator (`x 3 = 0`). -/
structure Weyl.Screen (g : MetricField K) (x : Pt K) : Prop extends Weyl g x where
  split : g =ᶠ[hood x] fun y =>
    diag2 (y 2 • shapeQ g y) (baseScale g y • 1)
  equator : x 3 = 0
  even (r s) : ∀ᶠ y in hood x, y 3 = 0 → ∀ᶠ t : K in nhdsZ 0,
    shapeQ g (y + t • Pi.single 3 1) r s =
    shapeQ g (y - t • Pi.single 3 1) r s
  constant (a : Fin 4) (ha : a ≠ 2) (ha' : a ≠ 3) (r s) :
    ∀ᶠ y in hood x, D a (fun y => shapeQ g y r s) y = 0

/-- It suffices to transmit two shape entries through order n (the
coefficient test along a single area line, with any nonzero speed). -/
theorem Weyl.Screen.join [ArcTheory] [ZoomTheory] {n : ℕ}
    (a : Screen g x) (b : Screen h x) (base : baseScale g x = baseScale h x)
    {c : K} (hc : c ≠ 0) (data : ∀ r k, k ≤ n →
      coeffZ (fun t => shapeQ g (x + t • c • Pi.single 2 1) r 1) k =
      coeffZ (fun t => shapeQ h (x + t • c • Pi.single 2 1) r 1) k) :
    JoinMat n x g h := by
  have q := a.join_shape b.toWeyl (n := n) fun r => by
    refine JoinAt.planar (i := 2) (a.shape r 1) (b.shape r 1)
      (fun i h h' => ((a.constant i h h' r 1).and (b.constant i h h' r 1)).mono
        (fun _ w => w.1.trans w.2.symm))
      (fun _ l => replicate_scaled hc _ (a.shape r 1) (b.shape r 1) (data _ _ l))
      (fun k _ => ?_)
    rw [even_word (a.shape r 1) a.equator (by decide) (a.even r 1),
      even_word (b.shape r 1) b.equator (by decide) (b.even r 1)]
  have m := a.join_base b.toWeyl base q
  have fiber : JoinMat n x (fun y => y 2 • shapeQ g y) (fun y => y 2 • shapeQ h y) :=
    fun r s => (JoinAt.refl (nice_proj _)).mul (q r s)
  have rest : JoinMat n x (fun y => baseScale g y • (1 : KMat 2 2))
      (fun y => baseScale h y • 1) := fun _ _ => m.mul (.const _)
  exact fun r s => (fiber.diagonal rest r s).congr
    (a.split.mono fun _ e => congrArg (fun M => M r s) e.symm)
    (b.split.mono fun _ e => congrArg (fun M => M r s) e.symm)

end

open ZoomCalc Cal Filter
open scoped Matrix

variable [Zoom]

/-! ## Taking the jet back into other charts -/

lemma JoinMat.pull [ZoomTheory] {x : KV 4} {n : ℕ}
    {g h : KV 4 → KMat 4 4} {φ ψ : KV 4 → KV 4}
    (p : JoinMat n (φ x) g h)
    (q : ∀ i, JoinAt (n+1) x (fun y => φ y i) (fun y => ψ y i)) :
    JoinMat n x (Glide.pull g φ) (Glide.pull h ψ) :=
  have j : JoinMat n x (Glide.jac φ) (Glide.jac ψ) := fun r s => (q r).diff s
  have d : JoinMat n x (fun y => (Glide.jac φ y)ᵀ) (fun y => (Glide.jac ψ y)ᵀ) :=
    fun r s => j s r
  have e : JoinMat n x (fun y => g (φ y)) (fun y => h (ψ y)) :=
    fun r s => (p r s).comp (fun i => (q i).less)
  (d.mul e).mul j

variable [ArcTheory] [ZoomTheory]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {x : ι → K} {f g : (ι → K) → K}
  {w : ℝ} {n : ℕ}

lemma JoinAt.of_close (hf : Hol f (disc w x)) (hg : Hol g (disc w x)) {p : ℝ}
    (near : ∀ s ≥ w, ∀ y ∈ disc s x, Price (p + (n+1:ℕ)*s) (f y - g y)) :
    JoinAt n x f g := by
  have a := hf.atZ (.disc ..)
  have b := hg.atZ (.disc ..)
  refine .of_iter (nice_zoom.mpr a) (nice_zoom.mpr b) ?_
  intro k hk u
  rw [← sub_eq_zero, ← a.iterZ_sub b]
  refine PriceGroup.sep fun r => ?_
  let s := max (max 0 w) (r - p)
  have hsw : w ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs : 0 ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
  have h : Price 0 (fun j => (Pi.single (u j) 1 : ι → K)) := by
    intro j i
    dsimp only
    rw [Pi.single_apply]
    split <;> zprice []
  exact (((hf.sub hg).mono (disc_anti hsw)).price_iterZ_disc'
    (near s hsw) (by zprice []) k h).mono
      (by rw [zero_sub, Nat.cast_add, Nat.cast_one]
          have h1 : (k : ℝ) * s ≤ n * s :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs
          linear_combination h1 + (le_max_right _ _ : r - p ≤ s))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
