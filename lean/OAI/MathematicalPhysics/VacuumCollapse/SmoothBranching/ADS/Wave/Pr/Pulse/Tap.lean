module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKCurlbackAPI

/-!
# Tapping a Maxwell field

Here we construct the source operators we'll feed to `Radio`.
The full curvature (not just Weyl) is the right variable:
it yields column Maxwell fields with **Ricci curl** sources
up to lower order terms. In the cell these curls give
exactly the tidal ribbon; outside, geometric optics
transparency will hold even after differentiation, since
pure longitudinal terms are killed by the curls.

We give some finite-dimensional identities explaining
the sources, then define their differential expressions
on the disk, with an elementary certificate of their
orders and coefficient regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

/-! ## Some pointwise algebra -/

abbrev Volume := M4 KC
abbrev Current := X4 → X4 → X4 → KC
abbrev Forms := X4 → Volume

def tau (J : Current) (j) :=
  -J 0 0 j + ∑ i : X3, J i.succ i.succ j

abbrev eta : Volume := Hyp.η4

def field (J : Current) (a : X3) (i j k : X4) : KC :=
  let f (r s) := eta r i * J s j k + eta r j * J s k i + eta r k * J s i j
  let g (r s) := f s r - f r s
  g 0 a.succ - KC.I * g (fstC a).succ (sndC a).succ

def speed (J : Current) (j : X3) :=
  KC.I * field J j 1 2 3 + 2 * tau J j.succ

def shear (i j : X3) (w : V3 KC) :=
  if j = i+1 then w (i+2) else if j = i+2 then -w (i+1) else 0

def speed₂ (J : Current) (i j : X3) :=
  KC.I/2 *
    (field J i 0 (fstC j).succ (sndC j).succ + field J j 0 (fstC i).succ (sndC i).succ) +
  eta i.succ j.succ * (2 * tau J 0) + KC.I/2 * shear i j (speed J)

/-- Ricci frame shape of the Kulkarni-Nomizu term. -/
def shape (U : Volume) (a j) :=
  2 * U a j + eta a j * (-U 0 0 + ∑ i : X3, U i.succ i.succ)

/-- Self-dual projection on the first pair. -/
def partC (U : Volume) :=
  chiral KC.I (EE.kul eta U)

/-- Principal symbol curl on a first derivative. -/
def rotor (T : Forms) : Current :=
  fun a i j => T i a j - T j a i

private theorem diag_shape (i j) :
    eta i j = if i = j then if i = 0 then -1 else 1 else 0 := by
  simp only [eta,Hyp.η4,Matrix.diagonal_apply]
  cases i using Fin.cases <;> simp [put]

theorem first (i : X3) : fstC i = i+1 := by fin_cases i <;> rfl
theorem nextC (i : X3) : sndC i = i+2 := by fin_cases i <;> rfl

private theorem orbit_current (J : Current) (i) (a : X3) :
    field J i 1 2 3 = field J i a.succ (a+1).succ (a+2).succ := by
  have e (a b c : X4) : field J i a b c = field J i b c a := by
    unfold field; dsimp only; ring
  fin_cases a
  · rfl
  · exact e ..
  · exact (e ..).symm

@[simp] theorem neighbors_one (i : X3) : i ≠ i+1 := by fin_cases i <;> decide
@[simp] theorem neighbors_two (i : X3) : i ≠ i+2 := by fin_cases i <;> decide
@[simp] theorem one_back (i : X3) : i+1 ≠ i := (neighbors_one i).symm
@[simp] theorem two_back (i : X3) : i+2 ≠ i := (neighbors_two i).symm
private theorem distinct (i : X3) : (0:X4) ≠ i.succ := (Fin.succ_ne_zero i).symm
theorem rotor_speed (T : Forms) (h : ∀ i, (T i).IsSymm) (j : X3) :
    speed (rotor T) j + (∑ i : X3, partC (T i.succ) i j) =
      shape (T j.succ) 0 0 - shape (T 0) 0 j.succ := by
  have e (i a b) := (h i).apply a b
  rw [speed,orbit_current _ _ j]
  simp [rotor,shape,partC,WCart.chiral,electric,magnetic,EE.kul,
    tau,field,diag_shape,sum_tri j,distinct,first,nextC]
  simp only [X3,e]
  ring_nf
  rw [KC.I_sq]
  ring

theorem triples (i j : X3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

theorem rotor_speed₂ (T : Forms) (h : ∀ i, (T i).IsSymm) (i j : X3) :
    speed₂ (rotor T) i j +
      (partC (T 0) i j + KC.I *
        (partC (T (i+1).succ) (i+2) j - partC (T (i+2).succ) (i+1) j)) =
      shape (T j.succ) i.succ 0 - shape (T 0) i.succ j.succ := by
  have e (k a b) := (h k).apply a b
  have d := funext (fun j => eq_sub_of_add_eq (rotor_speed T h j))
  rw [speed₂,d]
  rcases triples i j with m|m|m <;> subst j
  all_goals
    simp [rotor,shape,partC,WCart.chiral,electric,magnetic,EE.kul,
      tau,field,diag_shape,shear,sum_tri i,distinct,first,nextC]
    simp only [X3,e]
    ring_nf
    rw [KC.I_sq]; ring

theorem speed_plus (J B : Current) :
    (∀ j, speed (J+B) j = speed J j + speed B j) ∧
    (∀ i j, speed₂ (J+B) i j = speed₂ J i j + speed₂ B i j) := by
  have a i : tau (J+B) i = tau J i + tau B i := by
    simp only [tau,Pi.add_apply,Finset.sum_add_distrib]; ring
  have f i j k l : field (J+B) i j k l = field J i j k l + field B i j k l := by
    simp only [field,Pi.add_apply]; ring
  have b j : speed (J+B) j = speed J j + speed B j := by simp only [speed,f,a]; ring
  refine ⟨b, fun i j => ?_⟩
  have c : shear i j (speed (J+B)) = shear i j (speed J) + shear i j (speed B) := by
    simp only [shear,b]; split_ifs <;> ring
  simp only [speed₂,a,f,c]; ring

/-- Passing from symmetrized to column curl via divergence. -/
theorem column_dirac (C : M3 KC) (D : X4 → M3 KC) (h : ∀ i, Stf (D i)) (i j : X3) :
    (dirac KC.I C D).1 i j + KC.I/2 * shear i j (dirac KC.I C D).2 =
      D 0 i j + KC.I * (D (i+1).succ (i+2) j - D (i+2).succ (i+1) j + 3*C i j) := by
  have a k s t : D k s t = D k t s := congrFun (congrFun (h k).1 t) s
  have d k : D k i i = -D k (i+1) (i+1) - D k (i+2) (i+2) := by
    have b := (h k).2
    simp only [Matrix.trace,Matrix.diag_apply,sum_tri i] at b
    linear_combination b
  rcases triples i j with m|m|m <;> subst j <;>
    simp [dirac,symcurl,WCart.div,first,nextC,shear,sum_tri i,d,a] <;> ring

abbrev Input := Disk K KC

theorem charge_source {H : Input} {y} (z : ∀ i, tau (srcCurl H y) i = 0)
    {C D} (h : ∀ i, Stf (D i)) (e : dirac KC.I C D = source KC.I H y) (j : X3) :
    (∑ i : X3, D i.succ i j) = speed (srcCurl H y) j ∧
    ∀ i : X3,
      D 0 i j + KC.I * (D (i+1).succ (i+2) j - D (i+2).succ (i+1) j + 3*C i j) =
        speed₂ (srcCurl H y) i j := by
  have d : (source KC.I H y).2 = speed (srcCurl H y) := by
    funext k; rw [speed,z,mul_zero,add_zero]; rfl
  refine ⟨congrFun ((congrArg Prod.snd e).trans d) j,fun i => ?_⟩
  rw [← column_dirac C D h,e,d,speed₂,z]
  simp only [mul_zero,add_zero]
  rfl

/-! ## Source operators -/

abbrev inc : K →+* KC := algebraMap K KC

def depth (x : KV 4) := inc (z x)

/-- Contribution to full curvature in addition to (stripped)
Weyl curvature is a Kulkarni-Nomizu product with this. -/
def layer (H : Input) (x) := depth x • schFrame H x

def edgeCorrection (T : Volume) (i : X4) (x : KV 4) :=
  let v := inc ∘ ((Hyp.frame x)ᵀ *ᵥ Hyp.v x)
  (3 * v i - Q i depth x) • T - depth x • ((conn i)ᵀ * T + T * conn i)

/-- Algebraic remainder in the Weyl source curl. -/
def brace (H : Input) (x : KV 4) : Current :=
  let T := schFrame H x
  let v := inc ∘ ((Hyp.frame x)ᵀ *ᵥ Hyp.v x)
  let tv := T *ᵥ (eta *ᵥ v)
  fun a i j => edgeCorrection T i x a j - edgeCorrection T j x a i -
    (eta a i * tv j - eta a j * tv i)

def contour (H : Input) (a j) (x) := shape (layer H x) a j

def lower (H : Input) (j : X3) (x) := speed (brace H x) j

def lower₂ (H : Input) (i j : X3) (x) :=
  speed₂ (brace H x) i j + 3 * KC.I * partC (layer H x) i j

def rotorLine (H : Input) (j : X3) (a : X4) (x) :=
  S j (contour H a 0) x - Q 0 (contour H a j.succ) x

def token (t : K) (x : KV 4) := KC.phase (2 * (x 0 - t))

def ink (H : Input) (t) (j : X3) (x) :=
  token t x * (rotorLine H j 0 x + lower H j x)

def ink₂ (H : Input) (t) (j : X3) (i : X3) (x) :=
  token t x * (rotorLine H j i.succ x + lower₂ H i j x)

def paint (H : Input) (t) (i j : X3) :=
  force (ink H t j) (ink₂ H t j) i

/-! ## Certificates -/

abbrev Command := Input → K → Scalar

structure Wax (w : K → Scalar) : Prop where
  reg (t) : RegularZ 0 (w t) kTube
  price (t x) (m : x ∈ deck) : Price 0 (w t x)
  joint : LiftsOn (Function.uncurry w) (Set.univ ×ˢ deck)

/-- Linear differential operator in the source of order at most n,
with regular price-zero coefficients (also depending on a time parameter). -/
inductive License : ℕ → Command → Prop
  | entry (n : ℕ) (a b : X4) : License n (fun H _ x => H x a b)
  | add {n f g} : License n f → License n g → License n (fun H t x => f H t x + g H t x)
  | scale {n w f} : License n f → Wax w → License n (fun H t x => w t x * f H t x)
  | step {n f} : License n f → ∀ i, License (n+1) (fun H t => Q i (f H t))

namespace Wax
variable {f g : K → Scalar}

theorem static {f : Scalar} (h : RegularZ 0 f kTube) (p : ∀ x ∈ deck, Price 0 (f x)) :
    Wax (fun _ => f) :=
  ⟨fun _ => h, fun _ => p, h.lifts.comp LiftsOn.id.snd fun _ m => m.2⟩

theorem const {b : KC} (p : Price 0 b) : Wax (fun _ _ => b) := static (.const b) fun _ _ => p

theorem mul (u : Wax f) (v : Wax g) : Wax (fun t x => f t x * g t x) :=
  ⟨fun t => (u.reg t).mul (v.reg t),fun t x m => by zprice [u.price t x m,v.price t x m],
    u.joint.mul v.joint⟩

theorem sub (u : Wax f) (v : Wax g) : Wax (fun t x => f t x - g t x) :=
  ⟨fun t => (u.reg t).sub (v.reg t), fun t x m => (u.price t x m).sub (v.price t x m),
    u.joint.sub v.joint⟩

theorem dep : Wax (fun _ => depth) :=
  static ((Road.deck_id le_rfl).boundary.ofK.mono subset_kThick)
    fun _ m => (p_z (deck_price m)).ofK

theorem frame (a b) : Wax (fun _ x => inc (Hyp.frame x a b)) :=
  static ((reg_frame le_rfl).entry a b).ofK fun _ m => ((p_frame (deck_price m)).entry a b).ofK

theorem base (a b) : Wax (fun _ x => FG.base KC x a b) :=
  static (((Road.deck_id le_rfl).g.entry a b).ofK.mono subset_kThick)
    fun _ m => ((p_g (deck_price m)).entry a b).ofK

theorem baseInv (a b) : Wax (fun _ x => (FG.base KC x)⁻¹ a b) :=
  static (((Road.deck_id le_rfl).baseInv.entry a b).mono subset_kThick)
    fun _ m => (p_baseInv (deck_price m)).entry a b

theorem vec (a) : Wax (fun _ x => inc (((Hyp.frame x)ᵀ *ᵥ Hyp.v x) a)) := by
  have r := Road.deck_id le_rfl
  refine static (((r_mv (r_trans r.frame) r.v).apply a).ofK.mono subset_kThick) ?_
  intro x m
  have b := deck_price m
  exact Price.ofK (by zprice [p_frame b,p_v b])

theorem depthQ (i) : Wax (fun _ => Q i depth) := by
  refine static (reg_Q (dep.reg 0) le_rfl i) ?_
  rintro x m
  have p : Price 0 ((Hyp.frame x).col i) := fun _ => (p_frame (deck_price m)).entry _ _
  have a := ((dep.reg 0).thick.hol _ m).price_difZ_disc (fun _ e => dep.price 0 _ ?_) mem_kBall p
  · simpa using! a
  · obtain ⟨y,d,r⟩ := m
    exact ⟨y,d,(disc_eq r).subset e⟩

theorem phase : Wax token where
  price _ _ _ := Price.phase _
  reg t := by
    refine regularZ_phase.comp
      ((RegularZ.const _).mul ((RegularZ.id'.apply _).sub (.const t))) (fun _ _ => trivial) ?_
    intro x _ y e
    change High 0 (_ - _)
    change High 0 (y-x) at e
    rw [← mul_sub,sub_sub_sub_cancel_right]
    change High 0 (2 * (y-x) 0)
    zprice [e]
  joint :=
    regularZ_phase.liftsOn.comp
      ((LiftsOn.const _).mul ((LiftsOn.id.snd.apply _).sub LiftsOn.id.fst))
      (fun _ _ => trivial)

theorem flat (a b) : Wax (fun _ _ => eta a b) := const (p_eta4.entry a b)

theorem rotation (i a b) : Wax (fun _ _ => conn i a b) := by
  apply const
  cases i using Fin.cases with
  | zero => simp [conn]
  | succ i =>
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [conn,Collar.block,put,xGen]
    split_ifs <;> zprice []

theorem sum {ι : Type} [Fintype ι] {w : ι → K → Scalar} (h : ∀ i, Wax (w i)) :
    Wax (fun t x => ∑ i, w i t x) :=
  ⟨fun t => .sum fun i _ => (h i).reg t,
    fun t x m => .sum fun i _ => (h i).price t x m,
    .sum fun i _ => (h i).joint⟩

end Wax

namespace License
variable {n : ℕ} {f g : Command}

theorem right (h : License n f) {w} (u : Wax w) :
    License n (fun H t x => f H t x * w t x) := by
  simpa only [mul_comm] using h.scale u

theorem factor (h : License n f) {b : KC} (p : Price 0 b) :
    License n (fun H t x => b * f H t x) :=
  h.scale (.const p)

theorem neg (h : License n f) : License n (fun H t x => - f H t x) := by
  simpa using h.factor (b:= -1) (by zprice [])

theorem sub (h : License n f) (k : License n g) :
    License n (fun H t x => f H t x - g H t x) := by
  simpa [sub_eq_add_neg] using h.add k.neg

theorem zero : License n (fun _ _ _ => 0) := by
  simpa using (entry n 0 0).factor Price.zero

theorem sum {ι : Type} [Fintype ι] {f : ι → Command} (h : ∀ i, License n (f i)) :
    License n (fun H t x => ∑ i, f i H t x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (zero (n:=n))
  | insert a s m i =>
    simp_rw [Finset.sum_insert m]
    exact (h a).add i

theorem div (h : License n f) {b} (p : Price 0 b⁻¹) :
    License n (fun H t x => f H t x / b) := by
  simp_rw [div_eq_mul_inv]
  exact h.right (.const p)

theorem sch_pass (n a b) :
    License n (fun H _ x => sch x (H x) a b) := by
  simp only [sch,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,EE.pair]
  refine ((entry ..).factor (by zprice [])).sub (((sum fun _ =>
    sum fun _ => (entry ..).scale (Wax.baseInv ..)).div (by zprice [])).right (Wax.base ..))

theorem schFrame_pass (n a b) :
    License n (fun H _ x => schFrame H x a b) :=
  sum fun k => (sum fun l => (sch_pass n l k).scale (Wax.frame l a)).right (Wax.frame k b)

theorem layer_pass (n a b) : License n (fun H _ x => layer H x a b) :=
  (schFrame_pass n a b).scale Wax.dep

theorem shape_pass (n a b) :
    License n (fun H _ x => shape (schFrame H x) a b) := by
  unfold shape
  exact ((schFrame_pass ..).factor (by zprice [])).add
    (((schFrame_pass ..).neg.add (sum fun _ => schFrame_pass ..)).scale (Wax.flat ..))

theorem contour_pass (n a b) : License n (fun H _ => contour H a b) := by
  unfold contour shape
  exact ((layer_pass ..).factor (by zprice [])).add
    (((layer_pass ..).neg.add (sum fun _ => layer_pass ..)).scale (Wax.flat ..))

theorem part_pass (n i j) : License n (fun H _ x => partC (layer H x) i j) := by
  have a k l p q : License n (fun H _ x => EE.kul eta (layer H x) k l p q) := by
    unfold EE.kul
    have b i j k l := (layer_pass n k l).scale (Wax.flat i j)
    exact (((b ..).sub (b ..)).sub (b ..)).add (b ..)
  simp only [partC,WCart.chiral,Matrix.sub_apply,electric,magnetic,Matrix.smul_apply,
    Matrix.of_apply,smul_eq_mul]
  exact (a ..).sub ((a ..).factor (by zprice []))

theorem brace_pass (n a i j) : License n (fun H _ x => brace H x a i j) := by
  let v (x : KV 4) := inc ∘ ((Hyp.frame x)ᵀ *ᵥ Hyp.v x)
  have t b : License n (fun H _ x => (schFrame H x *ᵥ (eta *ᵥ v x)) b) :=
    sum fun l => (schFrame_pass n b l).right
      (Wax.sum fun s => (Wax.flat l s).mul (Wax.vec s))
  have e i a b : License n (fun H _ x => edgeCorrection (schFrame H x) i x a b) :=
    ((schFrame_pass n a b).scale
      (((Wax.const (b:=3) (by zprice [])).mul (Wax.vec i)).sub (Wax.depthQ i))).sub
        (((sum fun l => (schFrame_pass n l b).scale (Wax.rotation i l a)).add
          (sum fun l => (schFrame_pass n a l).right (Wax.rotation i l b))).scale Wax.dep)
  exact ((e i a j).sub (e j a i)).sub (((t j).scale (Wax.flat a i)).sub
    ((t i).scale (Wax.flat a j)))

theorem field_pass (n a i j k) : License n (fun H _ x => field (brace H x) a i j k) := by
  have f r s := (((brace_pass n s j k).scale (Wax.flat r i)).add
    ((brace_pass n s k i).scale (Wax.flat r j))).add
      ((brace_pass n s i j).scale (Wax.flat r k))
  unfold field; dsimp only
  exact ((f ..).sub (f ..)).sub (((f ..).sub (f ..)).factor (by zprice []))

theorem tau_pass (n a) : License n (fun H _ x => 2 * tau (brace H x) a) := by
  unfold tau
  exact ((brace_pass ..).neg.add (sum fun _ => brace_pass ..)).factor (by zprice [])

theorem low_pass (n j) : License n (fun H _ => lower H j) := by
  unfold lower speed
  exact ((field_pass ..).factor (by zprice [])).add (tau_pass ..)

theorem low₂_pass (n i j) : License n (fun H _ => lower₂ H i j) := by
  have s : License n (fun H _ x => shear i j (speed (brace H x))) := by
    unfold shear
    split_ifs
    · exact low_pass n (i+2)
    · exact (low_pass n (i+1)).neg
    · exact zero
  unfold lower₂ speed₂
  exact (((((field_pass ..).add (field_pass ..)).factor (by zprice [])).add
    ((tau_pass ..).scale (Wax.flat ..))).add (s.factor (by zprice []))).add
      ((part_pass ..).factor (by zprice []))

theorem line_pass (n j a) : License (n+1) (fun H _ => rotorLine H j a) :=
  ((contour_pass n a 0).step j.succ).sub ((contour_pass n a j.succ).step 0)

theorem ink_pass (n j) : License (n+1) (fun H t => ink H t j) :=
  ((line_pass n j 0).add (low_pass _ j)).scale Wax.phase

theorem ink₂_pass (n j i) : License (n+1) (fun H t => ink₂ H t j i) :=
  ((line_pass n j i.succ).add (low₂_pass _ i j)).scale Wax.phase

theorem paint_pass (i j) : License 2 (fun H t => paint H t i j) := by
  unfold paint force spinCurl S
  exact (((ink₂_pass 0 _ _).step _).sub
    (((((ink₂_pass 0 _ _).step _).sub ((ink₂_pass 0 _ _).step _)).add
      (ink₂_pass 1 _ _)).factor (by zprice []))).sub ((ink_pass 0 _).step _)

theorem regular (a : License n f) {H : Input} {p} (h : RegularZ p H kTube) (hp : 0 ≤ p) (t) :
    RegularZ p (f H t) kTube := by
  induction a with
  | entry => exact h.entry ..
  | add _ _ b c => exact b.add c
  | scale _ w b => exact ((w.reg _).weaken hp).mul b
  | step _ _ b => exact reg_Q b hp _

end License

variable {x : KV 4} {H : Input}

theorem Q_fd {f : Scalar} (i) (h : HolAt f x) :
    Q i f x = fd f x i := by
  rw [Q,show (Hyp.frame x).col i = ∑ j, Hyp.frame x j i • Pi.single j 1 by
      ext j; simp [Pi.single_apply,Finset.sum_apply],
    h.difZ_dir_sum]
  simp_rw [h.difZ_dir_smul]
  rfl

theorem order_Q {f : Scalar} {n : ℕ} (h : FG.Order (n+1) f x) (i) : FG.Order n (Q i f) x := by
  have b : FG.Order n (fun y => fd f y i) x :=
    .sum (fun j => (h.diff j).smul_base (Hyp.nice_frame x j i))
  exact b.congr (h.eventually.mono fun _ e => (Q_fd _ e.nice).symm)

theorem Wax.order {w} (h : Wax w) {n : ℕ} {f : Scalar}
    (g : FG.Order n f x) (m : x ∈ kTube) (t) :
    FG.Order n (fun y => w t y * f y) x :=
  FG.Order.nice_mul (show HolAt (w t) x from ⟨_,(h.reg t).hol x m⟩) g

theorem License.wall {f} (a : License 0 f) (m : x ∈ kTube) (h : FG.OrderM 2 H x) (t) :
    FG.Order 2 (f H t) x := by
  generalize e : 0 = n at a
  induction a with
  | entry => exact h _ _
  | add _ _ b c => exact (b e).add (c e)
  | scale _ w b => exact w.order (b e) m t
  | step => cases e

theorem shape_scale (T : Volume) (c : KC) (a b) :
    shape (c • T) a b = c * shape T a b := by
  simp only [shape, Matrix.smul_apply,smul_eq_mul, ← Finset.mul_sum]
  ring

theorem contour_structure :
    contour H = fun a b x => depth x * shape (schFrame H x) a b :=
  funext fun _ => funext fun _ => funext fun _ => shape_scale ..

theorem order_line (m : x ∈ kTube) (h : FG.OrderM 2 H x) (j a) :
    FG.Order 2 (rotorLine H j a) x := by
  have b a c : FG.Order 3 (contour H a c) x := by
    rw [contour_structure]
    simpa [Algebra.smul_def,depth] using! ((License.shape_pass 0 a c).wall m h 0).mul_powZ 1
  exact (order_Q (b ..) _).sub (order_Q (b ..) _)

theorem order_ink (m : x ∈ kTube) (h : FG.OrderM 2 H x) (t j) :
    FG.Order 2 (ink H t j) x :=
  Wax.phase.order ((order_line m h _ _).add ((License.low_pass ..).wall m h t)) m t

theorem order_ink₂ (m : x ∈ kTube) (h : FG.OrderM 2 H x) (t j i) :
    FG.Order 2 (ink₂ H t j i) x :=
  Wax.phase.order ((order_line m h _ _).add ((License.low₂_pass ..).wall m h t)) m t

/-! ## Dirac to Maxwell -/

abbrev Chiral := KV 4 → M3 KC

def chg (C : Chiral) (i j : X3) : Scalar := fun x => C x i j

def qmatrix (C : Chiral) (x : KV 4) (k : X4) : M3 KC :=
  Matrix.of fun i j => Q k (chg C i j) x

def lensField (H : Input) (C : Chiral) : Chiral :=
  fun x => C x + partC (layer H x)

def light (H : Input) (C : Chiral) (t : K) (i j : X3) : Scalar :=
  fun x => token t x * lensField H C x i j

structure Ray (p : ℝ) (H : Input) (C : Chiral) : Prop where
  cost : 0 ≤ p
  source_reg : RegularZ p H kTube
  reg : RegularZ p C kTube
  layer_sym (x : _) (m : x ∈ kTube) : (layer H x).IsSymm
  trace (x : _) (m : x ∈ kTube) (i) : tau (srcCurl H x) i = 0
  stf (x : _) (m : x ∈ kTube) : Stf (C x)
  dirac_eq (x : _) (m : x ∈ kTube) : dirac KC.I (C x) (qmatrix C x) = source KC.I H x
  order (x : _) (m : x ∈ kTube) : FG.OrderM 2 H x
  seam (t n) : C (east t n) = C (west t n)

variable {p : ℝ}

namespace Tune
variable {f g : Scalar} {k : X4} {b c : KC}

theorem mul (a : Tune p k x f b) (d : Tune p k x g c) :
    Tune p k x (fun y => f y * g y) (b*g x + f x*c) :=
  ⟨a.reg.mul d.reg,a.derivative.mul d.derivative⟩

theorem factor (a : Tune p k x f b) (d : KC) :
    Tune p k x (fun y => d * f y) (d*b) :=
  ⟨(RegularZ.const d).mul a.reg,by simpa using! (HasDifZ.const d).mul a.derivative⟩

theorem neg (a : Tune p k x f b) :
    Tune p k x (fun y => -f y) (-b) :=
  ⟨a.reg.neg,a.derivative.neg⟩

end Tune

def edges (H : Input) (x : KV 4) : Forms :=
  fun k => Matrix.of fun i j => Q k (fun y => layer H y i j) x

namespace Ray
variable {C : Chiral} (r : Ray p H C)
include r

theorem edge (m : x ∈ kTube) (k i j) :
    Tune p k x (fun y => layer H y i j) (edges H x k i j) :=
  Tune.mk' ((License.layer_pass 0 i j).regular r.source_reg r.cost 0) m k

theorem sym_edge (m : x ∈ kTube) (k) : (edges H x k).IsSymm :=
  Matrix.ext fun i j => (r.edge m k j i).matched (r.edge m k i j) m fun y t => (r.layer_sym y t).apply i j

theorem contour_Q (m : x ∈ kTube) (k i j) :
    Q k (contour H i j) x = shape (edges H x k) i j :=
  let a := r.edge m k
  (((a i j).factor 2).add
    (((a 0 0).neg.add (Tune.sum fun l : X3 => a l.succ l.succ)).factor (eta i j))).read

theorem base_tone (m : x ∈ kTube) (k i j) :
    Tune p k x (chg C i j) (qmatrix C x k i j) :=
  Tune.mk' (r.reg.entry i j) m k

theorem stf_Q (m : x ∈ kTube) (k) : Stf (qmatrix C x k) :=
  let a := r.base_tone m k
  ⟨Matrix.ext fun i j => (a j i).matched (a i j) m fun _ d => congrFun (congrFun (r.stf _ d).1 i) j,
  (Tune.sum fun i => a i i).matched (g:=fun _ => 0) ⟨.const _,.const _⟩ m fun _ d => (r.stf _ d).2⟩

theorem pulse (m : x ∈ kTube) (k i j) :
    Tune p k x (chg (lensField H C) i j)
      (qmatrix C x k i j + partC (edges H x k) i j) :=
  let a b c d e := (r.edge m k d e).factor (eta b c)
  let f b c d e := (((a b d c e).sub (a c d b e)).sub (a b e c d)).add (a c e b d)
  (r.base_tone m k i j).add
    ((f 0 i.succ 0 j.succ).sub ((f (fstC i).succ (sndC i).succ 0 j.succ).factor KC.I))

theorem edge_fd (m : x ∈ kTube) (k i j) :
    edges H x k i j =
      Q k depth x * schFrame H x i j + depth x * fdM (schFrame H) x k i j := by
  have h : RegularZ p (fun y => schFrame H y i j) kTube :=
    (License.schFrame_pass 0 i j).regular r.source_reg r.cost 0
  have d := Tune.mk' h m k
  rw [Q_fd _ (show HolAt (fun y => schFrame H y i j) x from ⟨_, h.hol _ m⟩)] at d
  exact ((Tune.mk' ((Wax.dep.reg 0).weaken r.cost) m k).mul d).read

theorem split_current (m : x ∈ kTube) :
    srcCurl H x = rotor (edges H x) + brace H x := by
  funext a i j
  simp only [srcCurl,cd,brace,rotor,edgeCorrection,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Pi.add_apply,r.edge_fd m,depth,eta,inc]
  ring

theorem pulse_wave (m : x ∈ kTube) (j) :
    density (fun i => chg (lensField H C) i j) x =
      rotorLine H j 0 x + lower H j x ∧
    ∀ i, charge (fun i => chg (lensField H C) i j) i x +
      2 * KC.I * chg (lensField H C) i j x =
      rotorLine H j i.succ x + lower₂ H i j x := by
  obtain ⟨d,e⟩ := charge_source (r.trace x m) (r.stf_Q m) (r.dirac_eq x m) j
  rw [r.split_current m] at d e
  have p k i := (r.pulse m k i j).read
  simp only [density,charge,spinCurl,rotorLine,S,p,r.contour_Q m,lower,lower₂]
  obtain ⟨a,b⟩ := speed_plus (rotor (edges H x)) (brace H x)
  constructor
  · rw [Finset.sum_add_distrib,d,a,← rotor_speed _ (r.sym_edge m)]
    ring
  · intro i
    simp only [chg,lensField,Matrix.add_apply]
    linear_combination e i + b i j + rotor_speed₂ _ (r.sym_edge m) i j

omit r in
theorem token_Q (x : KV 4) (t k) :
    Q k (token t) x = if k = 0 then token t x * KC.I * 2 else 0 := by
  have d : HasDifZ (fun y => y) x ((Hyp.frame x).col k) _ := .id
  unfold Q token
  rw [((HasDifZ.const 2).mul ((d.apply 0).sub (.const t))).phase.difZ]
  cases k using Fin.cases <;> simp [Hyp.frame,Collar.border,Collar.block,put]

theorem turn (m : x ∈ kTube) (t k i j) :
    Q k (light H C t i j) x =
      (if k = 0 then token t x * KC.I * 2 else 0) * chg (lensField H C) i j x +
        token t x * Q k (chg (lensField H C) i j) x := by
  rw [← token_Q]
  exact ((Tune.mk' ((Wax.phase.reg t).weaken r.cost) m k).mul
    (Tune.mk' (r.pulse m k i j).reg m k)).read

theorem current (m : x ∈ kTube) (t j) :
    ink H t j x = density (fun i => light H C t i j) x := by
  rw [ink, ← (r.pulse_wave m j).1]
  simp [density,S,r.turn m,Finset.mul_sum]

theorem impulse (m : x ∈ kTube) (t j i) :
    ink₂ H t j i x = charge (fun a => light H C t a j) i x := by
  rw [ink₂, ← (r.pulse_wave m j).2]
  simp [charge,spinCurl,S,r.turn m]
  rw [show light H C t i j x = token t x * chg (lensField H C) i j x from rfl]
  ring

omit r in theorem z_east (t n) : z (east t n) = 0 :=
  FG.z_eq_zero.mpr (by rw [show tail (east t n) = _ from ksp_ktx ..]; exact n.property)

omit r in theorem z_west (t n) : z (west t n) = 0 :=
  FG.z_eq_zero.mpr (by rw [show tail (west t n) = _ from ksp_ktx ..]; exact (-n).property)

omit r in
theorem hush {f : Scalar} (h : ∀ x ∈ kTube, FG.Order 2 f x) :
    Matches f ∧ ∀ i, Matches (S i f) :=
  ⟨fun t n => ((h _ (east_mem ..)).eq_zero (z_east t n) (by decide)).trans
    (((h _ (west_mem ..)).eq_zero (z_west ..) (by decide)).symm),
   fun i t n => ((order_Q (h _ (east_mem ..)) i.succ).eq_zero (z_east ..) (by decide)).trans
     (((order_Q (h _ (west_mem ..)) _).eq_zero (z_west ..) (by decide)).symm)⟩

theorem matched (t i j) : Matches (light H C t i j) := by
  intro s n
  have e : token t (east s n) = token t (west s n) := by
    simp only [token,east,west,ktx_zero]
    rw [show 2 * (s+wall-t) = 2 * (s-wall-t) + (K.pi + K.pi) by unfold wall; ring,
      KC.phase_add]
    have : KC.phase (K.pi + K.pi) = 1 := by ext <;> simp [K.sin_add,K.cos_add]
    rw [this,mul_one]
  simp [light,lensField,e,r.seam,layer,depth,z_east,z_west]

theorem regular_light (t i j) : RegularZ p (light H C t i j) kTube :=
  ((Wax.phase.reg t).weaken r.cost).mul ((r.reg.entry i j).add
    ((License.part_pass 0 i j).regular r.source_reg r.cost t))

theorem radio (t j) :
    Radio p (fun i => light H C t i j) (ink H t j) (ink₂ H t j) := by
  have a := hush fun x m => order_ink m (r.order x m) t j
  have b i := hush fun x m => order_ink₂ m (r.order x m) t j i
  exact {
    cost := r.cost
    carrier i := r.regular_light t i j
    reg_d := (License.ink_pass 0 j).regular r.source_reg r.cost t
    reg_c i := (License.ink₂_pass 0 j i).regular r.source_reg r.cost t
    matched i := r.matched t i j
    density_eq _ m := r.current m t j
    charge_eq _ m := r.impulse m t j
    md := a.1
    mc i := (b i).1
    dmd := a.2
    dmc k i := (b i).2 k
  }

end Ray

/-! ## Formulas on real input -/

def colorize (H : Disk K K) : Input := fun x => (H x).map inc

abbrev mink : M4 K := Hyp.η4

def readSch (H : Disk K K) (x : KV 4) :=
  (2:K)⁻¹ • H x - (EE.pair (kBg x)⁻¹ (H x) / 6) • kBg x

def readFrame (H : Disk K K) (x) :=
  (Hyp.frame x)ᵀ * readSch H x * Hyp.frame x

theorem read_sch (H : Disk K K) (x) :
    sch x (colorize H x) = (readSch H x).map inc := by
  simp only [sch,colorize,readSch,base_invc]
  rw [
    show FG.base KC x = (kBg x).map inc by rfl]
  ext i j : 1
  simp only [Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,EE.pair,
    map_sum,map_sub,map_mul,map_div₀,map_inv₀,map_ofNat]
  rfl

theorem read_frame (H : Disk K K) (x) :
    schFrame (colorize H) x = (readFrame H x).map inc := by
  simp only [schFrame,read_sch,readFrame,Matrix.map_mul,Matrix.transpose_map]

theorem read_layer (H : Disk K K) (x) :
    layer (colorize H) x = (z x • readFrame H x).map inc := by
  rw [layer,read_frame]
  ext i j : 1
  simp [depth]

theorem frame_unit : mink * mink = 1 := by
  rw [mink,Hyp.η4,Matrix.diagonal_mul_diagonal]
  simp [← Matrix.diagonal_one]
  intro i; cases i using Fin.cases <;> simp [put]

theorem inverse_basis (x : KV 4) :
    (kBg x)⁻¹ = Hyp.frame x * mink * (Hyp.frame x)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [show kBg x = _ from (Hyp.co_metric x).symm]
  rw [← mul_assoc,← mul_assoc,mul_assoc ((Hyp.coframe x)ᵀ * _),Hyp.co_frame,mul_one,
    mul_assoc (Hyp.coframe x)ᵀ _ mink,frame_unit,mul_one,← Matrix.transpose_mul,Hyp.frame_co,Matrix.transpose_one]

theorem frame_trace (x : KV 4) (H : M4 K) :
    (mink * ((Hyp.frame x)ᵀ * H * Hyp.frame x)).trace = EE.pair (kBg x)⁻¹ H := by
  rw [EE.pair_eq_trace,inverse_basis,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose, show minkᵀ = mink by simp [mink,Hyp.η4],
    ← mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem real_shape (H : M4 K) (i j) :
    shape (H.map inc) i j = inc (2 * H i j + mink i j * (mink * H).trace) := by
  have b : (mink * H).trace = -H 0 0 + ∑ k : X3, H k.succ k.succ := by
    rw [Matrix.trace,Fin.sum_univ_succ]
    simp [mink,Hyp.η4,put]
  have a : eta i j = inc (mink i j) := by
    simp only [mink,Hyp.η4,Matrix.diagonal_apply,diag_shape]
    split
    · cases i using Fin.cases <;> simp [put]
    · simp
  simp only [shape,a,Matrix.map_apply,b,map_add,map_sum,map_neg,map_mul,map_ofNat]

def stamp (H : Disk K K) (x) :=
  (Hyp.frame x)ᵀ * EE.rev (kBg x) (kBg x)⁻¹ (H x) * Hyp.frame x

theorem shape_sch (H : Disk K K) (x i j) :
    shape (schFrame (colorize H) x) i j = inc (stamp H x i j) := by
  have m : (Hyp.frame x)ᵀ * kBg x * Hyp.frame x = mink := Hyp.frame_metric x
  rw [read_frame,real_shape]
  simp only [readFrame,readSch,stamp,EE.rev,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,m,
    Matrix.trace_sub,Matrix.trace_smul,frame_trace,frame_unit,Matrix.trace_one,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  congr 1
  norm_num [EE.half]
  ring

theorem read_contour (H : Disk K K) (x i j) :
    contour (colorize H) i j x = inc (z x * stamp H x i j) := by
  simp only [contour_structure,shape_sch,map_mul,depth]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
