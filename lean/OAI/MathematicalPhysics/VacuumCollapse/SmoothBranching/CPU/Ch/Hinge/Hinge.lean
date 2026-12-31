module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# One-step signed wave interface

After applying frequency and spatial cutoffs a short-time WKB symbol is
only an approximate solution operator. This contract lets us transport waves
by such symbols **modulo low frequencies**. The frequency rate in the
low-frequency remainder does not have to encode the number of steps.

* A `Prism` specifies symbol conditions in addition to the general chain
  hypotheses, in particular the negligible wave residual of the packets
  and jump data on a plateau.
* `Theory.split` decomposes a spatially confined solution (up to low
  frequency) into two displacement fields; as far as high frequencies are
  concerned they obey the signed seam recurrence. They and the conclusions
  apply simultaneously at all steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology MeasureTheory
open Ultra Param EAlg Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Symbols -/

def floorRate : ℝ := 0.18 * b

/-- An individual short-wave packet. -/
def raylet (F : Sym) (imp : Bool) (s : ℝ) (k : V 3) (v : Ten ℂ) : CFld :=
  fun z => Micro.cis (F.S s (z 0) (sp z) k) •
    (F.a imp s (z 0) (sp z) k *ᵥ v)

/-- Sum of impulse packets on the two branches. -/
def double (F : Sym) (s : ℝ) (k : V 3) (v : Ten ℂ) : CFld :=
  raylet F true s k v + star (raylet F true s (-k) (star v))

/-- Twice derivative in the co-normal direction. -/
def readout (c : Coeff) (u : CFld) : CFld :=
  fun z => (-2 : ℝ) • ∑ i, (c z).a 0 i • pd i u z

def afterimage (c : Coeff) (F : Sym) (s : ℝ) (k : V 3) (v : Ten ℂ) : VecFld :=
  fun x => Micro.cis (-(x ⬝ᵥ k)) • readout c (raylet F true s k v) (tx s x) - v

section
variable [Scale]

/-- Plateau hypotheses. The afterimage bound is only needed for uniqueness
of the single-sign branch from its displacement. -/
structure Settle (c : Hy Coeff) (F : Hy Sym) (s : Hy ℝ) (x k : Hy (V 3))
    (v : Hy (Ten ℂ)) : Prop where
  displacement :
    ‖raylet F false s k v (tx s x) - Micro.cis (x ⬝ᵥ k) • v‖ ≺[powb] 1
  velocity :
    ‖pd 0 (double F s k v) (tx s x) - Micro.cis (x ⬝ᵥ k) • v‖ ≺[powb] 1
  error :
    Typed (0.01 * b) (0.15 * b) (afterimage c F s k v) x

/-- Coefficient assumptions for short-time analysis. -/
structure Glass (C : Hy Studio) (c : Hy Coeff) : Prop where
  typed {z : Hy (V 4)} :
    Ev (z 0 ∈ Icc C.lo C.hi) → Typed b0 0 c z
  low {z : Hy (V 4)} :
    Ev (z 0 ∈ Icc C.lo C.hi) → Lim (jnorm 1 c z)
  compact : ∃ G : Hy (Set (Mat 4 4)), Std YY G ∧
    Ev (IsCompact G ∧ (∀ a ∈ G, WJ.GoodA a) ∧
      ∀ z, z 0 ∈ Icc C.lo C.hi → (c z).a ∈ G)

/-- Wave symbol and chart hypotheses. -/
structure Prism (C : Hy Studio) (c : Hy Coeff) (g : Hy Met) (F : Hy Sym)
    (P : Hy ℝ) : Prop where
  glass : Glass C c
  engine : Engine C g F
  step_std : Std YY C.step
  step_pos : Ev (0 < C.step)
  std : Std YY P
  bounds : Ev (1 ≤ P ∧ P ≤ C.top)
  cut : Ev (∀ x, (‖x‖ ≤ 0.28 → F.χ x = 1) ∧ (0.35 < ‖x‖ → F.χ x = 0))
  small : Ev (∀ s t, C.Slot s t → ∀ p, p.2 ≠ 0 → ‖(ray g s p t).1 - p.1‖ ≤ 0.001)
  wave {s t : Hy ℝ} {x k : Hy (V 3)} {v : Hy (Ten ℂ)} {e : Hy ℝ} (imp : Hy Bool) :
    Ev (C.Slot s t) → Ev (‖x‖ ≤ 0.27) → Studio.Range C ‖k‖ e → Lim ‖v‖ →
      ‖slate c (raylet F imp s k v) (tx t x)‖ ≺[powb] 1
  zero :
    Ev (∀ s, s ∈ Icc C.lo C.hi → ∀ x, ‖x‖ ≤ 0.35 → ∀ k v, double F s k v (tx s x) = 0)
  settle {s : Hy ℝ} {x k : Hy (V 3)} {v : Hy (Ten ℂ)} {e : Hy ℝ} :
    Ev (s ∈ Icc C.lo C.hi) → Ev (‖x‖ ≤ 0.27) →
    Studio.Range C ‖k‖ e → Ev (floorRate < e ∧ e ≤ P) → Lim ‖v‖ →
      Settle c F s x k v

end

/-! ## Split -/

def Low [Scale] {E A : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (p : Hy ℝ) (f : Hy (E → A)) : Prop :=
  ∃ d : Hy ℝ, Std YY d ∧ ∀ x : Hy E, Typed p d f x

def velocity (u : CFld) (t : ℝ) := sliceAt (pd 0 u) t

/-- Short-step source contribution for a sign. -/
def pump (F : Sym) (s t : ℝ) (f : CFld) : VecFld :=
  fun x => ∫ r in s..t, (F.kernel 1 true r t).send (sliceAt f r) x

section
variable [Scale]

structure Scene (C : Hy Studio) (P l r : Hy ℝ) (u : Hy CFld) : Prop where
  inside : Ev (C.lo < l ∧ r + C.step < C.hi)
  supp : Ev (∀ z, 0.14 < ‖sp z‖ → u z = 0)
  cost : ∃ d : Hy ℝ, Std YY d ∧ ∀ z : Hy (V 4), Ev (z 0 ∈ Icc l r) → Typed P d u z

/-- One of the displacements advanced in the high-frequency approximation. -/
structure Leaf (F : Hy Sym) (P step l r : Hy ℝ) (f : Hy CFld)
    (v : Hy (ℝ → VecFld)) : Prop where
  low {t : Hy ℝ} : Ev (t ∈ Icc l r) → Low P (v t)
  supp {t : Hy ℝ} : Ev (t ∈ Icc l r) → Ev (∀ x, 0.35 < ‖x‖ → v t x = 0)
  integrand {s t : Hy ℝ} :
    Ev (l ≤ s ∧ s ≤ t ∧ t ≤ r ∧ 2 * (t-s) ≤ step) →
      Ev (ContinuousOn (fun z : ℝ × V 3 =>
        (F.kernel 1 true z.1 t).send (sliceAt f z.1) z.2) ((Icc s t) ×ˢ Set.univ))
  advance {s t : Hy ℝ} :
    Ev (l ≤ s ∧ s ≤ t ∧ t ≤ r ∧ 2 * (t-s) ≤ step) →
      Low floorRate (v t - (F.kernel 1 false s t).send (v s) - pump F s t f)

structure Diptych (F : Hy Sym) (c : Hy Coeff) (P step l r : Hy ℝ) (u : Hy CFld)
    (v w : Hy (ℝ → VecFld)) : Prop where
  first : Leaf F P step l r (slate c u) v
  second : Leaf F P step l r (star (slate c u)) w
  vanishes {t : Hy ℝ} :
    Ev (t ∈ Icc l r) → Ev (sliceAt u t = 0 ∧ velocity u t = 0) → Ev (v t = 0 ∧ w t = 0)
  low {t : Hy ℝ} :
    Ev (t ∈ Icc l r) → Low floorRate (sliceAt u t - v t - star (w t))

end

class Theory : Prop where
  split [Scale] {C : Hy Studio} {c : Hy Coeff} {g : Hy Met} {F : Hy Sym}
      {P l r : Hy ℝ} {u : Hy CFld} :
    Prism C c g F P → Scene C P l r u →
      ∃ v w : Hy (ℝ → VecFld), Diptych F c P C.step l r u v w

namespace Prism
export Theory (split)
end Prism

/-! ## Low-frequency calculus -/

lemma b0_lt_floor : b0 < floorRate := by
  norm_num [b0, floorRate, b]

lemma floor_pos : 0 < floorRate := lt_trans (by unfold b0; positivity) b0_lt_floor

lemma floor_lt : floorRate < 1 := by
  norm_num [floorRate, b]

namespace Low
open scoped FilterAll

variable [Scale] {p q : Hy ℝ}
  {E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f g : Hy (E → A)}

lemma congr (hf : Low p f) (h : Ev (f = g)) : Low p g :=
  let ⟨_,sd,u⟩ := hf
  ⟨_,sd,fun x => (u x).congr (h.mono fun e => e.symm ▸ EventuallyEq.refl ..)⟩

lemma cd (hf : Low p f) {n : Hy ℕ} (sn : Std YY n) : Ev (ContDiff ℝ n f) := by
  obtain ⟨_,_,u⟩ := hf
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => ((u x).jet sn).cd

lemma continuous (hf : Low p f) : Ev (Continuous f) :=
  (hf.cd (.const 0)).mono fun h => h.continuous

lemma pd_low {n : ℕ} {f : Hy (V n → A)} (hf : Low p f)
    (sp : Std YY p) (i : Hy (Fin n)) : Low p (pd i f) :=
  let ⟨_,sd,u⟩ := hf
  ⟨_,sd.map₂ sp _,fun x => (u x).pd i⟩

variable [Fact Scale.Ok]

lemma mono (hf : Low p f) (le : Ev (p ≤ q)) : Low q f :=
  let ⟨_,sd,u⟩ := hf
  ⟨_,sd,fun x => (u x).mono_p le⟩

lemma moderate (hf : Low p f) (x : Hy E) : ‖f x‖ ≲[powb] 1 :=
  let ⟨_,sd,u⟩ := hf
  ((u x).val.mono sub_le_powb).trans (scaleOk.powb_rpow sd).1

lemma audible {f : Hy VecFld} (hf : Low p f) : Audible f :=
  ⟨hf.continuous,fun x _ => hf.moderate x⟩

lemma zero : Low p (0 : Hy (E → A)) :=
  ⟨_, .const 0, fun _ => Typed.zero⟩

lemma add (hf : Low p f) (hg : Low p g) : Low p (f + g) :=
  let ⟨_,sd,u⟩ := hf
  let ⟨_,se,v⟩ := hg
  ⟨_, sd.map₂ se min, fun x => ((u x).mono_cost (.of_forall (min_le_left ..))).add
    ((v x).mono_cost (.of_forall (min_le_right ..)))⟩

lemma neg (hf : Low p f) : Low p (-f) :=
  let ⟨_,sd,u⟩ := hf
  ⟨_, sd, fun x => (u x).neg⟩

protected lemma sub (hf : Low p f) (hg : Low p g) : Low p (f - g) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma map (hf : Low p f) (m : A →L[ℝ] B) :
    Low p (fun x => m (f x)) :=
  let ⟨_,sd,u⟩ := hf
  ⟨_, sd, fun x => (u x).map m⟩

protected lemma star {f : Hy (E → Ten ℂ)} (hf : Low p f) :
    Low p (star f) :=
  hf.map (starL' ℝ).toContinuousLinearMap

lemma bilinear {g : Hy (E → B)} (hf : Low p f) (hg : Low p g)
    (m : A →L[ℝ] B →L[ℝ] D) : Low p (fun x => m (f x) (g x)) :=
  let ⟨_,sd,u⟩ := hf
  let ⟨_,se,v⟩ := hg
  ⟨_, sd.map₂ se _, fun x => (u x).bilinear m (v x)⟩

lemma smul {g : Hy (E → ℝ)} (hg : Low p g) (hf : Low p f) :
    Low p (fun x => g x • f x) :=
  hg.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

lemma prodMk {g : Hy (E → B)} (hf : Low p f) (hg : Low p g) :
    Low p (fun x => (f x, g x)) :=
  let ⟨_,sd,u⟩ := hf
  let ⟨_,se,v⟩ := hg
  ⟨_, sd.map₂ se min, fun x => ((u x).mono_cost (.of_forall (min_le_left ..))).prodMk
    ((v x).mono_cost (.of_forall (min_le_right ..)))⟩

lemma sharpen (hf : Low p f) (hp : Ev (0 ≤ p)) {a : Hy ℝ} (sa : Std YY a)
    (h : ∀ x : Hy E, ‖f x‖ ≲[sub] hh ^ a) (x : Hy E) : Typed p a f x :=
  let ⟨_,sd,u⟩ := hf
  typed_sharpen sd sa hp (fun y _ => u y) (fun y _ => h y)

lemma negligible (hf : Low p f) (sp : Std YY p) (hq : Ev (0 ≤ q))
    (h : ∀ x : Hy E, ‖f x‖ ≺[powb] 1) : Low q f :=
  let ⟨_,sd,u⟩ := hf
  ⟨_, .const 0, fun _ _ sn => (jet_negl sn sp sd (fun y _ => (u y).jet (sn.map _))
    (fun y _ => h y) (.const 0)).mono_p hq⟩

/-- Through an internal family of low fields the type estimate can be made
uniform. We do not have to control all derivative levels together in choosing
the bound. -/
lemma uniform {I : Type} [Nonempty I] (s : Hy (Set I))
    (f : Hy (I → E → A)) (hp : Ev (0 ≤ p))
    (hf : ∀ i : Hy I, Ev (i ∈ s) → Low p (f i)) :
    ∃ d : Hy ℝ, Std YY d ∧ ∀ i : Hy I, Ev (i ∈ s) → ∀ x : Hy E, Typed p d (f i) x := by
  obtain ⟨M,m,_,h⟩ := powb.uniform (fun z : I × E => z.1 ∈ s)
    (fun z => ‖f z.1 z.2‖) (fun _ => 1) (fun z e => (hf _ e).moderate _)
  obtain ⟨d,sd,b⟩ := scaleOk.moderate_iff.mp (powb.bound_one.mpr m)
  refine ⟨d,sd,fun i hi => (hf i hi).sharpen hp sd (fun x =>
    Budget.Bound.trans (.of_abs_le ?_) b)⟩
  simp only [abs_one, mul_one] at h
  exact filter_all _ => ((¡h) (i,x) ¡hi).trans (le_abs_self _)

end Low

/-! ## Regularity in the seam integral -/

open SpK

lemma smooth_send {n : ℕ} {F : Sym} {m : Band} {s t : ℝ} (hr : F.Regular n m s t)
    {f : CFld} (hf : ∀ y, ContDiffAt ℝ n f (tx s y)) (imp : Bool) (x : V 3) :
    ContDiffAt ℝ n
      (fun z : ℝ × ℝ × V 3 => (F.kernel m imp z.1 z.2.1).send (sliceAt f z.1) z.2.2)
      (s,t,x) := by
  simp only [send_apply, sliceAt]
  refine contDiffAt_intV compact_disk (.of_forall fun _ _ h => by
    rw [hr.toEnvelope.kernel_right _ _ _ _ h, Matrix.zero_mulVec]) ?_
  intro y _
  refine cdAt_mulVec ?_ ((hf y).comp (f := fun z => tx z.1.1 z.2) ((s,t,x),y)
    ((txCLE 3).contDiff.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)))
  exact (hr.kernel imp x y).comp (f := fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2)) ((s,t,x),y)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
      (contDiffAt_fst.snd.snd.prodMk contDiffAt_snd)))

lemma smooth_pump_arg {n : ℕ} {F : Sym} {s t : ℝ} {f : CFld}
    (hr : F.Regular n 1 s t) (hf : ∀ y, ContDiffAt ℝ n f (tx s y)) (x : V 3) :
    ContDiffAt ℝ n
      (fun z : ℝ × V 3 => (F.kernel 1 true z.1 t).send (sliceAt f z.1) z.2)
      (s,x) :=
  (smooth_send hr hf true x).comp (f := fun z => (z.1,t,z.2)) (s,x)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge
