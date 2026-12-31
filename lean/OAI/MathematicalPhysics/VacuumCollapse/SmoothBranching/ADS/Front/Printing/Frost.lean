module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVFrozen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Reading spatial principal symbols on packets

We integrate the error in freezing each step in a kernel formula.
At that level we just use covariance of the analyzer under translations
and Lipschitz multipliers (`RakeProfile`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll Ultra.Auction

open MeasureTheory RM Ultra Micro
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Integrating bounds -/

theorem uniform_rule {ι : Type} [Nonempty ι] (b : Budget) (f g : Hy (ι → ℝ))
    (hg : Ev (∀ i, 0 ≤ g i)) (h : ∀ i : Hy ι, f i ≲[b] g i) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ i, f i ≤ C * g i) := by
  obtain ⟨C,c,d,e⟩ := GRel.uniform (R := b.Bound) (fun _ => True) f g (fun i _ => h i)
  refine ⟨C,c,d,?_⟩
  filter_upwards [e,hg] with _ e hg i
  simpa only [abs_of_nonneg (hg i)] using le_trans (le_abs_self _) (e i trivial)

theorem snow {I J : Hy Type} {b : Budget} (f : [UIdx] → V 3 → MatOp I J)
    {T : [UIdx] → MatOp I J} {A : Hy ℝ} (hA : Ev (0 ≤ A))
    (h : ∀ z : Hy (V 3), OMB b 1 1 (f z) (A / (1 + ‖z‖)^4))
    (hi : Ev (∀ j i, Integrable (fun z => (f z).get j i) ∧
      (∫ z, (f z).get j i) = T.get j i)) :
    OMB b 1 1 T A := by
  obtain ⟨C,c,d,e⟩ := uniform_rule b (fun z => bdNorm 1 1 (f z).run)
    (fun z => A / (1 + ‖z‖)^4) (hA.mono (by intros; positivity))
    (fun z => (RMB.iff.mp (h z)).2)
  have hm : Ev (∀ z, MMaps 1 1 (f z)) := ev_forall.mpr fun z => (h z).maps
  let g (z : V 3) : ℝ := ((1 + ‖z‖)^4)⁻¹
  have ig : Integrable g := by
    convert integrable_one_add_norm (μ := (volume : Measure (V 3))) (r := (4:ℕ)) _ using 1
    · ext z
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    · change (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < _
      norm_num
  suffices k : Ev (MBd 1 1 T (C * A * ∫ z, g z)) from ⟨_, k, by aprice [c]⟩
  filter_upwards [e,hi,hm] with _ e hi hm
  rw [← integral_const_mul]
  refine MBd.of_test (TestBd.of_integral (A := fun z => (f z).run)
    (fun j i => by simp only [MatOp.mat_run]; exact (hi j i).1)
    (ig.const_mul _) (.of_forall (fun z => ?_))
    (fun j i => by simp only [MatOp.mat_run]; exact (hi j i).2.symm))
  exact ((hm z).self.mono (by simpa only [div_eq_mul_inv, ← mul_assoc] using e z)).bd.test

namespace Frost

abbrev Mono := SOp Unit Unit
abbrev Sym := Page.space.Sym Unit Unit

theorem mono_op (f : S3 → Matrix Unit Unit ℂ) :
    smatrixOp f = sscalarOp (fun x => f x () ()) := by
  rw [sscalarOp_eq]
  congr 1
  ext x ⟨⟩ ⟨⟩
  simp [scalarMat]

def shard (a : Sym) (z : V 3) (x : S3) := kernelIFT (a x) z () ()

def wind (q : ℝ) (z ξ : V 3) := plusExp (-(q⁻¹ • z)) ξ

theorem wind_norm (q : ℝ) (z ξ : V 3) : ‖wind q z ξ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Fourier inversion for a symbol at phase points. -/
def Inverts (a : Sym) : Prop :=
  ∀ q x ξ, Integrable (fun z => wind q z ξ * shard a z x) ∧
    (∫ z, wind q z ξ * shard a z x) = a x (q⁻¹ • ξ) () ()

theorem inverts [HPeriod] [SnapAPI] {b : Budget} {A r : Hy ℝ} {a : Hy Sym}
    (h : Profile .space b A r 96 1 a) : Ev (Inverts a) := by
  refine ev_forall.mpr fun q => ev_forall.mpr fun x => ?_
  have f := h.fleet x
  have g := Fleet.ift (n := 88) f (by decide)
  filter_upwards [f.inversion (by decide) (by decide), g.integrable_plus (by decide)]
    with _ inv int ξ
  have key (z) : wind q z ξ = plusExp (q⁻¹ • ξ) (-z) := by
    simp only [wind, plusExp, neg_dotProduct, dotProduct_neg, smul_dotProduct,
      dotProduct_comm z ξ]
  simp only [key]
  have hf : Integrable (fun z => plusExp (q⁻¹ • ξ) (-z) • kernelIFT (a x) z) := by
    have k (z) : plusExp (q⁻¹ • ξ) (-z) = plusExp z (-(q⁻¹ • ξ)) := by
      rw [plusExp, plusExp, dotProduct_neg, dotProduct_neg, dotProduct_comm]
    simp only [k]
    exact int _
  let L := (Matrix.entryLinearMap ℂ ℂ () ()).toContinuousLinearMap
  exact ⟨L.integrable_comp hf, (L.integral_comp_comm hf).trans (congrArg L (inv _))⟩

abbrev Coat (L : Type) := MatOp L (S3.Freq × Unit)

section

variable [Period] {L : Type} (C : Coat L) (X : Mono) (a : Sym) (q : ℝ)
  (P : L → S3) (ξ : L → V 3)

def wet (z : V 3) (x : S3) := stepKernel .space q X x z () ()

def fog (z : V 3) : Coat L :=
  sscalarOp (wet X q z) ⊚ leftShift (S3.exp (-(q⁻¹ • z))) ⊚ C -
  (C ⊚ MatOp.diag (fun i => shard a z (P i))) ⊚ MatOp.diag (fun i => wind q z (ξ i))

omit [Period] in
def expected : MatOp L L :=
  MatOp.diag (fun i => a (P i) (q⁻¹ • ξ i) () ())

theorem thaw [KernelAPI] (hc : MMaps 1 1 C) (hx : RegularKernel .space X)
    (ha : Inverts a) (hq : 0 < q) (j i) :
    Integrable (fun z => (fog C X a q P ξ z).get j i) ∧
    (∫ z, (fog C X a q P ξ z).get j i) =
      (X ⊚ C - C ⊚ expected a q P ξ).get j i := by
  have key (z) : (fog C X a q P ξ z).get j i =
      smatrixOp (stepKernel .space q X · z)
        (leftShift (S3.exp (-(q⁻¹ • z))) (C.col i)) j -
        C.get j i * (wind q z (ξ i) * shard a z (P i)) := by
    rw [fog, MatOp.sub_get, MatOp.mul_get, MatOp.mul_diag_get, MatOp.mul_diag_get,
      mul_assoc, mul_comm _ (wind ..), mono_op, MatOp.mul_col]
    rfl
  simp only [key]
  obtain ⟨i₁,h₁⟩ := ha q (P i) (ξ i)
  have ci := hc.col i
  have i₂ := hx.integrable_step_apply ci hq j
  refine ⟨i₂.sub (i₁.const_mul _), ?_⟩
  rw [integral_sub i₂ (i₁.const_mul _), integral_const_mul, h₁,
    ← hx.step_apply ci hq j, MatOp.sub_get, expected, MatOp.mul_diag_get, MatOp.mul_get]

end

end Frost

/-- Multiplication on the sphere with pointwise bound. -/
theorem dye_cost [BaseAPI] {b : Budget} {f : Hy (S3 → ℂ)} {B : Hy ℝ}
    (I : Type) [Fintype I] (hc : Ev (Continuous f)) (hp : Ev (0 ≤ B))
    (h : ∀ x : Hy S3, ‖f x‖ ≲[b] B) : OMB b 1 1 (sscalarOp (I := I) f) B := by
  obtain ⟨C,c,-,e⟩ := uniform_rule b (fun x => ‖f x‖) (fun _ => B)
    (hp.mono (fun h _ => h)) h
  have h : Ev (MBd 1 1 (sscalarOp (I := I) f) (C * B)) := by
    filter_upwards [hc,e] with _ hc e
    exact mbd_sscalarOp hc.aestronglyMeasurable (.of_forall e)
  exact ⟨_, h, by aprice [c]⟩

theorem diag_unit_cost {I : Hy Type} {b : Budget} {d : [UIdx] → Arr I}
    (h : Ev (∀ i, ‖d i‖ ≤ 1)) :
    OMB b 1 1 (MatOp.diag d) 1 :=
  .of_mbd (h.mono fun h => .diag zero_le_one fun i => by
    simpa only [Wt.one_apply,one_mul] using h i)

namespace Frost

structure Lining (b : Budget) {L : Hy Type} (C : [UIdx] → Coat L) (P : [UIdx] → L → S3)
    (ξ : [UIdx] → L → V 3) (w : Hy ℝ) : Prop where
  cost : OMB b 1 1 C 1
  shift (v : Hy (V 3)) :
    OMB b 1 1 (leftShift (S3.exp v) ⊚ C - C ⊚ MatOp.diag (fun i => plusExp v (ξ i))) (‖v‖ / w)
  scalar (f : Hy (S3 → ℂ)) {B : Hy ℝ} (hp : Ev (0 ≤ B))
      (h : Ev (∀ x y, ‖f x - f y‖ ≤ B * dist x y)) :
    OMB b 1 1 (sscalarOp f ⊚ C - C ⊚ MatOp.diag (fun i => f (P i))) (B * w)

section
variable {b : Budget} {L : Hy Type} {C : [UIdx] → Coat L}
  {P : [UIdx] → L → S3} {ξ : [UIdx] → L → V 3} {w : Hy ℝ}

theorem Lining.lip (hc : Lining b C P ξ w) {f : Hy (S3 → ℂ)} {B : Hy ℝ}
    (hp : Ev (0 ≤ B)) (h : ∀ x y : Hy S3, ‖f x - f y‖ ≲[b] B * dist x y) :
    OMB b 1 1 (sscalarOp f ⊚ C - C ⊚ MatOp.diag (fun i => f (P i))) (B * w) := by
  obtain ⟨D,d,d₀,e⟩ := uniform_rule b (fun x : S3 × S3 => ‖f x.1 - f x.2‖)
    (fun x => B * dist x.1 x.2) (hp.mono (by intros; positivity)) (fun x => h _ _)
  exact (hc.scalar f (filter_all _ => mul_nonneg (¡d₀).le ¡hp)
    (e.mono fun e x y => by rw [mul_assoc]; exact e (x,y))).trans (by aprice [d])

variable [HPeriod] [SnapAPI] [BaseAPI] [KernelAPI] [TranslateAPI]
variable {X : Hy Mono} {a : Hy Sym} {q A r : Hy ℝ}
variable (hc : Lining b C P ξ w) (hw : Ev (0 < w)) (hs : SnapRange b q r) (hA : Ev (0 ≤ A))
  (hx : Snap .space b A q r 96 1 X a)

include hc hw hs hA hx

theorem fog_cost (z : Hy (V 3)) :
    OMB b 1 1 (fog C X a q P ξ z) (A * ((q*w)⁻¹ + r*w) / (1 + ‖z‖)^4) := by
  have k := Profile.ift (n := 5) (hx.profile.lower (by decide)) hs.hr
  have sc : Ev (Continuous (shard a z)) :=
    k.cont.mono fun h =>
      (h.comp (continuous_id.prodMk continuous_const)).matrix_elem () ()
  have wc : Ev (Continuous (wet X q z)) :=
    hx.swift.reg.mono fun h => (h.stepKernel_continuous q z).matrix_elem () ()
  -- Replacing the kernel
  have replace_kernel :
      OMB b 1 1 ((sscalarOp (wet X q z) : Mono) - sscalarOp (shard a z))
        (A * (r/q) / (1 + ‖z‖)^4) := by
    simp only [← map_sub]
    refine dye_cost _ (filter_all _ => (¡wc).sub ¡sc) ?_ (fun x => ?_)
    · filter_upwards [hA, hs.rpos, hs.ppos] with _ ha hr hq; positivity
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
      (Snap.step (n := 4) (hx.lower hs.hp (by decide)) hs x z)
    exact Matrix.norm_entry_le_entrywise_sup_norm (i := ()) (j := ())
      (stepKernel .space q X x z - kernelIFT (a x) z)
  have sv :
      OMB b 1 1 (sscalarOp (I := Unit) (shard a z)) (A / (1 + ‖z‖)^5) := by
    refine dye_cost _ sc (hA.mono (by intros; positivity)) (fun x => ?_)
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) ((k.fleet x).val z)
    exact Matrix.norm_entry_le_entrywise_sup_norm (i := ()) (j := ())
      (kernelIFT (a x) z)
  -- Multiplier freezing
  have sl :
      OMB b 1 1 (sscalarOp (shard a z) ⊚ C - C ⊚ MatOp.diag (fun i => shard a z (P i)))
        (A * r / (1 + ‖z‖)^5 * w) := by
    refine hc.lip ?_ (fun x y => ?_)
    · filter_upwards [hA, hs.rpos] with _ ha hr; positivity
    rw [show (fun [UIdx] => A * r / (1 + ‖z‖)^5 * dist x y) =
      (fun [UIdx] => A * r * dist x y / (1 + ‖z‖)^5) by funext; ring]
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) ((k.lip x y).val z)
    exact Matrix.norm_entry_le_entrywise_sup_norm (i := ()) (j := ())
      (kernelIFT (a x) z - kernelIFT (a y) z)
  have wn : OMB b 1 1 (MatOp.diag (fun i => wind q z (ξ i))) 1 :=
    diag_unit_cost (.of_forall (fun _ => (wind_norm ..).le))
  have sh : OMB b 1 1 (leftShift (I := Unit) (S3.exp (-(q⁻¹ • z)))) 1 :=
    .of_mbd (.of_forall (mbd_leftShift_one _))
  refine RMB.congr (RMB.add
    ((replace_kernel.mul (sh.mul hc.cost)).trans ?a)
    (RMB.add ((sv.mul (hc.shift (-(q⁻¹ • z)))).trans ?b) ((sl.mul wn).trans ?c))) (.of_forall ?_)
  case a => aprice [hs.ppos,hs.rpos,hs.hrp,hw]
  case b =>
    simp only [norm_neg,norm_smul,Real.norm_eq_abs]
    aprice [hs.ppos,hs.rpos,hw]
  case c => aprice [hs.ppos,hs.rpos,hw]
  · intro
    rw [MatOp.sub_mul, MatOp.mul_sub, MatOp.sub_mul, MatOp.mul_assoc_diag]
    unfold fog wind
    abel

/-- Scalar freezing estimate. -/
theorem scalar_est :
    OMB b 1 1 (X ⊚ C - C ⊚ expected a q P ξ) (A * ((q*w)⁻¹ + r*w)) := by
  refine snow (fog C X a q P ξ) ?_ (fog_cost hc hw hs hA hx) ?_
  · filter_upwards [hA,hw,hs.rpos,hs.ppos] with _ ha hw hr hq; positivity
  filter_upwards [hc.cost.maps, hx.swift.reg, inverts hx.profile, hs.ppos] with _ hc hx ha hq
  exact thaw _ _ _ _ _ _ hc hx ha hq

end
end Frost

/-! ## Entry calculus for a rake -/

variable {I J : Type}

section
variable (r : Rake) (t : ℝ) (sg : I → Sense)

theorem entry_on_coat [Fintype I] [BaseAPI] {p} (h : r.Tight p)
    {K : Type} (X : MatOp (S3.Freq × I) (K × J)) (j i) :
    (X ⊚ (r.readFiber t sg)†).entry j i = X.entry j i ⊚ (r.read t (sg i))† := by
  rw [(h.readFiber_rowFin t sg).dag.entry_mul, Finset.sum_eq_single i]
  · rw [MatOp.entry_dag, Rake.readFiber_entry, ite_eq_left rfl]
  · intro k _ hn
    rw [MatOp.entry_dag, Rake.readFiber_entry, ite_eq_right (Ne.symm hn), MatOp.dag_zero, MatOp.mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem entry_under_coat [Fintype I]
    {K : Type} (X : MatOp (K × J) (Fin r.n × I)) (i j) :
    ((r.readFiber t sg)† ⊚ X).entry i j = (r.read t (sg i))† ⊚ X.entry i j := by
  rw [(Rake.finite_rowFin _).entry_mul, Finset.sum_eq_single i]
  · rw [MatOp.entry_dag, Rake.readFiber_entry, ite_eq_left rfl]
  · intro k _ hn
    rw [MatOp.entry_dag, Rake.readFiber_entry, ite_eq_right hn, MatOp.dag_zero, MatOp.zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

variable (tg : J → Sense) (q : ℝ) (a : Page.space.Sym I J)

def Respects : Prop := ∀ x ξ j i, a x ξ j i ≠ 0 → tg j = sg i

variable {sg tg a}

theorem Respects.dag (h : Respects sg tg a) :
    Respects tg sg (fun x ξ => (a x ξ)ᴴ) := by
  intro x ξ i j hne
  exact (h x ξ j i (fun e => hne (by beta_reduce; rw [Matrix.conjTranspose_apply,e,star_zero]))).symm

variable (sg a) in
theorem entry_display (j i) :
    (r.display t sg q a).entry j i =
      MatOp.diag (fun k => a (r.pos t (sg i) k) (q⁻¹ • r.freq t (sg i) k) j i) := by
  refine MatOp.ext fun j' i' => ?_
  rw [MatOp.entry_get,Rake.display_get,MatOp.diag_get]
  by_cases e : j' = i' <;> simp [e]

theorem dag_display (h : Respects sg tg a) :
    (r.display t sg q a)† = r.display t tg q (fun x ξ => (a x ξ)ᴴ) := by
  refine MatOp.ext fun ⟨k,i⟩ ⟨k',j⟩ => ?_
  simp only [MatOp.dag_get, Rake.display_get, Matrix.conjTranspose_apply]
  by_cases hk : k = k'
  · subst k'
    rw [ite_eq_left rfl,ite_eq_left rfl]
    by_cases e : tg j = sg i
    · rw [e]; rfl
    have z (x ξ) : a x ξ j i = 0 := by_contra fun hn => e (h x ξ j i hn)
    rw [z,z]
    rfl
  · rw [ite_eq_right hk,ite_eq_right (Ne.symm hk),map_zero]

theorem read_display_entry (h : Respects sg tg a) [Fintype J] (j i) :
    ((r.readFiber t tg)† ⊚ r.display t sg q a).entry j i =
    (r.read t (sg i))† ⊚ (r.display t sg q a).entry j i := by
  rw [entry_under_coat]
  by_cases e : tg j = sg i
  · rw [e]
  have z (x ξ) : a x ξ j i = 0 := by_contra fun hn => e (h x ξ j i hn)
  have u : (r.display t sg q a).entry j i = 0 := MatOp.ext fun _ _ => by
    simp [MatOp.entry_get,Rake.display_get,z,MatOp.zero_get]
  rw [u,MatOp.mul_zero,MatOp.mul_zero]

theorem error_display_entry (h : Respects sg tg a)
    [Fintype I] [Fintype J] [BaseAPI] {p} (hr : r.Tight p) (X : SOp I J) (j i) :
    let C := (r.readFiber t (fun _ : Unit => sg i))†
    (X ⊚ (r.readFiber t sg)† - (r.readFiber t tg)† ⊚ r.display t sg q a).entry j i =
    (X.cell j i ⊚ C - C ⊚ Frost.expected (fun x ξ => .of fun _ _ => a x ξ j i)
      q (fun k => r.pos t (sg i) k.1) (fun k => r.freq t (sg i) k.1)).entry () () := by
  dsimp only
  rw [MatOp.entry_sub, MatOp.entry_sub, entry_on_coat r t _ hr, entry_on_coat r t _ hr,
    read_display_entry r t q h, entry_under_coat, Frost.expected, MatOp.entry_diag,
    unit_apply, ite_eq_left rfl, one_smul, entry_display]
  rfl

end

/-! ## Freeze -/

section

variable [Request] [Design] [Scene] [RakeData] [RakeBasic]
  [WGeo.Yard] [Action.Kit] [RakeDynamics]
variable {p R tc t : Hy ℝ}

theorem rakeLining (hp : RakeScale p R) (ht : Ev (|t - tc| ≤ 0.003 * R)) (s : Hy Sense) :
    let r : Hy Rake := rake p R tc
    Frost.Lining faint (r.readFiber t (fun _ : Unit => s))†
      (fun k => r.pos t s k.1) (fun k => r.freq t s k.1) (rakeWidth p R) where
  cost := .of_mbd ((RakeBasic.structured hp tc).mono fun h =>
    (h.toTight.readFiber_mbd ..).dag_one)
  shift := (RakeDynamics.profile hp ht (fun _ : Unit => s)).left
  scalar := (RakeDynamics.profile hp ht (fun _ : Unit => s)).scalar

variable [Fintype I] [Fintype J] [SnapAPI] [KernelAPI] [BaseAPI] [TranslateAPI]

theorem freeze_coat (hp : RakeScale p R) (ht : Ev (|t - tc| ≤ 0.003 * R))
    {A q r : Hy ℝ} (hA : Ev (0 ≤ A)) (hs : SnapRange faint q r)
    {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
    (hx : Snap .space faint A q r 96 1 X a)
    {sg : Hy (I → Sense)} {tg : Hy (J → Sense)} (ha : Ev (Respects sg tg a)) :
    let w : Hy ℝ := rakeWidth p R
    let b : Hy Rake := rake p R tc
    OMB faint 1 1 (X ⊚ (b.readFiber t sg)† - (b.readFiber t tg)† ⊚ b.display t sg q a)
      (A * ((q * w)⁻¹ + r * w)) := by
  refine RMB.of_entry (w := 1) (z := 1) fun j i => ?_
  have g := Frost.scalar_est (rakeLining hp ht (sg i))
    (filter_all _ => rakeWidth_pos ¡(hp.p_pos) ¡(hp.R_pos)) hs hA
    ((Snap.cell_iff (by decide)).mp hx j i)
  refine RMB.congr (RMB.entry g () ()) ?_
  filter_upwards [ha,RakeBasic.structured hp tc] with _ ha hr
  exact (error_display_entry _ _ _ ha hr.toTight X j i).symm

theorem provideFreeze : FreezeAPI where
  snap hp ht _ _ _ _ _ hA hq hr hrq hx sg tg ha := by
    have hs := SnapRange.mk hq hr hrq
    refine ⟨?_, freeze_coat hp ht hA hs (hx.lower hq (by decide)) ha⟩
    refine RMB.congr (freeze_coat hp ht hA hs (hx.dag hs) (ha.mono Respects.dag)).dag_one ?_
    filter_upwards [ha] with _ ha
    rw [← dag_display _ _ _ ha, MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul]
    simp only [MatOp.dag_dag]

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Printing.provideFreeze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
