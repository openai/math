module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic.Flights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Song
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.LeafAction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Range

/-!
# Activity tests on optical potentials

We aim to test finite-dimensional constraints involving certain
potential derivatives on flights. This file isolates the slots,
computes mixed responses to kicks, and proves the resulting dimension
criterion (`Place.Tested`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase Program
open Code Bichar Geometry Cal Stab Kick Filter Topology Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

/-!
## Rows in the potential tests

A small table of derivatives. Shapes are contiguous strips of pure
second-coordinate derivatives, then a strip after one derivative
in the first coordinate. Optionally include the pure second
derivative in that first coordinate too.
-/

section

open Leaf Taylor

def ex : U := (1,0)
def ey : U := (0,1)

structure Shape where
  pure : ℕ
  mixed : ℕ
  xx : Bool

namespace Shape
variable (s : Shape)

def Fits := s.pure ≤ 5 ∧ s.mixed ≤ 4

abbrev Slot := Fin s.pure ⊕ Fin s.mixed ⊕ Fin s.xx.toNat
abbrev Row := s.Slot → ℝ

lemma finrank : Module.finrank ℝ s.Row = s.pure + s.mixed + s.xx.toNat := by
  simp [Row, Slot, add_assoc]

def degree : s.Slot → ℕ
  | .inl i => i
  | .inr (.inl i) => i + 1
  | .inr (.inr _) => 2

lemma Fits.degree {s} (h : Fits s) (i : s.Slot) : s.degree i ≤ 4 := by
  have ⟨_, _⟩ := h
  rcases i with _ | (_|_) <;> simp [Shape.degree] <;> omega

def dirs : (i : s.Slot) → Fin (s.degree i) → U
  | .inl _ => fun _ => ey
  | .inr (.inl _) => Fin.snoc (fun _ => ey) ex
  | .inr (.inr _) => fun _ => ex

def table (f : U → ℝ) (x : U) : s.Row :=
  fun i => iteratedFDeriv ℝ (s.degree i) f x (s.dirs i)

section
variable {s} {f g : U → ℝ} {x : U}

lemma table_congr (h : f =ᶠ[𝓝 x] g) : s.table f x = s.table g x := by
  ext i; rw [table, table, (h.iteratedFDeriv ℝ _).self_of_nhds]

lemma Fits.order (hs : s.Fits) (hf : ContDiffAt ℝ 4 f x) (i : s.Slot) :
    ContDiffAt ℝ (s.degree i) f x :=
  hf.of_le (by exact_mod_cast hs.degree i)

lemma Fits.sub (hs : s.Fits) (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x) :
    s.table (f - g) x = s.table f x - s.table g x := by
  ext i
  rw [table, iteratedFDeriv_sub_apply (hs.order hf i) (hs.order hg i)]
  rfl

lemma Fits.add (hs : s.Fits) (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x) :
    s.table (f + g) x = s.table f x + s.table g x := by
  ext i
  rw [table, iteratedFDeriv_add_apply (hs.order hf i) (hs.order hg i)]
  rfl

lemma Fits.smul (hs : s.Fits) (hf : ContDiffAt ℝ 4 f x) (c : ℝ) :
    s.table (c • f) x = c • s.table f x := by
  ext i
  rw [table, iteratedFDeriv_const_smul_apply (hs.order hf i)]
  rfl

end

end Shape
open scoped ContDiff

lemma cd_iterated_param {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {x : E} {g : E → F} {m n : ℕ∞ω} {i : ℕ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, g x)) (hg : ContDiffAt ℝ m g x)
    (hmn : m + i ≤ n) (v : Fin i → F) :
    ContDiffAt ℝ m (fun y => iteratedFDeriv ℝ i (f y) (g y) v) x := by
  induction i generalizing G n with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact (hf.of_le (by simpa using hmn)).comp x (contDiffAt_id.prodMk hg)
  | succ i ih =>
    have cd : ContDiffAt ℝ (m+i)
        (Function.uncurry fun y => fderiv ℝ (f y)) (x, g x) :=
      ContDiffAt.fderiv (f := fun p => f p.1)
        (hf.comp ((x, g x), g x) (f := fun p => (p.1.1, p.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
        contDiffAt_snd (by simpa [add_assoc] using hmn)
    simp only [iteratedFDeriv_succ_apply_right]
    exact (ih cd le_rfl _).clm_apply contDiffAt_const

def Stamp.row (σ : Stamp) (u : Arena) (s : Shape) (v : u.panel.Space) (p : Y) : s.Row :=
  s.table (slice (σ.height u v) p) p.2.2

lemma Shape.table_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Shape} {F : E → Y → ℝ} {v : E} {p : Y}
    (hf : ContDiffAt ℝ 10 (Function.uncurry F) (v,p)) (hs : s.Fits) :
    ContDiffAt ℝ 3 (fun z => s.table (slice (F z.1) z.2) z.2.2.2) (v,p) := by
  apply contDiffAt_pi.mpr
  intro i
  refine cd_iterated_param (f := fun z => slice (F z.1) z.2) (n := 10) ?_
    contDiffAt_snd.snd.snd ?_ (s.dirs i)
  · exact hf.comp ((v,p),p.2.2) (f := fun z => (z.1.1, z.1.2.1, z.1.2.2.1, z.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
        (contDiffAt_fst.snd.snd.fst.prodMk contDiffAt_snd)))
  · have hd := hs.degree i
    exact_mod_cast show 3 + s.degree i ≤ 10 by omega

namespace Place.Print
open scoped Hall
variable [Hall] {u : Arena} {a : Place u} {s : Shape} {σ : Stamp} {b : End}
  {x : Generic.Shot} {p : Patch}

lemma cd_row [Leaf.Basic] (h : a.Print b x p σ) (hs : s.Fits) :
    ContDiffAt ℝ 3 (Function.uncurry (σ.row u s)) (a.e, a.seed b x p) := by
  exact Shape.table_cd (F := σ.height u) h.cd hs

lemma base_row (h : a.Print b x p σ) (s : Shape) :
    σ.row u s a.e (a.seed b x p) =
      s.table (p.leaf (a.book b x.node)) (a.root b x p) :=
  Shape.table_congr h.leaf

lemma quiet_row [Activity] [MarkAPI] (h : a.Print b x p σ) (s : Shape)
    {c y} (hg : a.Guards c y b x) :
    ∀ᶠ v in a.silence c y, σ.row u s v (a.seed b x p) = σ.row u s a.e (a.seed b x p) :=
  (h.quiet hg).mono fun _ he => Shape.table_congr he
end Place.Print

namespace Shape
variable (s : Shape)

/-! ## Differential symbols -/

def word : (i : s.Slot) → Fin (s.degree i) → Fin 2
  | .inl _ => fun _ => 1
  | .inr (.inl _) => Fin.snoc (fun _ => 1) 0
  | .inr (.inr _) => fun _ => 0

def index (i : s.Slot) : Multiset (Fin 2) :=
  ↑(List.ofFn (s.word i))

lemma index_card (i : s.Slot) : (s.index i).card = s.degree i := by simp [index]

lemma index_x (i : s.Slot) :
    (s.index i).count 0 = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2)) i := by
  rcases i with i| (i|i)
  · simp [index, word, List.ofFn_const]
  · simp only [index, word, Sum.elim_inr, Sum.elim_inl, degree]
    rw [List.ofFn_succ']
    simp [List.ofFn_const, List.count_replicate]
  · simp [index, word, degree]

lemma index_injective : Function.Injective s.index := by
  intro i j e
  have hc := congrArg Multiset.card e
  have hx := congrArg (Multiset.count 0) e
  rw [index_card, index_card] at hc
  rw [index_x, index_x] at hx
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> simp at hx ⊢
  · exact Fin.ext hc
  · exact Fin.ext (Nat.succ.inj hc)
  · have : s.xx.toNat ≤ 1 := by cases s.xx <;> decide
    exact Fin.ext (by omega)

def axes : V 2 →L[ℝ] U :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

lemma axes_x : axes (Pi.single 0 1) = ex := by
  ext <;> simp [axes, ex]
lemma axes_y : axes (Pi.single 1 1) = ey := by
  ext <;> simp [axes, ey]

lemma axes_word (i : s.Slot) :
    (fun k => axes (Pi.single (s.word i k) 1)) = s.dirs i := by
  rcases i with i|(i|i) <;> simp [word, dirs, degree, axes_x, axes_y]
  ext1 k
  cases k using Fin.lastCases <;> simp [axes_x, axes_y]

def shift (x : U) (v : V 2) := x + axes v

@[simp] lemma shift_zero (x : U) : shift x 0 = x := by simp [shift]

lemma shift_cd (x : U) {m} : ContDiff ℝ m (shift x) :=
  contDiff_const.add axes.contDiff

lemma Fits.coeff {s} (hs : Fits s) {f : U → ℝ} {x}
    (hf : ContDiffAt ℝ 4 f x) (i : s.Slot) :
    coeff (f ∘ shift x) (s.index i) = s.table f x i := by
  have h := hs.order hf i
  have hc := ContDiffAt.comp (n := s.degree i) (g := f) 0
    (by simpa) (shift_cd x).contDiffAt
  rw [index, coeff_coe (by simpa), pds_ofFn hc]
  rw [show f ∘ shift x = fun z => (fun y => f (x + y)) (axes z) from rfl,
    iteratedFDeriv_comp_clm (f := fun y => f (x + y)) axes]
  · simp [iteratedFDeriv_comp_add_left, axes_word, table]
  · exact ContDiffAt.comp (g := f) (f := fun y => x+y) (axes 0) (by simpa)
      (contDiffAt_const.add contDiffAt_id)

abbrev Dual := s.Row →L[ℝ] ℝ
def indices := Finset.univ.image s.index
def number : s.Slot ≃ s.indices :=
  Equiv.ofBijective (fun i => ⟨s.index i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ e => s.index_injective (congrArg Subtype.val e), by
      rintro ⟨j, hj⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i, rfl⟩⟩

namespace Dual
variable {s} (q : s.Dual)

def weights (i : s.indices) := q (Pi.single (s.number.symm i) 1)

lemma apply (v : s.Row) :
    q v = ∑ i : s.Slot, q.weights (s.number i) * v i := by
  conv_lhs => rw [show v = ∑ i, Pi.single i (v i) by ext; simp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weights, Equiv.symm_apply_apply,
    show Pi.single i (v i) = v i • (Pi.single i 1 : s.Row) by rw [← Pi.single_smul]; simp,
    map_smul, smul_eq_mul, mul_comm]

lemma table (hs : s.Fits) {f : U → ℝ} {x} (hf : ContDiffAt ℝ 4 f x) :
    q (s.table f x) = jetTest s.indices q.weights (f ∘ shift x) := by
  rw [q.apply, jetTest]
  refine Fintype.sum_equiv s.number _ _ fun i => ?_
  rw [← hs.coeff hf]
  rfl

def supp : Finset s.indices :=
  Finset.univ.filter (fun i => q.weights i ≠ 0)

def order := q.supp.sup (fun i => i.val.card)

lemma order_bound (hs : s.Fits) (i : s.indices) (ne : q.weights i ≠ 0) :
    i.val.card ≤ q.order ∧ i.val.card ≤ 4 := by
  refine ⟨Finset.le_sup (s := q.supp) (f := fun i => i.val.card) (by simpa [supp]), ?_⟩
  obtain ⟨j, rfl⟩ := s.number.surjective i
  exact (s.index_card j).le.trans (hs.degree j)

/-- Leading symbol. -/
def symbol : V 2 → ℝ := jetSym s.indices q.weights q.order

lemma symbol_smul (x : V 2) (c : ℝ) :
    q.symbol (c • x) = c ^ q.order * q.symbol x := by
  simp only [symbol, jetSym, powMon_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [‹i.val.card = q.order›, mul_left_comm]
  · rw [mul_zero]

lemma ext {x : V 2} (h : ∀ᶠ y in 𝓝 x, q.symbol y = 0) : q = 0 := by
  have w (i : s.indices) : q.weights i = 0 := by
    by_contra ne
    have hi : i ∈ q.supp := by simpa [supp]
    obtain ⟨j, hj, e⟩ := q.supp.exists_mem_eq_sup ⟨i, hi⟩ (fun i => i.val.card)
    exact (Finset.mem_filter.mp hj).2 (jetSym_ext h j e.symm)
  ext v
  simp [q.apply v, w]

end Dual
end Shape

end

/-!
## Probe signals on a potential table
-/

section

open Ultra Leaf
namespace Shape
variable {s : Shape}

lemma Fits.coef [UIdx] {f : Cu (U → ℝ)} {x : U} (hs : s.Fits)
    (hf : OnCube duo (ContDiffAt ℝ 4 f x)) :
    s.table (coef duo f) x = coef duo (s.table f x) := by
  ext i
  have hi : OnCube duo (ContDiffAt ℝ (s.degree i) f x) :=
    fun _ ht => hs.order (hf ht) _
  rw [table, iterated_coef hi, coef_apply]
  exact (coef_map duo (ContinuousMultilinearMap.apply ℝ _ ℝ (s.dirs i))
    (iteratedFDeriv ℝ (s.degree i) f x)).symm

namespace Dual
variable (q : s.Dual) {x : U}

lemma dim (hs : s.Fits) {f : Hy (U → ℝ)} (h : JSmall 4 f x) :
    Dim (q (s.table f x)) := by
  simp only [q.apply (s.table _ _)]
  refine Dim.sum _ _ fun i _ => ?_
  have h0 : Close (iteratedFDeriv ℝ (s.degree i) f x) 0 :=
    close_zero.mpr ((h.iter (hs.degree i)).2 trivial)
  have c := Close.app_right (.const (ContinuousMultilinearMap.apply ℝ _ ℝ (s.dirs i))) h0
  simp only [map_zero] at c
  simp only [mul_comm (q.weights _)]
  exact (Dim.zero.close c).mul (.const _)

lemma dim_iff (hs : s.Fits) {f : HC (U → ℝ)} {T : Hy (U → ℝ)}
    (hf : Ev (OnCube duo (ContDiffAt ℝ 4 f x))) (h : PairJet 4 f x T) :
    Dim (coef duo (q (s.table f x))) ↔ Dim (q (s.table T x)) := by
  have d : Dim (coef duo (q (s.table f x)) - q (s.table T x)) := by
    apply (q.dim hs h.error).congr
    filter_upwards [hf, h.error.cd] with _ hf he
    rw [show ({0,1} : Finset ℕ) = duo from rfl] at he ⊢
    have hc : ContDiffAt ℝ 4 (coef duo f) x := coef_cd (m := 4) hf
    have ht : ContDiffAt ℝ 4 T x := by simpa using hc.sub he
    rw [hs.sub hc ht, hs.coef hf, coef_map, map_sub]
  exact ⟨fun hd => by simpa using hd.sub d, fun hd => by simpa using d.add hd⟩

private lemma real_ne (c : ℂ) (hr : c.re ≠ 0) (hi : c.im ≠ 0) (n : ℕ) :
    (Complex.I ^ n * c).re ≠ 0 ∧ (Complex.I ^ n * c).im ≠ 0 := by
  induction n with
  | zero => simp [hr, hi]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    simpa only [Complex.I_mul_re, Complex.I_mul_im, ne_eq, neg_eq_zero] using ih.symm

def pulse (l : Spark Phase) (r : ℕ) (o : U → Phase) : Hy (U → ℝ) :=
  fun u => l.drive r 0 0 (0, o u)

lemma pulse_eq (l : Spark Phase) (r : ℕ) (o : U → Phase) [UIdx] (u : U) :
    pulse l r o u = (oscillate K (fun u => l.phase (0, o u))
      (fun u => l.amp 0 0 (0, o u)) u).re := by
  simp [pulse, Spark.drive, oscillate, resize]

variable {l : Spark Phase} {r : ℕ} {o : U → Phase} {B : M2}

lemma pulse_cd (hl : l.Glow 4 r (o x) B) (ho : ContDiffAt ℝ 4 o x) :
    Ev (ContDiffAt ℝ 4 (pulse l r o) x) := by
  filter_upwards [(hl.jet 0 0).cd] with _ h
  rw [funext (pulse_eq l r o)]
  have cd : ContDiffAt ℝ 4 (fun u => ((0:ℝ), o u)) x := contDiffAt_const.prodMk ho
  exact Complex.reCLM.contDiff.comp_contDiffAt x
    (((contDiffAt_const (c := Complex.I * K)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffAt x
        (hl.cd.comp x (f := fun u => (0, o u)) cd))).cexp.mul
      (h.comp x (f := fun u => (0, o u)) cd))

lemma pulse_dim (hs : s.Fits) (hl : l.Glow 4 r (o x) B) (ho : ContDiffAt ℝ 4 o x)
    (hd : Dim (q (s.table (- (√K)⁻¹ • pulse l r o) x))) :
    Limit (q (s.table (pulse l r o) x)) 0 := by
  have h0 : Limit (√K * q (s.table (- (√K)⁻¹ • pulse l r o) x)) 0 :=
    Limit.of_zero ((abs_same _).1.trans_strict hd)
  have h := h0.neg
  rw [neg_zero] at h
  apply h.congr
  filter_upwards [huge_K.pos, pulse_cd hl ho] with _ hp hc
  rw [hs.smul hc, map_smul, smul_eq_mul, neg_mul, mul_neg, neg_neg, mul_inv_cancel_left₀]
  exact (Real.sqrt_pos.mpr hp).ne'

lemma symbol_zero (hs : s.Fits) (hl : l.Glow 4 r (o x) B) (ho : ContDiffAt ℝ 4 o x)
    (hd : Dim (q (s.table (- (√K)⁻¹ • pulse l r o) x))) :
    q.symbol (fun i => fderiv ℝ l.phase (0, o x)
      (0, fderiv ℝ o x (axes (Pi.single i 1)))) = 0 := by
  have hk : Limit K⁻¹ 0 :=
    tendsto_inv_atTop_zero.comp (show Tendsto @K uf atTop from
      tendsto_atTop.2 fun b => (huge_K b (.const b)).mono fun hb => hb.le)
  have h0 := (hk.pow q.order).mul (q.pulse_dim hs hl ho hd)
  rw [mul_zero] at h0
  let f (z : V 2) := ((0:ℝ), o (shift x z))
  have f0 : f 0 = (0, o x) := by simp [f]
  let φ := l.phase ∘ f
  let a : Hy (V 2 → ℂ) := l.amp 0 0 ∘ f
  have cd : ContDiffAt ℝ 4 f 0 := contDiffAt_const.prodMk
    (ContDiffAt.comp 0 (g := o) (by simpa) (shift_cd x).contDiffAt)
  have jf : JetAt .base 4 1 f 0 := ⟨.of_forall cd, .const _⟩
  have jφ : JetAt .base 4 1 φ 0 :=
    ⟨.of_forall (ContDiffAt.comp 0 (by simpa [f0] using hl.cd) cd), .const _⟩
  have ja : JetAt .base 4 1 a 0 :=
    jf.comp_left (by rw [f0]; exact hl.jet 0 0) (.const _)
  apply (mul_eq_zero.mp _).resolve_right (real_ne l.c hl.re hl.im q.order).1
  refine Limit.unique (limit_jetTest _ _ _ (q.order_bound hs) (huge_K.pos.mono fun h => h.ne')
    hk jφ ja (.of_forall (by simp [φ, f0, hl.zero])) ?_ ?_) ?_
  · intro i
    have do' := (ho.differentiableAt (by decide)).hasFDerivAt
    have dl := (hl.cd.differentiableAt (by decide)).hasFDerivAt
    have dx : HasFDerivAt (shift x) axes 0 := axes.hasFDerivAt.const_add x
    have df : HasFDerivAt f ((0 : V 2 →L[ℝ] ℝ).prod ((fderiv ℝ o x).comp axes)) 0 :=
      (hasFDerivAt_const _ _).prodMk (HasFDerivAt.comp 0 (by simpa) dx)
    have dφ := HasFDerivAt.comp 0 (g := l.phase) (g' := fderiv ℝ l.phase (0, o x))
      (by rwa [f0]) df
    simp only [pd, φ, dφ.fderiv]
    exact Limit.const _
  · simpa [a, f0] using hl.value 0 0
  · apply h0.congr
    filter_upwards [pulse_cd hl ho] with _ hc
    rw [q.table hs hc, funext (pulse_eq l r o)]
    rfl

end Dual

def pull (D : U →L[ℝ] V 3) : V 3 →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap
  { toFun := fun p i => p ⬝ᵥ D (axes (Pi.single i 1))
    map_add' := by intros; ext; exact add_dotProduct ..
    map_smul' := by intros; ext; exact smul_dotProduct .. }

lemma pull_surjective {D : U →L[ℝ] V 3} (hd : Function.Injective D) :
    Function.Surjective (pull D) := by
  intro v
  let F := (D.comp axes).toLinearMap
  have hf : Function.Injective F := by
    refine hd.comp (f := axes) ?_
    intro v w e
    ext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  obtain ⟨q, e⟩ := LinearMap.dualMap_surjective_of_injective hf (dotProductBilin ℝ ℝ v)
  let p (j) := q (Pi.single j 1)
  have eq (w) : p ⬝ᵥ w = q w := by
    conv_rhs => rw [show w = ∑ j, Pi.single j (w j) by ext; simp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show Pi.single j (w j) = w j • (Pi.single j 1 : V 3) by rw [← Pi.single_smul]; simp,
      map_smul, mul_comm]
    rfl
  refine ⟨p, funext fun i => ?_⟩
  change p ⬝ᵥ F (Pi.single i 1) = v i
  rw [eq, show q (F _) = v ⬝ᵥ Pi.single i 1 from DFunLike.congr_fun e _]
  simp

/-- The spatial-derivative map used to sweep the symbol arguments. -/
def spread (p : Passage) (o : U → Phase) (x : U) : U →L[ℝ] V 3 :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((phaseD (ray p.g) p.A p.z p.t).comp (fderiv ℝ o x))

def echo (S : Hy (ℝ × Phase → ℝ)) (o : U → Phase) : Hy (U → ℝ) :=
  - (√K)⁻¹ • (fun u => S (0, o u))

lemma Dual.blank {p : Passage} {α : Type*} {g : Target α} {C : Set (V 3)}
    {o : U → Phase} {x : U}
    (q : s.Dual) (hs : s.Fits) (hc : (interior C).Nonempty)
    (hp : Sliced (p.g p.event)) (hh : p.hit.2 ≠ 0)
    (ho : ContDiffAt ℝ 4 o x) (hz : p.z = o x)
    (hi : Function.Injective (spread p o x))
    (volley : Volley p g (p.normalize '' C))
    (read : ∀ v y S, g.ok v → Strike p g.r (g.g v) (g.m v) y S →
      (g.small v ↔ Dim (q (s.table (echo S o) x)))) : q = 0 := by
  have v := volley (fun v y hv h => (read _ _ _ hv h).mpr (by
    apply q.dim hs
    change JSmall 4 (- (√K)⁻¹ • (0 : U → ℝ)) x
    simp only [smul_zero]
    exact JAt.zero))
  have pick {S : Set (V 3)} (h : (interior S).Nonempty) : ∃ d ∈ interior S, d ≠ 0 := by
    obtain ⟨d, hd⟩ := h
    by_cases e : d = 0
    · subst d
      exact ((eventually_nhdsWithin_of_eventually_nhds
        (isOpen_interior.eventually_mem hd)).and (eventually_mem_nhdsWithin
          (s := {0}ᶜ))).exists
    · exact ⟨d, hd, e⟩
  obtain ⟨d, hd, ne⟩ := pick (interior_sky_diff hp hh hc hc)
  refine q.ext (x := pull (spread p o x) d)
    (Eventually.filter_mono (((pull _).isOpenMap (pull_surjective hi)).nhds_le d)
      (eventually_map.mpr ?_))
  filter_upwards [mem_interior_iff_mem_nhds.mp hd, eventually_ne_nhds ne] with z h ne
  obtain ⟨a, ha, b, hb, -, -, e⟩ := h
  change p.normalize a - p.normalize b = z at e
  obtain ⟨c, T, hc, -, hr⟩ := v {p.normalize a, p.normalize b} (by
    simpa [insert_subset_iff] using And.intro (mem_image_of_mem p.normalize ha) (mem_image_of_mem p.normalize hb))
  obtain ⟨l, glow, slope, h⟩ := hr (p.normalize a) (by simp) (p.normalize b) (by simp)
    (sub_ne_zero.mp (e ▸ ne))
  obtain ⟨_, _, ok, strike, small⟩ := h 0 0
  rw [hz] at glow slope
  have eq := q.symbol_zero hs (glow 4) ho ((read _ _ _ ok strike).mp small)
  simp only [slope, ← smul_sub, e] at eq
  change q.symbol (pull (spread p o x) (c • z)) = 0 at eq
  rw [map_smul, q.symbol_smul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hc.ne')

end Shape

/-- Restrict a strike to the zero slow slice. -/
lemma fires {p : Passage} {r : ℕ} {g m : HC Met} {y : Kick.Exit}
    {S : Hy (ℝ × Phase → ℝ)} {f : HC (Phase → Phase)}
    (h : Strike p r g m y S)
    (e : Ev (OnCube duo (f =ᶠ[𝓝 p.z] (fun z => ray g p.A z p.B)))) :
    Fires 4 f p.z (fun z => (√K)⁻¹ * S (0,z)) := by
  let j (z : Phase) := ((0:ℝ), z)
  have eq : Ev (OnCube duo (f =ᶠ[𝓝 p.z] y ∘ j)) := by
    filter_upwards [e, h.like'] with _ e l
    intro _ ht
    filter_upwards [e ht, l ht] with z ez lz
    simpa [trueExit, ez] using lz.1.symm
  have cj : JetAt poly 4 1 j p.z := ⟨.of_forall (contDiffAt_const.prodMk contDiffAt_id), .const _⟩
  have c {i : Finset ℕ} (hi : i ⊆ duo) :
      Ev (coef i f =ᶠ[𝓝 p.z] coef i y ∘ j) := by
    simp only [← coef_precomp]
    exact eq.mono fun he => coef_congr_germ (he.subset hi)
  constructor
  · exact (JAt.comp (f := j) (h.left 4) cj).congr (c (by decide))
  · exact (JAt.comp (f := j) (h.right 4) cj).congr (c (by decide))
  apply (JAt.comp (f := j) (h.error 4) cj).congr
  filter_upwards [eq, c (i := {0,1}) (by decide)] with _ he hc
  filter_upwards [he.vertex (Finset.empty_subset _), hc] with z he hc
  simp only [Pi.sub_apply, Leaf.imprint, hc]
  change vertex ∅ f z = vertex ∅ y (j z) at he
  rw [he]
  rfl

end

/-!
## Activity in potential tests

A nonzero potential-table functional, when private access is available,
has full-rank probe signal. Thus it cannot occur in the deficiency
rule obtained from a fat obstruction.

Indeed we have a private kicking range. Off resonance the test has
dim (negligible) result. Hence if we had the deficiency rule, we
could even get dim results for a volley covering differences of momenta
in a normalized cap. But the result reads off the symbol on such
a difference. Thus the symbol must vanish on a whole open set, which
is absurd.
-/

section

open Ultra Leaf
open scoped Hall

/-- Context for firing, including leaf transfer. -/
class Battery where
  [toHall : Hall]
  [toMarkAPI : MarkAPI]
  [toTracks : Tracks]
  [toRangeAPI : RangeAPI]
  [toBasic : Leaf.Basic]
  [toActivity : Leaf.Activity]
  [toResponse : Leaf.Response]
  [toTransferAPI : Hb.TransferAPI]

namespace Battery
attribute [instance_reducible] toHall toTracks
attribute [scoped instance]
  toHall toMarkAPI toTracks toRangeAPI toBasic toActivity toResponse
  toTransferAPI
end Battery
open scoped Battery

namespace Place

variable [Battery] {u : Arena} (a : Place u) {b : End} {x : Generic.Shot} {p : Patch}

lemma metric_per (v : u.panel.Space) (k : ℤ) :
    shift (k * a.P) (u.panel.metric v) = u.panel.metric v := by
  have h : Function.Periodic (u.panel.metric v) (tx a.P 0) := by
    rw [← a.period]
    exact congrFun v.1.shape.period
  have e := h.zsmul k
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at e
  exact funext e

local notation "bk" => a.book b x.node
local notation "seat" => p.root bk

/-- Privacy backdrop. -/
structure Covering (b : End) (x : Generic.Shot) (p : Patch)
    (Q : u.panel.Space → Prop) (A B : ℝ) (S : Set (V 4)) : Prop where
  cov : a.Covers S
  ok : ∀ᶠ v in 𝓝 a.e, a.Still S v → Q v
  active (v) : a.Still S v →
    p.Active (a.book b x.node) A B ((album u b x.node).read v)

/-- A private firing solution. -/
structure Aim (b : End) (x : Generic.Shot) (p : Patch) (A B : ℝ) (d : Passage) : Prop where
  image : a.Image b x p
  slab : p.Slab (a.book b x.node) A B
  shift : ∃ k : ℤ, d.A = A + k * a.P ∧ d.B = B + k * a.P
  launch : d.z = p.orbit (a.book b x.node) A (p.root (a.book b x.node))
  immersive : Function.Injective
    (Shape.spread d (p.orbit (a.book b x.node) A) (p.root (a.book b x.node)))

variable {a} {Q : u.panel.Space → Prop}

lemma Image.along (h : a.Image b x p) : p.Along bk 10 :=
  (a.live b h.mem).along h.home (a.pinned _ h.mem)

lemma Image.normal (h : a.Image b x p) (t) (ht : t ∈ a.attack b x) :
    normed (p.orbit bk t seat) = pRay a.i x.time (a.d.dir b x) t := by
  change pRay a.g p.t (p.terminus bk seat) t = _
  rw [← pRay_normed, h.along.normed, h.time, h.dir]
  exact (h.shadow (a.attack_lt ht).le).pRay.symm

lemma Image.immersive (h : a.Image b x p) {A t : ℝ} {d : Passage} {k : ℤ}
    (hg : d.g = a.g) (hA : d.A = A + k * a.P) (ht : d.t = t + k * a.P)
    (hz : d.z = p.orbit bk A seat) (ha : p.Before bk A) (hb : p.Before bk t)
    (hr : (a.book b x.node).Regular (p.also t)) :
    Function.Injective (Shape.spread d (p.orbit bk A) seat) := by
  have e : phaseD (ray d.g) d.A d.z d.t = phaseD (ray a.g) A d.z t := by
    rw [hg, hA, ht, ← phaseD_shift]
    unfold g
    rw [a.metric_per]
  intro v w eq
  apply h.along.immersive hb hr
  dsimp only
  rw [← h.along.phase_move (by decide) ha hb, ← h.along.phase_move (by decide) ha hb]
  rw [Shape.spread, e, hz] at eq
  exact eq

lemma Fighter.aim (h : a.Fighter b x) (hi : a.Image b x p)
    (hQ : ∀ᶠ v in a.silence b x, Q v) :
    ∃ A B d C, a.Aim b x p A B d ∧ SkyVolley u a.page (a.Covering b x p Q A B) d C := by
  obtain ⟨A, B, k, c, lt, sub, hA, hB, hz, cg, reg, rest⟩ :=
    h.raid hQ _ (hi.regular hi.center) _ hi.normal
  have bef {t} (ht : t ∈ uIcc A B) : p.Before bk t :=
    (hi.before hi.center).mpr (a.attack_lt (sub ht)).le
  obtain ⟨t, C, cap, volley⟩ := RangeAPI.volley a.good a.has cg
  obtain ⟨w, hw, time, hr⟩ := reg _ cap.mem
  refine ⟨A, B, _, _, ?_, volley _ ?_⟩
  · exact ⟨hi,
      ⟨bef right_mem_uIcc, by
        change 0 ≤ signed b (A - B)
        cases b <;> simpa [signed] using lt.le⟩,
      ⟨k, hA, hB⟩, hz,
      hi.immersive (a.good.starMetric a.has).symm hA time hz (bef left_mem_uIcc)
        (bef (Ioo_subset_Icc_self hw)) hr⟩
  · intro S r
    obtain ⟨c, ok, e⟩ := rest S r
    refine ⟨c, ok, fun v s t ht ho => ?_⟩
    rw [hi.event hi.center ht]
    exact s.agree _ (e ⟨t, ⟨(hi.before hi.center).mp ht, ho⟩, rfl⟩)

lemma Image.cd_page (h : a.Image b x p) :
    ∀ᶠ v in 𝓝 a.e, ContDiffAt ℝ 4 (p.page bk ((album u b x.node).read v)) seat := by
  have hw := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (h.persists.cd_G.eventually (by decide))
  filter_upwards [hw] with v hv
  exact (hv.of_le (by decide)).comp seat (f := fun y => (v, p.t, p.label bk, y))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))

variable {A B : ℝ} {d : Passage} {r : Choir}

lemma Aim.respond (h : a.Aim b x p A B d) {v : Chord u}
    (ready : Ready u a.page r (a.Covering b x p Q A B) v)
    {y : Kick.Exit} {F : Hy (ℝ × Phase → ℝ)}
    (st : Strike d r.r (u.panel.metric v.1) (unmask v.2) y F) :
    Ev (OnCube duo (Q v.1)) ∧
    PairJet 4 (p.page bk ((album u b x.node).read v.1)) seat
      (Shape.echo F (p.orbit bk A)) := by
  obtain ⟨_, -, trial⟩ := ready.extra
  obtain ⟨S, cs, tube, -⟩ := ready.tubes
  have still : Ev (OnCube duo (a.Still S v.1)) := by
    have t := tube.agrees
    rw [← a.good.starMetric a.has] at t
    filter_upwards [t, ready.fixed] with _ t e
    exact fun _ ht => ⟨e ht, t ht⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [still, trial.trial.eventually cs.ok] with _ s ok
    exact fun _ ht => ok ht (s ht)
  have f : Fires 4 (((album u b x.node).read v.1).sail A B) (p.orbit bk A seat)
      (fun z => (√K)⁻¹ * F (0,z)) := by
    rw [← h.launch]
    apply fires st
    obtain ⟨_, hA, hB⟩ := h.shift
    refine .of_forall fun _ => Eventually.of_forall fun z => ?_
    dsimp only
    rw [hA, hB, ← ray_shift, a.metric_per]
    rfl
  have echo [UIdx] : Shape.echo F (p.orbit bk A) =
      -((fun z => (√K)⁻¹ * F (0,z)) ∘ p.orbit bk A) := by
    ext w
    exact neg_mul ..
  simp only [echo]
  refine (a.live b h.image.mem).respond h.image.home (a.pinned _ h.image.mem)
    (a.protect b h.image.mem cs.cov) h.slab (by decide) trial.trial.reg trial.trial.root ?_ ?_ f
  · filter_upwards [still, trial.trial.eventually (a.hush_book b h.image.mem cs.cov)]
      with _ s hush
    exact fun _ ht => hush ht (s ht)
  · filter_upwards [still] with _ s
    exact fun _ ht => cs.active _ (s ht)

/-- Full-rank activity on a fighter. The reading need only agree with
a table functional under silence conditions. -/
theorem Fighter.activate (hf : a.Fighter b x) {σ} (hi : a.Print b x p σ)
    {T : u.panel.Space → ℝ}
    (rule : Rule (a.page,0) (u.panel.Trial u.G a.page) (fun v => Dim (coef duo (T v))))
    {s : Shape} (hs : s.Fits) (q : s.Dual) (c : ℝ)
    (sig : ∀ᶠ v in a.silence b x, T v = q (σ.row u s v (a.seed b x p)) + c) :
    q = 0 := by
  let Q (v) := T v = q (s.table (p.page bk ((album u b x.node).read v)) seat) + c
  have hQ : ∀ᶠ v in a.silence b x, Q v := by
    filter_upwards [sig, hi.view.filter_mono a.near] with v hv e
    have h : σ.row u s v (a.seed b x p) =
        s.table (p.page bk ((album u b x.node).read v)) seat := by
      rw [hi.root]
      exact Shape.table_congr e
    rw [h] at hv; exact hv
  obtain ⟨A, B, d, C, aim, sky⟩ := hf.aim hi.toImage hQ
  have volley := sky.volley (small := fun v => Dim (coef duo (T v.1))) (Choir.ok_empty _)
    (rule.transfer fun _ _ v t => ⟨v.1, t.trial, Iff.rfl⟩)
  have hit := sky.through.lives.sub (Ioo_subset_Icc_self sky.between)
  refine q.blank hs (by simpa only [sky.op.interior_eq] using sky.ne)
    hit.finish.1.sliced ?_ ((hi.along.cd aim.slab.input).of_le (by decide))
    aim.launch aim.immersive volley ?_
  · exact rad_pos_iff.mp (by rw [Passage.hit, hit.rad_pRay]; norm_num)
  intro v y F ready st
  change Ready _ _ _ _ _ at ready
  obtain ⟨ok, rsp⟩ := aim.respond ready st
  obtain ⟨_, -, t⟩ := ready.extra
  refine Iff.trans ?_ (q.dim_iff hs (t.trial.eventually hi.cd_page) rsp)
  have e : Ev (coef duo (T v.1) =
      coef duo (q (s.table (p.page bk ((album u b x.node).read v.1)) seat))) := by
    filter_upwards [ok] with _ eq
    calc
      _ = coef duo (q (s.table (p.page bk ((album u b x.node).read v.1)) seat) + c) :=
        coef_congr eq
      _ = _ := by rw [coef_add, coef_const (by decide), add_zero]
  exact ⟨fun h => Dim.congr h e, fun h => Dim.congr h (e.mono Eq.symm)⟩

end Place

variable [Battery] {u : Arena}

abbrev typical (u : Arena) := Filter.comap (Place.page (u := u)) (residual Page)

/-- Deficient combination: cannot read a nonzero table functional
under silence of a fighter. -/
def Place.Weak (a : Place u) (T : u.panel.Space → ℝ) :=
  ∀ {b x p σ}, a.Fighter b x → a.Print b x p σ →
    ∀ {s : Shape}, s.Fits → ∀ (q : s.Dual) (c : ℝ),
      (∀ᶠ v in a.silence b x, T v = q (σ.row u s v (a.seed b x p)) + c) → q = 0

variable {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- Criterion for a finite-dimensional test. -/
def Place.Tested (a : Place u) (F : u.panel.Space × A → D) :=
  ∀ y, ContDiffAt ℝ 3 F (a.e,y) → F (a.e,y) = 0 →
    (∀ q : D →L[ℝ] ℝ, a.Weak (fun v => q (F (v,y))) → q = 0) →
    Module.finrank ℝ D ≤ Module.finrank ℝ A

open scoped Weyl

theorem tested (F : u.panel.Space × A → D) : ∀ᶠ a in typical u, a.Tested F := by
  apply eventually_comap.mpr
  filter_upwards [residual_fat (fun p y => F (u.G (p,0),y) = 0)] with _ hp
  rintro a rfl y cd zero trivial
  by_contra! big
  obtain ⟨_, _, _, _, _, pg, fat, loc, event⟩ := hp y zero
  obtain ⟨q, ne, w, rule⟩ := a.screen.rule (F := F) cd big pg loc fat event
  apply ne
  apply trivial
  intro b x p σ hf hi s hs k c sig
  refine hf.activate (T := fun v => q (F (v,y)) + u.panel.tax w v) hi rule hs k (c + u.panel.tax w a.e) ?_
  filter_upwards [a.hushed, sig] with _ hush e
  rw [e, hush.tax, add_assoc]

omit [FiniteDimensional ℝ A] in
lemma Place.Tested.single {a : Place u} {s : Shape} {F : u.panel.Space × A → s.Row}
    (test : a.Tested F) {y : A} {b x p σ}
    (hf : a.Fighter b x) (hi : a.Print b x p σ) (hs : s.Fits)
    (big : Module.finrank ℝ A < s.pure + s.mixed + s.xx.toNat)
    (cd : ContDiffAt ℝ 3 F (a.e,y)) (zero : F (a.e,y) = 0) (c : s.Row)
    (sig : ∀ᶠ v in a.silence b x, F (v,y) = σ.row u s v (a.seed b x p) - c) :
    False := by
  rw [← s.finrank] at big
  refine big.not_ge (test y cd zero (fun q h => h hf hi hs q (-q c) ?_))
  filter_upwards [sig] with _ eq
  rw [eq, map_sub, sub_eq_add_neg]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic
