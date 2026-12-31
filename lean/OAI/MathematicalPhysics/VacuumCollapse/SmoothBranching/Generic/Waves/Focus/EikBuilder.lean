module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Retarded
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Retarded WKB

Application of `Current` to waves, allowing an auxiliary parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Current

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

abbrev Physical (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := V 4 →L[ℝ] X

namespace Physical

variable (P : Physical X)

section
open SmoothBranching.Extensions
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def d (i : Fin 4) (f : X → F) (x : X) := fderiv ℝ f x (P (Pi.single i 1))

def j (f : X → F) (x : X) : Jet2 F :=
  ((f x, fun i => P.d i f x), fun i k => P.d i (P.d k f) x)

def cov (φ : X → ℝ) (x : X) : Cov :=
  ((P.j φ x).1.2, (P.j φ x).2)

lemma d_jet {b} {k : ℕ} {A} {f : Hy (X → F)} {z} (h : JetAt b (k+1) A f z) (i) :
    JetAt b k A (P.d i f) z :=
  h.fderiv.map (ContinuousLinearMap.apply ℝ F _)

lemma j_jet {b} {k : ℕ} {A} {f : Hy (X → F)} {z} (h : JetAt b (k+2) A f z) :
    JetAt b k A (P.j f) z :=
  .prodMk (.prodMk (h.of_le (.of_forall (by omega)))
    (.pi fun i => P.d_jet (h.of_le (.of_forall (by omega))) i))
    (.pi fun i => .pi fun j => P.d_jet (P.d_jet h j) i)

variable {f g : X → F} {x : X} {m n : ℕ∞ω}

lemma d_cd (h : ContDiffAt ℝ n f x) (le : m + 1 ≤ n) (i) : ContDiffAt ℝ m (P.d i f) x :=
  (h.fderiv_right le).clm_apply contDiffAt_const

lemma cov_cd {φ : X → ℝ} (h : ContDiffAt ℝ n φ x) (le : m + 2 ≤ n) :
    ContDiffAt ℝ m (P.cov φ) x :=
  .prodMk
    (contDiffAt_pi.mpr fun i => P.d_cd h (le_trans (by gcongr; decide) le) i)
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k =>
      P.d_cd (P.d_cd h (m := m+1) (by rwa [add_assoc]) k) le_rfl i)

lemma d_congr (h : f =ᶠ[𝓝 x] g) (i) : P.d i f =ᶠ[𝓝 x] P.d i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ eq => DFunLike.congr_fun eq _

lemma j_congr (h : f =ᶠ[𝓝 x] g) : P.j f x = P.j g x :=
  Prod.ext (Prod.ext h.self_of_nhds (funext fun i => (P.d_congr h i).self_of_nhds))
    (funext fun i => funext fun k => (P.d_congr (P.d_congr h k) i).self_of_nhds)

lemma j_add_right (p : X) : P.j f (x+p) = P.j (fun z => f (z+p)) x := by
  have d_shift (i) (g : X → F) : P.d i (fun z => g (z+p)) = fun z => P.d i g (z+p) :=
    funext fun _ => DFunLike.congr_fun (fderiv_comp_add_right p) _
  simp only [j, d_shift]

lemma j_zero (x : X) : P.j (fun _ => (0:F)) x = 0 := by
  unfold j d
  simp only [fderiv_const_apply, zero_apply]
  rfl

lemma d_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i) :
    P.d i (f-g) x = P.d i f x - P.d i g x :=
  DFunLike.congr_fun (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv _

lemma j_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    P.j (f-g) x = P.j f x - P.j g x := by
  have eq i : P.d i (f-g) =ᶠ[𝓝 x] P.d i f - P.d i g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with z hf hg
    exact P.d_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)) _
  exact Prod.ext (Prod.ext (by rfl) (funext fun i => (eq i).self_of_nhds))
    (funext fun i => funext fun k => (P.d_congr (eq k) i).self_of_nhds.trans (P.d_sub
      ((P.d_cd hf (m := 1) (by decide) k).differentiableAt (by decide))
      ((P.d_cd hg (m := 1) (by decide) k).differentiableAt (by decide)) _))

variable {g : V 4 → X} {y : V 4}

lemma d_realize (hf : DifferentiableAt ℝ f (g y)) (hg : HasFDerivAt g P y) (i) :
    pd i (f ∘ g) y = P.d i f (g y) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp y hg).fderiv _

lemma realize (hf : ContDiffAt ℝ 2 f (g y)) (hg : ∀ z, HasFDerivAt g P z) :
    j2 (f ∘ g) y = P.j f (g y) := by
  have eq i : pd i (f ∘ g) =ᶠ[𝓝 y] P.d i f ∘ g := by
    filter_upwards [(hg y).continuousAt.eventually (hf.eventually (by decide))] with z hf
    exact P.d_realize (hf.differentiableAt (by decide)) (hg z) i
  exact Prod.ext (Prod.ext (by rfl) (funext fun i => (eq i).self_of_nhds))
    (funext fun i => funext fun k => ((eq k).pd i).self_of_nhds.trans
      (P.d_realize ((P.d_cd hf (m := 1) (by decide) k).differentiableAt (by decide)) (hg y) _))

lemma cov_realize {φ : X → ℝ} (hp : ContDiffAt ℝ 2 φ (g y)) (hg : ∀ z, HasFDerivAt g P z) :
    jCov (φ ∘ g) y = P.cov φ (g y) :=
  congrArg (fun j : Jet2 ℝ => (j.1.2, j.2)) (P.realize hp hg)

end

def wave (l : X → LC ι ℝ) (a : SectionC X ι) (x : X) :=
  (l x).toComplex.resid (P.j a x)

def acc [UIdx] (φ : X → ℝ) (l : X → LC ι ℝ) (a : SectionC X ι) :=
  demod φ (P.wave l (modulate φ a))

variable {φ : X → ℝ} {x : X} {a b : SectionC X ι}

lemma wave_sub (l) (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    P.wave l (a-b) x = P.wave l a x - P.wave l b x := by
  simp only [wave, P.j_sub ha hb, ← LC.residL_apply, map_sub]

lemma wave_congr (l) (h : a =ᶠ[𝓝 x] b) : P.wave l a x = P.wave l b x :=
  congrArg (l x).toComplex.resid (P.j_congr h)

lemma wave_zero (l) (h : ∀ᶠ y in 𝓝 x, a y = 0) : P.wave l a x = 0 := by
  rw [P.wave_congr l (b := fun _ => 0) h, wave, P.j_zero, ← LC.residL_apply, map_zero]

section
variable [DecidableEq ι]

lemma transport_eq (l : LC ι ℝ) (q : Cov) :
    l.toComplex.transport q (P.j a x).1 =
      fderiv ℝ a x (P (l.vec q.1)) - up (l.phasePot q) *ᵥ a x := by
  have e : up (l.phasePot q) = l.toComplex.phasePot q := by
    simp only [LC.phasePot, map_add, map_smul, Current.up_one, map_sum]
    rfl
  rw [LC.transport_eq_vec, e]
  congr 1
  change (∑ i, l.vec q.1 i • P.d i a x) = _
  simp only [d, ← map_smul, ← map_sum]
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

lemma acc_eq [UIdx] (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 a x) (l) :
    P.acc φ l a x = P.wave l a x + iK •
      (fderiv ℝ a x (P ((l x).vec (P.cov φ x).1)) -
        up ((l x).phasePot (P.cov φ x)) *ᵥ a x) -
      iK^2 • symb (l x).a (P.cov φ x).1 • a x := by
  let g (z : V 4) := P z + x
  have dg z : HasFDerivAt g P z := P.hasFDerivAt.add_const _
  have cg : ContDiffAt ℝ 2 g 0 := P.contDiff.contDiffAt.add contDiffAt_const
  rw [show x = g 0 by simp [g]] at hp ha ⊢
  rw [← P.transport_eq, ← P.cov_realize hp dg]
  unfold acc demod wave
  rw [← P.realize (modulate_cd hp ha) dg, ← P.realize ha dg]
  exact accelerator_eq (hp.comp 0 cg) (ha.comp 0 cg) (l ∘ g)

end

def lift : LC ι ℝ →L[ℝ] LC ι ℂ :=
  ContinuousLinearMap.fst ℝ _ _ |>.prod
    (((ContinuousLinearMap.pi fun i => Current.up.comp (ContinuousLinearMap.proj i)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (Current.up.comp (ContinuousLinearMap.snd ℝ _ _))
      |>.comp (ContinuousLinearMap.snd ℝ _ _))

variable {k : ℕ} {B : Hy ℝ} {φ : Hy (X → ℝ)} {l : Hy (X → LC ι ℝ)}
  {a : Hy (SectionC X ι)} {z : Hy X}

lemma wave_jet {b} (hl : JetAt b k 1 l z) (ha : JetAt b (k+2) B a z) :
    JetAt b k B (P.wave l a) z :=
  ((hl.map lift).bilinear (LC.residL _ _) (P.j_jet ha) (.const _)).mono (by aprice [])

lemma iK_norm [UIdx] : ‖iK‖ = K := by simp [iK, abs_of_pos K_pos]

lemma iK_cost : ‖iK‖ ≲[Budget.base] K := by simp only [iK_norm]; exact .rfl

lemma compactJet {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (X → E)} (hf : JetAt .base k 1 f z) {g : E → G} (hg : ContDiff ℝ k g) :
    JetAt .base k 1 (fun x => g (f x)) z := by
  have h := Budget.base.bound_one.mp hf.val
  obtain ⟨C, h⟩ := h
  have := FiniteDimensional.proper_real E
  obtain ⟨x, hx⟩ := exists_near_of_norm_le (x := f z) (C := C)
    (h.2.mono fun q => (le_abs_self _).trans (by simpa only [abs_one, mul_one] using q))
  exact hf.comp_left (.of_near hg.contDiffAt hx) (.const _)

lemma csmulJet {s : Hy (X → ℂ)} {A : Hy ℝ} {b}
    (hs : JetAt b k A s z) (ha : JetAt b k B a z) :
    JetAt b k (A*B) (fun x => s x • a x) z :=
  hs.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) ha (.const _)

lemma cov_jet (hp : JetAt .base (k+2) 1 φ z) :
    JetAt .base k 1 (P.cov φ) z :=
  (P.j_jet hp).fst.snd.prodMk (P.j_jet hp).snd

lemma acc_est {D : Hy ℝ} (hp : JetAt .base (k+2) 1 φ z)
    (hl : JetAt .base k 1 l z) (ha : JetAt .base (k+2) B a z)
    (hd : 1/K ≲ D)
    (hs : JetAt .base k D (fun x => symb (l x).a (P.cov φ x).1) z) :
    JetAt .base k (K^2 * D * B) (P.acc φ l a) z := by
  classical
  have hc := P.cov_jet hp
  have h1 : JetAt .base k B a z := ha.of_le (.of_forall (by omega))
  have jv := (compactJet (hl.prodMk hc.fst) LC.vec_cd).map P
  have jm := (compactJet (hl.prodMk hc) LC.phasePot_cd).map Current.up
  have d := (ha.fderiv.of_le (.of_forall (by omega))).clm_apply jv (.const _)
  have m := jm.bilinear Micro.cmatVecL h1 (.const _)
  have core := csmulJet (.const iK_cost) (d.sub (m.mono (by aprice [])))
  have sq : ‖iK^2‖ ≲[Budget.base] K^2 := by simp only [norm_pow, iK_norm]; exact .rfl
  have top := csmulJet (.const sq) (hs.smul h1 (.const _))
  refine (((P.wave_jet hl ha).mono (by aprice [hd, K_one])).add
    (core.mono (by aprice [hd, K_one])) |>.sub (top.mono (by aprice []))).congr ?_
  filter_upwards [(hp.of_le (j := 2) (.of_forall (by omega))).cd,
    (ha.of_le (j := 2) (.of_forall (by omega))).cd] with i hp ha
  filter_upwards [hp.eventually (by decide), ha.eventually (by decide)] with y hp ha
  exact P.acc_eq hp ha l

lemma acc_jet (hp : JetAt .base (k+2) 1 φ z) (hl : JetAt .base k 1 l z)
    (ha : JetAt .base (k+2) B a z) :
    JetAt .base k (K^2*B) (P.acc φ l a) z := by
  have cd : ContDiff ℝ k (fun p : Mat 4 4 × V 4 => symb p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      cd_symb contDiffAt_id.fst contDiffAt_id.snd
  exact (P.acc_est hp hl ha (by aprice [K_one])
    (compactJet (hl.fst.prodMk (P.cov_jet hp).fst) cd)).mono (by aprice [])

lemma acc_eik (hp : JetAt .base (k+2) 1 φ z) (hl : JetAt .base k 1 l z)
    (he : Ev (∀ᶠ y in 𝓝 z, symb (l y).a (P.cov φ y).1 = 0))
    (ha : JetAt .base (k+2) B a z) :
    JetAt .base k (K*B) (P.acc φ l a) z :=
  (P.acc_est hp hl ha .rfl (JetAt.zero.congr he)).mono (by aprice [])

end Physical

structure Ride (X ι : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  U : Set X
  P : Physical X
  φ : X → ℝ
  l : X → LC ι ℝ
  age : X → ℝ
  track : X → ℝ → X

namespace Ride

variable (r : Ride X ι)

def cov := r.P.cov r.φ
def vel (x : X) := r.P ((r.l x).vel (r.cov x).1)
def tc (x : X) := (r.l x).tc (r.cov x).1

variable [DecidableEq ι]

def rate (x : X) := (r.l x).phaseRate (r.cov x)
def c : Current X ι := ⟨r.U, r.age, r.vel, r.rate, r.track⟩

def boost [UIdx] (a : SectionC X ι) (x : X) := iK • r.tc x • a x
def damp [UIdx] (a : SectionC X ι) (x : X) := (r.tc x)⁻¹ • iK⁻¹ • a x
def L [UIdx] (a : SectionC X ι) := r.damp (r.P.wave r.l a)
def acc [UIdx] := r.P.acc r.φ r.l

structure Fine (n : ℕ) : Prop where
  open' : IsOpen r.U
  φ : ∀ x ∈ r.U, ContDiffAt ℝ ((n+2:ℕ):ℕ∞ω) r.φ x
  l : ∀ x ∈ r.U, ContDiffAt ℝ n r.l x
  age : ∀ x ∈ r.U, ContDiffAt ℝ n r.age x
  tc : ∀ x ∈ r.U, r.tc x ≠ 0
  eik : ∀ x ∈ r.U, symb (r.l x).a (r.cov x).1 = 0
  speed : ∀ x ∈ r.U, fderiv ℝ r.age x (r.vel x) = 1
  here : ∀ x ∈ r.U, r.track x (r.age x) = x
  back : ∀ x ∈ r.U, ∀ t ∈ uIcc 0 (r.age x), r.track x t ∈ r.U ∧
    HasDerivWithinAt (r.track x) (r.vel (r.track x t)) (uIcc 0 (r.age x)) t

namespace Fine

variable {r} {n} (h : r.Fine n)
include h

omit [DecidableEq ι] in
lemma cov_cd {x} (hx : x ∈ r.U) : ContDiffAt ℝ n r.cov x :=
  r.P.cov_cd (h.φ x hx) (by simp)

omit [DecidableEq ι] in
lemma tc_cd {x} (hx : x ∈ r.U) : ContDiffAt ℝ n r.tc x :=
  have a := LC.tc_cd.contDiffAt.comp x ((h.l x hx).prodMk (h.cov_cd hx).fst)
  a

lemma live (hn : 1 ≤ n) : r.c.Live n where
  order := hn
  open' := h.open'
  age := h.age
  vel x hx := by
    have j := (h.l x hx).prodMk (h.cov_cd hx).fst
    have u := (LC.vel_cd (z := (r.l x,(r.cov x).1)) (h.tc x hx)).comp_of_eq x j (fun _ _ => trivial) rfl
    exact r.P.contDiff.contDiffAt.comp x u
  rate x hx := by
    have j := (h.l x hx).prodMk (h.cov_cd hx)
    have u := (LC.phaseRate_cd (z := (r.l x,r.cov x)) (h.tc x hx)).comp_of_eq x j (fun _ _ => trivial) rfl
    exact u
  speed := h.speed
  here := h.here
  back := h.back

omit [DecidableEq ι] in
lemma boost_damp [UIdx] {x} (hx : x ∈ r.U) (a) : r.boost (r.damp a) x = a x := by
  have hk : iK ≠ 0 := norm_pos_iff.mp (Physical.iK_norm.symm ▸ K_pos)
  rw [boost, damp, smul_inv_smul₀ (h.tc x hx), smul_inv_smul₀ hk]

omit [DecidableEq ι] in
lemma damp_boost [UIdx] {x} (hx : x ∈ r.U) (a) : r.damp (r.boost a) x = a x := by
  have hk : iK ≠ 0 := norm_pos_iff.mp (Physical.iK_norm.symm ▸ K_pos)
  rw [damp, boost, inv_smul_smul₀ hk, inv_smul_smul₀ (h.tc x hx)]

lemma acc_eq [UIdx] {x} (hx : x ∈ r.U) {a : SectionC X ι} (ha : ContDiffAt ℝ 2 a x) :
    r.acc a x = r.boost (r.c.Op r.L a) x := by
  have hp : ContDiffAt ℝ 2 r.φ x := (h.φ x hx).of_le (by exact_mod_cast Nat.le_add_left 2 n)
  have e := r.P.acc_eq hp ha r.l
  rw [← acc, ← cov] at e
  rw [e, h.eik x hx, zero_smul, smul_zero, sub_zero, Op, boost, Pi.add_apply, smul_add, smul_add]
  rw [add_comm]
  congr 1
  · unfold Current.T
    change _ = iK • r.tc x • (fderiv ℝ a x (r.vel x) - Current.up (r.rate x) *ᵥ a x)
    unfold vel rate LC.vel LC.phaseRate
    rw [map_smul, map_smul, map_smul, Matrix.smul_mulVec, ← smul_sub]
    rw [show (r.l x).tc (r.cov x).1 = r.tc x from rfl, smul_inv_smul₀ (h.tc x hx)]
  · exact (h.boost_damp hx (r.P.wave r.l a)).symm

variable {m : ℕ} {B : Hy ℝ} {a : Hy (SectionC X ι)}

omit [DecidableEq ι] in
lemma slow_boost (mn : m ≤ n) (ha : Slow r.U m B a) : Slow r.U m (K*B) (r.boost a) := by
  have jt := (Slow.of_cd fun _ => h.tc_cd).weaken mn
  exact fun z hz => (Physical.csmulJet (.const Physical.iK_cost)
    ((jt z hz).smul (ha z hz) (.const _))).mono (by aprice [])

omit [DecidableEq ι] in
lemma slow_damp (mn : m ≤ n) (ha : Slow r.U m B a) : Slow r.U m (B/K) (r.damp a) := by
  have jt := (Slow.of_cd fun x hx => (h.tc_cd hx).inv (h.tc x hx)).weaken mn
  have c : ‖iK⁻¹‖ ≲[Budget.base] K⁻¹ := by simp only [norm_inv, Physical.iK_norm]; exact .rfl
  exact fun z hz => ((jt z hz).smul (Physical.csmulJet (.const c) (ha z hz)) (.const _)).mono
    (by aprice [])

lemma small : r.c.Small n r.L where
  bound mn ha := h.slow_damp mn fun z hz =>
    r.P.wave_jet ((Slow.of_cd h.l).weaken mn z hz) (ha z hz)
  linear := .of_forall fun x _ a b ha hb => by
    rw [L, damp, r.P.wave_sub r.l ha hb, smul_sub, smul_sub]
    rfl

end Fine

def series [UIdx] (j : ℕ) (g f : SectionC X ι) := r.c.series r.L j g (r.damp f)

lemma Fine.quiet {r : Ride X ι} [CompleteSpace X] {n} (h : r.Fine n) (hn : 1 ≤ n) [UIdx]
    {Z} (hz : r.c.Quiet Z) {g f : SectionC X ι}
    (hg : ∀ x ∈ Z, r.age x = 0 → g x = 0) (hf : ∀ x ∈ Z, f x = 0)
    (j : ℕ) :
    ∀ x ∈ Z, r.series j g f x = 0 :=
  (h.live hn).quiet_series _ _ _ _ hz (fun a ha x hx => by
    have m := hz.op.mem_nhds hx
    rw [L, damp, r.P.wave_zero _ (Eventually.mono m ha), smul_zero, smul_zero])
    hg fun x hx => by rw [damp, hf x hx, smul_zero, smul_zero]

omit [DecidableEq ι] in
lemma acc_congr [UIdx] {a b : SectionC X ι} {x} (he : a =ᶠ[𝓝 x] b) :
    r.acc a x = r.acc b x := by
  have hm : modulate r.φ a =ᶠ[𝓝 x] modulate r.φ b := by
    filter_upwards [he] with y hy
    rw [modulate, modulate, hy]
  unfold acc Physical.acc demod
  rw [r.P.wave_congr _ hm]

lemma Fine.repeats {r : Ride X ι} [CompleteSpace X] {n} (h : r.Fine n) (hn : 1 ≤ n)
    {p} (hu : ∀ x, x+p ∈ r.U ↔ x ∈ r.U) (hp : r.c.Repeats p r.φ)
    (hl : r.c.Repeats p r.l) (ha : r.c.Repeats p r.age)
    [UIdx] {g f : SectionC X ι} (hg : r.c.Repeats p g) (hf : r.c.Repeats p f)
    (j : ℕ) :
    r.c.Repeats p (r.series j g f) := by
  have pc : r.c.Repeats p r.cov := by
    intro x hx
    unfold cov Physical.cov
    have e : (fun z => r.φ (z+p)) =ᶠ[𝓝 x] r.φ := Eventually.mono (h.open'.mem_nhds hx) hp
    rw [r.P.j_add_right, r.P.j_congr e]
  have per : r.c.Period p := by
    refine ⟨hu, ha, fun x hx => ?_, fun x hx => ?_⟩
    · change r.vel _ = r.vel _
      rw [vel, vel, hl x hx, pc x hx]
    · change r.rate _ = r.rate _
      rw [rate, rate, hl x hx, pc x hx]
  have pd (a) (he : r.c.Repeats p a) : r.c.Repeats p (r.damp a) := by
    intro x hx
    rw [damp, damp, he x hx, Ride.tc, Ride.tc, hl x hx, pc x hx]
  refine (h.live hn).repeats_series _ _ _ _ per (fun a he => pd _ ?_) hg (pd _ hf)
  intro x hx
  have e : (fun z => a (z+p)) =ᶠ[𝓝 x] a := Eventually.mono (h.open'.mem_nhds hx) he
  rw [Physical.wave, Physical.wave, hl x hx, r.P.j_add_right, r.P.j_congr e]

lemma Fine.trunc {r : Ride X ι} [CompleteSpace X] {n} (h : r.Fine n)
    {k} (j) (hm : k+2+2*j ≤ n) {g f : Hy (SectionC X ι)}
    (hg : Slow r.c.slice (k+2+2*j) 1 g) (hf : Slow r.U (k+2+2*j) K f) :
    Slow r.U (k+2) 1 (r.series j g f) ∧
    Slow r.U k ((K^j)⁻¹) (r.acc (r.series j g f) - f) := by
  obtain ⟨a, -, e⟩ := (h.live (by omega)).series_estimate h.small j hm hg
    ((h.slow_damp hm hf).mono (by aprice []))
  refine ⟨a, ((h.slow_boost (by omega) e).mono (by aprice [])).congr ?_⟩
  intro z hz
  filter_upwards [hz.mem h.open', (a.weaken (m := 2) (by omega)).cd hz] with i hz ha
  rw [Pi.sub_apply, series, h.acc_eq hz ha]
  conv_lhs => rhs; rw [← h.boost_damp hz f]
  rw [boost, boost, boost, Pi.sub_apply, smul_sub, smul_sub]

end Ride

def flat : Physical (V 4) := ContinuousLinearMap.id ℝ _

namespace Route

def ride (r : Route ι) : Ride (V 4) ι := ⟨r.U, flat, r.φ, r.l, r.age, r.track⟩

lemma OK.fine {m n} {r : Route ι} (h : r.OK m) (hm : n+2 ≤ m) : r.ride.Fine n := by
  have le : (n:ℕ∞ω) ≤ m := by exact_mod_cast show n ≤ m by omega
  exact ⟨h.isOpen,
    fun _ hx => (h.φ.contDiffAt (h.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hm),
    fun _ hx => (h.l.contDiffAt (h.isOpen.mem_nhds hx)).of_le le,
    fun _ hx => (h.age.contDiffAt (h.isOpen.mem_nhds hx)).of_le le,
    h.tc, h.eik, h.rate, h.here, h.back⟩

theorem OK.correct {r : Route ι} {m k j} (h : r.OK m) (hm : k+2*j+8 ≤ m)
    {f : Hy (Wave ι)} (hf : Slow r.U m 1 f) :
    ∃ b : Hy (Wave ι), r.Correction f b k j := by
  classical
  have hv := h.fine (n := k+2+2*j) (by omega)
  let F : Hy (Wave ι) := K • f
  let A : Hy (Wave ι) := r.ride.series j 0 F
  let b : Hy (Wave ι) := r.U.indicator A
  have FF : Slow r.U (k+2+2*j) K F := by
    apply Slow.weaken _ (n := m) (by omega)
    intro z hz
    have c : ‖K‖ ≲[Budget.base] K := by aprice []
    exact ((JetAt.const c).smul (hf z hz) (.const _)).mono (by aprice [])
  obtain ⟨s, e⟩ := hv.trunc j le_rfl Slow.zero FF
  refine ⟨b, Slow.iff_local.mp ((s.weaken (by omega)).congr (fun z hz =>
    (hz.mem h.isOpen).mono fun hx => indicator_of_mem hx A)), ?_, ?_, ?_⟩
  · change LocalJet r.U _ _ (r.ride.acc b - F)
    apply Slow.iff_local.mp (e.congr _)
    intro z hz
    filter_upwards [hz.mem h.isOpen] with i hx
    have m : b =ᶠ[𝓝 z] A := Eventually.mono (h.isOpen.mem_nhds hx) fun _ hy => indicator_of_mem hy A
    exact congrArg (· - F z) (r.ride.acc_congr m)
  · intro Z hz hf
    filter_upwards [hf] with i hf
    have q : r.ride.c.Quiet Z := ⟨hz.isOpen, hz.sub, hz.back⟩
    have p : ∀ x ∈ Z, F x = 0 := fun x hx => by
      change K • f x = 0
      rw [hf x hx, smul_zero]
    intro x hx
    exact (indicator_of_mem (hz.sub hx) A).trans
      (hv.quiet (by omega) q (fun _ _ _ => rfl) p j x hx)
  · intro p hp hf
    filter_upwards [hf] with i hf
    intro x
    change r.U.indicator A (x+p) = r.U.indicator A x
    by_cases hx : x ∈ r.U
    · rw [indicator_of_mem ((hp.carrier x).mpr hx), indicator_of_mem hx]
      have per : r.ride.c.Repeats p F := fun y hy => congrArg (K • ·) (hf y hy)
      exact hv.repeats (by omega) hp.carrier hp.φ hp.l hp.age (g := 0) (fun _ _ => rfl)
        per j x hx
    · rw [indicator_of_notMem (mt (hp.carrier x).mp hx), indicator_of_notMem hx]

end Route

theorem solver : SolverAPI where
  solve _ _ hm hr _ hf := hr.correct hm (Slow.iff_local.mpr hf)
  accelerator_bound hp hl he ha := flat.acc_eik hp hl he ha

/-! ## The all-orders solution and persistence statement -/

def PriceOK (B : Hy ℝ) := ∃ r : ℕ, @B = (K^r : Hy ℝ)

lemma PriceOK.one : PriceOK 1 := ⟨0, by simp⟩
lemma PriceOK.pow (r : ℕ) : PriceOK (K^r) := ⟨r,rfl⟩
lemma PriceOK.poly {B} (h : PriceOK B) : B ≲[poly] 1 := by
  obtain ⟨r,rfl⟩ := h
  exact (Budget.PowClosed.const r) K_poly

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Mild (U : Set X) (u : Hy (X → F)) :=
  ∀ z : Hy X, InRegion U z → AllJetAt poly 1 u z

variable {U V : Set X} {B : Hy ℝ} {u v : Hy (X → F)}

lemma Mild.cd (h : Mild U u) (n : ℕ) {z : Hy X} (hz : InRegion U z) :
    Ev (ContDiffAt ℝ n u z) := (h z hz n).cd

lemma Mild.sub (hu : Mild U u) (hv : Mild U v) : Mild U (u-v) :=
  fun z hz => (hu z hz).sub (hv z hz)

lemma Mild.congr (hu : Mild U u) (he : ∀ z : Hy X, InRegion U z → Ev (v z = u z)) :
    Mild U v := fun z hz => (hu z hz).congr (hz.germ he)

lemma Amp.mild (h : Amp U B u) (hb : B ≲[poly] 1) : Mild U u :=
  fun z hz k => ((h z hz k).mono_budget (Budget.base_le _)).mono hb

lemma Mild.restrict (h : Mild U u) (sub : V ⊆ U) : Mild V u :=
  fun z hz => h z (hz.mono sub)

lemma Amp.restrict (h : Amp U B u) (sub : V ⊆ U) : Amp V B u :=
  fun z hz => h z (hz.mono sub)

lemma Dust.restrict (h : Dust U u) (sub : V ⊆ U) : Dust V u :=
  fun z hz => h z (hz.mono sub)

lemma Amp.fixed {f : X → F} (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    Amp U 1 f :=
  fun _ ⟨x,hx,hz⟩ => .of_near (hf x hx) hz

lemma Dust.mild (h : Dust U u) : Mild U u :=
  (h.amp 0).mild (by aprice [])

end

variable {U : Set X} {B : Hy ℝ} {u v : Hy (SectionC X ι)} {φ : Hy (X → ℝ)}

lemma Dust.wave (h : Dust U u) (P : Physical X) {l : Hy (X → LC ι ℝ)} (hl : Amp U 1 l) :
    Dust U (P.wave l u) :=
  dust.mpr fun d z hz k => P.wave_jet (hl z hz k) (h.amp d z hz (k+2))

lemma Dust.wave_diff (h : Dust U (u-v)) (hu : Mild U u) (hv : Mild U v)
    (P : Physical X) {l : Hy (X → LC ι ℝ)} (hl : Amp U 1 l) :
    Dust U (P.wave l u - P.wave l v) := by
  refine (h.wave P hl).congr fun z hz => ?_
  filter_upwards [hu.cd 2 hz, hv.cd 2 hz] with i hu hv
  exact (P.wave_sub _ hu hv).symm

lemma Dust.modulate (h : Dust U u) (hp : Amp U 1 φ) : Dust U (modulate φ u) :=
  dust.mpr fun d z hz k =>
    (modulate_jet (hp z hz k) (h.amp (d+k) z hz k)).mono (by aprice [])

lemma Dust.demod (h : Dust U u) (hp : Amp U 1 φ) : Dust U (demod φ u) :=
  dust.mpr fun d z hz k =>
    (demod_jet (hp z hz k) (h.amp (d+k) z hz k)).mono (by aprice [])

lemma remod_mild (hp : Amp U 1 φ) (hu : Amp U B (demod φ u)) (hb : PriceOK B) : Mild U u := by
  intro z hz
  simpa only [modulate_demod] using (modulate_all (hp.mild .rfl z hz) (hu.mild hb.poly z hz))

namespace Ride

variable [DecidableEq ι] (r : Ride X ι)

def Runs := ∀ n, r.Fine n

namespace Runs

variable {r} (h : r.Runs)
include h

lemma smallAll : r.c.SmallAll r.L := ⟨fun n => (h n).live, fun n => (h n).small⟩
lemma live : r.c.Live 1 := h.smallAll.live 1 le_rfl

omit [DecidableEq ι] in
lemma phase : Amp r.U 1 r.φ :=
  amplitude.mpr fun n => (Slow.of_cd (h n).φ).weaken (by omega)

omit [DecidableEq ι] in
lemma dust_boost (hu : Dust r.U u) : Dust r.U (r.boost u) :=
  dust.mpr fun d => amplitude.mpr fun n =>
    ((h n).slow_boost le_rfl ((hu.amp (d+1)).slow n)).mono (by aprice [])

omit [DecidableEq ι] in
lemma amp_damp (hu : Amp r.U B u) : Amp r.U (B/K) (r.damp u) :=
  amplitude.mpr fun n => (h n).slow_damp le_rfl (hu.slow n)

omit [DecidableEq ι] in
lemma dust_damp (hu : Dust r.U u) : Dust r.U (r.damp u) :=
  dust.mpr fun d => (h.amp_damp (hu.amp d)).mono (by aprice [K_one])

lemma dust_op (hu : Amp r.U B (demod r.φ u)) (he : Dust r.U (r.P.wave r.l u)) :
    Dust r.U (r.c.Op r.L (demod r.φ u)) := by
  refine (h.dust_damp (he.demod h.phase)).congr fun z hz => ?_
  filter_upwards [(hu.slow 2).cd hz, hz.mem h.live.open'] with i hu hz
  have e := (h 0).acc_eq hz hu
  rw [acc, Physical.acc, modulate_demod] at e
  rw [damp, e]
  exact ((h 0).damp_boost hz _).symm

/-- Solve with a right-hand side (-f) and initial amplitude. Support is
optional; exact silence on a backwards-stable open set. -/
lemma solve [FiniteDimensional ℝ X] (hb : PriceOK B) {Z} (hz : r.c.Quiet Z)
    {g f : Hy (SectionC X ι)}
    (hg : Amp r.c.slice B g) (mg : Ev (∀ x ∈ Z, r.age x = 0 → g x = 0))
    (hf : Amp r.U (K*B) (demod r.φ f)) (mf : Ev (∀ x ∈ Z, f x = 0)) :
    ∃ u : Hy (SectionC X ι), Amp r.U B (demod r.φ u) ∧
      Dust r.U (r.P.wave r.l u + f) ∧
      Ev (∀ x ∈ Z, u x = 0) ∧
      Ev (∀ x, r.age x = 0 → demod r.φ u x = g x) := by
  obtain ⟨d,e⟩ := hb
  change @B = _ at e
  subst B
  let F : Hy (SectionC X ι) := -(demod r.φ f)
  obtain ⟨j, ha, hd⟩ := h.smallAll.solve hg
    ((h.amp_damp (u := F) (fun z hz => (hf z hz).neg)).mono (by aprice []))
  let a : Hy (SectionC X ι) := r.series j g F
  change Amp r.U _ a at ha
  change Dust r.U (r.c.Op r.L a - r.damp F) at hd
  refine ⟨modulate r.φ a, ?_⟩
  simp only [demod_modulate]
  refine ⟨ha, ?_, ?_, .of_forall (r.c.series_seed _ _ _ _)⟩
  · refine ((h.dust_boost hd).modulate h.phase).congr fun y hy => ?_
    filter_upwards [hy.mem h.live.open', (ha.slow 2).cd hy] with i hy ha
    have e : r.boost (r.c.Op r.L a - r.damp F) y =
        demod r.φ (r.P.wave r.l (modulate r.φ a) + f) y := by
      rw [boost, Pi.sub_apply, smul_sub, smul_sub, ← boost, ← boost, (h 0).boost_damp hy F,
        ← (h 0).acc_eq hy ha, acc, Physical.acc]
      simp [F, demod]
    rw [modulate, e, ← modulate, modulate_demod]
  · filter_upwards [mg, mf] with i mg mf
    have mute (x) (hx : x ∈ Z) : F x = 0 := by simp [F, demod, mf x hx]
    intro x hx
    rw [modulate, show a x = 0 from (h 1).quiet le_rfl hz mg mute j x hx, smul_zero]

variable [CompleteSpace X]

lemma unique (hb : PriceOK B) (hu : Amp r.U B (demod r.φ u)) (he : Dust r.U (r.P.wave r.l u))
    (hs : ∀ z : Hy X, InRegion r.U z → Ev (r.age z = 0 → u z = 0)) :
    Dust r.U u := by
  obtain ⟨d,e⟩ := hb
  change @B = _ at e
  subst B
  have hd := h.smallAll.unique hu (fun z hz => (hs z hz).mono fun h eq => by
    rw [demod, h eq, smul_zero]) (h.dust_op hu he)
  simpa only [modulate_demod] using! hd.modulate h.phase

lemma compare (hb : PriceOK B)
    (hu : Amp r.U B (demod r.φ u)) (hv : Amp r.U B (demod r.φ v))
    {f g : Hy (SectionC X ι)}
    (du : Dust r.U (r.P.wave r.l u + f)) (dv : Dust r.U (r.P.wave r.l v + g))
    (df : Dust r.U (f-g))
    (hs : Ev (∀ x ∈ r.U, r.age x = 0 → u x = v x)) :
    Dust r.U (u-v) := by
  refine h.unique hb ((hu.sub hv).congr (fun z _ => .of_forall (smul_sub ..))) ?_ ?_
  · refine ((du.sub dv).sub df).congr fun z hz => ?_
    filter_upwards [(remod_mild h.phase hu hb).cd 2 hz,
      (remod_mild h.phase hv hb).cd 2 hz] with i hu hv
    rw [r.P.wave_sub _ hu hv]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  · intro z hz
    filter_upwards [hs, hz.mem h.live.open'] with i hs hz eq
    rw [Pi.sub_apply, hs z hz eq, sub_self]

omit h in
lemma small_remainder {E : Type*} [NormedAddCommGroup E] {a b : Hy E} {c : E}
    (hb : Near (𝓝 c) b) (ha : ‖a-b‖ ≲ K⁻¹) : Near (𝓝 c) a := by
  have e : Near (𝓝 0) (a-b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    simp only [dist_zero_right]
    by_contra h
    have q : Ev (ε ≤ ‖a-b‖) := (ev_not.mpr h).mono le_of_not_gt
    aprice [ha, q, he, K_big]
  simpa only [zero_add, sub_add_cancel] using e.add hb

lemma leading (hu : Amp r.U 1 (demod r.φ u)) (he : Dust r.U (r.P.wave r.l u)) {x} (hx : x ∈ r.U)
    {b} (hin : Near (𝓝 b) (demod r.φ u (r.track x 0))) :
    Near (𝓝 (Current.up (r.c.frame x) *ᵥ b)) (demod r.φ u x) := by
  have ls := h.smallAll.leading hu (hu.restrict (fun _ hx => hx.1))
    (fun _ _ => .of_forall fun _ => rfl) (h.dust_op hu he) ⟨x, hx, .const _⟩
  rw [h.live.matches_track hx left_mem_uIcc] at ls
  exact small_remainder (hin.map (Micro.cmatVecL _).continuous.continuousAt) ls

end Runs
end Ride

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Waves.Focus.solver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
