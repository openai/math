module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatEgAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Focus

/-!
# Half-wave generator: Weyl reordering and propagation prerequisites

For Egorov (V.D1). The construction uses the left symbol; this file
puts the generator into exact Weyl form. The global symmetric part
needed for energy is small even after losing sub-power budget. We
also need sharper estimates on real and imaginary parts separately,
at the reference frequency: expand the reordering symbol in local
terms with alternating parity, charging a full extra power in the
remainder for budget upgrade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "M" => Mat 10 10

namespace Recenter
open scoped Ultra.Grow

/-! ## Low order terms -/

local notation "σ" => Mix.mk (- (1/2)) 0 0 0

variable {s : Spot} {A : Hy ℝ}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def pair (i : Fin 3) : Sym E →ₗ[ℝ] Sym E :=
  (sd (ey i.succ)).comp (sd (eξ i))

/-- Mixed derivative, linear version. -/
def twirl : Sym E →ₗ[ℝ] Sym E := ∑ i, pair i

theorem twirl_apply (f : Sym E) : twirl f = ∑ i, pair i f := LinearMap.sum_apply ..

theorem twirl_map (L : E →L[ℝ] F) (f : Sym E) :
    twirl (sMap L f) = sMap L (twirl f) := by
  simp only [twirl_apply, pair, LinearMap.comp_apply, sd_map, map_sum]

variable {f g : Hy (Sym E)}

theorem freq (h : Size s A f) (i : Fin 3) :
    Size s (A * s.p⁻¹) (sd (eξ i) f) := by
  refine h.sd ?_
  simp [eξ, dil_apply, Prod.norm_def, norm_smul]
  fgrow []

theorem paired (h : Size s A f) (i : Fin 3) :
    Size s (A * s.μ) (pair i f) := by
  have hx := (freq h i).δ i.succ
  simp only [δ_apply, Chart.rate, ite_eq_right (Fin.succ_ne_zero i), one_smul] at hx
  exact hx.mono (by unfold Spot.μ; fgrow [])

theorem twirled (h : Size s A f) : Size s (A * s.μ) (twirl f) := by
  simp only [twirl_apply]
  exact Size.sum (fun i _ => paired h i)

theorem actual (h : Size s A f) (he : Coin s g f) (i : Fin 3) :
    Coin s (fun t => px i (pξ i (g t))) (pair i f) := by
  have e : Coin s (fun t => pξ i (g t)) (sd (eξ i) f) :=
    Coin.slice (L := ContinuousLinearMap.id ℝ E) he h _
  have hp := Coin.slice_x (L := ContinuousLinearMap.id ℝ E) e (freq h i) i
  simp only [δ_apply, Chart.rate, ite_eq_right (Fin.succ_ne_zero i), one_smul] at hp
  exact hp

end

theorem div_twirl {f : Hy (Sym ℝ)} (h : Size s A f) : Coin s (divξ f) (twirl f) := by
  refine (Here.all (fun i => actual h .rfl i)).imp ?_
  intro _ t z ht
  simp only [divξ, twirl_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => ht i)

theorem step (k : ℕ) (z : PS 3) (F : MSym 3 SymIx SymIx) :
    mixIter σ (k+1) (fun u v => u z * v z) F (fun _ => (1 : CM SymIx SymIx)) =
      ∑ i, (Complex.I/2) •
        mixIter σ k (fun u v => u z * v z) (px i (pξ i F)) (fun _ => (1 : CM SymIx SymIx)) := by
  rw [mixIter, Function.iterate_succ_apply', mixD]
  simp [mixIter, div_eq_mul_inv, mul_comm]

def coeff (k : ℕ) (F : Gen) : Gen := fun t => mixTerm σ k (F t) (fun _ => 1)

theorem expansion {F G : Hy Gen} (h : Size s A F) (he : Coin s G F) (k : ℕ) :
    Here s (fun t z =>
      mixIter σ k (fun u v => u z * v z) (G t) (fun _ => (1 : CM SymIx SymIx)) =
        (Complex.I/2)^k • ((twirl ^ k) F t z)) := by
  induction k generalizing F G A with
  | zero =>
    simpa only [mixIter, Function.iterate_zero_apply, Matrix.mul_one, pow_zero, one_smul] using! he
  | succ k ih =>
    refine (Here.all (fun i => ih (paired h i) (actual h he i))).imp ?_
    intro _ t z ht
    rw [step, pow_succ', pow_succ, Module.End.mul_apply]
    rw [twirl_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht, smul_smul]

theorem second {F : Hy Gen} (h : Size s A F) :
    Coin s (coeff 1 F + coeff 2 F)
      ((Complex.I/2) • twirl F - (1/8 : ℝ) • twirl (twirl F)) := by
  refine ((expansion h .rfl 1).both (expansion h .rfl 2)).imp ?_
  rintro _ t z ⟨h₁,h₂⟩
  simp only [coeff, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, mixTerm]
  rw [h₁,h₂,smul_smul,smul_smul, pow_one, pow_one, div_pow, Complex.I_sq, pow_two twirl,
    Module.End.mul_apply]
  rw [sub_eq_add_neg, ← neg_smul, ← Complex.coe_smul]
  norm_num [Nat.factorial]

def corrections (F : Gen) : Gen :=
  (1/2 : ℝ) • (Complex.I • twirl F) - (1/8 : ℝ) • twirl (twirl F)

theorem correction_re (F : Gen) :
    sMap real (corrections F) =
      (1/2 : ℝ) • -twirl (sMap imag F) - (1/8 : ℝ) • twirl (twirl (sMap real F)) := by
  have hi (G : Gen) : sMap real (Complex.I • G) = -sMap imag G :=
    funext fun _ => funext fun _ => real_I _
  simp only [corrections, map_sub, map_smul, hi, twirl_map]

theorem correction_im (F : Gen) :
    sMap imag (corrections F) =
      (1/2 : ℝ) • twirl (sMap real F) - (1/8 : ℝ) • twirl (twirl (sMap imag F)) := by
  have hi (G : Gen) : sMap imag (Complex.I • G) = sMap real G :=
    funext fun _ => funext fun _ => imag_I _
  simp only [corrections, map_sub, map_smul, hi, twirl_map]

theorem tidy (G : Gen) :
    (Complex.I/2) • twirl G - (1/8 : ℝ) • twirl (twirl G) = corrections G := by
  rw [corrections, ← Complex.coe_smul (1/2 : ℝ), smul_smul]
  push_cast
  rw [one_div_mul_eq_div]

def dReal (H : Sym ℝ) (F W : Gen) : Sym M :=
  sMap real W - sMap real F - (1/2 : ℝ) • sMap idMat (twirl H)

theorem dReal_eq (H : Sym ℝ) (F W : Gen) :
    dReal H F W =
      sMap real (W - F - corrections F) -
        (1/2 : ℝ) • twirl (sMap imag F + sMap idMat H) -
        (1/8 : ℝ) • twirl (twirl (sMap real F)) := by
  simp only [dReal, map_sub, correction_re, map_add, twirl_map, smul_add, smul_neg]
  abel

theorem symmetric_eq (H : Sym ℝ) (F W : Gen) :
    sMap real (W + sMap tr W) =
      (sMap real (F + sMap tr F) + sMap idMat (twirl H)) +
      dReal H F W + sMap tr (dReal H F W) := by
  have ht (a : Gen) : sMap real (sMap tr a) = sMap tr (sMap real a) := rfl
  have hu (a : Sym ℝ) : sMap tr (sMap idMat a) = sMap idMat a := by
    funext t z
    change (a t z • (1:M))ᵀ = _
    rw [transpose_smul, transpose_one]
    rfl
  simp only [dReal, map_add, map_sub, map_smul, hu, ht]
  module

theorem inherit_size {H : Hy (Sym ℝ)} {F W : Hy Gen}
    (hq : s.q ≲[s.b] 1)
    (hh : Size s (s.c.D*s.p) H)
    (hf : Size s (s.c.D*s.p) F)
    (hr : Size s s.c.D (sMap real F))
    (hi : Size s (s.c.D/s.p) (sMap imag F + sMap idMat H))
    (hs : Size s (s.c.D/s.p^2) (sMap real (F + sMap tr F) + sMap idMat (divξ H)))
    (he : Size s (s.c.D/s.p^2) (W - F - corrections F)) :
    Size s s.c.D (sMap real W) ∧
      Size s (s.c.D/s.p^2) (sMap real (W + sMap tr W)) ∧
      Size s (s.c.D/s.p) (sMap imag W + sMap idMat H) := by
  have hp := s.qlo.trans s.sep
  have hm : s.μ ≲[s.b] s.p⁻¹ := by unfold Spot.μ; fgrow [hq]
  have hd : Size s (s.c.D/s.p^2) (dReal H F W) := by
    simp only [dReal_eq]
    exact ((he.map real).sub (((twirled hi).mono (by fgrow [hm])).scale (1/2 : ℝ))).sub
      (((twirled (twirled hr)).mono (by fgrow [hm])).scale (1/8 : ℝ))
  refine ⟨?_,?_,?_⟩
  · have he' : Size s s.c.D (dReal H F W) := hd.mono (by fgrow [hp])
    refine ((he'.add hr).add
      ((((twirled hh).map idMat).mono (by fgrow [hm])).scale (1/2 : ℝ))).eq ?_
    intro; rw [dReal]; abel
  · have hs' : Size s (s.c.D/s.p^2) (sMap real (F + sMap tr F) + sMap idMat (twirl H)) :=
      hs.congr ((div_twirl hh).symm.here.imp fun t z e => by
        simp only [Pi.add_apply, sMap_apply, e])
    exact ((hs'.add hd).add (hd.map tr)).eq (fun [_] => symmetric_eq ..)
  · have hc : Size s (s.c.D/s.p) (sMap imag (corrections F)) := by
      simp only [correction_im]
      exact (((twirled hr).mono (by fgrow [hm])).scale (1/2 : ℝ)).sub
        (((twirled (twirled (hf.map imag))).mono (by fgrow [hm])).scale (1/8 : ℝ))
    refine ((hi.add hc).add ((he.map imag).mono (by fgrow [hp]))).eq ?_
    intro; rw [map_sub, map_sub]; abel

/-! ## Remainder -/

def centeredSymbol (K : ℝ) (F : Gen) : Gen :=
  fun t => reorder K (1/2) (F t)

def tail (K : ℝ) (F : Gen) : Gen :=
  fun t => mixError K σ 4 (F t) (fun _ => 1)

theorem decompose (K : ℝ) (F : Gen) :
    centeredSymbol K F - F - (coeff 1 F + coeff 2 F) = tail K F + coeff 3 F := by
  funext t
  simp only [centeredSymbol, coeff, tail, Pi.sub_apply, Pi.add_apply]
  rw [mixError_succ, sub_add_cancel, mixError_succ, mixError_succ, mixError_reorder]
  abel

theorem local_result {H : Hy (Sym ℝ)} {F : Hy Gen} {K : Hy ℝ}
    (hq : s.q ≲[s.b] 1)
    (hh : Size s (s.c.D*s.p) H)
    (hf : Size s (s.c.D*s.p) F)
    (hr : Size s s.c.D (sMap real F))
    (hi : Size s (s.c.D/s.p) (sMap imag F + sMap idMat H))
    (hs : Size s (s.c.D/s.p^2) (sMap real (F + sMap tr F) + sMap idMat (divξ H)))
    (ht : Size s (s.c.D/s.p^2) (tail K F)) :
    Size s s.c.D (sMap real (centeredSymbol K F)) ∧
      Size s (s.c.D/s.p^2) (sMap real (centeredSymbol K F + sMap tr (centeredSymbol K F))) ∧
      Size s (s.c.D/s.p) (sMap imag (centeredSymbol K F) + sMap idMat H) := by
  have h3 : Size s (s.c.D/s.p^2) (coeff 3 F) :=
    (hf.good.mixTerm (TGoodAt.const (v := fun [_] => (1 : CM SymIx SymIx)) (.const _))
      s.nr s.np s.nq σ 3).mono (by fgrow [hq])
  refine inherit_size hq hh hf hr hi hs ((ht.add h3).congr ((second hf).here.imp ?_))
  intro _ t z e
  rw [tidy] at e
  simp only [← decompose, Pi.sub_apply, e]

variable [Freq] [Later] {c : Hy Chart} {p : Hy ℝ}
variable {F : Hy Gen} {H : Hy (Sym ℝ)} {b : Budget}

/-- The initial generator is in the band on the entire annulus. -/
theorem band (hc : Chart.Valid c) (hp : High p) (h : Left c p b H F) (t : Hy ℝ) :
    TBand p 1 p F t :=
  ((h.full.band t).mono (by fgrow [hc.dSub])).band hp.scale .one hp.tame

variable [HardAPI]

theorem tail_band (hc : Chart.Valid c) (hp : High p)
    (h : Left c p b H F) (t : Hy ℝ) :
    TBand p 1 (p⁻¹^3) (tail capFreq F) t :=
  (TBand.mixError (fun s _ => band hc hp h s)
    (fun _ _ => .const (v := fun [_] => (1 : CM SymIx SymIx)) (.const _) .one)
    hp.gap hp.tame .one σ 4).mono (by fgrow [])

theorem match_center (hc : Chart.Valid c) (hp : High p)
    (hb : b ≤ subpow) (h : Left c p b H F)
    (t : Hy ℝ) (z : Hy (PS 3)) (hz : ‖z.2‖ ≐[b] p) :
    Matches b c.D p H (centeredSymbol capFreq F) t z := by
  let spot : Spot :=
    { b, c, p, z := (t,z), q := 1, r := c.D,
      qlo := .rfl, sep := by ugrow [hp.large], nD := by ugrow [hc.dSub], time := by ugrow [] }
  have ht : Size spot (c.D/p^2) (tail capFreq F) := by
    have he := (tail_band hc hp h t).good z.1 z.2 (by ugrow [hz,hb])
    have he' := he.rescale (r' := c.D) ev_one_ne hp.tame.nz ev_one_ne hc.dSub.2 .rfl .rfl
    change TGoodAt b c.D p 1 (c.D/p^2) _ t z.1 z.2
    intro k
    have hk := he'.jet k
    exact ⟨hk.cd, by ugrow [hk.bound, hc.dSub, hp.large]⟩
  obtain ⟨hr, hs, hi⟩ := local_result (s := spot) (H := H) .rfl
    (h.ham.good _ _ _ hz) (h.full.good _ _ _ hz) (h.re.good _ _ _ hz)
    (h.im.good _ _ _ hz) (h.sym.good _ _ _ hz) ht
  exact ⟨h.ham.good _ _ _ hz, hr, hs, hi⟩

/-! ## Energy -/

end Recenter

namespace Recenter

theorem force (K : ℝ) (S : Set (Λ 3 × SymIx)) (g : MSym 3 SymIx SymIx) :
    boxGen K S g + adj (boxGen K S g) = boxGen K S (g + fun z => (g z)ᴴ) := by
  rw [map_add]
  congr 1
  change adj (projOp S ∘ₗ op K (1/2) g ∘ₗ projOp S) = _
  rw [adj_projOp_comp, adj_comp_projOp, adj_op_half]
  rfl

theorem plus (h : ℝ) (a : CM SymIx SymIx) :
    a + aᴴ = cx ((a + aᵀ).map Complex.re) +
      Complex.I • cx ((a.map Complex.im + h • 1) - tr (a.map Complex.im + h • 1)) := by
  rw [tr_apply, transpose_add, transpose_smul, transpose_one, add_sub_add_right_eq_sub]
  refine Matrix.ext fun i j => ?_
  change a i j + starRingEnd ℂ (a j i) =
    ((a i j + a j i).re : ℂ) + Complex.I * (((a i j).im - (a j i).im : ℝ) : ℂ)
  apply Complex.ext <;> simp [sub_eq_add_neg]

variable [Freq] [Later] {c : Hy Chart} {p : Hy ℝ}
variable {H : Hy (Sym ℝ)}

theorem low_sym (hc : Chart.Valid c) (hp : High p)
    {G : Hy Gen} (t : Hy ℝ) (hb : TBand p 1 p G t)
    (hm : ∀ z : Hy (PS 3), ‖z.2‖ ≐ₛ p → Matches subpow c.D p H G t z) :
    TBand p 1 p⁻¹ (G + fun s z => (G s z)ᴴ) t := by
  refine ⟨hb.reg.add hb.reg.conjTranspose, fun x ξ hξ => ?_⟩
  have hs := hm (x,ξ) hξ
  have hi := hs.im.sub (hs.im.map tr)
  have hr := hs.sym.mono (B := c.D/p) (by fgrow [hp.large])
  refine TGoodAt.rescale (r := c.D) ?_ (by fgrow [hc.dSub]) hp.tame.nz ev_one_ne
    hc.dSub.1 .rfl .rfl
  refine (((hr.map cx).add ((hi.map cx).const_smul_std Complex.I)).mono
    (B := p⁻¹) (by fgrow [hc.dSub])).congr ?_
  exact .of_forall (fun [_] => .of_forall fun w => plus (H w.1 w.2) _)

variable [PacketAPI] [SymbolAPI]

theorem ring (hc : Chart.Valid c) (hp : High p) {G : Hy Gen}
    (t : Hy ℝ) (hb : TBand p 1 p G t)
    (hm : ∀ z : Hy (PS 3), ‖z.2‖ ≐ₛ p → Matches subpow c.D p H G t z) :
    RingGen p (box c p) G t := by
  have hg := box_gate hc hp
  refine ⟨hg,hb,?_⟩
  obtain ⟨C,hC,_,h⟩ :=
    ((low_sym hc hp t hb hm).slice.boxGen_bd hp.gap hp.tame.inv hg).out
  have e : Ev (C * |p⁻¹| ≤ 1) := by fgrow [hC,hp.large]
  filter_upwards [h,e] with _ h e
  rw [force]
  exact h.mono e

variable [HardAPI]

theorem centered (hc : Chart.Valid c) (hp : High p)
    {F : Hy Gen} (h : Left c p subpow H F) :
    Centered c p H F (centeredSymbol capFreq F) where
  quant := .of_forall fun [_] t => by
    simpa only [sub_zero] using! op_reorder capFreq 0 (1/2) (F t)
  ring t := ring hc hp t
    (TBand.reorder (fun s _ => band hc hp h s) hp.gap hp.tame (1/2))
    (match_center hc hp le_rfl h t)
  good _ _ hb h := match_center hc hp hb h

end Recenter

public theorem supplyCenter [PacketAPI] [HardAPI] [SymbolAPI] : CenterAPI where
  center hc hp h := ⟨_, Recenter.centered hc hp h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Wave.supplyCenter

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
