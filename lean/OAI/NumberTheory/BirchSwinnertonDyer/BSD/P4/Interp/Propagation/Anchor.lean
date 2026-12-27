module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Ride
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Jets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Venues


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
open BSD.Common BSD.P2
open scoped BSD.Common.Analytic
open Filter Scene DivTable
open Real (exp)
variable {T : Tower} {S U : DivTable T} {C : Scene T}
  {M : C.Mark S} {N : C.Mark U} {σ : Emb} {n : ℕ+}

namespace Anchor
variable {d : ℕ} {B : ℝ}

/-- Recovery with `s+1` jets per center; total `s` is the zero count,
target `o` allocated at least the request or saturated. -/
def Rig (U S : DivTable T) (σ : Emb) (d : ℕ) (B : ℝ)
    (o : U.Index n) (k : ℕ) : Prop :=
  ∃ s : U.Index n → ℕ, ∑ i, s i = d * T.deg n ∧
    (k ≤ s o ∨ s o = d * T.deg n) ∧ U.Safe S σ d (fun i => s i + 1) B

def cost (U S : DivTable T) (n : ℕ+) : ℕ :=
  Fintype.card (U.Index n) + ∑ g, (S.pencil n).start g

variable {o : U.Index n} {k : ℕ}

lemma Rig.single {E D : ℝ} (h : Rig U S σ d B o k) (hE : 0 ≤ E) (he : Fintype.card (S.Mon n d) ≤ exp E)
    (hb : E+B ≤ D) :
    Focus S σ d o k (cost U S n) D := by
  classical
  obtain ⟨s, total, target, safe⟩ := h
  by_cases hok : k ≤ s o
  · -- Bounded-codimension inverse, padding target data by zeros
    let l (i : U.Index n) := if i = o then k else 0
    have pad : U.CanFill S σ d l (cost U S n) D := by
      refine (safe.fill he hb ?_).mono ?_
      · rw [sub_le_iff_le_add, card_rows, Finset.sum_add_distrib, total, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, mul_one]
        have hm : d * T.deg n ≤ Fintype.card (S.Mon n d) + ∑ g, (S.pencil n).start g := by
          rw [← S.pencil_deg]
          exact (Nat.mul_le_mul_right _ (Nat.le_succ d)).trans (Pencil.card_hMon_lower ..)
        unfold cost
        exact_mod_cast (by omega : d * T.deg n + Fintype.card (U.Index n) ≤
          Fintype.card (U.Index n) + (∑ g, (S.pencil n).start g) + Fintype.card (S.Mon n d))
      · intro i
        by_cases hi : i = o
        · subst i
          exact (by simp [l] : l o ≤ k).trans (hok.trans (Nat.le_succ _))
        · simp [l, hi]
    exact pad.focus (by simp [l]) (fun i hn => by simp [l, hn])
  · -- Saturated: kill the finitely many auxiliary rows and take y=z
    have rem : ∑ i ∈ Finset.univ.erase o, s i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)] at total
      have := target.resolve_left hok
      omega
    refine ⟨LinearMap.ker (U.jets S σ (fun _ => 1)), (loss_ker _).trans ?_, fun z hz => ?_⟩
    · rw [Module.finrank_fintype_fun_eq_card, card_rows]
      simp [cost]
      positivity
    · refine ⟨z, (safe z).trans (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hE,hb])) ?_
        (norm_nonneg _) (Real.exp_pos _).le), by simp⟩
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
      rintro ⟨i, j, hj⟩
      change j < s i + 1 at hj
      by_cases hi : i = o
      · subst i
        exact norm_le_pi_norm (o.coeffs S σ k z) ⟨j, by omega⟩
      · have hsi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
          rem i (by simpa)
        have eq := congrFun (LinearMap.mem_ker.mp hz) ⟨i, j, by change j < 1; omega⟩
        change U.jets S σ (fun i => s i + 1) z ⟨i, j, hj⟩ = 0 at eq
        rw [eq, norm_zero]
        exact norm_nonneg _

lemma flex {F K : ℝ} (h : ∀ᶠ d : ℕ in atTop, ∀ (o : U.Index n) (k : ℕ),
    (k:ℝ) ≤ F * o.mult * d → Rig U S σ d (K*d-d) o k) :
    U.Flex S n σ F K := by
  refine ⟨∑ _o : U.Index n, (cost U S n : ℝ), ?_⟩
  filter_upwards [h,S.absorb_mon n zero_lt_one zero_le_one] with d hd he l hl
  rw [mul_one,one_mul] at he
  exact gather fun o => (hd o _ (hl o)).single (by positivity) he (by linarith)

lemma deep {R : Reading S U} {K : ℝ} (hR : R.Agrees σ)
    (h : ∀ n F, 1 ≤ F → U.Flex S n σ F (K*F^2/4)) :
    R.Deep σ K := by
  intro n w hw F hF ε hε
  filter_upwards [(h n F hF).scale hw hF le_rfl hε] with m hm
  obtain ⟨P, hP, hp⟩ := hm
  refine ⟨P, hP, fun z hz o => ?_⟩
  rw [hR.norm]
  exact hp z hz o

variable {m : ℕ} {L : ℝ}

def Readback (U S : DivTable T) (n : ℕ+) (σ : Emb) (m d : ℕ) (L : ℝ) : Prop :=
  ∀ (z : S.Mon n d → ℂ) {A : ℝ}, 0 ≤ A →
    (∀ (i : U.Index n) (j : ℕ), j ≤ 2*m*d → ‖(i.read S σ z).coeff j‖ ≤ A) →
    ‖z‖ ≤ exp (22 * rate m L * d) * A

lemma wide (hc : U.Capped m) {b j : ℕ} (hd : b ≤ d)
    (i : U.Index n) (hj : j < i.mult * (d+b)) : j ≤ 2*m*d := by
  calc
    _ ≤ _ := hj.le
    _ ≤ m * (d+d) := Nat.mul_le_mul (hc i.base) (Nat.add_le_add_left hd _)
    _ = _ := by ring

lemma readback (huu : U.Assay U n σ m L) (hsu : S.Assay U n σ m L)
    (hss : S.Assay S n σ m L) :
    ∀ᶠ d : ℕ in atTop, Readback U S n σ m d L := by
  filter_upwards [huu.recover,hss.recover,hsu.forward_coeff,eventually_ge_atTop 1]
    with d hu' hs' hf hb z A hA hj
  let y : U.Mon n d → ℂ := (U.sections σ).symm (S.sections σ z)
  have eq {V : DivTable T} (i : V.Index n) : i.read U σ y = i.read S σ z := by
    simp only [y, Index.read_eq, LinearEquiv.apply_symm_apply]
  have hy := hu' y hA (fun i j h => by rw [eq]; exact hj i j (wide huu.cap hb i h))
  calc
    ‖z‖ ≤ exp (8 * rate m L * d) * (exp (6 * rate m L * d) * ‖y‖) := by
      refine hs' z (by positivity) ?_
      intro i j h
      rw [← eq]
      exact hf i y j ((wide hss.cap hb i h).trans (by gcongr; decide))
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add]
      exact pay hy hA (le_of_eq (by ring))

open Dipole Ad.RS Metric BasisRatio

open Hops

variable {r : ℝ} {u : Link T C.τ σ}
  {H : Config (((T.X n).bc σ).pts ℂ) (U.Index n)}

lemma thru_recovery (hr : 0 < r) (hrN : r < N.r) (ha : Aligned N u)
    (hits : ∀ i : U.Index n, ∃ G : Ride C u n, G.Hits N i ∧
      ∀ z, (H.hole i).map z = G.g (N.d i.base (r * z)))
    {s : U.Index n → ℕ}
    (recov : Dipole.Recovers H r (fun i => i.mult * d) s B)
    (v : S.Mon n d → ℂ) (i : U.Index n) (j : ℕ) :
    ‖(i.read S σ v).coeff j‖ ≤
      exp B * ‖U.jets S σ (fun i => s i + 1) v‖ / r^j := by
  choose G hit agree using hits
  have center (i : U.Index n) : (H.hole i).center = (T.X n).map σ rfl i.pt := by
    change (H.hole i).map 0 = _
    rw [agree, mul_zero]
    exact hit i
  let V := S.sections σ v
  let g : ((T.X n).bc σ).pts ℂ → ℂ := gr (arm U n σ) V
  let f (i : U.Index n) := (G i).printRef V ∘ N.d i.base
  have hg : HolOn g (punctured H) := by
    intro x hx
    apply gr_hol
    change On U.low ((T.p n).app σ x)
    apply U.on_low
    intro a e
    obtain ⟨i, _, hi⟩ := U.fiber_index _ e
    exact hx i (hi.trans (center i).symm)
  have hf (i : U.Index n) : AnalyticOnNhd ℂ (f i) (closedBall 0 r) :=
    ((G i).anRef ha V _).mono (closedBall_subset_ball hrN)
  have he (i : U.Index n) (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1) :
      f i (r*z) = g ((H.hole i).map z) * (r*z)^(i.mult * d) := by
    rw [agree, mul_comm (g _), pow_mul]
    have hm : (r:ℂ) * z ∈ ball 0 N.r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le hz').trans_lt hrN
    obtain ⟨ho, eq⟩ := (G i).radial ha i.base hm
    simp only [f, Ride.printRef, Function.comp_apply]
    have ne : ((r:ℂ) * z)^U.mult i.base ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hr.ne') hz)
    rw [gr_change V ho ((ratio_ne (arm U n σ) ho).mp (eq.symm ▸ ne)), eq]
  have coef (i : U.Index n) (j : ℕ) :
      ‖(i.read S σ v).coeff j‖ = ‖(taylor 0 (f i)).coeff j‖ :=
    (G i).norm_coeff ha (hit i) V j
  rw [coef]
  refine norm_coeff_taylor hr (hf i) (recov g f hg hf he _ (norm_nonneg _) ?_ i) j
  intro i j hj
  rw [← coef]
  exact norm_le_pi_norm (U.jets S σ (fun i => s i + 1) v) ⟨i, j, Nat.lt_succ_of_le hj⟩

variable {K F Hc : ℝ}

lemma from_config (hr : 0 < r) (hr' : r ≤ 1) (hrN : r < N.r) (ha : Aligned N u)
    (hHc : 1 ≤ Hc) (hc : ConnectedHarnack H Hc)
    (hits : ∀ i : U.Index n, ∃ G : Ride C u n, G.Hits N i ∧
      ∀ z, (H.hole i).map z = G.g (N.d i.base (r * z)))
    (huu : U.Assay U n σ m L) (hsu : S.Assay U n σ m L)
    (hss : S.Assay S n σ m L)
    (hF : 1 ≤ F)
    (hK : 4 * (1 + 22 * rate m L + (Dipole.fee Hc m r + 2*m*(-Real.log r))) ≤ K) :
    U.Flex S n σ F (K*F^2/4) := by
  have hf : 0 ≤ F := by linarith
  have hl := neg_nonneg.mpr (Real.log_nonpos hr.le hr')
  apply flex
  filter_upwards [readback huu hsu hss, eventually_ge_atTop 1] with d read hd o k hk
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast huu.cap.one_le
  have hdr : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm (i : U.Index n) : i.mult ≤ m := huu.cap i.base
  have hk' : (k:ℝ) ≤ F * m * d := hk.trans (by gcongr; exact hm _)
  have lo (i : U.Index n) : (d:ℝ) ≤ ↑(i.mult * d) := by
    exact_mod_cast (Nat.mul_le_mul_right d (show 1 ≤ i.mult from i.pos)).trans'
      (show d ≤ 1*d by simp)
  have hi (i : U.Index n) : ((i.mult * d : ℕ):ℝ) ≤ m * (d:ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right d (hm i)
  obtain ⟨s, total, target, recover⟩ :=
    Dipole.recover hc hHc hmr hr hr' hF hdr lo hi o k hk'
  rw [← Finset.sum_mul, U.sum_mult_index, mul_comm] at total target
  refine ⟨s, total, target, fun v => ?_⟩
  let J := ‖U.jets S σ (fun i => s i + 1) v‖
  have hJ : 0 ≤ J := norm_nonneg (U.jets S σ (fun i => s i + 1) v)
  have hcoef (i : U.Index n) (j : ℕ) (hj : j ≤ 2*m*d) :
      ‖(i.read S σ v).coeff j‖ ≤
        exp (Dipole.fee Hc m r * F^2 * d + (2*m*d)*(-Real.log r)) * J := by
    refine (thru_recovery hr hrN ha hits recover v i j).trans ?_
    rw [div_eq_mul_inv, ← Real.exp_log (pow_pos hr j), Real.log_pow, ← Real.exp_neg,
      mul_right_comm, ← Real.exp_add, ← mul_neg]
    exact pay_mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl)) hJ
  refine (read v (mul_nonneg (Real.exp_pos _).le hJ) hcoef).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine pay_mono ?_ hJ
  have hsquare : 1 ≤ F^2 := one_le_pow₀ hF
  have := huu.rate_pos
  have grow : (22 * rate m L + 2*m*(-Real.log r)) ≤
      (22 * rate m L + 2*m*(-Real.log r)) * F^2 :=
    le_mul_of_one_le_right (by positivity) hsquare
  linarith only [mul_le_mul_of_nonneg_right grow (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hsquare (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hK (show 0 ≤ F^2 * d by positivity)]

end Anchor

public lemma deep_ev (hc : IsCoveringMap C.π) (hm : Radial M) (hn : Radial N) :
    ∀ᶠ K in atTop, ∀ σ (L : Link T C.τ σ), L.Sync S →
      ∀ R : Reading S U, Correct N L R → R.Deep σ K := by
  obtain ⟨r, hr, hr', hrN, Hc, hHc, hp⟩ := Hops.harnack_venues hc hn
  obtain ⟨m, hmu, hms⟩ := ((capped_ev U).and (capped_ev S)).exists
  obtain ⟨L, huu, hsu, hss⟩ := ((assay_ev hn U hmu).and
    ((assay_ev hm U hms).and (assay_ev hm S hms))).exists
  filter_upwards [eventually_ge_atTop
    (4 * (1 + 22 * rate m L + (Dipole.fee Hc m r + 2*m*(-Real.log r))))]
    with K hK σ u hs R hR
  apply Anchor.deep hR.agrees
  intro n F hF
  have hu := hR.aligned.sync
  obtain ⟨H, connected, hits⟩ := hp σ u hu n
  exact Anchor.from_config hr hr' hrN hR.aligned hHc connected hits
    (huu σ u hu hu n) (hsu σ u hs hu n) (hss σ u hs hs n) hF hK

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
