module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
import OAI.NumberTheory.Langlands.BlochKato.SR.Reels
import OAI.NumberTheory.Langlands.BlochKato.SR.Strip.Train.Haul
import OAI.NumberTheory.Langlands.BlochKato.SR.Grows.Growth
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-! # Recurrence (§46) -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Real Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {k : ℕ} {δ : ℝ}

namespace Strip.Train
open Barrier

lemma gets_ready (T : Strip) (R : Spectrum ι)
    (hk : 8 ≤ (k:ℝ)) (hd : 0 < δ) (hs : δ*k ≤ 1/100) {c} (hc : 0 < c) :
    ∃ v, 0 < v ∧ ∀ᶠ n : ℝ in atTop, Ready T R k δ c v n := by
  obtain ⟨v,vp,hv⟩ := reels R k δ c hk hd (by nlinarith) hc
  have gain := gain_pos hd
  have little : Tendsto (fun n => v/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have little' : Tendsto (fun n => 67*exp (3*k)*(v/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using little.const_mul (67*exp (3*k))
  have slack : Tendsto (fun n => exp (-δ*n)*n^2) atTop (𝓝 0) :=
    ((Grows.e (-δ)).mul Grows.arg.sq).vanish (by linarith)
  have hr : ∀ᶠ n : ℝ in atTop, ∀ l ∈ Set.Icc 8 k, ∀ (y : R.M.Space) B,
      0 < B → ‖y‖ ≤ exp (2*k*n)*B →
      ∃ A : Reel R l δ c v n, ⟪R.M.vec A.F, y⟫ ≤ exp (-n)*B :=
    (eventually_all_finite (Set.finite_Icc ..)).mpr fun l hl =>
      hv l (by exact_mod_cast hl.1) (by exact_mod_cast hl.2)
  refine ⟨v,vp,?_⟩
  filter_upwards [hr, eventually_ge_atTop 10, little.eventually (ge_mem_nhds zero_lt_one),
    little'.eventually (ge_mem_nhds gain),
    slack.eventually (ge_mem_nhds (sq_pos_of_pos vp)),
    (Grows.c (2*T.M+1)).bound (b := k) (by linarith)]
    with n reel large a b s huge
  have np : 0 < n := by linarith
  refine ⟨⟨hk,hd,hs,by positivity,a,large,b⟩, ?_, huge, fun l l8 lk => reel _ ⟨l8,lk⟩⟩
  rw [div_pow]
  exact (le_div_iff₀ (by positivity)).mpr s

lemma endpoint (k g v : ℝ) (hk : 0 < k) (hg : 0 < g) (hv : 0 < v) :
    ∃ C, ∀ᶠ n in atTop, ∃ j : ℕ,
      (j:ℝ) ≤ n^3 ∧ 2*k*n ≤ g*(v/n)*j ∧ (j:ℝ)/n^2 ≤ C := by
  let d := 2*k / (g*v)
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d+1,?_⟩
  filter_upwards [eventually_ge_atTop (d+1)] with n hn
  let j := ⌈d*n^2⌉₊
  have np : 0 < n := by linarith
  have cap : (j:ℝ) ≤ (d+1)*n^2 := (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ d*n^2)).le.trans (by nlinarith)
  refine ⟨j, cap.trans ?_, ?_, (div_le_iff₀ (by positivity)).mpr cap⟩
  · exact (mul_le_mul_of_nonneg_right hn (sq_nonneg n)).trans_eq (by ring)
  · calc
      _ = g*(v/n)*(d*n^2) := by unfold d; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

end Strip.Train

namespace Ports

variable {G : Ground} {p : Ports ι G} {A : Device R → Prop} {K : ℝ}

public theorem Prepared.recurrence_y
    (h : p.Prepared A k δ K)
    (hk : 100 ≤ (k:ℝ)) (hd : 0 < δ) (hs : δ*k ≤ 1/100) (cl : CompleteLayers A) :
    ∃ C, ∀ᶠ n : ℝ in atTop, ∃ y, dist y G.o ≤ C ∧
      -1 ≤ p.H y (exp (-(k:ℝ)*n)) (-(4*k*n)) ∧
      -exp n ≤ p.H y (exp (-(k:ℝ)*n)) (-(100*n)) := by
  obtain ⟨T,L,c,uses,cpos,tr⟩ := h.recurrence
  obtain ⟨w,resp⟩ := cl _ _ uses
  have k8 : 8 ≤ (k:ℝ) := by linarith
  obtain ⟨v,vp,ready⟩ := Strip.Train.gets_ready T R k8 hd hs cpos
  obtain ⟨D,en⟩ := Strip.Train.endpoint k _ _ (by linarith) (Barrier.gain_pos hd) vp
  refine ⟨T.C*(1+D),?_⟩
  filter_upwards [tr, ready, en, T.roof p k8] with n htr s hlast roof
  obtain ⟨t,lit⟩ := htr
  obtain ⟨j,hj,time,cap⟩ := hlast
  have np : 0 < n := by linarith [s.small.long]
  refine ⟨t.y j, (t.move j).trans (mul_le_mul_of_nonneg_left
    (by linarith) T.C_pos.le), ?_, ?_⟩
  · rw [show -(4*(k:ℝ)*n) = -2*(2*k*n) by ring]
    exact (t.cold j (by nlinarith : 16*n ≤ 2*k*n)).trans
      (p.D.d.h.M_mono (exp_pos _) (exp_le_exp.mpr (by nlinarith)) _)
  · have table := Strip.Train.table np lit s (roof t np) resp
    have ok : Barrier.Lane k n k (50*n) :=
      ⟨⟨by exact_mod_cast k8,le_rfl⟩, by linarith, by nlinarith⟩
    have fin := (table.bound s.small j hj _ _ ok).trans (Barrier.final s.small time (by linarith))
    rw [Strip.Train.debt] at fin
    rw [show -(100*n) = -2*(50*n) by ring]
    linarith [show 0 ≤ Strip.noon n from (exp_pos _).le]

end Ports
end OAI.NumberTheory.Langlands.BlochKato.SR
