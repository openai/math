module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Net

/-!
# Panel comparison of peaks

Use a common tape realizing any maximizing option. Its tensor
after summing labels is still integral and satisfies a fee bound;
it realizes a net-price lower bound for peaks on every panel.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K α : Type} [Field K] {D : Deck} [NumberField K]
variable {B : TPM.Board D K} {v : Flavor K} {t : ℕ+}

section
variable {θ : ℝ} {W : Stage D θ} [Fintype α]

namespace Tape

def tensorSum (A : Tape K α W) : A.X → K := fun x => ∑ i, A.a x i

private lemma logsum {I : Type} [Fintype I] {f : I → ℝ}
    (h : 0 < ∑ i, f i) {r} (g : ∀ i, f i ≤ Real.exp r) :
    Real.log (∑ i, f i) ≤ mass I + r := by
  rw [Real.log_le_iff_le_exp h, Real.exp_add]
  apply (Finset.sum_le_sum fun i _ => g i).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  gcongr
  rw [mass,Nat.card_eq_fintype_card]
  exact Real.le_exp_log _

lemma fee_bound {C f} {A : Tape K α W}
    (h : A.Good True C t f) (hne : A.tensorSum ≠ 0) (σ : Arch K) :
    (OAI.NumberTheory.RankCircuits.Config.Flavor.arch σ).mass (σ ∘ A.tensorSum) ≤
      C * slow t + (t * f + C + mass α) := by
  let := Fintype.ofFinite A.X
  change Real.log (∑ᶠ x, ‖σ (A.tensorSum x)‖) ≤ _
  rw [finsum_eq_sum_of_fintype]
  refine le_trans (logsum ?_ ?_) (add_le_add h.volume le_rfl)
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨x,Finset.mem_univ _, norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)⟩
  intro x
  rw [tensorSum, map_sum]
  exact growth_sum _ fun _ => h.growth trivial σ ..

def quote (A : Tape K α W) (p : B.Panel v t) :=
  p.net (A.N.map (W.place lo)) (A.w lo) A.tensorSum

lemma cost_here (A : Tape K α W) (p : B.Panel v t) :
    cost (A.render (burner p) (hereAt lo)) =
      if A.tensorSum = 0 then (⊥:EReal) else A.quote p := by
  rw [render_here, cost_burner]
  rfl

lemma formula [TPM.Buckets] {C f} {A : Tape K α W}
    (h : A.Good True C t f) (hne : A.tensorSum ≠ 0) (pc : B.Panel .cold t) :
    TPM.NetPF pc A.N (W.place lo) (A.w lo) A.tensorSum :=
  TPM.Buckets.pf pc _ _ _ _ (A.score lo) hne
    fun _ => IsIntegral.sum _ fun _ _ => h.integral trivial ..

end Tape
end

variable (B) (M : Mesh) {n : ℕ} (hn : 0 < n)
variable [Nonempty α] {x : XCfg D.S K α} [TPM.Buckets]
include hn

section
variable [Fintype α]

private lemma max_tape (hx : x.Valid) :
    ∃ W : Stage D 0, ∃ C, ∀ (t : ℕ+) (v) (p : B.Panel v t),
      ∃ A : Tape K (Fin n → α) W,
        A.Good True C t (n * (fees M).total x) ∧
        A.tensorSum ≠ 0 ∧
        A.quote p = n * high M n p x ∧
        (∀ v (p : B.Panel v t), A.quote p ≤ n * high M n p x) ∧
        ∀ pc pc' : B.Panel .cold t, ∀ s : ℝ, 0 < s →
          s * A.quote pc ≤ n * high M n pc' (scale s x) := by
  obtain ⟨W,C,_,h⟩ := (purePress K).tour_static
    (H:=True) (θ:=0) (M:=M) (n:=n) (fun _ => honestPure) x
  refine ⟨W,C,fun t v p => ?_⟩
  obtain ⟨u,hu,e⟩ := (panel_good M hn p).peak_witness hx.sep
  obtain ⟨A,g,a,q⟩ := h t (burner p) (hereAt lo) u (by simpa [hereAt])
  have e := (A.cost_here p).symm.trans ((congrArg cost a).trans e)
  dsimp only at q
  split at e
  · exact (EReal.coe_ne_bot _ e.symm).elim
  rename_i nz
  refine ⟨A,g,nz,EReal.coe_eq_coe_iff.mp e,fun v p => ?_, fun pc pc' s hs => ?_⟩
  · specialize q (burner p) (hereAt lo)
    rw [show scale (hereAt lo).s x = x by simp [hereAt]] at q
    have z := (panel_good M hn p).le_peak hx.sep q
    have z := ((A.cost_here p).trans (ite_eq_right nz)).ge.trans z
    exact EReal.coe_le_coe_iff.mp z
  specialize q (burner pc') ⟨lo,s,hs.le⟩
  have z := (panel_good M hn pc').le_peak (hx.scale hs.le).sep q
  change cost (A.render (burner pc') ⟨lo,s,hs.le⟩) ≤ _ at z
  unfold Tape.tensorSum at nz
  simp only [Tape.render, cost_burner, ite_eq_right nz] at z
  rw [Tape.quote, ← (Tape.formula g nz pc).cold pc' hs]
  exact EReal.coe_le_coe_iff.mp z

end

variable {B} [Finite α]

private lemma high_scale_ge (hx : x.Valid)
    (pc pc' : B.Panel .cold t) {s : ℝ} (hs : 0 < s) :
    s * high M n pc x ≤ high M n pc' (scale s x) := by
  let := Fintype.ofFinite α
  obtain ⟨_,_,h⟩ := max_tape B M hn hx
  obtain ⟨A,_,_,e,_,h⟩ := h t _ pc
  specialize h pc pc' s hs
  rw [e, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

lemma high_scale (hx : x.Valid)
    (pc pc' : B.Panel .cold t) {s : ℝ} (hs : 0 < s) :
    high M n pc' (scale s x) = s * high M n pc x := by
  refine le_antisymm ?_ (high_scale_ge M hn hx pc pc' hs)
  have h := high_scale_ge M hn (hx.scale hs.le) pc' pc (inv_pos.mpr hs)
  rwa [scale_scale (by positivity) hs.le, inv_mul_cancel₀ hs.ne', scale_one,
    inv_mul_le_iff₀ hs] at h

lemma high_same (hx : x.Valid) (pc pc' : B.Panel .cold t) :
    high M n pc x = high M n pc' x := by
  simpa using high_scale M hn hx pc' pc zero_lt_one

lemma high_fin_le (hx : x.Valid) (pc : B.Panel .cold t)
    (v : FinPlace K) (p : B.Panel (.fin v) t) :
    high M n p x ≤ high M n pc x := by
  let := Fintype.ofFinite α
  obtain ⟨_,_,h⟩ := max_tape B M hn hx
  obtain ⟨A,g,nz,e,a,_⟩ := h t _ p
  exact le_of_mul_le_mul_left (e.ge.trans (((Tape.formula g nz pc).fin v p).trans (a _ pc)))
    (by positivity)

omit hn [TPM.Buckets] in
lemma pnat_real : Tendsto (fun t : ℕ+ => (t : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).mono fun _ ht =>
      le_trans (Nat.le_succ n) ht)

omit hn [TPM.Buckets] in
lemma slow_sublinear : Tendsto (fun t : ℕ+ => slow t / t) atTop (𝓝 0) := by
  simpa [slow, add_div] using!
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop pnat_real).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp pnat_real)

variable (B) in
lemma high_arch_le (hx : x.Valid) :
    ∃ δ : ℕ+ → ℝ, Tendsto δ atTop (𝓝 ((fees M).total x)) ∧
      ∀ t (pc : B.Panel .cold t) (σ : Arch K) (p : B.Panel (.arch σ) t),
        high M n p x ≤ high M n pc x + δ t := by
  let := Fintype.ofFinite α
  obtain ⟨_,C,h⟩ := max_tape B M hn hx
  let e t := C * (slow t / t) + (C + mass (Fin n → α))/(t : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (slow_sublinear.const_mul C).add
      ((tendsto_const_nhds (x:=C+mass (Fin n → α))).div_atTop pnat_real)
  refine ⟨fun t => (fees M).total x + e t / n, by
    simpa using (he.div_const (n:ℝ)).const_add ((fees M).total x), ?_⟩
  intro t pc σ p
  obtain ⟨A,g,nz,eq,a,_⟩ := h t _ p
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← eq, mul_add]
  refine ((Tape.formula g nz pc).arch σ p).trans (add_le_add (a _ pc) ?_)
  apply (div_le_div_of_nonneg_right (Tape.fee_bound g nz σ) (by positivity)).trans
  dsimp only [e]
  apply le_of_eq
  field_simp
  ring

omit [TPM.Buckets] in
lemma high_nn (hx : x.Valid) (p : B.Panel v t) : 0 ≤ high M n p x :=
  (panel_good M hn p).peak_nn hx.sep

variable (B)

lemma high_bounded (hx : x.Valid) (v : Flavor K) (t) :
    Mean.Bounded (fun p : B.Panel v t => high M n p x) := by
  obtain ⟨δ,_,h⟩ := high_arch_le B M hn hx
  obtain ⟨pc⟩ := (B.μ .cold t).nonempty
  refine ⟨high M n pc x + max 0 (δ t), fun p => ?_⟩
  rw [abs_of_nonneg (high_nn M hn hx p)]
  have u := le_add_of_nonneg_right (a:=high M n pc x) (le_max_left 0 (δ t))
  cases v with
  | cold => exact (high_same M hn hx p pc).le.trans u
  | fin v => exact (high_fin_le M hn hx pc v p).trans u
  | arch σ => exact (h t pc σ p).trans (by gcongr; exact le_max_right ..)

lemma high_pf (hx : x.Valid) (s : Finset (FinPlace K)) (pc : B.Panel .cold t) :
    ∑ v ∈ s, (high M n pc x - (B.μ (.fin v) t).avg (fun p => high M n p x)) ≤
      ∑ σ, ((B.μ (.arch σ) t).avg (fun p => high M n p x) - high M n pc x) := by
  let := Fintype.ofFinite α
  obtain ⟨_,_,h⟩ := max_tape B M hn hx
  obtain ⟨A,g,nz,e,a,_⟩ := h t _ pc
  have u := (Tape.formula g nz pc).pf s _ a
    (fun v => (high_bounded B M hn hx v t).const_mul _)
  unfold Tape.quote at e
  simp only [e, Mean.const_mul, ← mul_sub, ← Finset.mul_sum] at u
  exact le_of_mul_le_mul_left u (by positivity)

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
