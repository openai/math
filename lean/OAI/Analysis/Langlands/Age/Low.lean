module

public import OAI.Analysis.Langlands.Age.WalkLimit
import OAI.Analysis.Langlands.Age.Recovery
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Profiles with finitely many surviving frequencies
-/

public section
noncomputable section

open MeasureTheory Filter Multiplicative Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

@[expose] def notes (μ : Measure ℝ) := {t : ℝ | t ≠ 0 ∧ μ.real {t} ≠ 0}

variable (Z : UDual G → Measure ℝ)

/-- Sparseness off zero and scalar gap at zero. -/
structure Sparse : Prop where
  gap : (Z 1).real {0} = 0
  sum (ρ) : Summable (fun i : notes (Z ρ) => Walk.fee i)

/-- All surviving frequencies are in s. -/
@[expose] def Low (s : Finset ℝ) (f : Age G) : Prop :=
  ∀ ρ t, (Z ρ).real {t} ≠ 0 → t ∉ s → f.sample ρ t = 0

variable {Z} {M : Score G} {s : Finset ℝ} {f : Age G}

theorem Score.Atoms.barrier (h : M.Atoms Z) (s : Sparse Z) :
    ∃ f : Age G, f.Scalar ∧ Continuous f ∧ Age.barrier G ≤ f ∧ M.Null f := by
  have cb : Continuous (Age.barrier G) := (continuous_sig_iff _).mp continuous_tail
  have sb : (Age.barrier G).Scalar := by
    intro z
    rw [apply_eq, apply_eq _ (z.1,1), sig_barrier,sig_barrier]
    rfl
  obtain ⟨g,l,c,z,_⟩ := Walk.exists_limit_zeros cb
    (fun i : notes (Z 1) => i.prop.1) (s.sum 1) le_rfl
  have sg := l.scalar sb
  have n : M.Null g := by
    refine (h.null_iff _).mpr fun ρ t ht => ?_
    by_cases e : ρ = 1
    · subst ρ
      exact z 1 ⟨t,fun e => ht (e.symm ▸ s.gap),ht⟩
    · exact sg.sample_trivial e t
  exact ⟨_,(fun x => congrArg (_ * ·) (sg x)),continuous_const.mul c,l.barrier,n.smul _⟩

theorem Score.Atoms.co_final (h : M.Atoms Z) (s : Sparse Z) (f : Age G) :
    ∃ b : Age G, f ≤ b ∧ Continuous b ∧ M.Null b := by
  obtain ⟨a,-,ca,l,n⟩ := h.barrier s
  obtain ⟨c,hc,b⟩ := abs_le_barrier f
  exact ⟨_,(le_abs_self f).trans (b.trans (smul_le_smul_of_nonneg_left l hc)),
    continuous_const.mul ca,n.smul c⟩

open scoped Frobenius in
theorem Score.Atoms.annihilates (h : M.Atoms Z) (s : Sparse Z) : ∃ C, M.Annihilates C := by
  let d := ∑' i : notes (Z 1), Walk.fee i
  obtain ⟨W,c,z⟩ := Walk.zeros_seq
    (fun i : notes (Z 1) => i.prop.1) (s.sum 1) (le_rfl (a := d))
  refine ⟨fun a => 2 * Real.exp (a^2*d),fun a _ f sf ε ep => ?_⟩
  have t : Tendsto (fun n => ‖M.vec ((W n).act f)‖ ^ 2) atTop (𝓝 0) := by
    have eq n := (h.multiplier f _ _ (Walk.sample_act (W n) f)).tsum_eq.symm
    simp_rw [eq]
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∑' _ : UDual G × ℝ, (0:ℝ)) by simp]
    refine tendsto_tsum_of_dominated_convergence (h f).summable ?_ (Eventually.of_forall ?_)
    · rintro ⟨ρ,t⟩
      by_cases r : ρ = 1
      · subst ρ
        by_cases e : (Z 1).real {t} = 0
        · simp [atom,e]
        have ht := z ⟨t,(fun ht => e (ht.symm ▸ s.gap)),e⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht] with n hn
        simp [show (W n).symbol t = 0 from hn]
      · simp [atom,sf.sample_trivial r]
    · rintro n ⟨ρ,t⟩
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (atom_nonneg ..))]
      exact mul_le_of_le_one_left (atom_nonneg ..)
        (pow_le_one₀ (norm_nonneg _) (Walk.norm_symbol ..))
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (pow_pos ep 2))).exists
  have hn' : ‖M.vec ((W n).act f)‖ < ε := lt_of_pow_lt_pow_left₀ _ ep.le hn
  let e := (Fintype.equivFin (W n).I).symm
  refine ⟨_,fun i => (W n).p (e i),fun i => (W n).x (e i),
    fun _ => (W n).nonneg _,(e.sum_comp _).trans (W n).total,?_,?_⟩
  · dsimp only; rw [e.sum_comp (fun i => (W n).p i * Real.exp (a * |(W n).x i|))]
    exact (c n).abs a
  · dsimp only; rw [e.sum_comp (fun i => (W n).p i • M.vec (f.slide ((W n).x i)))]
    simpa [Walk.act] using hn'


theorem Short.low_approx (hf : f.Short) (fc : f.Compact) (cf : Continuous f)
    (sp : Sparse Z) {ε : ℝ} (ep : 0 < ε) :
    ∃ g : Age G, (∃ s, Low Z s g) ∧ Continuous g ∧ |g - f| ≤ ε • barrier G ∧
      ∀ {P B}, Modulus f.sig P B → Modulus g.sig P B := by
  classical
  obtain ⟨r,fr,m⟩ := hf
  let I := (ρ : r) × (notes (Z ρ.val))
  let t (i : I) := i.2.val
  have ht : Summable (fun i => Walk.fee (t i)) := by
    let := fr.fintype
    exact (summable_sigma_of_nonneg (fun _ => Walk.fee_nonneg _)).mpr
      ⟨fun ρ => sp.sum _,(hasSum_fintype _).summable⟩
  obtain ⟨d,dp,h⟩ := Walk.close_act fc cf ep
  obtain ⟨bad,b⟩ := ((tendsto_tsum_compl_atTop_zero (fun i => Walk.fee (t i))).eventually
    (gt_mem_nhds dp)).exists
  obtain ⟨g,l,c,z,m'⟩ := Walk.exists_limit_zeros cf
    (u := fun i : {i // i ∉ bad} => t i.val) (fun i => i.val.2.prop.1) (ht.subtype _) b.le
  refine ⟨g,⟨insert 0 (bad.image t),fun ρ u hu hn => ?_⟩,c,l.close h,m'⟩
  by_cases hr : ρ ∈ r
  · simp only [Finset.mem_insert,not_or] at hn
    let i : I := ⟨⟨ρ,hr⟩,u,hn.1,hu⟩
    exact z ρ ⟨i,fun hi => hn.2 (Finset.mem_image_of_mem t hi)⟩
  · exact l.of_zero _ _ (m ρ hr u)


theorem Sparse.low_induction (sp : Sparse Z) {P : Age G → Prop}
    (low : ∀ g s, Low Z s g → P g)
    (lim : ∀ a : ℕ → Age G, (∀ n, P (a n)) → ∀ g, Fades (fun n => a n - g) → P g)
    (f : Age G) : P f := by
  refine lim _ (fun n => ?_) _ (fades_trunc f)
  obtain ⟨a,h,l,-⟩ := (compact_trunc f (n:ℝ)).mollifying_seq
  refine lim _ (fun k => ?_) _ l
  obtain ⟨e,he,pe,le⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨sh,hc,ca⟩ := h k
  choose b lo _ bd m using fun i => sh.low_approx hc ca sp (pe i)
  refine lim b (fun i => low _ _ (lo i).choose_spec) _ ⟨⟨?_,?_⟩,ae_of_all _ fun z => ?_⟩
  · exact ⟨e 0 • barrier G, fun i => (bd i).trans
      (smul_le_smul_of_nonneg_right (he.antitone (Nat.zero_le i)) barrier_nonneg)⟩
  · intro p
    obtain ⟨B,-,hB⟩ := (a k).regular.modulus p
    obtain ⟨C,-,hC⟩ := (-(a k)).regular.modulus p
    exact ⟨B+C, fun i => by
      rw [sub_eq_add_neg,sig_add]
      exact (m i hB).add hC (b i).regular.integrable (Age.regular _).integrable⟩
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => bd i z) (by simpa using! le.mul_const (barrier G z)))


theorem Low.null (h : Low Z ∅ f) (a : M.Atoms Z) : M.Null f :=
  (a.null_iff f).mpr fun ρ t ht => h ρ t ht (by simp)

theorem Low.neg (h : Low Z s f) : Low Z s (-f) := by
  intro ρ t ht hn
  simpa [h ρ t ht hn] using sample_smul ρ t f (-1)


private theorem returns (t : ℝ) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ ∀ n, timeChar t (ofAdd (x n)) = 1 := by
  suffices h : ∃ a : ℝ, 0 < a ∧ timeChar t (ofAdd a) = 1 by
    obtain ⟨a,ap,e⟩ := h
    refine ⟨fun n => n * a,tendsto_natCast_atTop_atTop.atTop_mul_const' ?_,fun n => ?_⟩
    · exact ap
    · dsimp only; rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, e, one_pow]
  by_cases ht : t = 0
  · exact ⟨1,zero_lt_one,by simp [ht]⟩
  let a := 2 * Real.pi / t
  have ha : timeChar t (ofAdd a) = 1 := by
    have e : Complex.I * t * a = 2 * (Real.pi:ℂ) * Complex.I := by
      have : (t:ℂ) ≠ 0 := by exact_mod_cast ht
      unfold a; push_cast; field_simp
    rw [timeChar_apply,toAdd_ofAdd,e,Complex.exp_two_pi_mul_I]
  rcases (show a ≠ 0 by unfold a; positivity).lt_or_gt with h|h
  · exact ⟨-a,neg_pos.mpr h,by simp [ha]⟩
  · exact ⟨_,h,ha⟩


/-- Erase one surviving frequency by a distant positive correction. -/
theorem Low.erase {t : ℝ} (h : Low Z (insert t s) f) (a : M.Atoms Z) (sp : Sparse Z) :
    ∃ g : Age G, 0 ≤ g ∧ (Continuous f → Continuous g) ∧
      ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ ∀ n, Low Z s (f + g.slide (x n)) := by
  obtain ⟨b,l,c,k⟩ := a.co_final sp f
  obtain ⟨x,tx,e⟩ := returns t
  refine ⟨b-f,sub_nonneg.mpr l,fun cf => c.sub cf,x,tx,fun n => ?_⟩
  intro ρ u hu hn
  rw [sample_add,sample_slide,sample_sub,(a.null_iff b).mp k ρ u hu]
  by_cases ht : u = t
  · simp [ht,e]
  · rw [h ρ u hu (by simp [ht,hn])]
    simp


namespace Score.Atoms

variable (a : M.Atoms Z) (sp : Sparse Z)

private def Maj (M : Score G) (f : Age G) :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Age G, f ≤ g ∧ M.Null g ∧ H g < H f + ε ∧ Continuous g

include a sp

private theorem majLow (h : Low Z s f) (cf : Continuous f) : Maj M f := by
  induction s using Finset.induction generalizing f with
  | empty => exact fun _ ep => ⟨_,le_rfl,h.null a,lt_add_of_pos_right _ ep,cf⟩
  | @insert t s _ ih =>
    obtain ⟨g,hg,c,x,tx,k⟩ := h.erase a sp
    intro ε ep
    obtain ⟨n,hn⟩ := (((tendsto_H_slide g).comp tx).eventually
      (gt_mem_nhds (half_pos ep))).exists
    have cg : Continuous (⇑(g.slide (x n))) := by
      rw [slide,funext (left_apply _ _)]
      exact continuous_const.mul ((c cf).comp (by fun_prop))
    obtain ⟨b,l,r,p,cb⟩ := ih (k n) (cf.add cg) _ (half_pos ep)
    rw [map_add] at p
    change H (g.slide (x n)) < _ at hn
    exact ⟨_,(le_add_of_nonneg_right (slide_nonneg hg _)).trans l,r,by linarith,cb⟩

private theorem close (ap : ∀ δ : ℝ, 0 < δ →
    ∃ g, Maj M g ∧ |g-f| ≤ δ • Age.barrier G) : Maj M f := by
  intro ε ep
  obtain ⟨b,-,c,l,n⟩ := a.barrier sp
  obtain ⟨e,-,pe,le⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨i,hi⟩ := ((le.mul_const (H b)).eventually
    (gt_mem_nhds (show 0 * H b < ε / 4 by rw [zero_mul]; positivity))).exists
  obtain ⟨g,m,h⟩ := ap _ (pe i)
  obtain ⟨d,gd,nd,p,cd⟩ := m _ (half_pos ep)
  have bd := h.trans (smul_le_smul_of_nonneg_left l (pe i).le)
  have fg := sub_le_iff_le_add'.mp (show f-g ≤ e i • b by
    rw [← neg_sub]
    exact (neg_le_abs _).trans bd)
  refine ⟨d + e i • b,fg.trans (add_le_add gd le_rfl),nd.add (n.smul _),?_,
    cd.add (continuous_const.mul c)⟩
  have hf := H_mono ((le_abs_self _).trans bd)
  rw [map_sub,map_smul,smul_eq_mul] at hf
  rw [map_add,map_smul,smul_eq_mul]
  linarith

private theorem majCompact (fc : f.Compact) (cf : Continuous f) : Maj M f := by
  obtain ⟨p,b,-,l⟩ := fc.mollifying_seq
  refine a.close sp (fun δ dp => ?_)
  obtain ⟨i,hi⟩ := (l cf δ dp).exists
  refine ⟨_,a.close sp ?_,hi⟩
  intro η ep
  obtain ⟨sh,hc,c⟩ := b i
  obtain ⟨g,⟨s,hs⟩,cg,h,-⟩ := sh.low_approx hc c sp ep
  exact ⟨_,a.majLow sp hs cg,h⟩

theorem majorant_H (f : Age G) (ε : ℝ) (ep : 0 < ε) :
    ∃ g, f ≤ g ∧ M.Null g ∧ H g < H f + ε ∧ Continuous (⇑g) := by
  obtain ⟨b,l,c,n⟩ := a.co_final sp f
  obtain ⟨u,hc,cu,-,hu,p⟩ := exists_minorant (sub_nonneg.mpr l) (half_pos ep)
  obtain ⟨d,ud,nd,q,cd⟩ := a.majCompact sp hc.neg cu.neg _ (half_pos ep)
  refine ⟨b+d,?_,n.add nd,?_,c.add cd⟩
  · refine (show f ≤ b + -u from ?_).trans (add_le_add le_rfl ud)
    rwa [← sub_eq_add_neg,le_sub_comm]
  · rw [map_neg] at q
    rw [map_sub] at p
    rw [map_add]; linarith

theorem majorant_V (ck : ∀ f, M.Q f.check = M.Q f) (f : Age G) (ε : ℝ) (ep : 0 < ε) :
    ∃ g, f ≤ g ∧ M.Null g ∧ V g < V f + ε ∧ Continuous (⇑g) := by
  obtain ⟨b,l,n,p,c⟩ := a.majorant_H sp f.check _ ep
  refine ⟨b.check,by simpa using check_mono l,
    M.Q_eq_zero.mp ((ck _).trans n.Q),by simpa using p,?_⟩
  rw [funext (check_apply _)]
  fun_prop

end Score.Atoms
end OAI.Analysis.Langlands.Age
