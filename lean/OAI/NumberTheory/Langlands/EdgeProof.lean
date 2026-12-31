module

public import OAI.NumberTheory.Langlands.ToriEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.ChartGuard
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FootGuard

/-!
# High lag edges

The changing ratio between two high visits obeys two constraints.
Its age depends only (affinely) on per-leg lag *differences*.
And its target norms are increasing by the nonnegative turns.
This gives safe motion, hence the high-leg fit, completing the edge law.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open LatticeModifications Tori FieldSetup Scope Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p q : Nat.Primes} {l : S.Scope p} {m : S.Scope q}
  {J : Type} {I : Type*}

namespace LatticeModifications.FieldSetup.Maple

private def wt {n : ℕ} {E : Type} [Fintype E] (j : Fin n) : Cochar n E →+ ℝ where
  toFun D := ∑ e, D e j
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

private lemma wt_shift {n : ℕ} {E : Type} [Fintype E] (σ : Equiv.Perm E) (D : Cochar n E) (j) :
    wt j (Tori.shift σ D) = wt j D :=
  σ.symm.sum_comp (fun e => (D e j:ℝ))

private lemma wt_orbit {n : ℕ} {E : Type} [Fintype E] (σ : Equiv.Perm E)
    (D : Cochar n E) (j) (k : ℤ) :
    wt j (osum (fun a => Tori.shift (σ^a) D) k) = wt j D * k := by
  induction k using int_ind with
  | zero => simp
  | succ => rw [osum_add_one,map_add,wt_shift,Int.cast_add,mul_add,Int.cast_one,mul_one,
      add_left_inj]

variable (M : S.Maple J) (s : l.Rigging J I) (t : m.Rigging J I)

private def dial (i : I) (a : S.Leg) : ℝ := s.k i a * Real.log p.val

private lemma stamp (h : M.OK) (r : s.nest.Ready) {i} (x : s.Reads M i) (j) :
    age (l.gems (s.retune M i)) j =
      wt j s.nest.D * Real.log p.val - ∑ a, wt j (M.η a) * dial s i a := by
  refine (l.gems_time _ (s.invariant _ _ x h r) j).trans ?_
  change wt j (s.nest.D - disp M.η l.perm (s.k i)) * _ = _
  rw [map_sub,sub_mul,disp,map_sum,Finset.sum_mul]
  simp_rw [wt_orbit,mul_assoc,dial]

private lemma rise (ne : p ≠ q) {i} (h : ∀ σ, Monotone (t.retune M i σ)) :
    WentUp q (M.burn s t i) := by
  refine ⟨M.burn_arch s t i,?_⟩
  intro v hv
  let w : AbovePrime F q := ⟨v,hv⟩
  have off : ∀ u : AbovePrime F p, v.toPlace ≠ u.val.toPlace := fun u e =>
    ne (by rw [← hv,Place.finite.inj e,u.property])
  change Monotone (fun j => ‖(Idele.eval w.val.toPlace (M.burn s t i j)).val‖)
  change ∀ u, w.val.toPlace ≠ _ at off
  simp_rw [burn,Pi.div_apply,map_div,l.gems_eval_off _ _ _ off,one_div,m.gems_eval _ _ w,
    Units.val_inv_eq_inv_val,Units.val_zpow_eq_zpow_val, norm_inv, norm_zpow]
  have pos : 0 < ‖w.pUnit.val‖ := norm_pos_iff.mpr w.pUnit.ne_zero
  have small : ‖w.pUnit.val‖ < 1 := by
    have : ‖(q.val : v.Comp)‖ = (q.val : ℝ)⁻¹ := by simpa only [hv] using v.norm_p
    exact this.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast q.property.one_lt))
  exact fun _ _ e => inv_anti₀ (zpow_pos pos _)
    ((zpow_right_strictAnti₀ pos small).antitone (h _ e))

private lemma high [HaveLocale] [Fit] {B u}
    (h : M.OK) (r : s.nest.Ready) (r' : t.nest.Ready)
    (e : s.x = t.x) (ne : p ≠ q)
    (mono : ∀ᶠ i in u, ∀ σ, Monotone (t.retune M i σ))
    (xs : ∀ᶠ i in u, s.Reads M i)
    (xt : ∀ᶠ i in u, t.Reads M i)
    (bd : ∃ C, IsCompact C ∧ ∀ᶠ i in u, dial s i - dial t i ∈ C) :
    M.Shares B u s t := by
  obtain ⟨C,c,d⟩ := bd
  apply M.dry s t e
  have f : Continuous (fun (b : S.Leg → ℝ) j =>
     (wt j s.nest.D * Real.log p.val - wt j t.nest.D * Real.log q.val) -
       ∑ a, wt j (M.η a) * b a) := by fun_prop
  apply m.safe_up (c.image f)
  filter_upwards [mono,xs,xt,d] with i up x y z
  refine ⟨⟨_,z,funext fun j => ?_⟩,M.rise s t ne up⟩
  simp_rw [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm,← M.stamp s h r x,← M.stamp t h r' y]
  simp [burn,age]

end LatticeModifications.FieldSetup.Maple

namespace ArithmeticShtukas.Config

variable (g : Config F)

private lemma ratchet (l : g.setup.Scope p) (A : Type) [Unique A]
    (k : I → g.d.High → ℤ) {i} (h : 0 ≤ k i) (σ) :
    Monotone ((g.drive l A k).retune (g.maple g.d.hi A) i σ) := by
  unfold Rigging.retune Rigging.D
  rw [maple_eta]
  change Monotone ((-g.d.mu - disp (g.d.eta g.d.hi) l.perm (g.d.highFold (k i)).turn) _)
  intro j j' le
  simp only [Pi.sub_apply,Pi.neg_apply]
  refine sub_le_sub (neg_le_neg ?_) ?_
  · unfold Lists.mu Step.blockMu; split_ifs <;> omega
  · simp only [disp,Finset.sum_apply]
    apply Finset.sum_le_sum
    rintro (a|a) _
    · rw [show (g.d.highFold (k i)).turn (.inl a) = 0 from rfl,osum_zero]
      exact le_refl _
    · rw [show (g.d.highFold (k i)).turn (.inr a) = k i a from rfl,osum_nonneg _ (h a)]
      simp only [Finset.sum_apply]
      refine Finset.sum_le_sum fun _ _ => ?_
      exact Step.eta_dom _ _ le

public theorem edgeProof [HaveLocale] [Fit] (B) (u : Filter I) : g.EdgeLaw B u where
  self M s := M.same s
  absolute _ _ _ _ _ _ _ _ := Maple.absolute _ _ _ _ _ rfl rfl rfl
  stage _ _ _ _ _ _ _ hp hq d o := Maple.stage _ _ _ _ _ rfl rfl hp hq d o
  high l m A _ k k' ne mono x y bd :=
    Maple.high _ _ _ (g.maple_ok _ _ g.d.goodHist_hi)
      (g.slotNest_ready _) (g.slotNest_ready _) rfl ne
      (mono.mono fun _ h => g.ratchet m A k' h)
      (x.mono fun _ e => g.drive_reads l A k _ (congrFun e))
      (y.mono fun _ e => g.drive_reads m A k' _ (congrFun e))
      bd
