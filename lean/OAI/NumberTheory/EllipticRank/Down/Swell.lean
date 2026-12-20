module
public import OAI.NumberTheory.RankCircuits.NSA.StrongSat
public import OAI.NumberTheory.RankCircuits.NSA.Slow
public import OAI.NumberTheory.RankCircuits.Square.Stamp
import all OAI.NumberTheory.RankCircuits.ScaleSeq
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

open ScaleSeq Growth Filter

private lemma tiny_big (n : ℕ) : std n < tinyHorizon := by
  apply (std_lt_idx n).trans_le
  apply le_tinyHorizon
  have h : Q 2 ≤ (horizonN : ℝˢ) := by change Q 2 ≤ horizonH; trop only [Q_below 2]
  have hp := std_lt_idx 1
  unfold Q QN at h
  rw [Qbits_def] at h
  generalize idx = t at *
  standardize with h hp
  rw [← Nat.cast_le (α := ℝ)]; apply le_trans _ h
  rw [Nat.cast_le]
  calc
    _ ≤ (2 ^ t) ^ (t + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ Nat.lt_two_pow_self.le
      exact (Nat.mul_le_mul_left _ (show t + 1 ≤ t ^ 2 by nlinarith)).trans_eq (by ring)

lemma swell_many {P : ℝˢ → (ℕ → ℕ) → Prop} (h : ∀ k, ∀ᶠ q in Swell, P q k) :
    ∀ᶠ q in Swell, ∀ k, P q k := by
  change ∀ k, ∀ᶠ x in Slow, P (x⁻¹) k at h
  choose c tiny enough using fun k => eventually_slow_iff.mp (h k)
  let I := HFin tinyHorizon
  have bound : hcard I ≤ tinyHorizon := by simp [I]
  have := testable_of_tiny (by unfold I; infer_instance) bound
  let v := (⊥ : Scale).v
  let gap (i : I) : ℝˢ := (v ^ hval i)⁻¹
  have lg : Legal gap := by unfold gap; legal
  let A (k : ℕ → ℕ) (i : I) := c k ≤ gap i ∧ |gap i| < (v ^ k 0)⁻¹
  let T k := ppred (A k)
  have e k i : i ∈ T k ↔ A k i := mem_ppred (by unfold A;legal) _
  have vp : 1 < v := lt_of_lt_of_le (by norm_num) (⊥ : Scale).two_le
  obtain ⟨i,ti⟩ := strong_sat (by unfold I;infer_instance) bound T (by
    intro s
    let n := s.sup (· 0) + 1
    obtain ⟨i,ei⟩ : ∃ i : I, hval i = std n := by
      have b := tiny_big n
      unfold I
      standardize with b
      exact ⟨⟨n,b⟩,rfl⟩
    have g : gap i = (v ^ n)⁻¹ := by
      unfold gap; rw [ei]
      standardize; rfl
    refine ⟨i,fun k hk => (e k i).mpr ?_⟩
    unfold A; rw [g]
    have vk : (⊥ : Scale).Tiny (c k) := by trop only [tiny k]
    have vz : 0 < v := by trop
    refine ⟨(le_abs_self _).trans (Scale.tiny_iff.mp vk n).le,?_⟩
    rw [abs_of_pos (by positivity),inv_lt_inv₀ (by positivity) (by positivity)]
    exact pow_lt_pow_right₀ vp (Nat.lt_add_one_iff.mpr (Finset.le_sup (f := (· 0)) hk)))
  have h_all k := (e k i).mp (ti k)
  have : (⊥ : Scale).Tiny (gap i) := Scale.tiny_iff.mpr fun n => (h_all (fun _ => n)).2
  exact via_slow <| eventually_slow_iff.mpr ⟨gap i,by trop,
    fun x xp xt xlo k => enough k x xp xt ((h_all k).1.trans xlo)⟩

open Cardinal ShelfModel

class Common (A : Obj.{0}) : Prop where
  size : ★(#A ≤ 𝔠)

instance {A B} [Common A] [Common B] : Common (A ×ᵢ B) := ⟨by
  have a := Common.size (A := A)
  have b := Common.size (A := B)
  standardize with a b
  rw [mk_prod]
  simp only [lift_id]
  exact (mul_le_mul' a b).trans (by simp)⟩

instance : Common ℝˢ := ⟨by standardize; exact mk_real.le⟩

instance : Common (fixed Square.Stamp) := ⟨by
  standardize
  have e : Function.Injective (fun s : Square.Stamp => (s.a,s.b,s.t)) := by
    intro s t h
    simp at h
    ext <;> tauto
  exact (mk_le_of_injective e).trans (by simp [mk_prod,mk_real])⟩

lemma swPair {A B : Obj.{0}} {P : ℝˢ → A → B → Prop}
    (h : ∀ᶠ q in Swell, ∀ i : A ×ᵢ B, P q (ifst i) (isnd i)) :
    ∀ᶠ q in Swell, ∀ a b, P q a b :=
  h.mono fun _ k a b => by simpa using k (ipair a b)

lemma swIntro {A : Obj.{0}} [Common A] {P : ℝˢ → A → Prop}
    (h : ∀ f : ShelfGrid ⟶ᵢ A, ∀ᶠ q in Swell, ∀ i, P q (f i)) :

    ∀ᶠ q in Swell, ∀ a, P q a := by
  cases isEmpty_or_nonempty A
  · exact .of_forall fun _ a => isEmptyElim a
  obtain ⟨f,hf⟩ : ∃ f : fixed Letter ⟶ᵢ A, ∀ a, ∃ l, f l = a := by
    have ac := Common.size (A := A)
    have na : Nonempty A := inferInstance
    standardize with ac na
    have g : Function.Injective (fun x : Set ℕ => (⟨1,x⟩ : Letter)) := by
      intro _ _ e
      exact eq_of_heq (Sigma.mk.inj e).2
    have k := mk_le_of_injective g
    rw [mk_set_nat] at k
    obtain ⟨e⟩ := ac.trans k
    exact ⟨Function.invFun e,fun x => ⟨_, Function.leftInverse_invFun e.injective x⟩⟩
  obtain ⟨v,cov⟩ := shelf_cover
  have allk : ∀ᶠ q in Swell, ∀ k i, P q (icomp f (v k) i) := swell_many (fun _ => h _)
  filter_upwards [allk] with q z a
  obtain ⟨l,rfl⟩ := hf a
  obtain ⟨k,i,rfl⟩ := cov l
  simpa using z k i
