module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum

/-!
# Rank comparison using a single finite realization

If an integral projective X retracts from Y on a prime tower
(with bounded denominators), then dim X ≤ dim Y.
Hence if at the real place Y retracts from X then that second
retraction must be an isomorphism.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Log P3 SharedCat

private def Split {C : Type*} [Category* C] [Preadditive C] (X Y : C) (n : ℕ) : Prop :=
  ∃ i : X ⟶ Y, ∃ r : Y ⟶ X, i ≫ r = n • (𝟙 X)

private lemma Split.map {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    {X Y : C} {n : ℕ} (h : Split X Y n) (F : C ⥤ D) [F.Additive] :
    Split (F.obj X) (F.obj Y) n := by
  obtain ⟨i,r,h⟩ := h
  exact ⟨F.map i, F.map r,
    by rw [← F.map_comp, h, F.map_nsmul, F.map_id]⟩

open Filter in
private lemma clear {K : Type*} [Ring K] (S : Subring K) (p : ℕ)
    (hc : ∀ x : K, ∃ n : ℕ, (p ^ n) • x ∈ S) {X Y : Raw S}
    (f : (Raw.baseChange S.subtype).obj X ⟶ (Raw.baseChange S.subtype).obj Y) :
    ∃ n : ℕ, ∃ g : X ⟶ Y, (Raw.baseChange S.subtype).map g = (p ^ n) • f := by
  have h : ∀ᶠ n : ℕ in atTop, ((p ^ n) • f).over S := by
    rw [show (fun n => ((p ^ n) • f).over S) =
        (fun n => ∀ i j, ((p ^ n) • f).matrix i j ∈ S) from rfl,
        eventually_all]
    intro i; rw [eventually_all]; intro j
    obtain ⟨n,hn⟩ := hc (f.matrix i j)
    filter_upwards [eventually_ge_atTop n] with m hm
    have he (k : ℕ) : (k • f).matrix i j = k • f.matrix i j := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, Proj.Hom.matrix_add, Matrix.add_apply, ih, succ_nsmul]
    rw [he]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, pow_add, mul_smul]
    exact S.nsmul_mem hn _
  obtain ⟨n,hn⟩ := h.exists
  let U := RawOver.unrestrict S
  let g : U.obj X ⟶ U.obj Y := RawOver.liftHom _ hn
  exact ⟨n, (RawOver.restrict S).map g, rfl⟩

private lemma cleared {K : Type*} [Ring K] (S : Subring K) (p : ℕ)
    (hc : ∀ x : K, ∃ n : ℕ, (p ^ n) • x ∈ S) (X Y : Raw S)
    (f : (Raw.baseChange S.subtype).obj X ⟶ (Raw.baseChange S.subtype).obj Y)
    (g : (Raw.baseChange S.subtype).obj Y ⟶ (Raw.baseChange S.subtype).obj X)
    (h : f ≫ g = 𝟙 _) : ∃ n, Split X Y (p ^ n) := by
  obtain ⟨n,i,hi⟩ := clear S p hc f
  obtain ⟨m,r,hr⟩ := clear S p hc g
  refine ⟨n + m, i, r, ?_⟩
  have := Raw.faithful_baseChange S.subtype S.subtype_injective
  apply (Raw.baseChange S.subtype).map_injective
  rw [CategoryTheory.Functor.map_comp, hi, hr, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      h, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id, pow_add, mul_smul]

variable (R : Realization) {X Y : Raw R.A}

private lemma split_eval (p : Nat.Primes)
    (f : X.finite p ⟶ Y.finite p) (g : Y.finite p ⟶ X.finite p) (h : f ≫ g = 𝟙 _) :
    ∃ n, ∀ k : ℕ,
      Split ((R.eval.obj (CoeffMod.cyc (p.val ^ k))).obj X)
        ((R.eval.obj (CoeffMod.cyc (p.val ^ k))).obj Y) (p.val ^ n) := by
  let T := Raw.baseChange (R.afi p)
  obtain ⟨n, hn⟩ := cleared (R.fi p) p.val (R.tower p).clear (T.obj X) (T.obj Y) f g h
  refine ⟨n, fun k => ?_⟩
  have eq : R.reduce (p.val ^ k) = (R.redF p k).comp (R.afi p) :=
    RingHom.ext fun _ => (R.redF_afi ..).symm
  rw [R.eval_cyc, eq]
  exact hn.map (Raw.baseChange (R.redF p k) ⋙ Raw.evaluate _)

open Real

/-- A retract on the bounded finite tower implies the same dimension inequality
on the archimedean side. -/
lemma rankA_le_of_finite_retract (p : Nat.Primes)
    (f : X.finite p ⟶ Y.finite p) (g : Y.finite p ⟶ X.finite p) (h : f ≫ g = 𝟙 _) :
    R.rankA.mat X.proj ≤ R.rankA.mat Y.proj := by
  obtain ⟨n,hn⟩ := R.split_eval p f g h
  obtain ⟨c,hc⟩ := R.erk_eval_lower ((p.val ^ n) • (𝟙 X))
  change R.rankA.raw (𝟙 X) ≤ R.rankA.raw (𝟙 Y)
  by_contra! e
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0
    (c / ((R.rankA.raw (𝟙 X) - R.rankA.raw (𝟙 Y)) * log p.val)))
  rw [max_lt_iff, div_lt_iff₀ (mul_pos (sub_pos.mpr e) (log_pos hp))] at hk
  have hm : 1 < p.val ^ k := one_lt_pow₀ p.prop.one_lt (by exact_mod_cast hk.1.ne')
  have : NeZero (p.val ^ k) := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  let M := CoeffMod.cyc (p.val ^ k)
  have : Finite M := inferInstanceAs (Finite (ZMod (p.val ^ k)))
  specialize hc (p.val ^ k) hm
  rw [R.rankA_nsmul (pow_ne_zero n p.prop.ne_zero), Nat.cast_pow, log_pow,
      CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] at hc
  obtain ⟨i,r,hir⟩ := hn k
  rw [← hir] at hc
  have hle := hc.trans ((erk_comp_le_left ..).trans (erk_le_elen_target _))
  have ha : Nat.card M = p.val ^ k := by
    change Nat.card (ZMod _) = _
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [R.elen_eval_obj M, ha, Nat.cast_pow, log_pow,
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (R.rankA.raw_nonneg _) (mul_nonneg hk.1.le (log_pos hp).le))] at hle
  linarith only [hk.2, hle]

open Vol

private lemma full_retract {P : Probe} [P.Saturated] {X Y : Ban ℝ P}
    (hx : X.Finite) (hy : Y.Finite) (h : Y.dim ≤ X.dim)
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 _) :
    r ≫ i = 𝟙 _ := by
  let p := r ≫ i
  have hp : p ≫ p = p := by
    simp [p, reassoc_of% hir]
  have rank : Ban.arrowRank p = X.dim := by
    rw [Ban.arrowRank_pre_retract hy hx i r hir i, ← Ban.arrowRank_id hx]
    exact (Category.id_comp i) ▸ Ban.arrowRank_post_retract hx (𝟙 _) i r hir
  have hsum := Ban.arrowRank_add_orthogonal hy p (𝟙 _ - p) hp
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, hp])
    (by simp [Preadditive.sub_comp, hp])
  rw [add_sub_cancel, Ban.arrowRank_id hy, rank] at hsum
  have hz : 𝟙 _ - p = 0 := by
    apply (Ban.arrowRank_eq_zero_iff hy _).mp
    linarith only [Ban.arrowRank_nonneg (𝟙 _ - p), hsum, h]
  exact (sub_eq_zero.mp hz).symm

lemma rankA_proj_real (X : Raw R.A) :
    R.rankA.mat X.proj = ((Ban.evalRaw (RingHom.id _)).obj X.real).dim :=
  R.rankA_proj X

lemma real_comp_self (h : R.rankA.mat Y.proj ≤ R.rankA.mat X.proj)
    (i : X.real ⟶ Y.real) (r : Y.real ⟶ X.real) (hir : i ≫ r = 𝟙 _) :
    r ≫ i = 𝟙 _ := by
  let ρ := RingHom.id (End R.W.arch)
  let F := Ban.evalRaw ρ
  have : F.Faithful := Ban.faithful_evalRaw ρ fun _ _ h => h
  apply F.map_injective
  rw [F.map_comp, F.map_id]
  rw [R.rankA_proj_real, R.rankA_proj_real] at h
  exact full_retract (Ban.finite_evalRaw ρ R.W.finite _)
    (Ban.finite_evalRaw ρ R.W.finite _) h _ _ (by rw [← F.map_comp, hir, F.map_id])

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma bridge {C : Type*} [Category* C] [Preadditive C]
    {X Y Z S : C}
    (a : ι → (X ⟶ S)) (b : ι → (S ⟶ Y)) (c : ι → (Y ⟶ S)) (d : ι → (S ⟶ Z))
    (h : ∀ i j, b i ≫ c j = if i = j then (𝟙 _) else 0) :
    (∑ i, a i ≫ b i) ≫ (∑ j, c j ≫ d j) = ∑ i, a i ≫ d i := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Category.assoc, ← Category.assoc (b i), h, _root_.ite_eq_left rfl, Category.id_comp]
  · intro j _ hij
    rw [Category.assoc, ← Category.assoc (b i), h, _root_.ite_eq_right (Ne.symm hij)]
    simp
  · simp

private lemma sum_slots {C : Type*} [Category* C] [Preadditive C] (Y : Raw R.A)
    (F : Raw R.A ⥤ C) [F.Additive] :
    let X := F.obj (Raw.sum fun _ : ι => Y)
    let S := F.obj Y
    ∃ (f : ι → (S ⟶ X)) (g : ι → (X ⟶ S)),
      (∀ i j, f i ≫ g j = if i = j then 𝟙 _ else 0) ∧ ∑ i, g i ≫ f i = 𝟙 _ := by
  let ys := fun _ : ι => Y
  refine ⟨fun i => F.map (Raw.sumIncl ys i), fun i => F.map (Raw.sumProj ys i), ?_, ?_⟩
  · intro i j
    rw [← F.map_comp]
    split
    · subst j
      rw [Raw.sumIncl_proj, F.map_id]
    · next h => rw [Raw.sumIncl_proj_ne h, F.map_zero]
  · simp_rw [← F.map_comp, ← F.map_sum, Raw.sum_total]
    exact F.map_id _

/-- Real rows are complete if matched by joint generation on a finite tower. -/
lemma real_complete (S X : Raw R.A)
    (f : ι → (S.real ⟶ X.real))
    (g : ι → (X.real ⟶ S.real))
    (h : ∀ i j, f i ≫ g j = if i = j then 𝟙 _ else 0)
    (p : Nat.Primes)
    (a : ι → (S.finite p ⟶ X.finite p))
    (b : ι → (X.finite p ⟶ S.finite p))
    (hp : ∑ i, b i ≫ a i = 𝟙 _) :
    ∑ i, g i ≫ f i = 𝟙 _ := by
  let Z := Raw.sum fun _ : ι => S
  have hle : R.rankA.mat X.proj ≤ R.rankA.mat Z.proj := by
    obtain ⟨c,d,hcd,_⟩ := sum_slots (ι := ι) R S
      (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p))
    exact R.rankA_le_of_finite_retract p _ _ ((bridge b c d a hcd).trans hp)
  obtain ⟨c,d,hcd,ht⟩ := sum_slots (ι := ι) R S
    (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ)
  exact (bridge g c d f hcd).symm.trans
    (R.real_comp_self hle _ _ ((bridge d f g c h).trans ht))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
