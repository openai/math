module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Greedy lattice flag

Our lattice need not be full dimensional in the ambient Hermitian space.
Integral coefficients may be real or complex; we need rounding within
3/4 in a subfield containing the pairings on the lattice. In one
application we will use Gaussian integers.

We record projected lengths using residual maps `P`. At each step, choose
an approximately shortest vector once projected, and project this out too.
Rounding in just one coordinate will show that we can keep going (and
will indeed yield lattice generators). Later we'll need a better estimate
to control lengths, and some reduction to get a well-conditioned basis.
-/


namespace OAI.NumberTheory.BSD.ArcReduce

open Module
open scoped InnerProductSpace

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Body where
  ints : Subring ℂ
  coeff : Subfield ℂ
  lat : AddSubgroup V
  H : ℝ
  height : 1 ≤ H
  smul : ∀ ⦃c⦄, c ∈ ints → ∀ ⦃x⦄, x ∈ lat → c • x ∈ lat
  round : ∀ ⦃z⦄, z ∈ coeff → ∃ c ∈ ints, ‖z - c‖ ≤ 3/4
  pair : ∀ ⦃x⦄, x ∈ lat → ∀ ⦃y⦄, y ∈ lat → ⟪x,y⟫_ℂ ∈ coeff
  lower : ∀ ⦃x⦄, x ∈ lat → x ≠ 0 → 1 ≤ ‖x‖
  span : ∀ ⦃x⦄, x ∈ lat → x ∈ Submodule.span ℂ {y | y ∈ lat ∧ ‖y‖ ≤ H}

variable {V} (A : Body V)

structure Step (P Q : End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) : Prop where
  lat : b ∈ A.lat
  pos : 0 < ‖P b‖
  upper : ‖P b‖ ≤ 2 * A.H
  shortest : ∀ ⦃x⦄, x ∈ A.lat → P x ≠ 0 → 9/10 * ‖P b‖ ≤ ‖P x‖
  unit : c b = 1
  end_eq : Q b = 0
  dec x : P x - Q x = c x • P b
  shorter x : ‖Q x‖ ≤ ‖P x‖
  bound x : ‖c x‖ * ‖P b‖ ≤ ‖P x‖
  coeff : ∀ ⦃x⦄, x ∈ A.lat → c x ∈ A.coeff
  integral : ∀ ⦃x⦄, x ∈ A.lat → Q x = 0 → c x ∈ A.ints

structure Flag where
  n : ℕ
  le_dim : n ≤ finrank ℂ V
  P : ℕ → End ℂ V
  b : ℕ → V
  c : ℕ → V →ₗ[ℂ] ℂ
  start : ∀ x, P 0 x = x
  step : ∀ ⦃i⦄, i < n → Step A (P i) (P (i+1)) (b i) (c i)
  finish : ∀ ⦃x⦄, x ∈ A.lat → P n x = 0

private structure State (P : End ℂ V) : Prop where
  shorter x : ‖P x‖ ≤ ‖x‖
  pair : ∀ ⦃x⦄, x ∈ A.lat → ∀ ⦃y⦄, y ∈ A.lat → ⟪P x,P y⟫_ℂ ∈ A.coeff
  lower : ∃ e > (0:ℝ), ∀ x ∈ A.lat, P x ≠ 0 → e ≤ ‖P x‖

private theorem choose_short (P : End ℂ V) (h : State A P)
    (hne : ¬ ∀ x ∈ A.lat, P x = 0) :
    ∃ b ∈ A.lat, P b ≠ 0 ∧ ‖P b‖ ≤ 2 * A.H ∧
      ∀ x ∈ A.lat, P x ≠ 0 → 9/10 * ‖P b‖ ≤ ‖P x‖ := by
  obtain ⟨y,hy,hyH,hy0⟩ : ∃ y ∈ A.lat, ‖y‖ ≤ A.H ∧ P y ≠ 0 := by
    by_contra! fail
    have le : Submodule.span ℂ {y | y ∈ A.lat ∧ ‖y‖ ≤ A.H} ≤ LinearMap.ker P :=
      Submodule.span_le.mpr fun _ h => fail _ h.1 h.2
    exact hne fun _ hx => le (A.span hx)
  let S := (fun x => ‖P x‖) '' {x | x ∈ A.lat ∧ P x ≠ 0}
  have hs : S.Nonempty := ⟨_, y, ⟨hy,hy0⟩, rfl⟩
  obtain ⟨e,he,lower⟩ := h.lower
  have he' : e ∈ lowerBounds S := by
    rintro _ ⟨x,⟨hx,hx0⟩,rfl⟩
    exact lower _ hx hx0
  have lo (x : V) (hx : x ∈ A.lat) (hx0 : P x ≠ 0) : sInf S ≤ ‖P x‖ :=
    csInf_le ⟨e,he'⟩ ⟨x,⟨hx,hx0⟩,rfl⟩
  have pos := he.trans_le (le_csInf hs he')
  obtain ⟨_,⟨b,⟨hb,hb0⟩,rfl⟩,hb'⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S * (10/9) by cash only [pos])
  refine ⟨b,hb,hb0,?_, fun x hx hx0 => ?_⟩
  · cash only [hb', pos, lo _ hy hy0, hyH, h.shorter y]
  · cash only [hb', lo _ hx hx0]

private theorem move (P : End ℂ V) (h : State A P) :
    ∃ Q b c, State A Q ∧ ((¬ ∀ x ∈ A.lat, P x = 0) → Step A P Q b c) := by
  by_cases hne : ∀ x ∈ A.lat, P x = 0
  · exact ⟨P,0,0,h,fun h => (h hne).elim⟩
  obtain ⟨b,hb,hb0,high,low⟩ := choose_short A P h hne
  have pos := norm_pos_iff.mpr hb0
  have hne' : ⟪P b,P b⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hb0
  let c := (⟪P b,P b⟫_ℂ)⁻¹ • (innerₛₗ ℂ (P b)).comp P
  let Q := P - c.smulRight (P b)
  have cf x : c x = (⟪P b,P b⟫_ℂ)⁻¹ * ⟪P b,P x⟫_ℂ := rfl
  have q x : Q x = P x - c x • P b := rfl
  have cb : c b = 1 := by rw [cf, inv_mul_cancel₀ hne']
  have qb : Q b = 0 := by rw [q, cb, one_smul, sub_self]
  have cm x (hx : x ∈ A.lat) : c x ∈ A.coeff :=
    A.coeff.mul_mem (A.coeff.inv_mem (h.pair hb hb)) (h.pair hb hx)
  have perp x : ⟪P b, Q x⟫_ℂ = 0 := by
    rw [q, inner_sub_right, inner_smul_right, cf]
    field_simp
    ring
  have shorter x : ‖Q x‖ ≤ ‖P x‖ ∧ ‖c x‖ * ‖P b‖ ≤ ‖P x‖ := by
    have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (c x • P b) (Q x) (by rw [inner_smul_left, perp, mul_zero])
    rw [show c x • P b + Q x = P x by rw [q]; abel, norm_smul] at e
    constructor <;> cash -zeta only [e, norm_nonneg (P x)]
  -- Another short projected vector would yield a shorter one at old stage,
  -- by clearing our new coordinate to within 3/4.
  have tiny x (hx : x ∈ A.lat) (hx' : ‖Q x‖ < ‖P b‖ / 10) :
      Q x = 0 ∧ c x ∈ A.ints := by
    obtain ⟨z,hz,dist⟩ := A.round (cm x hx)
    have van : P (x - z • b) = 0 := by
      by_contra ne
      have bad := low _ (A.lat.sub_mem hx (A.smul hz hb)) ne
      rw [show P (x - z • b) = Q x + (c x - z) • P b by
        rw [map_sub, map_smul, q, sub_smul]; abel] at bad
      have le := bad.trans (norm_add_le ..)
      rw [norm_smul] at le
      cash -zeta only [hx', le, pos, dist]
    have cv : c (x - z • b) = 0 := by rw [cf, van]; simp
    rw [map_sub, map_smul, cb, smul_eq_mul, mul_one, sub_eq_zero] at cv
    rw [q, cv, ← map_smul, ← map_sub, van]
    exact ⟨rfl,hz⟩
  have eqpos : 0 < ‖P b‖ / 10 := by positivity
  have state : State A Q := by
    refine ⟨fun x => (shorter x).1.trans (h.shorter _), ?_, _,
      eqpos, fun x hx ne => le_of_not_gt fun lt => ne (tiny x hx lt).1⟩
    intro x hx y hy
    rw [q x, inner_sub_left, inner_smul_left, perp, mul_zero, sub_zero,
      q, inner_sub_right, inner_smul_right]
    exact A.coeff.sub_mem (h.pair hx hy) (A.coeff.mul_mem (cm _ hy) (h.pair hx hb))
  exact ⟨Q,b,c,state,fun _ => ⟨hb,pos,high,fun _ => low _,cb,qb,
    fun x => by rw [q]; abel, fun x => (shorter x).1, fun x => (shorter x).2,
    fun _ => cm _, fun x hx he => (tiny x hx (by simpa [he])).2⟩⟩

private lemma Step.lt {A : Body V} {P Q : End ℂ V} {b : V} {c : V →ₗ[ℂ] ℂ}
    (s : Step A P Q b c) : LinearMap.ker P < LinearMap.ker Q := by
  refine lt_of_le_not_ge (fun x (hx : P x = 0) => ?_) fun le =>
    norm_pos_iff.mp s.pos (le (show b ∈ LinearMap.ker Q from s.end_eq))
  simpa [hx] using s.shorter x

theorem flag_exists [FiniteDimensional ℂ V] : Nonempty (Flag A) := by
  classical
  choose! next b c h using move A
  let P : ℕ → End ℂ V := Nat.rec 1 (fun _ => next)
  let S (i : ℕ) := Step A (P i) (P (i+1)) (b (P i)) (c (P i))
  by_contra fail
  have all n :
      State A (P n) ∧ (∀ i < n, S i) ∧ n ≤ finrank ℂ (LinearMap.ker (P n)) := by
    induction n with
    | zero =>
      exact ⟨⟨fun _ => le_rfl, @A.pair, 1, one_pos, fun _ hx => A.lower hx⟩,
        by simp, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨hp,hs,le⟩ := ih
      have sn : S n := (h _ hp).2 fun stop =>
        fail ⟨⟨n,le.trans (Submodule.finrank_le _),P,
          fun i => b (P i), fun i => c (P i), fun _ => rfl,
          fun _ => hs _, fun _ => stop _⟩⟩
      refine ⟨(h _ hp).1, ?_, le.trans_lt (Submodule.finrank_lt_finrank_of_lt sn.lt)⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact hs _ lt
      · exact sn
  exact (Nat.not_succ_le_self _) ((all (finrank ℂ V + 1)).2.2.trans (Submodule.finrank_le _))


namespace Flag

variable {A} (F : Flag A)

theorem shorter {i j} (ij : i ≤ j) (hj : j ≤ F.n) (x : V) :
    ‖F.P j x‖ ≤ ‖F.P i x‖ := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact ((F.step hj).shorter x).trans (ih (by omega))

theorem mono_zero {i j} (ij : i ≤ j) (hj : j ≤ F.n) {x : V} (h : F.P i x = 0) :
    F.P j x = 0 := by
  simpa [h] using F.shorter ij hj x

private theorem c_zero {i} (hi : i < F.n) {x : V} (hx : F.P i x = 0) : F.c i x = 0 := by
  have h := (F.step hi).bound x
  rw [hx, norm_zero] at h
  simpa using nonpos_of_mul_nonpos_left h (F.step hi).pos

noncomputable def len (i : ℕ) := ‖F.P i (F.b i)‖

/-- Approximate a target string by descending rounding. -/
private theorem approx (target : ℕ → ℕ) {s t} (st : s ≤ t) (ht : t ≤ F.n) :
    ∃ x ∈ A.lat, F.P t x = 0 ∧ ∀ i ∈ Finset.Ico s t, ‖F.c i x - target i‖ ≤ 1 := by
  induction st using Nat.decreasingInduction with
  | self => exact ⟨0, A.lat.zero_mem, map_zero _, by simp⟩
  | @of_succ s hs ih =>
    obtain ⟨x,hx,hend,close⟩ := ih
    have p := F.step (show s < F.n by omega)
    obtain ⟨z,hz,dist⟩ := A.round (A.coeff.sub_mem (p.coeff hx)
      (natCast_mem A.coeff (target s)))
    refine ⟨x - z • F.b s, A.lat.sub_mem hx (A.smul hz p.lat), ?_, ?_⟩
    · rw [map_sub, hend, map_smul, F.mono_zero hs ht p.end_eq, smul_zero, sub_zero]
    intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_Ico.mp hi
    rw [map_sub, map_smul]
    rcases hi.eq_or_lt with eq|lt
    · subst i
      rw [p.unit, smul_eq_mul, mul_one, sub_right_comm]
      exact dist.trans (by norm_num)
    · rw [F.c_zero (hi'.trans_le ht) (F.mono_zero lt (by omega) p.end_eq), smul_zero, sub_zero]
      exact close i (Finset.mem_Ico.mpr ⟨lt,hi'⟩)

private lemma bins (D : ℕ) (hd : 0 < D) :
    ∃ f : ℂ → Fin (40*D) × Fin (40*D), ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      f x = f y → ‖x - y‖ ≤ 1 / (4 * D) := by
  have d : (1 : ℝ) ≤ D := by exact_mod_cast hd
  let k (a : ℝ) := ⌊(a+1) * (16*D)⌋₊
  let g (a : ℝ) : Fin (40*D) := ⟨k a % (40*D), Nat.mod_lt _ (by omega)⟩
  have small (a : ℝ) (ha : |a| ≤ 1) : (g a).val = k a := by
    apply Nat.mod_eq_of_lt
    have : (k a : ℝ) < 40 * D := by cash only [ha, d]
    exact_mod_cast this
  have step {a b} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (e : g a = g b) :
      |a-b| ≤ 1 / (8 * D) := by
    have e' : k a = k b := by rw [← small _ ha, ← small _ hb, e]
    have bounds (a : ℝ) (ha : |a| ≤ 1) :
        (k a : ℝ) ≤ (a+1) * (16*D) ∧ (a+1) * (16*D) < (k a : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (by cash only [ha]) (by positivity)), Nat.lt_floor_add_one _⟩
    cash -zeta only [bounds a ha, bounds b hb, d, congrArg (Nat.cast (R := ℝ)) e']
  refine ⟨fun z => (g z.re, g z.im), fun x y hx hy e => ?_⟩
  have w := step ((Complex.abs_re_le_norm _).trans hx)
    ((Complex.abs_re_le_norm _).trans hy) (congrArg Prod.fst e)
  have v := step ((Complex.abs_im_le_norm _).trans hx)
    ((Complex.abs_im_le_norm _).trans hy) (congrArg Prod.snd e)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  cash only [w, v, d]

/-- Pack coordinates: upper half of a string can make a nonzero vector
with small lower-half coordinates. -/
private lemma packed {s m t D : ℕ} (sm : s ≤ m) (mt : m < t)
    (size : m-s ≤ t-m) (ht : t ≤ F.n) (hd : 0 < D) :
    ∃ x ∈ A.lat, F.P t x = 0 ∧ F.P s x ≠ 0 ∧
      (∀ i ∈ Finset.Ico s m, ‖F.c i x‖ ≤ 1 / (4 * D)) ∧
      (∀ i ∈ Finset.Ico m t, ‖F.c i x‖ ≤ 8 * (100 * D)^2) := by
  classical
  let N := (100*D)^2
  let U := Finset.Ico m t
  let L := Finset.Ico s m
  let target (a : U → Fin N) (i : ℕ) : ℕ :=
    if h : i ∈ U then 3 * (a ⟨i,h⟩).val else 0
  choose x hx hend close using fun a => F.approx (target a) (sm.trans mt.le) ht
  have lo a i (hi : i ∈ L) : ‖F.c i (x a)‖ ≤ 1 := by
    have h := Finset.mem_Ico.mp hi
    have hn : i ∉ U := fun h' => (h.2.not_ge (Finset.mem_Ico.mp h').1)
    simpa [target, hn] using close a i (Finset.mem_Ico.mpr ⟨h.1,h.2.trans mt⟩)
  have up a (i : U) : ‖F.c i (x a) - ((3 * (a i).val : ℕ) : ℂ)‖ ≤ 1 := by
    have h := Finset.mem_Ico.mp i.property
    simpa [target, i.property] using close a i (Finset.mem_Ico.mpr ⟨sm.trans h.1,h.2⟩)
  have atU a (i : U) : |‖F.c i (x a)‖ - 3 * (a i).val| ≤ 1 := by
    have h := (abs_norm_sub_norm_le ..).trans (up a i)
    rw [Complex.norm_natCast] at h
    exact_mod_cast h
  obtain ⟨f,hf⟩ := bins D hd
  have col : ¬ Function.Injective (fun a => fun i : L => f (F.c i (x a))) := by
    intro inj
    have bad := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, U, L, Nat.card_Ico] at bad
    apply bad.not_gt
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by positivity) size)
    apply Nat.pow_lt_pow_left _ (by omega)
    rw [← sq]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  unfold Function.Injective at col
  push Not at col
  obtain ⟨a,b,e,ne⟩ := col
  refine ⟨x a - x b, A.lat.sub_mem (hx a) (hx b), by simp [hend], ?_, ?_, ?_⟩
  · intro hp
    apply ne
    funext i
    obtain ⟨h,g⟩ := Finset.mem_Ico.mp i.property
    have wi := F.c_zero (g.trans_le ht) (F.mono_zero (sm.trans h) (by omega) hp)
    rw [map_sub, sub_eq_zero] at wi
    have ha := atU a i
    rw [wi] at ha
    have eq1 : (a i).val < (b i).val + 1 := by
      have : ((a i).val : ℝ) < (b i).val + 1 := by cash only [ha, atU b i]
      exact_mod_cast this
    have eq2 : (b i).val < (a i).val + 1 := by
      have : ((b i).val : ℝ) < (a i).val + 1 := by cash only [ha, atU b i]
      exact_mod_cast this
    exact Fin.ext (by omega)
  · intro i hi
    rw [map_sub]
    exact hf _ _ (lo a i hi) (lo b i hi) (congrFun e ⟨i,hi⟩)
  · have le a (i : U) : ‖F.c i (x a)‖ ≤ 4 * (100 * D)^2 := by
      have : ((a i).val : ℝ) + 1 ≤ (100 * D)^2 := by exact_mod_cast (a i).isLt
      cash only [this, atU a i]
    intro i hi
    rw [map_sub]
    exact (norm_sub_le ..).trans ((add_le_add (le a ⟨i,hi⟩) (le b ⟨i,hi⟩)).trans
      (by ring_nf; exact le_rfl))

theorem norm_sum_Ico_bound {X : Type} [SeminormedAddCommGroup X]
    {s t D : ℕ} (ht : t ≤ D) {f : ℕ → X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ Finset.Ico s t, ‖f i‖ ≤ M) :
    ‖∑ i ∈ Finset.Ico s t, f i‖ ≤ D * M := by
  apply (norm_sum_le_of_le _ (n := fun _ => M) h).trans
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le t s).trans ht) hM

/-- The max length on a string is at most polynomial times
the max on its upper half. -/
private theorem block {m t D : ℕ} (mt : m < t) (ht : t ≤ F.n) (td : t ≤ D)
    (B : ℝ) (bpos : 0 ≤ B)
    (hi : ∀ j, m ≤ j → j < t → F.len j ≤ B)
    (i : ℕ) (it : i < t) (size : m-i ≤ t-m) :
    F.len i ≤ (100 * D)^3 * B := by
  have hd : 0 < D := by omega
  have d : (1:ℝ) ≤ D := by exact_mod_cast hd
  by_contra! bad
  obtain ⟨s,hs,max⟩ := Finset.exists_max_image (Finset.Ico i t) F.len
    ⟨i, Finset.mem_Ico.mpr ⟨le_rfl,it⟩⟩
  obtain ⟨is_,st⟩ := Finset.mem_Ico.mp hs
  have lo := bad.trans_le (max _ (Finset.mem_Ico.mpr ⟨le_rfl,it⟩))
  have sm : s < m := by
    by_contra! ms
    exact lo.not_ge ((hi s ms st).trans
      (le_mul_of_one_le_left bpos (one_le_pow₀ (by cash only [d]))))
  obtain ⟨x,hx,hend,ne,lower,upper⟩ := F.packed sm.le mt (by omega) ht hd
  have p := F.step (st.trans_le ht)
  have pos : 0 < F.len s := p.pos
  have hard : 9/10 * F.len s ≤ ‖F.P s x‖ := p.shortest hx ne
  have easy : ‖F.P s x‖ ≤ D * (F.len s / (4 * D)) := by
    have e := Finset.sum_Ico_sub (fun j => F.P j x) st.le
    rw [hend, zero_sub] at e
    rw [← norm_neg, ← e]
    refine norm_sum_Ico_bound td (by positivity) ?_
    intro j hj
    obtain ⟨sj,jt⟩ := Finset.mem_Ico.mp hj
    have q := F.step (jt.trans_le ht)
    rw [norm_sub_rev, q.dec, norm_smul]
    change ‖F.c j x‖ * F.len j ≤ _
    have jpos : 0 < F.len j := q.pos
    rcases lt_or_ge j m with jm|mj
    · cash only [d, jpos, lower j (Finset.mem_Ico.mpr ⟨sj,jm⟩),
        max j (Finset.mem_Ico.mpr ⟨is_.trans sj,jt⟩)]
    · refine (mul_le_mul (upper j (Finset.mem_Ico.mpr ⟨mj,jt⟩)) (hi j mj jt)
        jpos.le (by positivity)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ lo.le
      calc
        _ = (8*4 * D * (100 * D)^2) * B := by ring
        _ ≤ (100 * D)^3 * B := by rw [pow_succ' (100 * (D:ℝ)) 2]; gcongr; norm_num
  cash only [pos, d, hard, easy]

/-- Uniform lower bound for the projected lengths. -/
theorem len_lower {D r : ℕ} (nd : F.n ≤ D) (size : F.n ≤ 2^r)
    {j} (hj : j < F.n) :
    1 ≤ ((100 * D)^3)^r * F.len j := by
  have lj : 0 < F.len j := (F.step hj).pos
  have claim (k s : ℕ) (sj : s ≤ j) (hs : j < s + 2^k) :
      F.len s ≤ ((100 * D)^3)^k * F.len j := by
    induction k generalizing s with
    | zero =>
      rw [pow_zero] at hs
      rw [pow_zero, one_mul, show s = j by omega]
    | succ k ih =>
      let m := (s+j+1)/2
      rw [pow_succ] at hs
      rw [pow_succ', mul_assoc]
      exact F.block (show m < j+1 by dsimp [m]; omega) hj (by omega)
        _ (by positivity) (fun i h hi => ih i (by omega) (by dsimp [m] at h; omega))
        s (by omega) (by dsimp [m]; omega)
  refine le_trans ?_ (claim r 0 (by omega) (by omega))
  have p := F.step (show 0 < F.n by omega)
  have pos := p.pos
  rw [len, F.start]
  rw [F.start] at pos
  exact A.lower p.lat (norm_pos_iff.mp pos)

end Flag

end OAI.NumberTheory.BSD.ArcReduce

noncomputable section

namespace OAI.NumberTheory.BSD.ArcReduce

open Module
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {A : Body V} (F : Flag A)

/-- Reduction of a string of indices. -/
private structure Frame (s t : ℕ) (B C : ℝ) where
  index : Type
  [inst : Fintype index]
  card : Fintype.card index = t - s
  v : index → V
  L : index → (V →ₗ[ℂ] ℂ)
  lat i : v i ∈ A.lat
  last i : F.P t (v i) = 0
  small i : ‖F.P s (v i)‖ ≤ B
  bound i x : ‖L i x‖ ≤ C * ‖F.P s x‖
  coeff i : ∀ ⦃x⦄, x ∈ A.lat → L i x ∈ A.coeff
  integral i : ∀ ⦃x⦄, x ∈ A.lat → F.P t x = 0 → L i x ∈ A.ints
  dual i j : L i (v j) = if i = j then 1 else 0
  residual x : F.P s (x - ∑ i, L i x • v i) = F.P t x

attribute [local instance] Frame.inst

private lemma add_bound {X : Type} [SeminormedAddCommGroup X]
    {ι : Type} [Fintype ι] {D : ℕ} (h : Fintype.card ι ≤ D)
    {M : ℝ} {x y : X} {f : ι → X} (e : y - x = ∑ i, f i) (hx : ‖x‖ ≤ M)
    (hf : ∀ i, ‖f i‖ ≤ M) : ‖y‖ ≤ (D+1) * M := by
  rw [← sub_add_cancel y x, e, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ hx)
  apply (norm_sum_le_of_le _ (n := fun _ => M) (fun _ _ => hf _)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) ((norm_nonneg _).trans hx)

private lemma Frame.zero {F : Flag A} {s t} {B C : ℝ} (a : Frame F s t B C)
    {x} (hx : F.P s x = 0) (i) : a.L i x = 0 := by
  simpa [hx] using a.bound i x

private lemma merge {s m t D} {B C : ℝ}
    (sm : s ≤ m) (mt : m ≤ t) (ht : t ≤ F.n) (td : t ≤ D)
    (pos : 0 ≤ C)
    (a : Frame F s m B C) (b : Frame F m t B C) :
    Nonempty (Frame F s t ((D+1)*B) ((D+1)*C)) := by
  -- Change upper vectors by lower ones, rounding to make their
  -- lower coordinates small.
  choose z hz close using fun j i => A.round (a.coeff i (b.lat j))
  let u j := b.v j - ∑ i, z j i • a.v i
  have ul j : u j ∈ A.lat :=
    A.lat.sub_mem (b.lat _) (A.lat.sum_mem fun i _ => A.smul (hz _ _) (a.lat i))
  have round i j : ‖a.L i (u j)‖ ≤ 1 := by
    simpa [u, a.dual] using (close j i).trans (show (3:ℝ)/4 ≤ 1 by norm_num)
  have proj j : F.P m (u j) = F.P m (b.v j) := by simp [u, a.last]
  have al i := F.mono_zero mt ht (a.last i)
  have cross i j := b.zero (a.last i) j
  have resp j k : b.L j (u k) = b.L j (b.v k) := by simp [u, cross]
  -- To read off new lower coordinates, first subtract upper contribution.
  let R : End ℂ V := LinearMap.id - ∑ j, (b.L j).smulRight (u j)
  have r x : R x = x - ∑ j, b.L j x • u j := by
    simp [R, LinearMap.sum_apply]
  have mid x : F.P m (R x) = F.P t x := by
    simpa [r, proj] using b.residual x
  refine ⟨{
    index := a.index ⊕ b.index
    card := by rw [Fintype.card_sum, a.card, b.card]; omega
    v := Sum.elim a.v u
    L := Sum.elim (fun i => (a.L i).comp R) b.L
    lat := Sum.rec a.lat ul
    last := Sum.rec al (fun j => by simp [u, al, b.last])
    small := ?_
    bound := ?_
    coeff := ?_
    integral := ?_
    dual := ?_
    residual := ?_ }⟩
  · rintro (i | j) <;> dsimp
    · exact (a.small i).trans
        (le_mul_of_one_le_left ((norm_nonneg _).trans (a.small i)) (by simp))
    · have e := a.residual (u j)
      rw [proj, map_sub, map_sum, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add] at e
      refine add_bound (by rw [a.card]; omega) e (b.small _) (fun i => ?_)
      rw [map_smul, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (round i j)).trans (a.small _)
  · have bound' j x : ‖b.L j x‖ ≤ C * ‖F.P s x‖ := (b.bound j x).trans
      (mul_le_mul_of_nonneg_left (F.shorter sm (mt.trans ht) x) pos)
    rintro (i | j) x <;> rw [mul_assoc] <;> dsimp
    · have e : a.L i (R x) - a.L i x = ∑ j, -(b.L j x * a.L i (u j)) := by
        simp [r]
      refine add_bound (by rw [b.card]; omega) e (a.bound _ _) (fun j => ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (round i j)).trans (bound' j x)
    · exact (bound' j x).trans (le_mul_of_one_le_left (by positivity) (by simp))
  · rintro (i | j) x hx
    · change a.L i (R x) ∈ _
      rw [r, map_sub, map_sum]
      refine A.coeff.sub_mem (a.coeff i hx) (A.coeff.sum_mem fun j _ => ?_)
      rw [map_smul]
      exact A.coeff.mul_mem (b.coeff j hx) (a.coeff i (ul j))
    · exact b.coeff j hx
  · rintro (i | j) x hx h
    · refine a.integral i (x := R x) ?_ ((mid x).trans h)
      rw [r]
      exact A.lat.sub_mem hx (A.lat.sum_mem fun j _ => A.smul (b.integral j hx h) (ul j))
    · exact b.integral j hx h
  · have low i : R (a.v i) = a.v i := by simp [r, cross]
    have high j : R (u j) = 0 := by simp [r, resp, b.dual]
    rintro (i | j) (i | j) <;> simp [low, high, a.dual, cross, resp, b.dual]
  · intro x
    rw [Fintype.sum_sum_type]
    dsimp
    rw [add_comm, ← sub_sub, ← r, a.residual, mid]

private lemma reduction {D r : ℕ} (nd : F.n ≤ D) (size : F.n ≤ 2^r)
    (k s t : ℕ) (st : s ≤ t) (ht : t ≤ F.n) (short : t-s ≤ 2^k) :
    Nonempty (Frame F s t
      ((D+1)^k * (2 * A.H))
      ((D+1)^k * ((100 * D)^3)^r)) := by
  induction k generalizing s t with
  | succ k ih =>
    let m := (s+t)/2
    rw [pow_succ] at short
    have sm : s ≤ m := by dsimp [m]; omega
    have mt : m ≤ t := by dsimp [m]; omega
    obtain ⟨a⟩ := ih _ _ sm (mt.trans ht) (by dsimp [m]; omega)
    obtain ⟨b⟩ := ih _ _ mt ht (by dsimp [m]; omega)
    simpa only [pow_succ', mul_assoc] using merge F sm mt ht (ht.trans nd) (by positivity) a b
  | zero =>
    rcases st.eq_or_lt with rfl|lt
    · exact ⟨{
        index := Empty
        card := by simp
        v := (fun i => i.elim), L := (fun i => i.elim)
        lat := (fun i => i.elim), last := (fun i => i.elim)
        small := (fun i => i.elim), bound := (fun i => i.elim)
        coeff := (fun i => i.elim), integral := (fun i => i.elim), dual := (fun i => i.elim)
        residual := by simp }⟩
    rw [pow_zero] at short
    obtain rfl : t = s + 1 := by omega
    have p := F.step ht
    rw [pow_zero, one_mul, one_mul]
    refine ⟨{
      index := Unit
      card := by simp
      v := fun _ => F.b s
      L := fun _ => F.c s
      lat := fun _ => p.lat
      last := fun _ => p.end_eq
      small := fun _ => p.upper
      bound := fun _ x => ?_
      coeff := fun _ => p.coeff
      integral := fun _ => p.integral
      dual := by simp [p.unit]
      residual := by intro; simp [← p.dec] }⟩
    calc
      _ ≤ ‖F.c s x‖ * (((100*D)^3)^r * F.len s) :=
            le_mul_of_one_le_right (norm_nonneg _) (F.len_lower nd size ht)
      _ = ((100*D)^3)^r * (‖F.c s x‖ * F.len s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (p.bound x) (by positivity)

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

/-- Pull the reduced vectors back along the measurement map. -/
private lemma obtain_basis (A : Body V) (F : Flag A) {B C : ℝ}
    (h : Nonempty (Frame F 0 F.n B C))
    (φ : K →+* ℂ)
    (M : X →ₛₗ[φ] V) (S : AddSubgroup X)
    (image : A.lat = S.map M.toAddMonoidHom)
    (faithful : ∀ x ∈ S, M x = 0 → x = 0)
    (smul : ∀ a, φ a ∈ A.ints → ∀ x ∈ S, a • x ∈ S)
    (surj : ∀ c ∈ A.ints, ∃ a, φ a = c)
    (span : Submodule.span K (S : Set X) = ⊤)
    {n : ℕ} (dim : finrank K X = n) :
    ∃ b : Basis (Fin n) K X,
      (∀ i, b i ∈ S) ∧
      (∀ x ∈ S, ∀ i, φ (b.repr x i) ∈ A.ints) ∧
      (∀ i, ‖M (b i)‖ ≤ B) ∧
      ∀ x i, ‖φ (b.repr x i)‖ ≤ C * ‖M x‖ := by
  obtain ⟨a⟩ := h
  have mem x (hx : x ∈ S) : M x ∈ A.lat := image.symm ▸ ⟨x,hx,rfl⟩
  have raw i : ∃ x ∈ S, M x = a.v i := by
    have h := a.lat i
    rw [image] at h
    exact h
  choose u hu e using raw
  have coeff (c : a.index → K) i : a.L i (M (∑ j, c j • u j)) = φ (c i) := by
    simp [map_smulₛₗ, e, a.dual]
  have li : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply φ.injective
    rw [← coeff, hc]
    simp
  have int x (hx : x ∈ S) i : a.L i (M x) ∈ A.ints :=
    a.integral _ (mem x hx) (F.finish (mem x hx))
  have le : ⊤ ≤ Submodule.span K (Set.range u) := by
    rw [← span]
    apply Submodule.span_le.mpr
    intro x hx
    choose c hc using fun i => surj _ (int x hx i)
    have he : x = ∑ i, c i • u i := by
      rw [← sub_eq_zero]
      refine faithful _ (S.sub_mem hx (S.sum_mem fun i _ =>
        smul _ ((hc i).symm ▸ int x hx i) _ (hu i))) ?_
      simpa [map_smulₛₗ, hc, e, F.start, F.finish (mem x hx)] using a.residual (M x)
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)
  let b := Basis.mk li le
  have rep x i : φ (b.repr x i) = a.L i (M x) := by
    rw [← coeff, show u = b from (Basis.coe_mk li le).symm, b.sum_repr]
  let t := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans dim)
  refine ⟨b.reindex t, ?_, ?_, ?_, ?_⟩
  · simp only [Basis.reindex_apply, b, Basis.coe_mk]
    exact fun _ => hu _
  · simp only [Basis.repr_reindex_apply, rep]
    exact fun x hx _ => int x hx _
  · simp only [Basis.reindex_apply, b, Basis.coe_mk, e]
    intro i
    simpa [F.start] using a.small (t.symm i)
  · intro x i
    rw [Basis.repr_reindex_apply, rep]
    simpa [F.start] using a.bound (t.symm i) (M x)

variable {ι : Type} [Fintype ι]

private lemma eucl_le {D : ℕ} (h : Fintype.card ι ≤ D)
    (x : EuclideanSpace ℂ ι) {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) :
    ‖x‖ ≤ D * B := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow]
  calc
    _ ≤ ∑ _i : ι, B^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    _ = (Fintype.card ι : ℝ) * B^2 := by simp
    _ ≤ _ := by
      have : (Fintype.card ι : ℝ) ≤ (D:ℝ)^2 := by
        exact_mod_cast h.trans (Nat.le_self_pow (by decide) D)
      gcongr


@[expose] public def loss (D : ℕ) : ℝ :=
  (D+1)^Nat.clog 2 D * ((100*D)^3)^Nat.clog 2 D * (2 * D)

/-- Small basis theorem. Measure size by max of a tuple of coordinates.
Their Hermitian pairing must be in a field with rounding by the allowed
integers (e.g., real pairing with rational integers, or no condition
with Gaussian integers). If lattice vectors have minimum size one
and those up to size H already span, get a basis generating the lattice.
Size loss is quasipolynomial in tuple dimension. Crucially we get the
inverse bound as well. -/
public theorem basis
    (φ : K →+* ℂ)
    (M : ι → X →ₛₗ[φ] ℂ) (S : AddSubgroup X)
    (ints : Subring ℂ) (coeff : Subfield ℂ)
    (round : ∀ z ∈ coeff, ∃ c ∈ ints, ‖z - c‖ ≤ 3/4)
    (surj : ∀ c ∈ ints, ∃ a, φ a = c)
    (smul : ∀ a, φ a ∈ ints → ∀ x ∈ S, a • x ∈ S)
    (pair : ∀ x ∈ S, ∀ y ∈ S, ∑ i, star (M i x) * M i y ∈ coeff)
    (lower : ∀ x ∈ S, x ≠ 0 → ∀ B : ℝ, (∀ i, ‖M i x‖ ≤ B) → 1 ≤ B)
    {H : ℝ} (height : 1 ≤ H)
    (span : Submodule.span K {x | x ∈ S ∧ ∀ i, ‖M i x‖ ≤ H} = ⊤)
    {D : ℕ} (hd : 1 ≤ D) (card : Fintype.card ι ≤ D)
    {n : ℕ} (dim : finrank K X = n) :
    ∃ b : Basis (Fin n) K X,
      (∀ i, b i ∈ S) ∧
      (∀ x ∈ S, ∀ i, φ (b.repr x i) ∈ ints) ∧
      (∀ i j, ‖M j (b i)‖ ≤ loss D * H) ∧
      ∀ x (B : ℝ), 0 ≤ B → (∀ j, ‖M j x‖ ≤ B) →
        ∀ i, ‖φ (b.repr x i)‖ ≤ loss D * B := by
  have d : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hp := zero_le_one.trans height
  let g : X →ₛₗ[φ] EuclideanSpace ℂ ι :=
    { toFun := fun x => WithLp.toLp 2 (fun i => M i x)
      map_add' := by intro; intros; ext; simp
      map_smul' := by intro; intros; ext; simp [map_smulₛₗ] }
  let L := S.map g.toAddMonoidHom
  have low x (hx : x ∈ S) (hne : x ≠ 0) : 1 ≤ ‖g x‖ :=
    lower x hx hne _ (PiLp.norm_apply_le (g x))
  have faith x (hx : x ∈ S) (e : g x = 0) : x = 0 := by
    by_contra ne
    exact (low x hx ne).not_gt (by simp [e])
  have act : ∀ ⦃c⦄, c ∈ ints → ∀ ⦃x⦄, x ∈ L → c • x ∈ L := by
    rintro c hc _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := surj c hc
    exact ⟨_, smul a hc x hx, map_smulₛₗ g a x⟩
  let U := Submodule.span ℂ {x | x ∈ L ∧ ‖x‖ ≤ D * H}
  have sp : ⊤ ≤ U.comap g := by
    rw [← span]
    exact Submodule.span_le.mpr fun x hx => Submodule.subset_span
      ⟨⟨x,hx.1,rfl⟩, eucl_le card (g x) hp hx.2⟩
  let A : Body (EuclideanSpace ℂ ι) := {
    ints := ints, coeff := coeff, lat := L, H := D * H
    height := one_le_mul_of_one_le_of_one_le d height
    smul := act, round := fun _ => round _
    pair := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      change inner ℂ (g x) (g y) ∈ coeff
      simpa [PiLp.inner_apply, g, mul_comm] using pair x hx y hy
    lower := by
      rintro _ ⟨x,hx,rfl⟩ ne
      exact low x hx (fun hx => ne (by simp [hx]))
    span := by
      rintro _ ⟨x,_,rfl⟩
      exact sp (Submodule.mem_top (x := x)) }
  obtain ⟨F⟩ := flag_exists A
  have nd := F.le_dim.trans (show finrank ℂ (EuclideanSpace ℂ ι) ≤ D by simpa)
  have size := nd.trans (Nat.le_pow_clog (by decide : 1 < 2) D)
  have h := reduction F nd size _ 0 F.n (by omega) le_rfl (by simpa using size)
  have s : Submodule.span K (S : Set X) = ⊤ := by
    apply top_unique
    rw [← span]
    exact Submodule.span_mono (fun _ hx => hx.1)
  obtain ⟨b,hb,bi,bm,bc⟩ := obtain_basis A F h φ g S rfl faith smul surj s dim
  refine ⟨b,hb,bi,?_,?_⟩
  · intro i j
    refine (PiLp.norm_apply_le (g (b i)) j).trans ((bm i).trans ?_)
    unfold loss
    rw [show A.H = D * H from rfl]
    simp only [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ?_) (by positivity)
    exact one_le_pow₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) d))
  · intro x B hB hx i
    apply (bc x i).trans
    unfold loss
    rw [mul_assoc _ (2 * _) B]
    refine mul_le_mul_of_nonneg_left ((eucl_le card _ hB hx).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num)) hB

end OAI.NumberTheory.BSD.ArcReduce

@[expose] public section

namespace OAI.NumberTheory.BSD.ArcReduce

open Real Filter Topology

/-- Permitted errors in log estimates. -/
structure Slow (f : ℕ → ℝ) : Prop where
  nonneg n : 0 ≤ f n
  lim : Tendsto (fun n => f n / n) atTop (𝓝 0)

namespace Slow

variable {f g : ℕ → ℝ} {c : ℝ}

theorem add (hf : Slow f) (hg : Slow g) : Slow (fun n => f n + g n) :=
  ⟨fun _ => add_nonneg (hf.nonneg _) (hg.nonneg _), by
    simpa only [add_div, add_zero] using hf.lim.add hg.lim⟩

theorem mul (hc : 0 ≤ c) (hf : Slow f) : Slow (fun n => c * f n) :=
  ⟨fun _ => mul_nonneg hc (hf.nonneg _), by
    simpa only [mul_div_assoc, mul_zero] using hf.lim.const_mul c⟩

theorem le (hg : Slow g) (h : ∀ n, 0 ≤ f n) (l : ∀ n > 0, f n ≤ g n) : Slow f :=
  ⟨h, squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (h _) (by positivity))
    ((eventually_gt_atTop 0).mono fun _ hn =>
      div_le_div_of_nonneg_right (l _ hn) (by positivity)) hg.lim⟩

theorem const (hc : 0 ≤ c) : Slow (fun _ => c) :=
  ⟨fun _ => hc, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

theorem resample (hf : Slow f) (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (k : ℕ) (h : ∀ n, a n ≤ k*n) : Slow (fun n => f (a n)) := by
  refine ⟨fun _ => hf.nonneg _, ?_⟩
  have lim : Tendsto (fun n => k * (f (a n) / a n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hf.lim.comp ha).const_mul (k:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (hf.nonneg _) (by positivity))
    ?_ lim
  filter_upwards [eventually_gt_atTop 0, ha.eventually (eventually_gt_atTop 0)] with n hn hm
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (k:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h _) (hf.nonneg _)

theorem stretch (hf : Slow f) (k : ℕ) : Slow (fun n => f (n * k)) := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simpa using const (hf.nonneg 0)
  exact hf.resample _ (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ hk)
    tendsto_id) k (fun _ => by rw [mul_comm])

theorem divide (hf : Slow f) {k : ℕ} (hk : 0 < k) : Slow (fun n => f (n / k)) := by
  refine hf.resample _ (tendsto_atTop.2 fun b => ?_) 1 (fun n => by simpa using Nat.div_le_self n k)
  exact (eventually_ge_atTop (b*k)).mono fun _ => (Nat.le_div_iff_mul_le hk).mpr

theorem log_pow (k : ℕ) : Slow (fun n => log n ^ k) :=
  ⟨fun n => pow_nonneg (log_natCast_nonneg n) _,
    isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop⟩

theorem log_id : Slow (fun n => log n) := by simpa using log_pow 1

theorem log_monomial {c : ℕ} (hc : 0 < c) (k : ℕ) :
    Slow (fun n => log (c * n^k : ℕ)) ∧ Slow (fun n => log (c * n^k : ℕ)^2) := by
  have e (n : ℕ) (hn : 0 < n) :
      log (c * n^k : ℕ) = log c + k * log n := by
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), Real.log_pow]
  have h := log_natCast_nonneg c
  constructor
  · exact ((const h).add (mul (Nat.cast_nonneg k) log_id)).le
      (fun _ => log_natCast_nonneg _) (fun n hn => (e n hn).le)
  · refine le (add (add (const (sq_nonneg (log c)))
      (mul (show 0 ≤ 2 * log c * k by positivity) log_id))
      (mul (sq_nonneg (k:ℝ)) (log_pow 2))) (fun _ => sq_nonneg _) ?_
    intro n hn
    rw [e n hn]
    exact le_of_eq (by ring)

end Slow

theorem loss_one {D : ℕ} (h : 0 < D) : 1 ≤ loss D := by
  have d : (1:ℝ) ≤ D := by exact_mod_cast h
  unfold loss
  bound

theorem log_loss_nonneg (D : ℕ) : 0 ≤ log (loss D) := by
  rcases D.eq_zero_or_pos with rfl|h
  · simp [loss]
  · exact log_nonneg (loss_one h)

private lemma log_loss_bound {D : ℕ} (h : 0 < D) :
    log (loss D) ≤
    5 * log (100 * D) + (4 / log 2) * log (100 * D)^2 := by
  have d : (1:ℝ) ≤ D := by exact_mod_cast h
  have l : 0 < log 2 := log_pos (by norm_num)
  let t := log (100 * D)
  have ht : 0 ≤ t := log_nonneg (by bound)
  have dl : (Nat.clog 2 D : ℝ) ≤ t / log 2 + 1 := by
    rw [← natCeil_logb_natCast, logb, Nat.cast_ofNat]
    refine le_trans (Nat.ceil_lt_add_one (div_nonneg (log_natCast_nonneg D) l.le)).le ?_
    gcongr
    exact log_le_log (by positivity) (by linarith)
  unfold loss
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_ofNat]
  apply le_trans (b :=
    (t / log 2 + 1) * t + (t / log 2 + 1) * (3*t) + t)
  · have h1 : log (D+1) ≤ t := log_le_log (by positivity) (by linarith)
    have h2 : log (2*D) ≤ t := log_le_log (by positivity) (by linarith)
    gcongr
    exact log_nonneg (by linarith)
  · unfold t
    exact le_of_eq (by ring)

theorem Slow.log_loss {c : ℕ} (hc : 0 < c) (k : ℕ) :
    Slow (fun n => log (loss (c * n^k))) := by
  obtain ⟨a,b⟩ := log_monomial (show 0 < 100 * c by positivity) k
  have l : 0 < log 2 := log_pos (by norm_num)
  refine ((mul (by norm_num : (0:ℝ) ≤ 5) a).add
    (mul (show 0 ≤ 4 / log 2 by positivity) b)).le
    (fun _ => log_loss_nonneg _) (fun n hn => ?_)
  rw [mul_assoc 100 c, Nat.cast_mul 100, Nat.cast_ofNat]
  exact log_loss_bound (by positivity)

end OAI.NumberTheory.BSD.ArcReduce
