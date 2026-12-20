module
public import OAI.NumberTheory.BSD.C10.Decouple.Phase
public import OAI.NumberTheory.BSD.C10.DSL.Config
public import OAI.NumberTheory.BSD.C10.Decouple.Seed
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open Sum Function Filter Topology
open scoped Matrix Quaternion

namespace OAI.NumberTheory.BSD.C10.Decoupling

open QHerm C09

structure Drops {i j : Type} (f : j ↪ i) (b : i) : Prop where
  avoids (x) : f x ≠ b
  covers (y) : y ≠ b → ∃ x, f x = y

inductive OrdCost (N : Numerics) :
    (I : Idx) → QHerm I → (I → ℝ) → ℝ → Prop
  | nil {I : Idx} {D : QHerm I} {l : I → ℝ} {c} (empty : IsEmpty I) (le : 0 ≤ c) : OrdCost N I D l c
  | step {I : Idx} {D : QHerm I} {l : I → ℝ} {c} (b : I) (J : Idx) (f : J ↪ I) (drop : Drops f b)
      (d : ℝ) (rest : OrdCost N J (D.submatrix f) (l ∘ f) d)
      (le : N.V 0 (D - spike b (l b / N.a)) + l b * d ≤ c) :
      OrdCost N I D l c

inductive AuxCost (N : Numerics) (M : Idx) (ε : ℝ) :
    (I : Idx) → QHerm (M ⊕ I) → ℝ → Prop
  | nil {I : Idx} {D c} (empty : IsEmpty I) (le : 0 ≤ c) : AuxCost N M ε I D c
  | step {I : Idx} {D : QHerm (M ⊕ I)} {c} (b : I) (J : Idx) (f : J ↪ I)
      (drop : Drops f b) (d : ℝ)
      (rest : AuxCost N M ε J (D.submatrix (Sum.map id f)) d)
      (le : ∀ t ∈ Set.Icc (0:ℝ) 1, N.exitBound 0 D b ε t + ε^N.a * d ≤ c) :
      AuxCost N M ε I D c

variable {N : Numerics} {I J : Idx}

private theorem exists_drop (I : Idx) (b : I) :
    ∃ (J : Idx) (f : J ↪ I), Drops f b ∧ Fintype.card J < Fintype.card I := by
  let J := Idx.of {x : I // x ≠ b}
  let f : J ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hd : Drops f b := ⟨fun x => x.2, fun y h => ⟨⟨y,h⟩,rfl⟩⟩
  exact ⟨J, f, hd, Fintype.card_lt_of_injective_not_surjective _ f.injective
    (fun h => by obtain ⟨x,hx⟩ := h b; exact hd.avoids x hx)⟩

private theorem drop_induction {motive : Idx → Prop}
    (nil : ∀ I : Idx, IsEmpty I → motive I)
    (step : ∀ I : Idx, ∀ b : I, ∀ (J : Idx) (f : J ↪ I),
      Drops f b → motive J → motive I)
    (I : Idx) : motive I := by
  refine (measure (fun I : Idx => Fintype.card I)).wf.induction I ?_
  intro I ih
  rcases isEmpty_or_nonempty I with h|⟨⟨b⟩⟩
  · exact nil I h
  obtain ⟨J,f,d,c⟩ := exists_drop I b
  exact step I b J f d (ih J c)

abbrev copies (I : Idx) (n : ℕ) := Idx.of (I × Fin n)

namespace AuxCost

variable (N) [N.CenterBasic] [N.SpreadBase] (I)

private theorem eventually_pairWith (H : QHerm I)
    {ε : ℝ} (hε : 0 < ε) (J : Idx) (g : J → I) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop,
      AuxCost N (copies I n) ε J (pairWith N.a n H ε g) c := by
  induction J using drop_induction generalizing c with
  | nil J h => exact .of_forall fun _ => .nil h hc.le
  | step J b K f drop ih =>
    have hr : 0 < ε ^ N.a := pow_pos hε _
    filter_upwards [ih (g ∘ f) (div_pos (half_pos hc) hr),
      phase_pair N H hε g b (half_pos hc)] with n h z
    refine .step b K f drop (c/2/ε^N.a) ?_ (fun t ht => ?_)
    · have he : (pairWith N.a n H ε g).submatrix (Sum.map id f) =
          pairWith N.a n H ε (g ∘ f) := by
        ext (x|x) (y|y) : 2 <;> rfl
      rw [he]
      exact h
    · cash only [hr, z t ht]

theorem eventually_pair (H : QHerm I)
    {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop,
      AuxCost N (copies I n) ε I (pair N.a n H ε) c := by
  simpa only [pairWith, Sum.map_id_id, submatrix_id] using eventually_pairWith N I H hε I id hc

end AuxCost

namespace OrdCost

variable {D : QHerm I} {l : I → ℝ} {c : ℝ}

theorem mono (h : OrdCost N I D l c) {c' : ℝ} (h' : c ≤ c') :
    OrdCost N I D l c' := by
  cases h with
  | nil e le => exact .nil e (le.trans h')
  | step b J f drop d rest le =>
    exact .step b J f drop d rest (le.trans h')

private theorem of_reindex [N.CenterBasic] {g : J → I} (hg : Bijective g)
    (h : OrdCost N J (D.submatrix g) (l ∘ g) c) :
    OrdCost N I D l c := by
  cases h with
  | nil e le => exact .nil (hg.surjective.isEmpty) le
  | step b K f drop d rest le =>
    refine .step (g b) K (f.trans ⟨g,hg.injective⟩) ?_ d rest ?_
    · refine ⟨fun x => hg.injective.ne (drop.avoids x), ?_⟩
      intro y hy
      obtain ⟨y,rfl⟩ := hg.surjective y
      obtain ⟨x,rfl⟩ := drop.covers y (ne_of_apply_ne g hy)
      exact ⟨x,rfl⟩
    · rw [← N.V_reindex _ _ (Equiv.ofBijective g hg), show ⇑(Equiv.ofBijective g hg) = g from rfl,
        submatrix_sub, submatrix_spike b _ hg.injective]
      exact le

private theorem march {n : ℕ} (Goal : ℕ → ℝ → Prop)
    (z t : Fin n → ℝ) (h0 : Goal 0 c)
    (step : ∀ k : Fin n, ∀ b : ℝ, Goal k b → Goal (k+1) (z k + t k * b)) :
    Goal n ((∑ k, z k * ∏ j ∈ Finset.Ioi k, t j) + (∏ k, t k) * c) := by
  have stage (m : ℕ) (hm : m ≤ n) : ∃ b, Goal m b ∧
      (∏ j : Fin n with m ≤ Fin.val j, t j) * b =
        (∑ k : Fin n with Fin.val k < m, z k * ∏ j ∈ Finset.Ioi k, t j) + (∏ k, t k) * c := by
    induction m with
    | zero => exact ⟨_, h0, by simp⟩
    | succ m ih =>
      obtain ⟨b,hb,eq⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin n := ⟨m,hm⟩
      refine ⟨_, step k b hb, ?_⟩
      have ep : ({j : Fin n | m+1 ≤ Fin.val j} : Finset (Fin n)) = Finset.Ioi k := by
        ext; simp [k, Fin.lt_def]
      have ep' : ({j : Fin n | m ≤ Fin.val j} : Finset (Fin n)) = insert k (Finset.Ioi k) := by
        ext
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_Ioi, k, Fin.lt_def, Fin.ext_iff]
        omega
      have es : ({j : Fin n | Fin.val j < m+1} : Finset (Fin n)) =
          insert k ({j : Fin n | Fin.val j < m} : Finset (Fin n)) := by
        ext
        simp [k, Fin.ext_iff]
        omega
      rw [ep', Finset.prod_insert (by simp)] at eq
      rw [ep, es, Finset.sum_insert (by simp [k]), add_assoc, ← eq]
      ring
  obtain ⟨b,hb,eq⟩ := stage n le_rfl
  simp [Fin.is_lt, not_le_of_gt (Fin.is_lt _)] at eq
  rwa [← eq]

end OrdCost

/-- Short lengths on an ordinary expansion. -/
def short (a : ℕ) (I : Idx) (n : ℕ) (r : ℝ) (x : copies I n) : ℝ :=
  exitLength a r x.2

theorem short_pos (a : ℕ) (I : Idx) (n : ℕ) {r : ℝ} (hr : 0 < r) (x : copies I n) :
    0 < short a I n r x :=
  exitLength_pos a hr x.2

theorem prod_short (a : ℕ) (I : Idx) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∏ x, short a I n r x = r ^ (a * Fintype.card I) := by
  rw [Fintype.prod_prod_type]
  simp only [short, prod_exitLength hn a hr, Finset.prod_const, Finset.card_univ, pow_mul]

namespace OrdCost

open SpreadExit

variable (N I) (n : ℕ)

private def Tag (H : QHerm I) (b : I) (r : ℝ) (m : ℕ) (c : ℝ) : Prop :=
  ∃ (J : Idx) (g : J ↪ copies I n),
    (∀ x, x ∈ Set.range g ↔ (x.1 = b → (x.2:ℕ) < m)) ∧
    OrdCost N J ((pool N.a n H).submatrix g) (short N.a I n r ∘ g) c

variable {N I n} {H : QHerm I} {b : I} {r c : ℝ}

private theorem tag_zero {f : J ↪ I} (drop : Drops f b)
    (smaller : OrdCost N (copies J n) (pool N.a n (H.submatrix f)) (short N.a J n r) c) :
    Tag N I n H b r 0 c := by
  refine ⟨copies J n, ⟨Prod.map f id, f.injective.prodMap injective_id⟩, ?_, ?_⟩
  · rintro ⟨x,k⟩
    simp only [Nat.not_lt_zero, imp_false]
    constructor
    · rintro ⟨⟨y,j⟩,hy⟩
      have he : f y = x := congrArg Prod.fst hy
      exact he ▸ drop.avoids y
    · intro h
      obtain ⟨y,rfl⟩ := drop.covers x h
      exact ⟨(y,k),rfl⟩
  · rw [← pool_submatrix _ _ _ f.injective] at smaller
    exact smaller

private theorem tag_end [N.CenterBasic] (h : Tag N I n H b r n c) :
    OrdCost N (copies I n) (pool N.a n H) (short N.a I n r) c := by
  obtain ⟨J,g,hg,h⟩ := h
  exact of_reindex ⟨g.injective,fun y => (hg y).2 (fun _ => y.2.2)⟩ h

private theorem drop_last {k : Fin n} (g : J ↪ copies I n)
    (hg : ∀ x, x ∈ Set.range g ↔ (x.1 = b → (x.2:ℕ) < k)) :
    ∃ f : J ↪ Upto b k, Drops f (Upto.last b k) ∧ Subtype.val ∘ f = g := by
  have hs (x) := (hg (g x)).mp ⟨x,rfl⟩
  let f : J ↪ Upto b k :=
    ⟨fun x => ⟨g x,fun h => le_of_lt (Fin.mk_lt_mk.mpr (hs x h))⟩,
      fun _ _ h => g.injective (congrArg Subtype.val h)⟩
  refine ⟨f, ⟨?_, ?_⟩, rfl⟩
  · intro x h
    have e : g x = (b,k) := congrArg Subtype.val h
    have hx := hs x
    rw [e] at hx
    exact Nat.lt_irrefl _ (hx rfl)
  · intro x hx
    have hm (h : x.val.1 = b) : x.val.2 < k :=
      lt_of_le_of_ne (x.property h) fun h' => hx (Subtype.ext (Prod.ext h h'))
    obtain ⟨y,hy⟩ := (hg x.val).mpr hm
    exact ⟨y,Subtype.ext hy⟩

private theorem test_value [N.CenterBasic] (H : QHerm I) (b : I) (r : ℝ) (k : Fin n) :
    N.V 0 ((pool N.a n H).submatrix (Subtype.val : Upto b k → _) -
      spike (Upto.last b k) (exitLength N.a r k / N.a)) =
    N.V 0 ((bare H).shorten N.a b r k) := by
  have he : ((bare H).shorten N.a b r k).submatrix inr =
      (pool N.a n H).submatrix Subtype.val -
        spike (Upto.last b k) (exitLength N.a r k / N.a) := by
    rw [shorten, submatrix_sub, submatrix_spike (Upto.last b k) _ inr_injective]
    rfl
  rw [← he]
  exact N.V_reindex 0 ((bare H).shorten N.a b r k) (Equiv.emptySum _ _).symm

private theorem tag_succ [N.CenterBasic] (k : Fin n) (h : Tag N I n H b r k c) :
    Tag N I n H b r (k+1)
      (N.V 0 ((bare H).shorten N.a b r k) + exitLength N.a r k * c) := by
  obtain ⟨J,g,hg,h⟩ := h
  obtain ⟨f,drop,hf⟩ := drop_last g hg
  refine ⟨.of (Upto b k), ⟨Subtype.val,Subtype.val_injective⟩, ?_,
    .step (Upto.last b k) J f drop c ?_ ?_⟩
  · intro x
    simp only [Nat.lt_succ_iff]
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
  · rw [← hf] at h
    exact h
  · rw [← test_value]
    exact le_rfl

private theorem one_team [N.CenterBasic] {f : J ↪ I} (drop : Drops f b)
    (smaller : OrdCost N (copies J n) (pool N.a n (H.submatrix f)) (short N.a J n r) c)
    (hr : 0 < r) (hn : 0 < n) :
    OrdCost N (copies I n) (pool N.a n H) (short N.a I n r)
      (N.exitError 0 (bare H) b r n + r ^ N.a * c) := by
  apply tag_end (b := b)
  rw [Numerics.exitError, ← prod_exitLength hn N.a hr]
  simp only [Edges.join_zero_zero]
  exact march _ _ _ (tag_zero drop smaller) (fun k _ => tag_succ k)

variable (N) [N.CenterBasic] [N.Spread]

private theorem eventually_error (b : I) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n in atTop, N.exitError 0 (bare (r • (1 : QHerm I))) b r n ≤ c := by
  let D := bare (r • (1 : QHerm I))
  obtain ⟨x, -, h⟩ := N.exitError_asymptotic 0 b (tendsto_const_nhds (x := D))
    hr tendsto_const_nhds tendsto_id
  have z : N.exitBound 0 D b r x = 0 := by
    refine N.exitBound_eq_zero' _ _ hr ?_ _
    unfold D
    rw [bare_inr]
    intro hp
    simpa [diag, spike_apply] using hp.diag_pos b
  rw [z] at h
  simpa only [zero_add, D, id_eq] using h c hc

theorem eventually_pool (I : Idx) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n in atTop, OrdCost N (copies I n)
      (pool N.a n (r • (1 : QHerm I))) (short N.a I n r) c := by
  induction I using drop_induction generalizing c with
  | nil I h =>
    exact .of_forall fun _ => .nil ⟨fun x => isEmptyElim x.1⟩ hc.le
  | step I b J f drop ih =>
    have hp : 0 < r ^ N.a := pow_pos hr _
    filter_upwards [ih (div_pos (half_pos hc) hp),
      eventually_error N b hr (half_pos hc), eventually_gt_atTop 0] with n h e hn
    rw [← submatrix_one f f.injective, ← submatrix_smul] at h
    apply (one_team drop h hr hn).mono
    cash only [hp, e]

end OrdCost

end OAI.NumberTheory.BSD.C10.Decoupling

namespace OAI.NumberTheory.BSD.C10.Decoupling

open QHerm C09

/-- Mass of a spread block, normalized to a preceding section. -/
def mass (a : ℕ) (I : Idx) (t : ℝ) := t ^ (a * Fintype.card I)

theorem mass_pos (a : ℕ) (I : Idx) {t : ℝ} (ht : 0 < t) :
    0 < mass a I t :=
  pow_pos ht _

@[simp] theorem mass_one (a : ℕ) (I : Idx) :
    mass a I 1 = 1 := one_pow _

namespace Seed

variable (S : Seed)

theorem σ_ratio (a : ℕ) (I : Idx) (r : ℝ) :
    S.σ a (Fintype.card I) r = mass a I (r + S.ε) / mass a I r :=
  div_pow ..

theorem short_ε_le (a : ℕ) (I : Idx) (n : ℕ) (x : copies I n) :
    short a I n S.ε x ≤ S.long n :=
  (exitLength_le_one a S.ε_pos S.ε_lt.le x.2).trans (S.one_le_long n)

/-- Joint numerical certificate (standard, unbarred). -/
structure Cert (N : Numerics) (I : Idx) (n : ℕ) (r : ℝ) : Prop where
  ready : S.Ready N.a (Fintype.card I) r
  copies_pos : 0 < n
  short_le : ∀ x, short N.a I n (r + S.ε) x ≤ S.long n
  early : OrdCost N (copies I n)
    (pool N.a n ((r + S.ε) • (1 : QHerm I)))
    (short N.a I n (r + S.ε)) (S.h * mass N.a I (r + S.ε))
  late : OrdCost N (copies I n)
    (pool N.a n (S.ε • (1 : QHerm I)))
    (short N.a I n S.ε) (S.h * mass N.a I S.ε)
  aux : AuxCost N (copies I n) S.ε I
    (pair N.a n (r • (1 : QHerm I)) S.ε)
    (S.h * (mass N.a I r * mass N.a I S.ε))
  lower : (1 - S.h) * mass N.a I S.ε ≤
    N.V 0 (pool N.a n (S.ε • (1 : QHerm I)))

variable (N : Numerics) [N.CenterBasic]

theorem eventually_cert [N.Spread] (I : Idx) {r : ℝ}
    (h : S.Ready N.a (Fintype.card I) r) :
    ∀ᶠ n in atTop, S.Cert N I n r := by
  have hp := add_pos h.pos S.ε_pos
  have h₁ := mass_pos N.a I hp
  have h₂ := mass_pos N.a I S.ε_pos
  have h₃ := mass_pos N.a I h.pos
  have hlow := (V_pool N I S.ε_pos).eventually
    (le_mem_nhds (show (1 - S.h) * mass N.a I S.ε < mass N.a I S.ε from
      mul_lt_of_lt_one_left h₂ (sub_lt_self _ S.h_pos)))
  filter_upwards [eventually_gt_atTop 0, eventually_exitLength_le h.fits,
    OrdCost.eventually_pool N I hp (mul_pos S.h_pos h₁),
    OrdCost.eventually_pool N I S.ε_pos (mul_pos S.h_pos h₂),
    AuxCost.eventually_pair N I (r • 1) S.ε_pos (mul_pos S.h_pos (mul_pos h₃ h₂)), hlow]
    with n hn hs early late aux low
  exact ⟨h, hn, fun x => hs _ hp (by rw [sub_add_cancel]) x.2, early, late, aux, low⟩

/-- Right-endpoint paired block parameter in barred situation. -/
def barred {I : Type} [DecidableEq I] (T : QHerm I) :=
  S.right • (1 : QHerm I) + S.δ • T

/-- `load`: relative pre-installation base rank after omission,
times the exit-object rank for omitted groups. -/
structure BarCert (N : Numerics) (I : Idx) (n : ℕ) (T : QHerm I) (load : ℝ) : Prop where
  wide (x : copies I n) :
    N.a * (pool N.a n (S.barred T + S.ε • 1)).diag x ≤ S.long n
  aux : ∃ c, 0 < c ∧
    c * load ≤ S.h * (mass N.a I S.right * mass N.a I S.ε) ∧
    AuxCost N (copies I n) S.ε I
      (pair N.a n (S.barred T) S.ε) c

private theorem wide (a : ℕ) (I : Idx) (T : QHerm I)
    (hs : ∀ i : I, S.s * |a * T.diag i| ≤ S.A)
    (n : ℕ) (x : copies I n) :
    a * (pool a n (S.barred T + S.ε • 1)).diag x ≤ S.long n := by
  rw [pool_diag, mul_add, ← mul_div_assoc, barred, add_right_comm, ← add_smul,
    right_add, one_smul, diag_add, Pi.add_apply,
    show (1 : QHerm I).diag x.1 = 1 by rw [diag, one_m, Matrix.one_apply_eq]; rfl, add_sub_cancel_left,
    diag_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (a:ℝ) S.δ, long]
  rw [add_comm 1]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) ?_
  · exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) S.δ_pos.le)
      ((mul_le_mul_of_nonneg_right S.δ_le (abs_nonneg _)).trans (hs _))
  · by_cases ha : (a:ℝ) = 0
    · rw [ha, zero_mul]; exact zero_le_one
    · exact (mul_inv_cancel₀ ha).le

private theorem small_payload {b : ℝ} (hb : 0 < b) (load : ℝ) :
    ∃ c, 0 < c ∧ c * load ≤ b := by
  have h : 0 < max 1 load := zero_lt_one.trans_le (le_max_left ..)
  exact ⟨_, div_pos hb h, (mul_le_mul_of_nonneg_left (le_max_right 1 _)
    (div_pos hb h).le).trans (div_mul_cancel₀ _ h.ne').le⟩

theorem eventually_barCert [N.SpreadBase] (I : Idx) (T : QHerm I)
    (load : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ S : Seed, S.A = A → S.s = s →
      ∀ᶠ n in atTop, S.BarCert N I n T load := by
  have hl : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, s * |N.a * T.diag i| ≤ A := by
    refine eventually_all.mpr fun i => (tendsto_id.mul_const _).eventually (ge_mem_nhds ?_)
    simpa using hA
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with s hs
  rintro S rfl rfl
  obtain ⟨c,hc,hc'⟩ := small_payload
    (mul_pos S.h_pos (mul_pos (mass_pos N.a I S.right_pos) (mass_pos N.a I S.ε_pos))) load
  exact (AuxCost.eventually_pair N I (S.barred T) S.ε_pos hc).mono fun n h =>
    ⟨S.wide N.a I T hs n, c, hc, hc', h⟩

end Seed

end OAI.NumberTheory.BSD.C10.Decoupling
