module

public import OAI.NumberTheory.BSD.C02.Rot.Core.Move

/-! Variants of `OAI.NumberTheory.HeckeWeil.T.Core` lemmas generalized to arbitrary site types. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rot
open HeckeWeil.T

/-! ## Shared -/

section Shared

open Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y : Type} {d : E → E → ℝ} [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

namespace General

variable (h : General d C p)
include h

variable {s : Finset E}

lemma ghz_nonneg (hs : s.Nonempty) [Nonempty X] : 0 ≤ p.ghz s X := by
  simpa [Book.ghz] using h.ventry (ghz_sep hs) 1 (Classical.ofNonempty : X)

lemma ghz_mono (hs : s.Nonempty) (hle : Nat.card X ≤ Nat.card Y) :
    p.ghz s X ≤ p.ghz s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  unfold Book.ghz
  obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le hle)
  obtain ⟨a, ha⟩ := hs
  have b := box_has (V := ghzView s Y)
    (View.has_copies ha id) (Set.range f)
  simp only [Set.preimage_id] at b
  apply le_trans _ (h.vproject b 1)
  apply le_of_eq
  apply h.vval_embed f f.injective
  · simp [ghzView]
  · simp
  · exact fun y ne => not_not.mp (fun (hn : y ∉ Set.range f) => ne (Set.indicator_of_notMem hn _))

lemma ghz_pow (s : Finset E) (X : Type) [Finite X] (n : ℕ) :
    p.ghz s (Fin n → X) = n • p.ghz s X := by
  rw [Book.ghz, Book.ghz, ← h.vval_pow]
  congr 1
  · ext
    simp only [ghzView, View.rel_copies, id_eq, funext_iff, View.rel_pow]
    exact forall_comm
  · ext; simp

lemma compare_ghz (hs : s.Nonempty) [Nonempty X] [Nonempty Y] (m n : ℕ)
    (hle : m * bits X ≤ n * bits Y) :
    m • p.ghz s X ≤ n • p.ghz s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← h.ghz_pow, ← h.ghz_pow]
  apply h.ghz_mono hs
  have hb : bits (Fin m → X) ≤ bits (Fin n → Y) := by simpa [bits_fun] using hle
  rw [bits_le_iff, rpow_bits] at hb
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact_mod_cast hb

omit h in
private lemma squeeze {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hu : ∀ m n : ℕ, m * c ≤ n → m * x ≤ n * y)
    (hl : ∀ m n : ℕ, (n : ℝ) ≤ m * c → n * y ≤ m * x) :
    x = y * c := by
  by_contra ne
  obtain ⟨m, hm⟩ := exists_nat_gt (y / |x - y * c|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))] at hm
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ _), ← abs_mul, lt_abs] at hm
  have hmc := mul_nonneg (Nat.cast_nonneg m) hc
  rcases hm with hm | hm
  · linarith only [hm, hu m _ (Nat.le_ceil _),
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hmc).le hy]
  · linarith only [hm, hl m _ (Nat.floor_le hmc),
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (m * c)).le hy]

lemma ghz_coe (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    ↑((p.ghz s X).unbotD 0) = p.ghz s X := by
  have h0 : 0 ≤ p.ghz s X := h.ghz_nonneg hs
  generalize p.ghz s X = z at *
  cases z with
  | bot => simp at h0
  | coe => rfl

lemma rate_nonneg (hs : s.Nonempty) : 0 ≤ p.rate s := by
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  rw [← WithBot.coe_nonneg, h.ghz_coe hs]
  exact h.ghz_nonneg hs

lemma ghz_eq (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.ghz s X = ↑(p.rate s * Real.log (Nat.card X)) := by
  rw [← h.ghz_coe hs, WithBot.coe_eq_coe, Book.rate, div_mul_eq_mul_div, mul_div_assoc]
  change _ = _ * bits X
  apply squeeze _ (bits_nonneg X)
  · intro m n hn
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
      WithBot.coe_nsmul, h.ghz_coe hs, h.ghz_coe hs]
    exact h.compare_ghz hs _ _ (by simpa)
  · intro m n hn
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
      WithBot.coe_nsmul, h.ghz_coe hs, h.ghz_coe hs]
    exact h.compare_ghz hs _ _ (by simpa)
  · rw [← WithBot.coe_nonneg, h.ghz_coe hs]
    exact h.ghz_nonneg hs

end General

end Shared

/-! ## Tag -/

section Tag

open ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X : Type} {d : E → E → ℝ} [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {I J : Type} [Fintype I] [Fintype J]

variable {s : Finset E} {V : View E X} {T : I → X → K}

namespace General

variable (h : General d C p)
include h

lemma vval_disjoint (hd : DisjointFamily s V T) :
    p.vval V (∑ i, T i) = p.tag s V T := by
  symm
  rw [Book.tag, h.vval_push (W := V) (f := Prod.snd)]
  · congr 1
    ext x; simp [View.push_snd]
  · exact fun _ hx _ hy a => ⟨fun r => r.2, fun r => ⟨fun ha => hd a ha _ _ _ _ r hx hy, r⟩⟩

lemma vval_tag_le (s : Finset E) (V : View E X) (T : I → X → K) :
    p.vval V (∑ i, T i) ≤ p.tag s V T + ↑(s.card * C.c * Real.log (Nat.card I)) := by
  have b := h.drop_copies s (Prod.fst : I × X → I) (V.comap Prod.snd) (Function.uncurry T)
  rw [bot_sup_eq, h.vval_comap] at b
  rw [show ∑ i, T i = View.push Prod.snd (Function.uncurry T) by ext; simp [View.push_snd]]
  exact b

lemma tag_embed (hs : s.Nonempty) (V : View E X) (T : I → X → K)
    (f : J → I) (hf : Function.Injective f) :
    p.tag s V (T ∘ f) ≤ p.tag s V T := by
  obtain ⟨a, ha⟩ := hs
  have h1 : ((ghzView s I).prod V).Has a Prod.fst :=
    fun _ _ r => r.1 ha
  unfold Book.tag
  apply le_trans _ (h.vproject (box_has h1 (Set.range f)) _)
  apply le_of_eq
  apply h.vval_embed (fun i => (f i.1, i.2))
  · rintro ⟨i, x⟩ ⟨j, y⟩ e; simp_all only [Prod.mk.injEq, hf.eq_iff]
  · simp [ghzView, hf.eq_iff]
  · rintro ⟨i, x⟩; rw [Set.indicator_of_mem (by simp)]; rfl
  · rintro ⟨i, x⟩ ne
    have hi : (i, x) ∈ Prod.fst ⁻¹' Set.range f :=
      by_contra fun hn => ne (Set.indicator_of_notMem hn _)
    obtain ⟨j, hj⟩ := hi
    exact ⟨(j, x), Prod.ext hj rfl⟩

lemma tag_constant (s : Finset E) (V : View E X) (U : X → K) :
    p.tag s V (fun _ : I => U) = p.vval V U + p.ghz s I := by
  rw [Book.tag, add_comm, Book.ghz, ← h.vval_tmul]
  congr 1
  ext; simp [Function.uncurry]

lemma tag_iso (hv : V.supp ⊆ s) {U : I → X → K} (f : I → X ≃ X)
    (hr : ∀ i a x y, V.rel a x y ↔ V.rel a (f i x) (f i y))
    (hm : ∀ i x, T i x = U i (f i x)) :
    p.tag s V T = p.tag s V U := by
  let e : I × X ≃ I × X :=
    { toFun := fun (i, x) => (i, f i x)
      invFun := fun (i, x) => (i, (f i).symm x)
      left_inv := by rintro ⟨i, x⟩; simp
      right_inv := by rintro ⟨i, x⟩; simp }
  refine h.vval_iso e ?_ (fun _ => hm ..)
  rintro a ⟨i, x⟩ ⟨j, y⟩
  refine and_congr_right fun hij => ?_
  by_cases ha : a ∈ V.supp
  · have ej : i = j := hij (hv ha)
    subst j; exact hr ..
  · exact iff_of_true (V.rel_of_notMem ha ..) (V.rel_of_notMem ha ..)

end General

end Tag

/-! ## Fold -/

section Fold

open Transcendence Tensor
open ExtendedRiemannHypothesis (View IsBlock soft)
open scoped Classical

variable {E K X I : Type} [Field K] {p : Book E K}
variable [Finite X] [Fintype I]

variable {s : Finset E} {w : ℝ} {V : View E X}

variable {d : E → E → ℝ} {C : Tariff K}

lemma General.split_ghz (r : General d C p) (h : Split p s w) (T : I → K) :
    p.vval (ghzView s I) T = soft w (fun i => C.scalar (T i)) := by
  rw [h.fiber (View.supp_copies s id) (f := id) (fun _ ha => View.has_copies ha _)]
  refine soft_congr fun i => ?_
  rw [← r.vval_single (ghzView s I) i (T i)]
  congr 1; ext x; by_cases e : x = i <;> simp [e]

lemma General.split_rate (r : General d C p) (h : Split p s w) : p.rate s = w := by
  simp [Book.rate, Book.ghz, r.split_ghz h, ExtendedRiemannHypothesis.soft_const,
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma General.split_tag (r : General d C p) (h : Split p s w) (hv : V.supp ⊆ s) (T : I → X → K) :
    p.tag s V T = soft w (fun i => p.vval V (T i)) := by
  rw [Book.tag, h.fiber
    (((ghzView s I).supp_prod V).trans (Set.union_subset (View.supp_copies s id) hv))
    (f := Prod.fst) (fun _ ha _ _ e => e.1 ha)]
  refine soft_congr fun i => ?_
  symm
  apply r.vval_embed (Prod.mk i) (fun _ _ e => congrArg Prod.snd e)
  · simp
  · simp
  · rintro ⟨j, x⟩ ne
    have e : j = i := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero ne
    exact ⟨x, by rw [e]⟩

lemma General.split_crude (r : General d C p) (h : Split p s w) (hs : s.Nonempty) :
    Crude p s (w + s.card * C.c) := by
  have hw := (r.split_rate h) ▸ r.rate_nonneg hs
  refine ⟨add_nonneg hw (mul_nonneg (by positivity) C.c_nonneg), ?_⟩
  intro X J _ _ L hL T c hb
  have ht := r.vval_tag_le s L.view T
  rw [r.split_tag h (V := L.view) hL] at ht
  simp only [r.vval_view] at ht
  apply ht.trans
  rw [Nat.card_eq_fintype_card, add_mul, WithBot.coe_add, ← add_assoc]
  exact add_le_add (ExtendedRiemannHypothesis.soft_le_add_log_card hw hb) le_rfl

end Fold

end OAI.NumberTheory.BSD.C02.Rot
