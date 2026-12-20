module
public import OAI.NumberTheory.BSD.C02.Rot.Capacity.Interface
import OAI.NumberTheory.EllipticRank.Star.Capacity.Spot
import OAI.NumberTheory.RankCircuits.PriceGeometry.Compact
import OAI.NumberTheory.RankCircuits.QPrice.Diagonal

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Capacity
open ExtendedRiemannHypothesis Transcendence.Tensor
open Transcendence.Schanuel.TensorPrice
open EllipticRank.Star.Capacity
open Sum

-- Keep image instances consistent; also useful for tensor formats.
public abbrev decEqAll (X : Type) : DecidableEq X := Classical.decEq X
attribute [local instance high] decEqAll

variable {S I C D : Type} [Fintype I]

/-- Uniform upper bound at all multiples (in bit units). -/
@[expose] public def Low {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) (o : S) (x : I → S)
    (a b : ℕ) (M : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ v : I → Bits (a*k) → Bits (b*k) → ℚ,
    p.val (layout o x _ _) (table v) ≤ ↑(k * (M * Real.log 2))

namespace Supply

variable (o : S) (x : I → S)

def site : Option I → S ⊕ I
  | none => inl o
  | some i => inr i

variable [Fintype C] [Fintype D]

abbrev resource (C D : Type) [Fintype C] [Fintype D] : Raw ℚ (S ⊕ I) :=
  (Raw.label ℚ (site o) C).prod
    (Raw.pi fun i => Raw.edge ℚ (inl (x i)) (inr i) D)

abbrev encode (t : C × (I → D)) : (resource o x C D).X :=
  (fun _ => t.1, fun i => (t.2 i, t.2 i))

lemma inj : Function.Injective (encode o x (C:=C) (D:=D)) :=
  Function.LeftInverse.injective
    (g := fun z => (z.1 none, fun i => (z.2 i).1))
    (fun _ => rfl)

lemma one (t : C × (I → D)) :
    (resource o x C D).val (encode o x t) = 1 := by
  change shared (Option I) C ℚ (fun _ => t.1) * ∏ i, wire D ℚ (t.2 i, t.2 i) = 1
  simp [shared, wire]

lemma outside (z : (resource o x C D).X) (h : z ∉ Set.range (encode o x)) :
    (resource o x C D).val z = 0 := by
  contrapose! h
  change shared (Option I) C ℚ z.1 * ∏ i, wire D ℚ (z.2 i) ≠ 0 at h
  have p := left_ne_zero_of_mul h
  have q := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
  simp [shared] at p
  simp [wire] at q
  exact ⟨(z.1 none, fun i => (z.2 i).1),
    Prod.ext (funext (p none)) (funext fun i => Prod.ext rfl (q i))⟩

lemma rel_left (s : S) {t t' : C × (I → D)} (h : (layout o x C D).rel s t t') :
    (resource o x C D).lay.rel (inl s) (encode o x t) (encode o x t') := by
  constructor
  · rintro (_|i) e
    · exact h.1 (Sum.inl.inj e)
    · cases e
  · intro i
    exact ⟨fun e => h.2 i (Sum.inl.inj e), by rintro ⟨⟩⟩

lemma rel_right (i : I) {t t' : C × (I → D)}
    (h : t.1 = t'.1) (g : t.2 i = t'.2 i) :
    (resource o x C D).lay.rel (inr i) (encode o x t) (encode o x t') :=
  ⟨fun _ _ => h, fun j => ⟨by rintro ⟨⟩, by rintro ⟨⟩; exact g⟩⟩

variable [Fintype S]

lemma pure_form {T X : Type} [Fintype T] (L : Layout T X) {k : X → ℚ} (h : L.Pure k) :
    ∃ (c : ℚ) (f : T → X → ℚ), (∀ i, L.At i (f i)) ∧ ∀ z, k z = c * ∏ i, f i z := by
  obtain ⟨s, c, f, hf, hk⟩ := h
  refine ⟨c, fun i z => if i ∈ s then f i z else 1, fun i a b e => ?_, fun z => ?_⟩
  · dsimp only
    rw [hf i a b e]
  · rw [Finset.prod_ite_mem, Finset.univ_inter, hk]

lemma split {X Y : Type} (L : Layout S X) (M : Layout S Y)
    (k : ((X × (resource o x C D).X) × Y) → ℚ)
    (h : (((L.map inl).prod (resource o x C D).lay).prod (M.map inl)).Pure k) :
    ∃ (v : I → C → D → ℚ) (w : _ → ℚ), ((L.prod (layout o x C D)).prod M).Pure w ∧
      ∀ a t b, k ((a, encode o x t), b) = w ((a, t), b) * table v t := by
  obtain ⟨c, f, hf, hk⟩ := pure_form _ h
  let F (s) (z : (X × (C × (I → D))) × Y) :=
    f s ((z.1.1, encode o x z.1.2), z.2)
  let proj (i : I) (z : (X × (C × (I → D))) × Y) :=
    (z.1.2.1, z.1.2.2 i)
  have hf' (i : I) : Function.FactorsThrough (F (inr i)) (proj i) := by
    intro z z' e
    exact hf _ _ _
      ⟨⟨by rintro _ ⟨⟩, rel_right o x i (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩, by rintro _ ⟨⟩⟩
  choose g hg using fun i => (Function.factorsThrough_iff _).mp (hf' i)
  refine ⟨fun i a b => g i (a, b), fun z => c * ∏ s, F (inl s) z,
    ⟨Finset.univ, c, fun s => F (inl s), ?_, fun _ => rfl⟩, ?_⟩
  · intro s z z' h
    exact hf _ _ _
      ⟨⟨by rintro _ ⟨⟩; exact h.1.1, rel_left o x s h.1.2⟩, by rintro _ ⟨⟩; exact h.2⟩
  · intro a t b
    rw [hk, Fintype.prod_sum_type, ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => congrFun (hg i) ((a, t), b))

lemma contract {r s : Obj ℚ S}
    (h : (Obj.map inl r * (resource o x C D).obj).Res (Obj.map inl s)) :
    ∃ v : I → C → D → ℚ, (r * lot (layout o x C D) (table v)).Res s := by
  obtain ⟨R, rfl⟩ := r.exists_rep
  obtain ⟨T, rfl⟩ := s.exists_rep
  let := Fintype.ofFinite R.X
  let := Fintype.ofFinite (resource o x C D).X
  change ((R.lay.map inl).prod (resource o x C D).lay).Res
    (tmul R.val (resource o x C D).val) (T.lay.map inl) T.val at h
  obtain ⟨k, hk, e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨v, w, hw, eq⟩ := split o x _ _ k hk
  refine ⟨v, ?_⟩
  change (R.lay.prod _).Res (tmul R.val (table v)) T.lay T.val
  refine (Layout.res_iff ..).mpr ⟨w, hw, fun y => ?_⟩
  rw [e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ =>
    (Fintype.sum_of_injective _ (inj o x) _ _ ?_ ?_).symm
  · intro z hz
    rw [tmul_apply, outside o x z hz, mul_zero, zero_mul]
  · intro t
    rw [tmul_apply, tmul_apply, eq, one, mul_one, mul_assoc, mul_comm (table _ _)]

end Supply

namespace Supply

variable (o : S) (x : I → S)

abbrev token (a b : ℕ) : Obj ℚ (S ⊕ I) :=
  (resource o x (Bits a) (Bits b)).obj

lemma token_eq (a b) :
    token o x a b = (Raw.label ℚ (site o) Bool).obj ^ a *
      (∏ i, (Raw.edge ℚ (inl (x i)) (inr i) Bool).obj) ^ b := by
  rw [token, resource, Raw.prod_obj, Raw.pi_obj, Raw.label_pow, ← Finset.prod_pow]
  simp only [Raw.edge_pow]

lemma token_pow (a b k) :
    token o x a b ^ k = token o x (a*k) (b*k) := by
  rw [token_eq, token_eq, mul_pow, pow_mul, pow_mul]

end Supply

section finite

open Supply

variable [Fintype S] [Nonempty S]
variable {W : Finset S → ℝ} {p : Rate W} {o : S} {x : I → S} {a b : ℕ} {M : ℝ}

def shelf (h : Low p o x a b M) : Offers (bank p) (inl : S → S ⊕ I) where
  cheap u c := ∃ r k, r ≠ 0 ∧ u = Obj.map inl r * token o x a b ^ k ∧
    c = (bank p).q r * Real.exp (M * Real.log 2) ^ (k:ℕ)
  pos := by
    rintro _ _ ⟨_, _, hr, _, rfl⟩
    exact mul_pos ((bank p).pos hr) (pow_pos (Real.exp_pos _) _)
  old hr := ⟨_, 0, hr, by simp, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨r, k, hr, rfl, rfl⟩ ⟨s, l, hs, rfl, rfl⟩
    exact ⟨r*s, k+l, mul_ne_zero hr hs, by rw [map_mul, pow_add, mul_mul_mul_comm],
      by rw [map_mul, pow_add, mul_mul_mul_comm]⟩
  sound := by
    rintro _ _ _ ⟨r, k, _, rfl, rfl⟩ g
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [pow_zero, mul_one] at g ⊢
      apply (bank p).res
      have f := g.map (Sum.elim id (fun _ => o))
      simpa only [Obj.map_map,
        show Sum.elim (id : S → S) (fun _ : I => o) ∘ inl = id from rfl, Obj.map_id] using f
    · rw [token_pow] at g
      obtain ⟨v, hv⟩ := contract _ _ g
      refine ((bank p).res hv).trans ?_
      rw [map_mul, ← Real.exp_nat_mul, bank_lot]
      exact mul_le_mul_of_nonneg_left (expBot_le_expBot.mpr (h k hk v)) ((bank p).nonneg _)

lemma finite_case (h : Low p o x a b M) :
    ∃ V, ∃ q : Rate (S := S ⊕ I) V, q.Extends inl p ∧
      a * V (Finset.univ.image inr) + b * ∑ i, q.d (inl (x i)) (inr i) ≤ M := by
  obtain ⟨s, old, cheap⟩ := (shelf h).extend
  refine ⟨_, s.rate, ?_, ?_⟩
  · intro X _ L t
    apply expBot_injective
    rw [← s.lot_q]
    exact old (lot L t)
  have l : s.q (Raw.label ℚ (site o : Option I → _) Bool).obj =
      Real.exp (s.generalized.width (Finset.univ.image (site o)) * Real.log 2) := by
    change s.q (lot _ _) = _
    rw [s.lot_q, s.rate.val_shared, expBot_coe]
    simp
  have d (t u) : s.q (Raw.edge ℚ t u Bool).obj =
      Real.exp (s.rate.d t u * Real.log 2) := by
    change s.q (lot _ _) = _
    rw [s.lot_q, s.rate.val_wire, expBot_coe]
    simp [Price.d]
  have paid := cheap (token o x a b) (Real.exp (M * Real.log 2))
    ⟨1, 1, one_ne_zero, by simp, by simp⟩
  rw [token_eq, map_mul, map_pow, map_pow, map_prod, l] at paid
  simp_rw [d] at paid
  rw [← Real.exp_sum, ← Finset.sum_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp, ← mul_assoc, ← mul_assoc, ← add_mul,
    mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two)] at paid
  refine (add_le_add (mul_le_mul_of_nonneg_left (s.generalized.width_mono ?_)
    (Nat.cast_nonneg _)) le_rfl).trans paid
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨some i, Finset.mem_univ _, rfl⟩

end finite

section compactness

variable {W : Finset S → ℝ} {p : Rate W} {o : S} {x : I → S} {a b : ℕ} {M : ℝ}

lemma low_pull {T : Type} (f : T → S) (e : T) (g : I → T)
    (h : Low p (f e) (f ∘ g) a b M) :
    Low (p.pull f) e g a b M := by
  simpa only [Low, layout, Price.pull_val, Layout.map_prod, Layout.map_atom, Layout.map_pi,
    Function.comp_apply] using h

lemma trial (h : Low p o x a b M) (c : Finset S) :
    ∃ V, ∃ q : Rate (S := S ⊕ I) V,
      (∀ s ∈ c, ∀ t ∈ c, q.d (inl s) (inl t) = p.d s t) ∧
      a * V (Finset.univ.image inr) + b * ∑ i, q.d (inl (x i)) (inr i) ≤ M := by
  let d := insert o (Finset.univ.image x ∪ c)
  let e : d := ⟨o, Finset.mem_insert_self ..⟩
  let g (i : I) : d := ⟨x i, Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have : Nonempty d := ⟨e⟩
  obtain ⟨V, q, ext, cost⟩ := finite_case (low_pull Subtype.val e g h)
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ d))).hasLeftInverse
  refine ⟨_, q.pull (Sum.map r id), ?_, ?_⟩
  · intro s hs t ht
    have eq (u) (hu : u ∈ c) :
        r u = ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)⟩ := hr ⟨u, _⟩
    rw [Price.pull_d, Sum.map_inl, Sum.map_inl, ext.d, Price.pull_d, eq s hs, eq t ht]
  · rw [Finset.image_image]
    have eq (i) : r (x i) = g i := hr (g i)
    simp_rw [Price.pull_d, Sum.map_inl, eq]
    exact cost

end compactness

open Filter Topology

/-- Duality: add a site for each `i` keeping old distances, with
width + distance cost at most M. -/
public theorem dual [Nonempty I]
    {W : Finset S → ℝ} {p : Price W (trivAV ℚ)}
    {o : S} {x : I → S} {a b : ℕ} {M : ℝ}
    (hb : 0 < b) (h : Low p o x a b M) :
    ∃ V : Finset (S ⊕ I) → ℝ, ∃ q : Price V (trivAV ℚ),
      (∀ s t, q.d (inl s) (inl t) = p.d s t) ∧
      a * V (Finset.univ.image inr) + b * ∑ i, q.d (inl (x i)) (inr i) ≤ M := by
  choose Vs qs eqd cost using trial h
  let u : Ultrafilter (Finset S) := Ultrafilter.of atTop
  have exactd s t : ∀ᶠ c in u, (qs c).d (inl s) (inl t) = p.d s t :=
    Ultrafilter.of_le atTop (eventually_atTop.mpr ⟨{s, t}, fun c hc =>
      eqd c s (hc (by simp)) t (hc (by simp))⟩)
  have ne : (Finset.univ.image (inr : I → S ⊕ I)).Nonempty :=
    Finset.univ_nonempty.image _
  have rad (y) : ∃ r, ∀ᶠ c in u, (qs c).d (inl o) y ≤ r := by
    cases y with
    | inl s => exact ⟨_, (exactd o s).mono (fun _ => Eq.le)⟩
    | inr i =>
      refine ⟨p.d o (x i) + M / b, (exactd o (x i)).mono fun c e =>
        ((qs c).d_triangle _ (inl (x i)) _).trans (add_le_add e.le ?_)⟩
      rw [le_div_iff₀' (by exact_mod_cast hb : (0:ℝ) < b)]
      refine le_trans (le_add_of_nonneg_of_le ?_
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) (cost c)
      · exact mul_nonneg (Nat.cast_nonneg _) ((qs c).width_nonneg _ ne)
      · exact Finset.single_le_sum (fun i _ => (qs c).d_nonneg (inl (x i)) (inr i))
          (Finset.mem_univ i)
  have bdd s t : ∃ r, ∀ᶠ c in u, (qs c).d s t ≤ r := by
    obtain ⟨r, hr⟩ := rad s
    obtain ⟨r', hr'⟩ := rad t
    refine ⟨r+r', ?_⟩
    filter_upwards [hr, hr'] with c hs ht
    rw [Price.d_comm] at hs
    exact ((qs c).d_triangle ..).trans (add_le_add hs ht)
  obtain ⟨V, q, -, dd, ww⟩ := Price.compact u qs bdd
  exact ⟨V, q, fun s t =>
    tendsto_nhds_unique_of_eventuallyEq (dd ..) tendsto_const_nhds (exactd s t),
    le_of_tendsto' (((ww _ ne).const_mul _).add
      ((tendsto_finsetSum _ fun _ _ => dd _ _).const_mul _)) cost⟩

end OAI.NumberTheory.BSD.C02.Rot.Capacity
