module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Deletion
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Sheet.Arr
open OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length]

/-- Rank loss on a cut (intersection with kernel). -/
def dropLen (f : C.Arr) (U : C.Cut) : ℝ :=
  len (U ⊓ f.ker)

lemma dropLen_nonneg (f : C.Arr) (U) : 0 ≤ f.dropLen U := Cut.len_nonneg _

lemma dropLen_mono (f : C.Arr) : Monotone f.dropLen :=
  fun _ _ h => len_mono (inf_le_inf h le_rfl)

variable {f g : C.Arr} {X : C.Ob} {U : C.Cut}

lemma len_map_drop (h : U ≤ f.src.full) :
    len (f.map U) = len U - f.dropLen U := len_map h

lemma dropLen_of_le {V} (e : f.dropLen V = 0) (h : U ≤ V) : f.dropLen U = 0 :=
  le_antisymm ((f.dropLen_mono h).trans_eq e) (f.dropLen_nonneg _)

lemma dropLen_comp (h : U ≤ f.src.full) (m : f.tgt = g.src) :
    (g ⊚ f).dropLen U = f.dropLen U + g.dropLen (f.map U) := by
  have := congrArg len (g.map_comp f U)
  rw [len_map_drop, len_map_drop, len_map_drop h] at this
  · linarith
  · rw [← m]; exact map_le_full ..
  · rw [src_comp]; exact h

lemma Mono.dropLen (m : f.Mono) (U) : f.dropLen U = 0 := by
  simp [Arr.dropLen, m.ker]

lemma recover [C.Ranked] (h : U ≤ f.src.full) (e : f.dropLen U = 0) {V} (v : V ≤ U) :
    U ⊓ f.comap (f.map V) = V := by
  rw [comap_map, inf_eq_left.mpr (v.trans h), ← inf_sup_assoc_of_le _ v,
    Cut.len_eq_zero.mp e, bot_sup_eq]

lemma map_inf_in [C.Ranked] (h : U ≤ f.src.full) (e : f.dropLen U = 0)
    {V V'} (v : V ≤ U) (v' : V' ≤ U) :
    f.map (V ⊓ V') = f.map V ⊓ f.map V' := by
  rw [← map_inf_comap]
  congr 1
  nth_rw 1 [← recover h e v']
  rw [← inf_assoc, inf_eq_left.mpr v]

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Ab]

lemma dropLen_id_mul (X : C.Ob) (h : U ≤ f.src.full) :
    (X.id * f).dropLen (X.full * U) = X.rk * f.dropLen U := by
  rw [dropLen, ker_id_mul, Cut.mul_inf_mul_cut le_rfl le_rfl h f.ker_le_full, inf_idem,
    Cut.len_mul le_rfl (inf_le_left.trans h)]
  rfl

lemma dropLen_mul_id (h : U ≤ f.src.full) (X : C.Ob) :
    (f * X.id).dropLen (U * X.full) = f.dropLen U * X.rk := by
  rw [dropLen, ker_mul_id, Cut.mul_inf_mul_cut h f.ker_le_full le_rfl le_rfl, inf_idem,
    Cut.len_mul (inf_le_left.trans h) le_rfl]
  rfl

/-- A two-stage exit estimate. Evaluate the left exit first. -/
lemma dropLen_mul {V} (v : V ≤ g.src.full) (h : U ≤ f.src.full * V) :
    let d := len (U ⊓ (f.ker * g.src.full))
    (f * g).dropLen U ∈ Set.Icc d (d + f.tgt.rk * g.dropLen V) := by
  dsimp only
  have eq : f * g = f.tgt.id * g ⊚ (f * g.src.id) := by
    rw [← comp_mul_comp, id_comp rfl, comp_id rfl] <;> simp
  have l : U ≤ (f * g.src.id).src.full := by
    rw [src_mul, Ob.src_id, Ob.full_mul]
    exact h.trans (mul_le_mul' le_rfl v)
  rw [eq, dropLen_comp l (by simp), ← ker_mul_id, ← dropLen]
  refine ⟨le_add_of_nonneg_right (dropLen_nonneg ..), ?_⟩
  rw [← dropLen_id_mul _ v]
  exact add_le_add le_rfl (dropLen_mono _ (((f * g.src.id).map_mono h).trans (by
    rw [map_mul_id le_rfl v]; exact mul_le_mul' (map_le_full ..) le_rfl)))

end Sheet.Arr

namespace C09.Weaver.Cloth
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} {S : Sky G a} {L : Weaver W G}
variable {ι J A : Type} [Fintype A]
variable (c : L.Cloth ι) (P : ι → Portion) (B : Edges ι Packet)

/-- Fees to anchors alone ensure that each exit kills no sections.
The condition persists on any subsystem containing the anchors. -/
structure Covers (t : A ↪ ι) : Prop where
  wide (k) : c.width (t k) ≤ (P (t k)).size
  le (i) : c.width i - ∑ k, (B i (t k)).comass ≤ (P i).size

omit [W.Core] in
lemma Covers.pull {c : L.Cloth ι} {P B} {t : A ↪ ι} (h : c.Covers P B t)
    (f : J ↪ ι) (u : A ↪ J) (e : ∀ k, f (u k) = t k) :
    (c.pull f).Covers (P ∘ f) (B.submatrix f) u := by
  constructor
  · simpa [e] using h.wide
  · intro j; simpa [e] using h.le (f j)

variable [L.Ready] [Finite ι] [Finite J]

/-- Loss on section. -/
def loss := (c.out P).dropLen (c.sec (B.profile G))

lemma loss_reindex {f : J ↪ ι} (h : Function.Surjective f) :
    c.loss P B = (c.pull f).loss (P ∘ f) (B.submatrix f) := by
  rw [loss, out, batch_reindex (c.commute_sprout P) h, c.sec_reindex h]
  rfl

variable [L.Masked]

lemma loss_peel (s : Shortening L S) {i} {f : J ↪ ι} (h : Removes i f) :
    let d := S.v B (c.width - B.fee - atOne i (P i).size)
    c.loss P B ∈ Set.Icc d
      (d + (c.paneAt P i).rk * (c.pull f).loss (P ∘ f) (B.submatrix f)) := by
  have v : (c.pull f).sec ((B.profile G).submatrix f) ≤ ((c.pull f).out (P ∘ f)).src.full := by
    rw [((c.pull f).out_on ..).src]
    exact (c.pull f).sec_le _
  have u := c.sec_le_peel h (B.profile G)
  rw [← (c.germ_on P i).src] at u
  have q := Arr.dropLen_mul v u
  dsimp only at q ⊢
  rw [← c.out_peel _ h, c.germ_ker, (c.germ_on ..).tgt, W.νη.rk_ob (W.νη.dom_all _),
    ((c.pull f).out_on ..).src] at q
  rw [← s.mask, c.cyl_peel h]
  exact q

omit [W.Core] [L.Masked] [L.Ready] in
lemma anchor_fee (t : A ↪ ι) (i : ι) : ∑ k, (B i (t k)).comass ≤ B.fee i := by
  let := Fintype.ofFinite ι
  rw [Edges.fee_eq_comass, ← Finset.sum_map _ t (fun j => (B i j).comass)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Packet.comass_nonneg _)

variable [S.Basic]

lemma loss_zero (s : Shortening L S) {t : A ↪ ι} (h : c.Covers P B t) :
    c.loss P B = 0 := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    by_cases all : Function.Surjective t
    · rw [loss, c.out_wide]
      · exact (Ob.mono_id _).dropLen _
      · intro i; obtain ⟨k,rfl⟩ := all i; exact h.wide k
    obtain ⟨i, hi⟩ := not_forall.mp all
    let f := Function.Embedding.subtype (· ≠ i)
    let u := t.codRestrict (· ≠ i) (fun k e => hi ⟨k, e⟩)
    have lt : Nat.card {j // j ≠ i} < n := by
      let := Fintype.ofFinite ι
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := i) (by simp)
    have v := ih _ lt _ _ _ (h.pull f u (fun _ => rfl)) rfl
    have z : S.v B (c.width - B.fee - atOne i (P i).size) = 0 := by
      apply S.v_vanish (i := i)
      rw [Pi.sub_apply, Pi.sub_apply, atOne_self]
      exact sub_nonpos.mpr ((sub_le_sub_left (anchor_fee B t i) _).trans (h.le _))
    have q := c.loss_peel P B s (removesSubtype i)
    dsimp only at q
    rw [v, z, mul_zero, add_zero] at q
    exact le_antisymm q.2 q.1

end C09.Weaver.Cloth
end OAI.NumberTheory.BSD.RADCOM
