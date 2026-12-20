module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Post

/-!
# Posting sparse chunks

Transport many chunks per slot along a permutation of slots,
with calls bounded in terms of active chunks. Compact at the sending end.
Use one letter to certify the receivers' knowledge of packed addresses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

namespace Mail

@[wire_rule] def active {k : ℕ} (m w : ℕ) (j : Fin k) := w * j.val < m

lemma pop_active (k m w : ℕ) :
    w * pop (active (k := k) m w) ≤ m + w := by
  rcases w.eq_zero_or_pos with rfl | wp
  · simp
  have f (j : Fin k) (h : active m w j) : j.val < m / w + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm]; exact h.le))
  have le : pop (active (k := k) m w) ≤ m / w + 1 := by
    nth_rw 1 [← Nat.card_fin (m / w + 1)]
    refine Nat.card_le_card_of_injective (fun j => ⟨_, f j.val j.property⟩) ?_
    exact fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val (m / w + 1)) e))
  apply (Nat.mul_le_mul_left w le).trans
  rw [mul_add, mul_one]
  gcongr
  exact Nat.mul_div_le ..

variable {c : Scale} (f : Focus c)

def linear : Address f ≃ Fin (Nat.card (Address f)) :=
  finProdFinEquiv.trans (finCongr (by oom))

lemma letter_width : width (Batch c → Address f) ≤ f.w := by oom

@[oom_inline] abbrev Index (c : Scale) := Unit ⊕ Batch c

variable [PairAPI] (want : Address f → Prop)

/-- At sender: packed address per original chunk. Same as `route`,
but using unpack to make the gates calculation easy. -/
def target := unpack want (linear f).symm

def route : Equiv.Perm (Address f) :=
  (compact want).trans (linear f).symm

def prepared (S : Words f) : Words f :=
  let chunks := pack want S
  fun p => chunks (linear f p)

/-- `tag`: receiving slot to sending slot. Witness `a`: packed address
at sender of each receiving chunk. Certificate via one call (letter)
plus posting by those addresses, for active batches only. -/
def sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    Index c → Query f.b f.w :=
  let goals := target f want
  let q := letter (letter_width f) tag (fun i j => a (j, i)) (fun i j => goals (j, i))
  let m := pop want
  concat (fun _ => q) (post f a (prepared f want S) R (active m f.b))

@[wire_rule] lemma sparse_gates :
    Gates (fun p : _ × _ × _ × _ × _ =>
      sparse f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (f.hop * c.S ^ ⌜20000⌝) := by
  unfold sparse target prepared
  wire
  oom

lemma uses_sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    f.b * uses (sparse f want tag S R a) ≤ 2 * f.b + pop want := by
  simp only [sparse, letter, uses_concat, uses_unit, uses_post]
  rw [mul_add, mul_one]
  have := pop_active (count c) (pop want) f.b
  omega

lemma prep_eq (S : Words f) (p) :
    prepared f want S (route f want p) = S p :=
  congrArg S ((route f want).symm_apply_apply p)

lemma packed (p) (h : want p) :
    active (pop want) f.b (route f want p).1 := by
  have le : (linear f (route f want p)).val < pop want := by
    simpa [route] using (compact_lt want p).mpr h
  exact lt_of_le_of_lt (Nat.le_add_left ..) le

variable (tag : Perm f)

def back : Equiv.Perm (Address f) :=
  Equiv.prodCongr (Equiv.refl _) tag

def destination : Equiv.Perm (Address f) :=
  (back f tag).trans (route f want)

lemma pass_sparse (S R : Words f) (a : Map f)
    (off : ∀ p, ¬want (back f tag p) → S (back f tag p) = R p) :
    Pass (sparse f want tag S R a) ↔
      a = destination f want tag ∧ ∀ p, S (back f tag p) = R p := by
  simp only [sparse, pass_concat, pass_unit, good_letter, tag.bijective, true_and]
  have auth : (∀ i, (fun j => target f want (j, tag i)) = (fun j => a (j, i))) ↔
      a = destination f want tag :=
    ⟨fun h => funext (fun p => (congrFun (h p.2) p.1).symm), by rintro rfl; exact fun _ => rfl⟩
  rw [auth]
  apply and_congr_right
  rintro rfl
  rw [pass_post]
  · simp only [destination, Equiv.trans_apply, prep_eq]
  · intro p dead
    rw [destination, Equiv.trans_apply, prep_eq]
    apply off
    exact fun hp => dead (packed f want _ hp)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Mail
