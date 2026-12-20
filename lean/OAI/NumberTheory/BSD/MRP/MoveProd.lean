module

public import OAI.NumberTheory.BSD.MRP.Move
public import OAI.NumberTheory.BSD.MRP.BitPair
public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.Nilpotent.Basic
import OAI.NumberTheory.BSD.Cat.CutPi

noncomputable section
namespace OAI.NumberTheory.BSD.MRP

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped Function

variable {ι : Type} {C : Stage} {X : C.Obj}

/-! ## Noncommutative products -/

public lemma unit_ncp {M : Type*} [Monoid M] {u : ι → M} (hu : ∀ i, IsUnit (u i))
    (s : Finset ι) (comm) :
    IsUnit (s.noncommProd u comm) :=
  Finset.noncommProd_induction s u comm IsUnit (fun _ _ => IsUnit.mul)
    isUnit_one (fun i _ => hu i)

public lemma cheap_ncp [C.Full] {F : X.Flt} {u : ι → X.End}
    (hu : ∀ i, u i ∈ cheap F) (s : Finset ι) (comm) :
    s.noncommProd u comm ∈ cheap F :=
  Finset.noncommProd_induction s u comm (· ∈ cheap F) (fun _ _ => (cheap F).mul_mem)
    (cheap F).one_mem (fun i _ => hu i)

/-- Semiconjugacy, allowing a permutation of the factors. -/
lemma ncp_semiconj [Fintype ι] {M : Type*} [Monoid M] {w : M} {u v : ι → M}
    (e : Equiv.Perm ι) (he : ∀ i, w * u i = v (e i) * w)
    (cu cv) :
    w * Finset.univ.noncommProd u cu =
      Finset.univ.noncommProd v cv * w := by
  suffices h : ∀ (s t : Finset ι), s.map e.toEmbedding = t → ∀ (cu cv),
      w * s.noncommProd u cu = t.noncommProd v cv * w from h _ _ (by simp) cu cv
  intro s
  induction s using Finset.cons_induction_on with
  | empty =>
      intro t h cu cv; rw [Finset.map_empty] at h; subst t; simp
  | cons i s hi ih =>
      intro t h cu cv
      rw [Finset.map_cons] at h
      subst t
      rw [Finset.noncommProd_cons, Finset.noncommProd_cons, ← mul_assoc, he,
          mul_assoc, mul_assoc]
      exact congrArg (v (e i) * ·) (ih _ rfl _ _)

/-! ## Adding in squares -/

public lemma move_ncp_sq [C.Full] {F : X.Flt} {u w : ι → X.End}
    (hu : ∀ i, IsUnit (u i))
    (hm : ∀ i, Mirror F (u i) (w i))
    (hc : ∀ i j, i ≠ j → Commute (w i) (u j))
    (s : Finset ι) (comm) :
    move F (s.noncommProd u comm) ^ 2 ≤ ∑ i ∈ s, move F (u i) ^ 2 := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
      rw [Finset.noncommProd_cons', Finset.sum_cons, add_comm]
      refine ((hm i).mul_sq (hu i) (unit_ncp hu _ _) ?_).trans (add_le_add (ih _) le_rfl)
      exact Finset.noncommProd_commute _ _ _ _ fun j hj =>
        hc i j (Ne.symm (ne_of_mem_of_not_mem hj hi))

/-! ## Replacing factors -/

section
variable [C.Full] {F : X.Flt} {u v p : ι → X.End}

/-- Compare `u` to `v` by one-at-a-time replacement.
The local comparison is assumed to continue to hold when decorated
on both sides by arbitrary factors commuting with the local witness. -/
lemma move_ncp_compare
    (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, IsUnit (v i))
    (hcu : ∀ i j, i ≠ j → Commute (p i) (u j))
    (hcv : ∀ i j, i ≠ j → Commute (p i) (v j))
    (h : ∀ i (a b : X.End), IsUnit a → IsUnit b → Commute (p i) a → Commute (p i) b →
      move F (a * v i * b) ≤ move F (a * u i * b))
    (s : Finset ι) (cu cv) :
    move F (s.noncommProd v cv) ≤ move F (s.noncommProd u cu) := by
  suffices h' : ∀ a, IsUnit a → (∀ i ∈ s, Commute (p i) a) →
      move F (a * s.noncommProd v cv) ≤ move F (a * s.noncommProd u cu) by
    simpa only [one_mul] using h' _ isUnit_one (fun _ _ => Commute.one_right _)
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
      intro a ha hca
      rw [Finset.noncommProd_cons, Finset.noncommProd_cons, ← mul_assoc, ← mul_assoc]
      refine le_trans (ih _ _ _ (ha.mul (hv i)) ?_)
        (h i _ _ ha (unit_ncp hu _ _) (hca i (Finset.mem_cons_self ..))
          (Finset.noncommProd_commute _ _ _ _ (fun j hj =>
            hcu i j (Ne.symm (ne_of_mem_of_not_mem hj hi)))))
      exact fun j hj => (hca j (Finset.mem_cons_of_mem hj)).mul_right
        (hcv j i (ne_of_mem_of_not_mem hj hi))

public lemma move_ncp_triangular
    (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, IsUnit (v i))
    (hcu : ∀ i j, i ≠ j → Commute (p i) (u j))
    (hcv : ∀ i j, i ≠ j → Commute (p i) (v j))
    (hp : ∀ i, p i * p i = p i)
    (hc : ∀ i, p i ∈ cheap F)
    (h₁ : ∀ i, u i * p i = v i * p i)
    (h₂ : ∀ i, (1 - p i) * u i = v i * (1 - p i))
    (s : Finset ι) (cu cv) :
    move F (s.noncommProd v cv) ≤ move F (s.noncommProd u cu) := by
  refine move_ncp_compare hu hv hcu hcv ?_ s cu cv
  intro i a b ha hb hca hcb
  apply move_triangular ((ha.mul (hu i)).mul hb) ((ha.mul (hv i)).mul hb) (hp i) (hc i)
  · simp only [mul_assoc]
    rw [← hcb.eq, ← mul_assoc (u i), h₁, mul_assoc]
  · have ca := (Commute.one_left a).sub_left hca
    have cb := (Commute.one_left b).sub_left hcb
    simp only [mul_assoc]
    rw [ca.left_comm, ← mul_assoc (1 - p i), h₂, mul_assoc, cb.eq]

lemma move_ncp_swap
    (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, IsUnit (v i))
    (hcu : ∀ i j, i ≠ j → Commute (p i) (u j))
    (hcv : ∀ i j, i ≠ j → Commute (p i) (v j))
    (hp : ∀ i, IsUnit (p i)) (hc : ∀ i, p i ∈ cheap F)
    (he : ∀ i, p i * v i = u i * p i)
    (s : Finset ι) (cu cv) :
    move F (s.noncommProd v cv) ≤ move F (s.noncommProd u cu) := by
  refine move_ncp_compare hu hv hcu hcv ?_ s cu cv
  intro i a b ha hb hca hcb
  refine le_of_eq (move_intertwine ((ha.mul (hv i)).mul hb) ((ha.mul (hu i)).mul hb)
    (hp i) (hc i) ?_)
  simp only [mul_assoc]
  rw [hca.left_comm, ← mul_assoc (p i), he, mul_assoc, hcb.eq]

end

/-! ## Fresh register -/

section Fresh
variable [Fintype ι] [DecidableEq ι]

/-- Elementary matrix unit. -/
def click (X : C.Obj) (i : ι) (a b : ZMod 2) : (C.copies (Bits ι) X).End :=
  Hom.pi fun d =>
    if d i = a then eval _ (Function.update d i b) else 0

lemma click_apply (i : ι) (a b : ZMod 2) (x : C.copies (Bits ι) X) (d : Bits ι) :
    click X i a b x d = if d i = a then x (Function.update d i b) else 0 := by
  by_cases h : d i = a <;> simp [click, h]

def fresh (X : C.Obj) (i : ι) : BitPair (C.copies (Bits ι) X).End where
  e := click X i 0 1
  f := click X i 1 0
  ee := by
    ext x; funext d
    rw [Hom.zero_apply]
    change _ = (0 : X)
    simp [click_apply]
  ff := by
    ext x; funext d
    rw [Hom.zero_apply]
    change _ = (0 : X)
    simp [click_apply]
  sum := by
    ext x; funext d
    change (click X i 0 1 (click X i 1 0 x) d) + (click X i 1 0 (click X i 0 1 x) d) = x d
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h (d i) with h | h <;>
      simp [click_apply, h] <;>
      rw [Function.update_idem, ← Function.eq_update_self_iff.mpr h]

lemma click_cheap [C.Full] (F : X.Flt) (i : ι) (a b : ZMod 2) :
    click X i a b ∈ cheap (Flt.copies (Bits ι) F) := by
  refine mem_cheap.mpr fun t => ?_
  rw [Flt.cut_copies]
  refine Hom.map_le.mpr fun x hx => Cut.mem_pi.mpr fun d => ?_
  rw [click_apply]
  split
  · exact hx _
  · exact Cut.zero_mem _

lemma fresh_joint (X : C.Obj) {i j : ι} (h : i ≠ j) :
    (fresh X i).Joint (fresh X j) := by
  have comm (a b c d) : Commute (click X j a b) (click X i c d) := by
    refine Hom.ext fun x => ?_
    funext e
    simp only [Hom.mul_apply, click_apply, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    rw [Function.update_comm h]
    split_ifs <;> rfl
  exact ⟨⟨comm .., comm ..⟩, ⟨comm .., comm ..⟩⟩

lemma fresh_central (i : ι) (r : X.End) :
    (fresh X i).Central (rep (Bits ι) r) := by
  have comm (a b) : Commute (rep (Bits ι) r) (click X i a b) := by
    refine Hom.ext fun x => ?_
    funext d
    simp only [Hom.mul_apply, rep_apply, click_apply]
    split
    · rfl
    · exact map_zero _
  exact ⟨comm .., comm ..⟩

end Fresh

/-! ## Moving to the fresh bits -/

public lemma unit_bit {R : Type*} [Ring R] {a : BitPair R} {r : R}
    (h : a.Central r) : IsUnit (1 + a.e * r) := by
  refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
  rw [pow_two, mul_assoc, h.e.left_comm, a.ee_mul]

variable [Fintype ι]

section
variable [DecidableEq ι]

def writeBit (r : ι → X.End) (i : ι) : (C.copies (Bits ι) X).End :=
  1 + (fresh X i).e * rep (Bits ι) (r i)

lemma writeBit_unit (r : ι → X.End) (i : ι) : IsUnit (writeBit r i) :=
  unit_bit (fresh_central ..)

lemma writeBit_pairwise {r : ι → X.End} (h : Pairwise (Commute on r)) :
    (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Commute on writeBit r) := by
  intro i _ j _ hij
  exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
    ((((fresh_joint X hij).symm.e.e).mul_right (fresh_central ..).e.symm).mul_left
      ((fresh_central ..).e.mul_right ((h hij).map _))))

variable [C.Full] {F : X.Flt}

lemma writeBit_cheap {r : ι → X.End} (h : ∀ i, r i ∈ cheap F) (i : ι) :
    writeBit r i ∈ cheap (Flt.copies (Bits ι) F) :=
  add_mem (one_mem _) (mul_mem (click_cheap F i 0 1) (rep_cheap _ (h i)))

lemma swap_cheap {a b : BitPair X.End}
    (ae : a.e ∈ cheap F) (af : a.f ∈ cheap F)
    (be : b.e ∈ cheap F) (bf : b.f ∈ cheap F) :
    a.swap b ∈ cheap F :=
  add_mem (add_mem (add_mem (mul_mem (mul_mem ae af) (mul_mem be bf))
      (mul_mem ae bf)) (mul_mem af be)) (mul_mem (mul_mem af ae) (mul_mem bf be))

lemma to_fresh
    (a : ι → BitPair X.End)
    (hj : Pairwise (BitPair.Joint on a))
    (he : ∀ i, (a i).e ∈ cheap F) (hf : ∀ i, (a i).f ∈ cheap F)
    (r : ι → X.End) (hc : ∀ i j, (a i).Central (r j))
    (hr : Pairwise (Commute on r))
    (comm) :
    Real.sqrt (Nat.card (Bits ι)) *
      move F (Finset.univ.noncommProd (fun i => 1 + (a i).e * r i) comm) ≤
        move (Flt.copies (Bits ι) F)
          (Finset.univ.noncommProd (writeBit r) (writeBit_pairwise hr)) := by
  let R := rep (X := X) (Bits ι)
  let b i := (a i).map R
  let c := fresh X (ι := ι)
  let w i := (b i).swap (c i)
  have joint (i j) : (c i).Joint (b j) :=
    ⟨fresh_central .., fresh_central ..⟩
  have rwc (i j) : Commute (R (r j)) (w i) :=
    ((hc i j).map R).commute_swap (fresh_central ..)
  have remap (i) : R (1 + (a i).e * r i) = 1 + (b i).e * R (r i) := by
    rw [map_add, map_one, map_mul]; rfl
  rw [← move_rep _ (unit_ncp (fun i => unit_bit (hc i i)) _ _),
      Finset.map_noncommProd]
  apply move_ncp_swap (p := w) (writeBit_unit r) (fun i => (unit_bit (hc i i)).map _)
  · intro i j hij
    apply Commute.symm
    exact (Commute.one_left _).add_left
      (((joint j i).symm.e.commute_swap (fresh_joint X hij).e).mul_left (rwc i j))
  · intro i j hij
    rw [remap]
    apply Commute.symm
    exact (Commute.one_left _).add_left
      ((((hj hij).map R).e.commute_swap (joint i j).e).mul_left (rwc i j))
  · intro i
    have sq := (joint i i).symm.swap_sq
    exact ⟨⟨w i, w i, sq, sq⟩, rfl⟩
  · intro i
    change (b i).swap (c i) ∈ _
    apply swap_cheap
    · exact rep_cheap _ (he i)
    · exact rep_cheap _ (hf i)
    · exact click_cheap F i 0 1
    · exact click_cheap F i 1 0
  · intro i
    have h : w i * (b i).e = (c i).e * w i := (joint i i).symm.swap_e
    rw [remap, mul_add, mul_one, ← mul_assoc, h, mul_assoc, ← (rwc i i).eq,
      ← mul_assoc, writeBit, add_mul, one_mul]

end

/-! ## Paying by permutation on literal sectors -/

variable {S : Type} [Fintype S] {Y : S → C.Obj}

section
variable (e : X ≅ₒ C.pi Y) (π : S → Equiv.Perm ι)

def many : C.copies (Bits ι) X ≅ₒ C.copies (Bits ι) (C.pi Y) :=
  Iso.pi fun _ => e

def transport : C.copies (Bits ι) X ≅ₒ C.copies (Bits ι) X :=
  ((many e).trans (bitPerm Y π)).trans (many e).symm

lemma transport_spec (x) :
    many e (transport e π x) = bitPerm Y π (many e x) :=
  (many e).apply_symm_apply _

lemma iso_unit {Z : C.Obj} (g : Z ≅ₒ Z) : IsUnit g.hom :=
  ⟨⟨_, g.symm.hom, Hom.ext g.apply_symm_apply, Hom.ext g.symm_apply_apply⟩, rfl⟩

lemma move_transport [C.Full] (F : X.Flt) :
    move (Flt.copies (Bits ι) F) (transport e π).hom =
      Real.sqrt (Nat.card (Bits ι)) * Real.sqrt (permCost π (e.mapF F)) := by
  have hf : (many e).mapF (Flt.copies (Bits ι) F) =
      Flt.copies (Bits ι) (e.mapF F) := by
    refine cut_ext fun t => ?_
    rw [Iso.cut_mapF, Flt.cut_copies, Flt.cut_copies, Iso.cut_mapF]
    exact Cut.piMap_map_pi (fun _ => e.hom) _
  rw [← move_iso (many e) (iso_unit _) (iso_unit (bitPerm Y π)), hf]
  · exact dist_bitPerm ..
  · exact Hom.ext fun x => (transport_spec e π x).symm

def part (p : Equiv.Perm ι) (z : X.End) : (C.copies (Bits ι) X).End :=
  Hom.pi fun d => z.comp (eval _ (d ∘ p))

lemma part_apply (p : Equiv.Perm ι) (z : X.End) (x) (d) :
    part p z x d = z (x (d ∘ p)) := rfl

lemma sum_part (z : S → X.End)
    (hz : ∀ s, e.hom.comp (z s) = (maskHom Y {s}).comp e.hom) :
    ∑ s, part (π s) (z s) = (transport e π).hom := by
  classical
  have he (s) (x) : e (z s x) = maskHom Y {s} (e x) :=
    DFunLike.congr_fun (hz s) x
  refine Hom.ext fun x => (many e).injective ?_
  rw [Iso.hom_apply, transport_spec, Hom.sum_apply]
  funext d s
  rw [bitPerm_apply]
  change eval Y s (e ((eval _ d) (∑ t, part (π t) (z t) x))) =
    e (x (d ∘ π s)) s
  rw [map_sum, map_sum, map_sum]
  simp [part_apply, he, maskHom_apply]

lemma part_rep (p : Equiv.Perm ι) {z r r' : X.End} (h : z * r = r' * z) :
    part p z * rep (Bits ι) r = rep (Bits ι) r' * part p z :=
  Hom.ext fun x => funext fun d => DFunLike.congr_fun h (x (d ∘ p))

variable [DecidableEq ι]

lemma part_fresh (p : Equiv.Perm ι) (z : X.End) (i : ι) :
    part p z * (fresh X i).e = (fresh X (p i)).e * part p z := by
  refine Hom.ext fun x => ?_
  funext d
  change part p z (click X i 0 1 x) d = click X (p i) 0 1 (part p z x) d
  rw [part_apply, click_apply, click_apply, Function.comp_apply]
  split
  · rw [part_apply, Function.update_comp_eq_of_injective _ p.injective]
  · exact map_zero _

lemma transport_write
    (z : S → X.End) (hz : ∀ s, e.hom.comp (z s) = (maskHom Y {s}).comp e.hom)
    (r g : ι → X.End)
    (hr : ∀ s i, z s * r i = g (π s i) * z s)
    (cr cg) :
    (transport e π).hom * Finset.univ.noncommProd (writeBit r) cr =
      Finset.univ.noncommProd (writeBit g) cg * (transport e π).hom := by
  rw [← sum_part e π z hz, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ncp_semiconj (π s) (fun i => ?_) cr cg
  rw [writeBit, writeBit, mul_add, add_mul, mul_one, one_mul, ← mul_assoc, part_fresh,
      mul_assoc, part_rep _ (hr s i), mul_assoc]

end

/-- Matched bit-shear cost. `z` are sector projectors; `r i` is obtained by
using a cheap right operator `g` at the position matched to `i`. A bit
`a i` at each left position is used to write the right operators at once. -/
public theorem move_bit_ncp [C.Full] (F : X.Flt)
    (e : X ≅ₒ C.pi Y) (π : S → Equiv.Perm ι)
    (z : S → X.End) (hz : ∀ s, e.hom.comp (z s) = (maskHom Y {s}).comp e.hom)
    (a : ι → BitPair X.End)
    (hj : Pairwise (BitPair.Joint on a))
    (he : ∀ i, (a i).e ∈ cheap F) (hf : ∀ i, (a i).f ∈ cheap F)
    (r g : ι → X.End)
    (hr : ∀ s i, z s * r i = g (π s i) * z s)
    (hg : ∀ j, g j ∈ cheap F)
    (cr : Pairwise (Commute on r))
    (cg : Pairwise (Commute on g))
    (hc : ∀ i j, (a i).Central (r j))
    (comm) :
    move F (Finset.univ.noncommProd (fun i => 1 + (a i).e * r i) comm) ≤
      2 * Real.sqrt (permCost π (e.mapF F)) := by
  classical
  have hpos : 0 < Real.sqrt (Nat.card (Bits ι)) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  apply le_of_mul_le_mul_left _ hpos
  refine (to_fresh a hj he hf r hc cr comm).trans ?_
  have ug := unit_ncp (writeBit_unit g) _ (writeBit_pairwise cg)
  refine (move_transport_le (unit_ncp (writeBit_unit r) _ _) ug (iso_unit _)
    (transport_write e π z hz r g hr _ _) _).trans_eq ?_
  rw [move_eq_zero ug (cheap_ncp (writeBit_cheap hg) _ _), move_transport, zero_add,
      mul_left_comm]

end OAI.NumberTheory.BSD.MRP
