module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Separation
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows

/-!
# Source selection of packets and joint reading rank
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

variable {C : Sheet} {n : ℕ} {a : C.Arr} {p f : Fin n → C.Arr}

structure Selective (X : C.Ob) (f : Fin n → C.Arr) : Prop where
  src (i) : (f i).src = X
  choose_one (i) : ∃ r, (r :ₒ X ⟶ X) ∧ f i ⊚ r = f i ∧
    ∀ j ≠ i, f j ⊚ r = X.zero (f j).tgt

theorem PacketSplit.selective (h : PacketSplit a p) :
    Selective a.src (fun i => p i ⊚ a) where
  src _ := by simp
  choose_one i := by simpa only [Arr.tgt_comp] using h.select i

namespace Selective

variable {X Y : C.Ob} (h : Selective X f)
include h

theorem comp (g : Fin n → C.Arr) : Selective X (fun i => g i ⊚ f i) where
  src i := by simp [h.src]
  choose_one i := by
    obtain ⟨r,hr,diag,off⟩ := h.choose_one i
    refine ⟨_,hr,by rw [Arr.comp_assoc, diag], ?_⟩
    intro j hj
    rw [Arr.comp_assoc, off j hj, Arr.tgt_comp, Arr.comp_zero]

theorem tensor [C.Tensor] {g : Fin n → C.Arr} (hg : ∀ i, (g i).src = Y) :
    Selective (X*Y) (fun i => f i * g i) where
  src i := by rw [Arr.src_mul, h.src, hg]
  choose_one i := by
    obtain ⟨r,hr,diag,off⟩ := h.choose_one i
    have eq j : f j * g j ⊚ r * Y.id = (f j ⊚ r) * g j := by
      rw [← Arr.comp_mul_comp (hr.tgt.trans (h.src j).symm)
        (show Y.id.tgt = (g j).src from (hg j).symm), Arr.comp_id (hg j)]
    refine ⟨r * Y.id, hr.mul ⟨rfl,rfl⟩, by rw [eq, diag], ?_⟩
    intro j hj
    rw [eq, off j hj, Arr.zero_mul_arr, hg, Arr.tgt_mul]

private theorem separate : RankVar.Separate X f := by
  choose r hr diag off using h.choose_one
  exact RankVar.Separate.of_sep (r := X.id) h.src rfl (by simp) r (fun i => (hr i).tgt)
    (fun i => by rw [diag, Arr.comp_id (h.src i)])
    (fun i j haj => by rw [off j i haj, (hr j).src])

theorem rank {ℓ : C.LocLen} (s : C.Stack (Fin n))
    (typed : ∀ i, f i :ₒ X ⟶ s.part i) (loc : ℓ.Local X.full) :
    ℓ.arr (s.lift X f) = ∑ i, ℓ.arr (f i) := by
  have eq : RankVar.joint X f Finset.univ = (s.lift X f).ker := by
    apply le_antisymm
    · obtain ⟨a,b⟩ := RankVar.le_joint.mp (le_refl (RankVar.joint X f Finset.univ))
      intro x hx
      refine Arr.mem_ker.mpr ⟨by simpa using a hx, ?_⟩
      apply s.el_ext ((s.lift_on X f).apply_mem x) (Cut.zero_mem _)
      intro i
      rw [map_zero, s.pr_lift_apply typed]
      exact (Arr.mem_ker.mp (b i (Finset.mem_univ i) hx)).2
    · refine RankVar.le_joint.mpr ⟨by simpa using (s.lift X f).ker_le_full, ?_⟩
      intro i _
      rw [← s.pr_lift typed i]
      exact Arr.ker_le_ker_comp ..
  rw [h.separate.sum_joint ℓ loc, eq, eq_sub_iff_add_eq, add_comm]
  simpa [LocLen.obj, LocLen.arr] using ℓ.ker_add_im (s.lift X f) (by simpa)

end Selective

theorem PacketSplit.rank [C.Tensor] (h : PacketSplit a p) {ℓ : C.LocLen} (g : C.Arr)
    (loc : ℓ.Local (a.src * g.src).full) :
    (∑ i, ℓ.arr ((p i ⊚ a) * g)) = ℓ.arr (a * g) := by
  let s := stack fun i => (p i).tgt
  have aa : a :ₒ a.src ⟶ a.tgt := ⟨rfl,rfl⟩
  have gg : g :ₒ g.src ⟶ g.tgt := ⟨rfl,rfl⟩
  have t (i) : p i ⊚ a :ₒ a.src ⟶ s.part i :=
    Arr.On.comp ⟨h.src i, rfl⟩ aa
  have sel := h.selective.tensor (g := fun _ => g) (fun _ => rfl)
  have iso : (s.lift a.tgt p).Iso := h.iso
  rw [← sel.rank (s.tensorRight g.tgt) (fun i => (t i).mul gg) loc,
    s.tensorRight_lift t gg, ← s.lift_comp aa p]
  have e : (s.lift a.tgt p ⊚ a) * g =
      s.lift a.tgt p * g.tgt.id ⊚ a * g := by
    rw [← Arr.comp_mul_comp (by simp) (by simp), Arr.id_comp rfl]
  rw [e, ℓ.arr_mono_comp (by simp) (iso.mul (by simp)).mono
    (LocLen.Local.im (by simpa))]

lemma uniform_of_sum {J : Type} [Infinite J] (hn : 0 < n)
    (f : J → ℝ) {S : ℝ} (hs : ∀ u : Fin n ↪ J, (∑ i, f (u i)) = S)
    (j : J) : f j = S / n := by
  have eq (k : J) : f k = f j := by
    cases n with
    | zero => cases hn
    | succ n =>
      let D : Set J := {j,k}
      let B := Set.univ \ D
      have : Infinite B :=
        (Set.infinite_univ.sdiff (show D.Finite from (Set.finite_singleton k).insert j)).to_subtype
      let u : Fin n ↪ B := Fin.valEmbedding.trans (Infinite.natEmbedding B)
      have rel (x) (hx : x ∈ D) : f x + (∑ i, f (u i)) = S := by
        have inj : Function.Injective (Fin.cons x (fun i => (u i).1)) := by
          apply Fin.cons_injective_iff.mpr
          refine ⟨?_, fun _ _ h => u.injective (Subtype.ext h)⟩
          rintro ⟨i,rfl⟩
          exact (u i).2.2 hx
        simpa [Fin.sum_univ_succ] using hs ⟨_,inj⟩
      exact add_right_cancel ((rel k (by simp [D])).trans (rel j (by simp [D])).symm)
  let v : Fin n ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  rw [eq_div_iff (by positivity), ← hs v]
  simp_rw [show (fun i => f (v i)) = fun _ => f j from funext fun _ => eq _]
  simp [mul_comm]

end OAI.NumberTheory.BSD.RADCOM.Braid
