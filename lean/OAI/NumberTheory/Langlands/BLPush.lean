module

public import OAI.NumberTheory.Langlands.BLAct
import Mathlib.Tactic.Linarith

/-!
# Pushing and pulling bounded lattices, with a floor or ceiling

`BF.push f L M` represents f(L) + M;
`BF.pull f L M` represents L ∩ preimage(f,M).
The excess gaps from these two operations agree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open BL

variable {C : Ac} [Abel C] [Tau C] {A B D : FB C}
variable {L L' : BL A} {M M' : BL B} {N : BL D}

namespace BF
variable (f : Mor (bd C A) (bd C B))

@[simp] theorem run_zero_arg : run f 0 = 0 := by
  simpa using (bounded f).sub 0 0

@[simp] theorem run_add_arg (x y) : run f (x + y) = run f x + run f y :=
  (bounded f).add_arg _ _

@[simp] theorem run_sub_arg (x y) : run f (x - y) = run f x - run f y :=
  (bounded f).sub _ _

theorem is_push_pull (L : BL A) (M : BL B) :
    IsBL (fun y => ∃ x ∈ L, run f x - y ∈ M) ∧
    IsBL (fun x => x ∈ L ∧ run f x ∈ M) := by
  obtain ⟨t,ht⟩ := exists_sends_move f L M
  have k : Sends f (L.move (-t)) M := by simpa using ht.move (-t)
  let P := M.move t ⊔ M
  have hM : M ≤ P := le_sup_right
  have h : Sends f L P := ht.mono le_rfl le_sup_left
  let R := layer L (L.move (-t))
  let S := layer P M
  obtain ⟨u,hu⟩ := R.exists_map S (bounded f) h (fun x _ => k x)
  have aux {B : FB C} {s : Tube B → Prop} (X : BL B) (h : ∀ x, x ∈ X ↔ s x) : IsBL s := by
    rw [show s = X.has from funext fun x => propext (h x).symm]
    exact X.isBL
  constructor
  · refine aux (S.lift u.range) fun y => ?_
    rw [Layer.mem_lift, Mor.mem_range]
    constructor
    · rintro ⟨hy,a,ha⟩
      obtain ⟨x,hx,rfl⟩ := R.onto a
      rw [hu x hx] at ha
      exact ⟨x,hx,(S.eq_iff (h x hx) hy).mp ha⟩
    · rintro ⟨x,hx,hm⟩
      have hy : y ∈ P := by simpa using P.sub_mem (h x hx) (hM hm)
      exact ⟨hy,R.cl x,(hu x hx).trans ((S.eq_iff (h x hx) hy).mpr hm)⟩
  · refine aux (R.lift u.ker) fun x => ?_
    rw [Layer.mem_lift, Mor.mem_ker]
    exact and_congr_right fun hx => by rw [hu x hx, S.ker (h x hx)]

def push (L : BL A) (M : BL B) : BL B :=
  ⟨_, (is_push_pull f L M).1⟩

def pull (L : BL A) (M : BL B) : BL A :=
  ⟨_, (is_push_pull f L M).2⟩

theorem mem_push {y} : y ∈ push f L M ↔ ∃ x ∈ L, run f x - y ∈ M := Iff.rfl

theorem mem_pull {x} : x ∈ pull f L M ↔ x ∈ L ∧ run f x ∈ M := Iff.rfl

theorem le_push (L : BL A) (M : BL B) : M ≤ push f L M :=
  fun y hy => ⟨0, L.zero_mem, by simpa using M.neg_mem hy⟩

theorem sends_push (L : BL A) (M : BL B) : Sends f L (push f L M) :=
  fun x hx => ⟨x,hx,by simp⟩

theorem pull_le (L : BL A) (M : BL B) : pull f L M ≤ L :=
  fun _ hx => hx.1

theorem sends_pull (L : BL A) (M : BL B) : Sends f (pull f L M) M :=
  fun _ hx => hx.2

theorem sends_from_push {g : Mor (bd C B) (bd C D)} :
    Sends g (push f L M) N ↔ Sends (f ≫ₐ g) L N ∧ Sends g M N := by
  refine ⟨fun h => ⟨(sends_push _ _ _).seq h, h.mono (le_push ..) le_rfl⟩, ?_⟩
  rintro ⟨h,k⟩ y ⟨x,hx,hxy⟩
  simpa only [run_seq, run_sub_arg, sub_sub_cancel] using N.sub_mem (h x hx) (k _ hxy)

theorem sends_to_pull {g : Mor (bd C D) (bd C A)} :
    Sends g N (pull f L M) ↔ Sends g N L ∧ Sends (g ≫ₐ f) N M :=
  ⟨fun h => ⟨h.mono le_rfl (pull_le ..), h.seq (sends_pull _ _ _)⟩,
   fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem push_le : push f L M ≤ M' ↔ Sends f L M' ∧ M ≤ M' := by
  rw [← sends_aid, sends_from_push, sends_aid, Mor.seq_aid]

theorem le_pull : L' ≤ pull f L M ↔ L' ≤ L ∧ Sends f L' M := by
  rw [← sends_aid, sends_to_pull, sends_aid, Mor.aid_seq]

theorem push_mono (h : L ≤ L') (k : M ≤ M') : push f L M ≤ push f L' M' := by
  rw [push_le]
  exact ⟨(sends_push _ _ _).mono h le_rfl, k.trans (le_push ..)⟩

theorem pull_mono (h : L ≤ L') (k : M ≤ M') : pull f L M ≤ pull f L' M' := by
  rw [le_pull]
  exact ⟨(pull_le ..).trans h, (sends_pull _ _ _).mono le_rfl k⟩

theorem push_sup (L L' : BL A) (M M' : BL B) :
    push f (L ⊔ L') (M ⊔ M') = push f L M ⊔ push f L' M' :=
  eq_of_forall_ge_iff fun _ => by simp only [push_le, sends_sup, sup_le_iff]; tauto

theorem pull_inf (L L' : BL A) (M M' : BL B) :
    pull f (L ⊓ L') (M ⊓ M') = pull f L M ⊓ pull f L' M' :=
  eq_of_forall_le_iff fun _ => by simp only [le_pull, sends_inf, le_inf_iff]; tauto

theorem push_move (L : BL A) (M : BL B) (t : ℝ) :
    push f (L.move t) (M.move t) = (push f L M).move t :=
  eq_of_forall_ge_iff fun X => by
    obtain ⟨Y, rfl⟩ : ∃ Y : BL B, X = Y.move t := ⟨X.move (-t), by simp⟩
    simp [push_le, move_le_move]

theorem pull_move (L : BL A) (M : BL B) (t : ℝ) :
    pull f (L.move t) (M.move t) = (pull f L M).move t :=
  BL.ext fun _ => by simp [mem_pull, mem_move, (bounded f).move]

end BF

open BF
namespace Length

variable (ℓ : Length C ℝ)

theorem bGap_mono {N N' : BL A} (h : L ≤ L') (k : N' ≤ N) :
    ℓ.bGap L N ≤ ℓ.bGap L' N' := by
  apply le_trans (b := ℓ.bGap L' N)
  · rw [← ℓ.bGap_sup L N, ← ℓ.bGap_sup L' N,
      ← ℓ.bRank_sub_of_le le_sup_right, ← ℓ.bRank_sub_of_le le_sup_right]
    exact sub_le_sub (ℓ.bRank_mono (sup_le_sup h le_rfl)) le_rfl
  · rw [← ℓ.bGap_inf L' N, ← ℓ.bGap_inf L' N',
      ← ℓ.bRank_sub_of_le inf_le_left, ← ℓ.bRank_sub_of_le inf_le_left]
    exact sub_le_sub (le_refl _) (ℓ.bRank_mono (inf_le_inf le_rfl k))

theorem bGap_triangle (L M N : BL A) :
    ℓ.bGap L N ≤ ℓ.bGap L M + ℓ.bGap M N := by
  calc
    _ ≤ ℓ.bGap (L ⊔ (M ⊔ N)) N := ℓ.bGap_mono le_sup_left le_rfl
    _ = ℓ.bGap (M ⊔ N) N + ℓ.bGap (L ⊔ (M ⊔ N)) (M ⊔ N) :=
      ℓ.bGap_add le_sup_right (inf_le_right.trans le_sup_right)
    _ ≤ _ := by
      rw [ℓ.bGap_sup, ℓ.bGap_sup, add_comm]
      exact add_le_add (ℓ.bGap_mono le_rfl le_sup_left) le_rfl

variable (f : Mor (bd C A) (bd C B))

theorem bGap_pull_eq_push (L : BL A) (M : BL B) :
    ℓ.bGap L (pull f L M) = ℓ.bGap (push f L M) M :=
  ℓ.bGap_map (bounded f) (sends_push f L M)
    (fun _ hx => ⟨fun h => ⟨hx,h⟩, And.right⟩) (fun _ h => h)

theorem bGap_push_le (L : BL A) (M : BL B) (h : Sends f L' M') :
    ℓ.bGap (push f L M) M' ≤ ℓ.bGap L L' + ℓ.bGap M M' := by
  apply (ℓ.bGap_triangle _ (M ⊔ M') _).trans
  rw [ℓ.bGap_sup]
  apply add_le_add _ le_rfl
  apply (ℓ.bGap_mono (push_mono f le_rfl (show M ≤ M ⊔ M' from le_sup_left)) le_rfl).trans
  rw [← ℓ.bGap_pull_eq_push, ← ℓ.bGap_inf L L']
  exact ℓ.bGap_mono le_rfl ((le_pull f).mpr ⟨inf_le_left, h.mono inf_le_right le_sup_right⟩)

theorem bGap_pull_le (h : Sends f L M) (L' : BL A) (M' : BL B) :
    ℓ.bGap L (pull f L' M') ≤ ℓ.bGap L L' + ℓ.bGap M M' := by
  apply (ℓ.bGap_triangle _ (L ⊓ L') _).trans
  rw [ℓ.bGap_inf]
  apply add_le_add le_rfl
  apply (ℓ.bGap_mono le_rfl (pull_mono f (show L ⊓ L' ≤ L' from inf_le_right) le_rfl)).trans
  rw [ℓ.bGap_pull_eq_push, ← ℓ.bGap_sup M M']
  exact ℓ.bGap_mono ((push_le f).mpr ⟨h.mono inf_le_left le_sup_left, le_sup_right⟩) le_rfl

theorem bGap_push (L L' : BL A) (M M' : BL B) :
    ℓ.bGap (push f L M) (push f L' M') ≤ ℓ.bGap L L' + ℓ.bGap M M' :=
  (ℓ.bGap_push_le f L M (sends_push f L' M')).trans <|
    add_le_add le_rfl (ℓ.bGap_mono le_rfl (le_push ..))

theorem bGap_pull (L L' : BL A) (M M' : BL B) :
    ℓ.bGap (pull f L M) (pull f L' M') ≤ ℓ.bGap L L' + ℓ.bGap M M' :=
  (ℓ.bGap_pull_le f (sends_pull f L M) L' M').trans <|
    add_le_add (ℓ.bGap_mono (pull_le ..) le_rfl) le_rfl

end Length
end OAI.NumberTheory.Langlands
