module

public import OAI.NumberTheory.BSD.C04.Wall.GOp
public import OAI.NumberTheory.BSD.Cat.FunDefs
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Sq

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.GOp

variable {C : Stage} {I : Type*} [AddCommGroup I]
variable {W X Y Z : I → C.Obj} {i j k l : I}

/-!
The first differential is `pair a b i j k`; the second is
`boundary a b j k l`, with sign convention positive on the **first**
summand (acted on by `b`).
-/

/-- The pair of two homogeneous operators at one grade. -/
def pair (a : GOp W X) (b : GOp W Y) (i j k : I) :
    W i ⟶ₒ X j ×ₒ Y k :=
  (a.run i j).prod (b.run i k)

/-- Copair with a sign. -/
def boundary (a : GOp Y Z) (b : GOp X Z) (j k l : I) :
    X j ×ₒ Y k ⟶ₒ Z l :=
  b.run j l ∘ₒ fst _ _ - a.run k l ∘ₒ snd _ _

section
variable (a : GOp W X) (b : GOp W Y)

@[simp]
theorem pair_apply (i j k) (w : W i) :
    pair a b i j k w = (a.run i j w, b.run i k w) := rfl

theorem ker_pair (ha : i + a.deg = j) (hb : i + b.deg = k) :
    (a.pair b i j k).ker = a.ker i ⊓ b.ker i := by
  rw [a.ker_eq ha, b.ker_eq hb]
  ext
  rw [Hom.mem_ker, pair_apply, Cut.mem_inf, Hom.mem_ker, Hom.mem_ker]
  exact Prod.ext_iff

theorem joint_iff_pair : a.Joint b ↔
    ∀ {i j k}, i + a.deg = j → i + b.deg = k → Function.Injective (a.pair b i j k) := by
  constructor
  · intro h i j k ha hb
    rw [← Hom.ker_eq_bot, ker_pair a b ha hb, h]
  · intro h i
    rw [← ker_pair a b rfl rfl, Hom.ker_eq_bot]
    exact h rfl rfl

variable {a b}
theorem Joint.pair_injective (h : a.Joint b) (ha : i + a.deg = j) (hb : i + b.deg = k) :
    Function.Injective (a.pair b i j k) := (joint_iff_pair _ _).mp h ha hb
end

section
variable (a : GOp Y Z) (b : GOp X Z)

@[simp]
theorem boundary_apply (j k l) (p : X j ×ₒ Y k) :
    boundary a b j k l p = b.run j l p.1 - a.run k l p.2 := rfl

theorem boundary_eq_zero (p : X j ×ₒ Y k) :
    boundary a b j k l p = 0 ↔ b.run j l p.1 = a.run k l p.2 :=
  sub_eq_zero

theorem range_boundary (ha : k + a.deg = l) (hb : j + b.deg = l) :
    (a.boundary b j k l).range = a.range l ⊔ b.range l := by
  rw [a.range_eq ha, b.range_eq hb]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro z hz
    obtain ⟨p, rfl⟩ := Hom.mem_range.mp hz
    rw [boundary_apply]
    exact Cut.sub_mem _
      (le_sup_right (b := (b.run j l).range) ((b.run j l).range_mem _))
      (le_sup_left (a := (a.run k l).range) ((a.run k l).range_mem _))
  · intro z hz
    obtain ⟨y, rfl⟩ := Hom.mem_range.mp hz
    exact Hom.mem_range.mpr ⟨(0, -y), by simp⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := Hom.mem_range.mp hz
    exact Hom.mem_range.mpr ⟨(x, 0), by simp⟩

theorem boundary_surjective_iff (ha : k + a.deg = l) (hb : j + b.deg = l) :
    Function.Surjective (a.boundary b j k l) ↔ a.Cover b l := by
  rw [← Hom.range_eq_top, range_boundary a b ha hb]
  rfl
end

/-! ### Left exactness -/

variable {a b : GOp X X}

theorem boundary_pair (h : Commute a b) (ha : i + a.deg = j) (hb : i + b.deg = k) (l) :
    a.boundary b j k l ∘ₒ a.pair b i j k = 0 := by
  ext x
  refine (boundary_eq_zero a b _).mpr ?_
  have t := congrArg (fun c => GOp.run c i l) h.eq.symm
  rw [run_mul_right _ _ ha, run_mul_right _ _ hb] at t
  exact DFunLike.congr_fun t x

theorem Lex.lexact (h : a.Lex b)
    (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    (a.pair b i j k).LExact (a.boundary b j k l) := by
  refine ⟨h.joint.pair_injective ha hb, le_antisymm
    (Hom.range_le_ker.mpr (boundary_pair h.commute ha hb l)) ?_⟩
  intro p hp
  have e := (boundary_eq_zero a b p).mp (Hom.mem_ker.mp hp)
  obtain ⟨z, hx, hy⟩ := h.lift ha hb hl e
  exact Hom.mem_range.mpr ⟨z, Prod.ext hx hy⟩

theorem lex_iff :
    a.Lex b ↔ ∀ {i j k l}, i + a.deg = j → i + b.deg = k → j + b.deg = l →
      (a.pair b i j k).LExact (a.boundary b j k l) := by
  refine ⟨fun h => h.lexact, fun h => ⟨?_, ?_, ?_⟩⟩
  · show a * b = b * a
    refine ext_on (by simp [add_comm]) ?_
    intro i l e
    rw [run_mul_right _ _ rfl, run_mul_right _ _ rfl]
    have hl : i + a.deg + b.deg = l := by rw [← e, deg_mul, add_right_comm, add_assoc]
    ext x
    exact ((boundary_eq_zero _ _ _).mp ((h rfl rfl hl).exact.apply_eq_zero x)).symm
  · exact (joint_iff_pair _ _).mpr fun ha hb => (h ha hb rfl).1
  · intro i j k l ha hb hl x y e
    obtain ⟨z, hz⟩ := (h ha hb hl).exact.exists_eq ((boundary_eq_zero a b (x,y)).mpr e)
    exact ⟨z, Prod.ext_iff.mp hz⟩

private theorem close_sq (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    k + a.deg = l := by rw [← hl, ← ha, ← hb, add_right_comm]

theorem len_sup_range_eq_sub (ha : k + a.deg = l) (hb : j + b.deg = l) :
    len (a.range l ⊔ b.range l) = (X j).vol + (X k).vol - len (a.boundary b j k l).ker := by
  rw [← range_boundary a b ha hb, ← vol_prod, ← len_top, eq_sub_iff_add_eq]
  simpa only [Hom.map_top, top_inf_eq] using (a.boundary b j k l).rank ⊤

namespace Joint

variable (h : a.Joint b)
include h

theorem len_pair_range (ha : i + a.deg = j) (hb : i + b.deg = k) :
    len (a.pair b i j k).range = (X i).vol := by
  rw [← Hom.map_top, Hom.len_map_of_injective (h.pair_injective ha hb), len_top]

theorem len_sup_range_le (hc : Commute a b)
    (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    len (a.range l ⊔ b.range l) ≤ (X j).vol + (X k).vol - (X i).vol := by
  rw [len_sup_range_eq_sub (close_sq ha hb hl) hl, ← h.len_pair_range ha hb]
  exact sub_le_sub_left (len_mono (Hom.range_le_ker.mpr (boundary_pair hc ha hb l))) _

theorem lexact_iff_len_sup_range [C.Strict] (hc : Commute a b)
    (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    (a.pair b i j k).LExact (a.boundary b j k l) ↔
      len (a.range l ⊔ b.range l) = (X j).vol + (X k).vol - (X i).vol := by
  rw [len_sup_range_eq_sub (close_sq ha hb hl) hl, ← h.len_pair_range ha hb,
    sub_right_inj]
  exact ⟨fun e => congrArg len e.2.symm, fun e =>
    ⟨h.pair_injective ha hb,
      eq_of_len_eq (Hom.range_le_ker.mpr (boundary_pair hc ha hb l)) e.symm⟩⟩

end Joint

namespace Lex

variable (h : a.Lex b)

include h in
theorem short_iff (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    (a.pair b i j k).Short (a.boundary b j k l) ↔ a.Cover b l := by
  rw [← boundary_surjective_iff a b (close_sq ha hb hl) hl]
  have he := h.lexact ha hb hl
  exact ⟨fun hx => hx.surjective, fun hx => ⟨he.1, he.2, hx⟩⟩

include h in
theorem len_sup_range (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    len (a.range l ⊔ b.range l) = (X j).vol + (X k).vol - (X i).vol := by
  rw [len_sup_range_eq_sub (close_sq ha hb hl) hl, ← (h.lexact ha hb hl).2,
    h.joint.len_pair_range ha hb]

include h in
theorem vol_le (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    (X j).vol + (X k).vol ≤ (X i).vol + (X l).vol := by
  rw [add_comm (X i).vol, ← sub_le_iff_le_add, ← h.len_sup_range ha hb hl, ← len_top]
  exact len_mono le_top

include h in
theorem cover_iff [C.Strict] (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l) :
    a.Cover b l ↔ (X j).vol + (X k).vol = (X i).vol + (X l).vol := by
  rw [add_comm (X i).vol, ← sub_eq_iff_eq_add, ← h.len_sup_range ha hb hl, ← len_top (X l)]
  exact ⟨congrArg len, eq_of_len_eq le_top⟩

variable {D : Stage}

include h in
/-- Project through a left exact additive functor. -/
theorem project (F : C.AddFun D) [F.LExact]
    {a' b' : GOp (fun i => F.obj (X i)) (fun i => F.obj (X i))}
    (da : a'.deg = a.deg) (db : b'.deg = b.deg)
    (ha : ∀ i j, a'.run i j = F.map (a.run i j))
    (hb : ∀ i j, b'.run i j = F.map (b.run i j)) :
    a'.Lex b' := by
  apply lex_iff.mpr
  intro i j k l hj hk hl
  rw [da] at hj
  rw [db] at hk hl
  have src := AddFun.map_lexact (F := F) (h.lexact hj hk hl)
  refine Sq.lexact (t := .refl _) (b := F.prodIso _ _) (b' := .refl _) ?_ ?_ src
  · apply Sq.of_apply
    intro x
    rw [pair_apply, ha, hb]
    exact Prod.ext
      (DFunLike.congr_fun (F.map_comp (fst _ _) (a.pair b i j k)) x)
      (DFunLike.congr_fun (F.map_comp (snd _ _) (a.pair b i j k)) x)
  · constructor
    rw [Iso.refl_hom, Hom.id_comp]
    unfold boundary
    rw [ha, hb]
    symm
    rw [sub_eq_add_neg, F.map_add, F.map_neg, F.map_comp, F.map_comp, ← sub_eq_add_neg]
    rfl

end Lex

/-- With commutation and strict volume, left exactness detected by volumes. -/
theorem lex_iff_joint_len_sup_range [C.Strict] (hc : Commute a b) :
    a.Lex b ↔ a.Joint b ∧ ∀ {i j k l}, i + a.deg = j → i + b.deg = k → j + b.deg = l →
      len (a.range l ⊔ b.range l) = (X j).vol + (X k).vol - (X i).vol :=
  ⟨fun h => ⟨h.joint, h.len_sup_range⟩, fun h => lex_iff.mpr fun ha hb hl =>
    (h.1.lexact_iff_len_sup_range hc ha hb hl).mpr (h.2 ha hb hl)⟩

end OAI.NumberTheory.BSD.GOp
