module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-! # Regularity under changing apertures

A sequence is regular in our sense if it is regular in any order. A
cons criterion only needs to check the tail sequence, then regularity
of the new cut on all partial quotients by the tail. Thus regularity
survives replacing each of the cuts by a smaller cut or a multiple.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.QSlot
open List
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {F : T ⥤ C} {p q : Cut T} {ps qs : List (Cut T)}

section
open FM


private lemma lift_π {x} {y : El (F.obj x)}
    (h : ap ((π F [p]).app x) y = 0) :
    ∃ t, ap (inc F p x) t = y :=
  (exact_mk_iff ..).mp (exact_π_app F p x).exact y h

private lemma ap_inc_π {x} (y : El (F.obj (x-p))) :
    ap ((π F [p]).app x) (ap (inc F p x) y) = 0 := by
  rw [← ap_comp, (exact_π_app F p x).zero, ap_zero]

private lemma ap_slide {x} (y : El (F.obj (x-p))) :
    ap ((π F ps).app x) (ap (inc F p x) y) =
    ap (inc (QSlot F ps) p x) (ap ((π F ps).app _) y) := by
  rw [← ap_comp,← ap_comp]
  exact congrArg (fun f => ap f y) ((π F ps).naturality _)

/-- Exchange: if `q` regular and `p` regular modulo `q`, also `q` regular modulo `p`. -/
lemma Reg.exchange (hq : Reg F q) (hp : Reg (QSlot F [q]) p) :
    Reg (QSlot F [p]) q := by
  intro x
  have := hp x
  have := hq x
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨y,rfl⟩ := surjective_ap ((π F [p]).app _) y
  rw [← ap_slide] at hy
  obtain ⟨z,hz⟩ := lift_π hy
  obtain ⟨t,rfl⟩ := lift_π (p := q) (y := z) (by
    apply injective_ap (inc (QSlot F [q]) p x)
    rw [← ap_slide,hz,ap_inc_π,_root_.map_zero])
  let e : x-p-q ⟶ x-q-p := homOfLE (sub_right_comm _ _ _).le
  have h : y = ap (inc F p (x-q)) (ap (F.map e) t) := by
    apply injective_ap (inc F q x)
    rw [← hz,← ap_comp,← ap_comp,← ap_comp]
    simp only [inc, ← F.map_comp]
    rfl
  rw [h,ap_inc_π]

end


private lemma subperm_tail {α : Type*} {p : α} {ps qs : List α}
    (h : qs <+~ p :: ps) (hp : p ∉ qs) : qs <+~ ps := by
  obtain ⟨r,e,l⟩ := h
  rcases sublist_cons_iff.mp l with l | ⟨_,rfl,_⟩
  · exact ⟨r,e,l⟩
  · exact (hp (e.mem_iff.mp mem_cons_self)).elim

/-- Adding a cut regular on partial quotients. -/
lemma Regular.cons_of_head (h : Regular F ps)
    (head : ∀ rs, rs <+~ ps → Reg (QSlot F rs) p) :
    Regular F (p :: ps) := by
  classical
  intro q qs hq
  by_cases e : p = q
  · subst q; exact head qs ((subperm_cons p).mp hq)
  by_cases hp : p ∈ qs
  · obtain ⟨rs,er⟩ : ∃ rs, qs ~ p :: rs := ⟨_,perm_cons_erase hp⟩
    have hr : q :: rs <+~ ps := (subperm_cons p).mp
      (((Perm.swap ..).trans (er.symm.cons q)).subperm.trans hq)
    exact ((h q rs hr).exchange (head (q :: rs) hr)).of_iso (perm F er.symm)
  · exact h _ _ (subperm_tail hq (by simpa [e]))

lemma regular_cons_iff :
    Regular F (p :: ps) ↔ Regular F ps ∧ ∀ qs, qs <+~ ps → Reg (QSlot F qs) p :=
  ⟨fun h => ⟨h.tail, fun _ hq => h _ _ ((subperm_cons _).mpr hq)⟩,
    fun h => h.1.cons_of_head h.2⟩


lemma Regular.cons_of_head_sublist (h : Regular F ps)
    (head : ∀ rs, rs <+ ps → Reg (QSlot F rs) p) :
    Regular F (p :: ps) := by
  refine h.cons_of_head ?_
  rintro qs ⟨rs,e,l⟩
  exact (head rs l).of_iso (perm F e)

/-- It suffices to check regularity tests in list order. -/
lemma regular_iff_sublist :
    Regular F ps ↔ ∀ p qs, p :: qs <+ ps → Reg (QSlot F qs) p := by
  refine ⟨fun h p qs l => h _ _ l.subperm, ?_⟩
  induction ps with
  | nil => exact fun _ => regular_nil F
  | cons p ps ih =>
    intro h
    exact (ih fun _ _ l => h _ _ (l.cons p)).cons_of_head_sublist fun rs l => h _ _ (l.cons_cons p)

lemma regular_cons_add :
    Regular F ((p+q) :: ps) ↔ Regular F (p :: ps) ∧ Regular F (q :: ps) := by
  simp only [regular_cons_iff, reg_add_iff, forall_and]
  tauto

lemma regular_cons_zero : Regular F (0 :: ps) ↔ Regular F ps := by
  simp [regular_cons_iff,reg_zero]

omit [Abelian C] in
lemma Reg.nsmul (hq : Reg F q) (n : ℕ) : Reg F (n • q) := by
  induction n with
  | zero => simp [reg_zero]
  | succ n ih => simpa [succ_nsmul] using ih.add hq

lemma Regular.of_head_le_smul (h : Regular F (q :: ps)) {n : ℕ} (hp : p ≤ n • q) :
    Regular F (p :: ps) := by
  rw [regular_cons_iff] at *
  exact ⟨h.1,fun rs l => ((h.2 rs l).nsmul n).of_le hp⟩


lemma Regular.scale (h : Regular F ps)
    (e : Forall₂ (fun q p => ∃ n : ℕ, q ≤ n • p) qs ps) :
    Regular F qs := by
  suffices ∀ rs, Regular F (rs ++ ps) → Regular F (rs ++ qs) from this [] h
  clear h
  induction e with
  | nil => exact fun _ => id
  | @cons q p qs ps hp _ ih =>
    intro rs h
    obtain ⟨n,hn⟩ := hp
    exact (ih (q :: rs) ((h.subperm perm_middle.symm.subperm).of_head_le_smul hn)).subperm
      perm_middle.subperm

lemma Regular.scale_map (h : Regular F ps) (f : Cut T → Cut T)
    (e : ∀ p ∈ ps, ∃ n : ℕ, f p ≤ n • p) :
    Regular F (ps.map f) := by
  apply h.scale
  clear h
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (e _ mem_cons_self) (ih fun q h => e q (mem_cons_of_mem _ h))

lemma Regular.nsmul (h : Regular F ps) (n : ℕ) :
    Regular F (ps.map (n • ·)) :=
  h.scale_map _ fun _ _ => ⟨n, le_rfl⟩

end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
