module

public import OAI.NumberTheory.Langlands.BLPush
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Direct sum of lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} [Abel C] [Tau C] {A B A' B' D : FB C}

namespace BF

/-- Typed aliases avoid ambiguity between FB and BF biproducts. -/
abbrev bfst : Mor (bd C (bip A B)) (bd C A) :=
  fst (X := bd C A) (Y := bd C B)

abbrev bsnd : Mor (bd C (bip A B)) (bd C B) :=
  snd (X := bd C A) (Y := bd C B)

abbrev binl : Mor (bd C A) (bd C (bip A B)) :=
  inl (X := bd C A) (Y := bd C B)

abbrev binr : Mor (bd C B) (bd C (bip A B)) :=
  inr (X := bd C A) (Y := bd C B)

abbrev bmap (f : Mor (bd C A) (bd C A')) (g : Mor (bd C B) (bd C B')) :
    Mor (bd C (bip A B)) (bd C (bip A' B')) :=
  bip.map (X := bd C A) (Y := bd C A') (Z := bd C B) (W := bd C B') f g

abbrev biso (e : IsoA (bd C A) (bd C A')) (e' : IsoA (bd C B) (bd C B')) :
    IsoA (bd C (bip A B)) (bd C (bip A' B')) :=
  bip.iso (X := bd C A) (Y := bd C A') (Z := bd C B) (W := bd C B') e e'

def pair (x : Tube A) (y : Tube B) : Tube (bip A B) :=
  run binl x + run binr y

@[simp] theorem fst_pair (x : Tube A) (y : Tube B) : run bfst (pair x y) = x := by
  rw [pair, run_add_arg, ← run_seq, ← run_seq]
  simp

@[simp] theorem snd_pair (x : Tube A) (y : Tube B) : run bsnd (pair x y) = y := by
  rw [pair, run_add_arg, ← run_seq, ← run_seq]
  simp

@[simp] theorem pair_eta (x : Tube (bip A B)) : pair (run bfst x) (run bsnd x) = x := by
  rw [pair, ← run_seq, ← run_seq, ← run_add, total]
  exact run_aid x

@[simp] theorem run_inl_fst (x : Tube A) :
    run bfst (run binl x : Tube (bip A B)) = x := by
  rw [← run_seq, inl_fst, run_aid]

@[simp] theorem run_inl_snd (x : Tube A) :
    run bsnd (run binl x : Tube (bip A B)) = 0 := by
  rw [← run_seq, inl_snd, run_zero]

@[simp] theorem run_inr_fst (x : Tube B) :
    run bfst (run binr x : Tube (bip A B)) = 0 := by
  rw [← run_seq, inr_fst, run_zero]

@[simp] theorem run_inr_snd (x : Tube B) :
    run bsnd (run binr x : Tube (bip A B)) = x := by
  rw [← run_seq, inr_snd, run_aid]

end BF

open BF

namespace BL

variable {L L' : BL A} {M M' : BL B} {N : BL D}

def sum (L : BL A) (M : BL B) : BL (bip A B) where
  has x := run bfst x ∈ L ∧ run bsnd x ∈ M
  isBL := by
    let P := push binl L (push binr M (base (bip A B)))
    have h : Sends binl L P := sends_push _ _ _
    have k : Sends binr M P := (sends_push _ _ _).mono le_rfl (le_push ..)
    let Q := pull bsnd (pull bfst P L) M
    have e : Q.has = fun x => run bfst x ∈ L ∧ run bsnd x ∈ M := by
      funext x
      exact propext ⟨fun hx => ⟨hx.1.2,hx.2⟩, fun hx =>
        ⟨⟨BF.pair_eta x ▸ P.add_mem (h _ hx.1) (k _ hx.2), hx.1⟩,hx.2⟩⟩
    rw [← e]; exact Q.isBL

theorem mem_sum {x} :
    x ∈ L.sum M ↔ run bfst x ∈ L ∧ run bsnd x ∈ M := Iff.rfl

theorem sends_inl (L : BL A) (M : BL B) : Sends binl L (L.sum M) :=
  fun x hx => by simp [mem_sum, hx]

theorem sends_inr (L : BL A) (M : BL B) : Sends binr M (L.sum M) :=
  fun x hx => by simp [mem_sum, hx]

theorem sends_fst (L : BL A) (M : BL B) : Sends bfst (L.sum M) L :=
  fun _ hx => hx.1

theorem sends_snd (L : BL A) (M : BL B) : Sends bsnd (L.sum M) M :=
  fun _ hx => hx.2

theorem sends_to_sum {f : Mor (bd C D) (bd C (bip A B))} :
    Sends f N (L.sum M) ↔ Sends (f ≫ₐ bfst) N L ∧ Sends (f ≫ₐ bsnd) N M :=
  ⟨fun h => ⟨h.seq (sends_fst L M), h.seq (sends_snd L M)⟩,
   fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem sends_from_sum {f : Mor (bd C (bip A B)) (bd C D)} :
    Sends f (L.sum M) N ↔ Sends (binl ≫ₐ f) L N ∧ Sends (binr ≫ₐ f) M N := by
  refine ⟨fun h => ⟨(sends_inl L M).seq h, (sends_inr L M).seq h⟩, fun h x hx => ?_⟩
  rw [← BF.pair_eta x, BF.pair, run_add_arg]
  exact N.add_mem (h.1 _ hx.1) (h.2 _ hx.2)

theorem le_sum {P : BL (bip A B)} :
    P ≤ L.sum M ↔ Sends bfst P L ∧ Sends bsnd P M := by
  rw [← sends_aid, sends_to_sum, Mor.aid_seq, Mor.aid_seq]

theorem sum_le {P : BL (bip A B)} :
    L.sum M ≤ P ↔ Sends binl L P ∧ Sends binr M P := by
  rw [← sends_aid, sends_from_sum, Mor.seq_aid, Mor.seq_aid]

@[simp] theorem sum_base (A B : FB C) :
    (base A).sum (base B) = base (bip A B) := by
  rw [le_antisymm_iff, le_sum, sum_le]
  exact ⟨⟨sends_bd inl, sends_bd inr⟩, ⟨sends_bd fst, sends_bd snd⟩⟩

theorem sum_mono (h : L ≤ L') (k : M ≤ M') :
    L.sum M ≤ L'.sum M' :=
  fun _ hx => ⟨h hx.1, k hx.2⟩

theorem sum_sup (L L' : BL A) (M M' : BL B) :
    (L ⊔ L').sum (M ⊔ M') = L.sum M ⊔ L'.sum M' :=
  eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff, sum_le, sends_sup]; tauto

theorem sum_inf (L L' : BL A) (M M' : BL B) :
    (L ⊓ L').sum (M ⊓ M') = L.sum M ⊓ L'.sum M' :=
  BL.ext fun _ => by simp only [mem_inf, mem_sum]; tauto

theorem sum_move (L : BL A) (M : BL B) (t : ℝ) :
    (L.move t).sum (M.move t) = (L.sum M).move t :=
  BL.ext fun _ => by simp only [mem_move, mem_sum, (bounded _).move]

set_option backward.isDefEq.respectTransparency.types false in
theorem sends_map {L' : BL A'} {M' : BL B'}
    (f : Mor (bd C A) (bd C A')) (g : Mor (bd C B) (bd C B')) :
    Sends (bmap f g) (L.sum M) (L'.sum M') ↔ Sends f L L' ∧ Sends g M M' := by
  simp [sends_to_sum, sends_from_sum, bmap, bfst, bsnd, binl, binr]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem sum_le_sum : L.sum M ≤ L'.sum M' ↔ L ≤ L' ∧ M ≤ M' := by
  simp [sum_le, sends_to_sum, binl, binr, bfst, bsnd]

theorem sum_act (e : IsoA (bd C A) (bd C A')) (e' : IsoA (bd C B) (bd C B'))
    (L : BL A) (M : BL B) :
    (act e L).sum (act e' M) = act (biso e e') (L.sum M) := by
  rw [eq_comm, act_eq]
  exact ⟨(sends_map e.hom e'.hom).mpr ⟨sends_act _ _, sends_act _ _⟩,
    (sends_map e.inv e'.inv).mpr ⟨sends_act_inv _ _, sends_act_inv _ _⟩⟩

end BL

open BL
namespace Length

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)

theorem bGap_sum_left (L L' : BL A) (M : BL B) :
    ℓ.bGap (L.sum M) (L'.sum M) = ℓ.bGap L L' :=
  ℓ.bGap_map (bounded bfst) (sends_fst L M)
    (fun _ hx => ⟨fun h => ⟨h,hx.2⟩, fun h => h.1⟩)
    (fun y hy => ⟨_, sends_inl L M y hy, by simp⟩)

theorem bGap_sum_right (L : BL A) (M M' : BL B) :
    ℓ.bGap (L.sum M) (L.sum M') = ℓ.bGap M M' :=
  ℓ.bGap_map (bounded bsnd) (sends_snd L M)
    (fun _ hx => ⟨fun h => ⟨hx.1,h⟩, fun h => h.2⟩)
    (fun y hy => ⟨_, sends_inr L M y hy, by simp⟩)

theorem bGap_sum (L L' : BL A) (M M' : BL B) :
    ℓ.bGap (L.sum M) (L'.sum M') = ℓ.bGap L L' + ℓ.bGap M M' := by
  rw [← ℓ.bGap_inf, ← sum_inf]
  have h : L.sum (M ⊓ M') ≤ L.sum M := sum_mono le_rfl inf_le_left
  have k : (L ⊓ L').sum (M ⊓ M') ≤ L.sum (M ⊓ M') := sum_mono inf_le_left le_rfl
  rw [ℓ.bGap_add h (inf_le_right.trans k), ℓ.bGap_sum_left, ℓ.bGap_sum_right,
    ℓ.bGap_inf, ℓ.bGap_inf]

theorem bRank_sum (ℓ : Length C ℝ) (L : BL A) (M : BL B) :
    ℓ.bRank (L.sum M) = ℓ.bRank L + ℓ.bRank M := by
  unfold bRank
  rw [← sum_base, ℓ.bGap_sum, ℓ.bGap_sum, add_sub_add_comm]

end Length

namespace BL

theorem sum_of_right_summand {M : BL B} {P : BL (bip A B)}
    (h : Sends binr M P) (k : Sends bsnd P M) :
    ∃ L : BL A, P = L.sum M := by
  obtain ⟨t, ht⟩ := exists_sends_move bfst P (base A)
  refine ⟨pull binl ((base A).move t) P, ?_⟩
  rw [le_antisymm_iff, sum_le, le_sum, sends_to_pull]
  refine ⟨⟨⟨ht, ?_⟩, k⟩, sends_pull _ _ _, h⟩
  have g := (sends_aid.mpr (le_refl P)).sub (k.seq h)
  have e : bfst ≫ₐ binl = aid (bd C (bip A B)) - bsnd ≫ₐ binr :=
    eq_sub_of_add_eq (total (bd C A) (bd C B))
  rw [e]; exact g

theorem sum_interval {L L' : BL A} {M : BL B} {P : BL (bip A B)}
    (h : L.sum M ≤ P) (k : P ≤ L'.sum M) : ∃ T : BL A, P = T.sum M :=
  sum_of_right_summand (sum_le.mp h).2 (le_sum.mp k).2

end BL

abbrev BF.bshear (f : Mor (bd C A) (bd C B)) :
    IsoA (bd C (bip A B)) (bd C (bip A B)) :=
  shear (A := bd C A) (B := bd C B) f

theorem BL.sup_shear (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    act (bshear f) (L.sum M) ⊔ L.sum M = L.sum (push f L M) := by
  refine eq_of_forall_ge_iff fun P => ?_
  have hl : binl ≫ₐ (bshear f).hom = binl + f ≫ₐ binr := inl_shear_hom f
  have hr : binr ≫ₐ (bshear f).hom = binr := inr_shear_hom f
  rw [sup_le_iff, act_le, sends_from_sum, hl, hr, sum_le, sum_le, sends_from_push]
  exact ⟨fun ⟨⟨h,_⟩,k,p⟩ => ⟨k, by simpa using h.sub k, p⟩,
    fun ⟨h,k,p⟩ => ⟨⟨h.add k,p⟩,h,p⟩⟩

theorem Length.bGap_shear {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)
    (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    ℓ.bGap (act (bshear f) (L.sum M)) (L.sum M) = ℓ.bGap (push f L M) M := by
  rw [← ℓ.bGap_sup, sup_shear, ℓ.bGap_sum_right]

theorem BF.push_aid (L M : BL A) : push (aid _) L M = L ⊔ M :=
  eq_of_forall_ge_iff fun _ => by simp [push_le]

abbrev BF.bswap (A B : FB C) :
    IsoA (bd C (bip A B)) (bd C (bip B A)) :=
  bip.swap (bd C A) (bd C B)

abbrev BF.bassoc (A B D : FB C) :
    IsoA (bd C (bip (bip A B) D)) (bd C (bip A (bip B D))) :=
  bip.assoc (bd C A) (bd C B) (bd C D)

set_option backward.isDefEq.respectTransparency.types false in
theorem BL.sum_swap (L : BL A) (M : BL B) :
    act (bswap _ _) (L.sum M) = M.sum L := by
  simp [act_eq, sends_to_sum, sends_from_sum, bswap, swap, bfst, bsnd, binl, binr]

set_option backward.isDefEq.respectTransparency.types false in
theorem BL.sum_assoc (L : BL A) (M : BL B) (N : BL D) :
    act (bassoc ..) ((L.sum M).sum N) = L.sum (M.sum N) := by
  simp [act_eq, sends_to_sum, sends_from_sum, bassoc, assoc, bfst, bsnd, binl, binr]

end OAI.NumberTheory.Langlands
