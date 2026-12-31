module

public import OAI.NumberTheory.Langlands.BLPush
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Reading a push gap on windows

For an integral arrow, consider pushing the source base lattice
with floor a shifted target base at depth d. Then the push layer is
the window image. Conversely any pair and bounded arrow is presented
in this way using charts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open BL

variable {C : Ac} [Abel C] [Tau C]
variable {A B A' B' : FB C}

namespace BF
variable (f : Mor (bd C A) (bd C B))

theorem push_act_dom (a : IsoA (bd C A') (bd C A)) (L : BL A') (M : BL B) :
    push f (act a L) M = push (a.hom ≫ₐ f) L M :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, sends_act_dom, push_le]

theorem act_push (b : IsoA (bd C B) (bd C B')) (L : BL A) (M : BL B) :
    act b (push f L M) = push (f ≫ₐ b.hom) L (act b M) :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, act_le, act_le, sends_from_push]

theorem push_act_cod (b : IsoA (bd C B') (bd C B)) (L : BL A) (M : BL B') :
    push f L (act b M) = act b (push (f ≫ₐ b.inv) L M) := by
  rw [act_push]; simp

theorem exists_push_chart (L : BL A) (M : BL B) :
    ∃ (A' B' : FB C) (a : IsoA (bd C A') (bd C A)) (b : IsoA (bd C B') (bd C B))
      (u : Mor A' B') (d : ℝ), 0 ≤ d ∧
      act a (base _) = L ∧ act b ((base _).move (-d)) = M ∧
      (bd C).map u = a.hom ≫ₐ f ≫ₐ b.inv := by
  obtain ⟨s,h⟩ := exists_sends_move f L M
  let d := max s 0
  obtain ⟨A',a,rfl⟩ := L.exists_chart
  obtain ⟨B',b,hb⟩ := (M.move d).exists_chart
  have k : Sends f (act a (base A')) (act b (base B')) :=
    h.mono le_rfl (hb.symm ▸ move_mono le_rfl (le_max_left s 0))
  rw [sends_act_cod, sends_act_dom, sends_base_iff] at k
  obtain ⟨u,hu⟩ := k
  exact ⟨A',B',a,b,u,d,le_max_right ..,rfl,by rw [act_move,hb]; simp, hu⟩

end BF

open BF

namespace BL

/-- A window subobject defines an intermediate lattice. -/
abbrev ofSb {d : ℝ} (S : Sb (win d A)) : BL A :=
  (baseLayer A d).lift S

variable {d : ℝ}

theorem mem_ofSb (S : Sb (win d A)) (x) :
    x ∈ ofSb S ↔ x ∈ base A ∧ residue d x ∈ S := Iff.rfl

theorem ofSb_le (S : Sb (win d A)) : ofSb S ≤ base A := fun _ hx => hx.1

theorem floor_le (A : FB C) (hd : 0 ≤ d) : (base A).move (-d) ≤ base A := by
  simpa using move_mono (le_refl (base A)) (neg_nonpos.mpr hd)

theorem le_ofSb (hd : 0 ≤ d) (S : Sb (win d A)) :
    (base A).move (-d) ≤ ofSb S := by
  simpa [inf_eq_right.mpr (floor_le A hd)] using (baseLayer A d).inf_le_lift S

@[simp] theorem ofSb_top : ofSb (⊤ : Sb (win d A)) = base A :=
  BL.ext fun _ => by simp [mem_ofSb]

theorem residue_eq (d : ℝ) {x y : Tube A} (hx : x ∈ base A) (hy : y ∈ base A) :
    residue d x = residue d y ↔ x - y ∈ (base A).move (-d) :=
  (baseLayer A d).eq_iff hx hy

theorem ofSb_push (hd : 0 ≤ d) (u : Mor A B) (S : Sb (win d A)) :
    ofSb (((win d).map u).push S) =
      push ((bd C).map u) (ofSb S) ((base B).move (-d)) := by
  refine BL.ext fun y => ?_
  rw [mem_ofSb, Mor.mem_push, mem_push, run_bd]
  constructor
  · rintro ⟨hy,z,hz,k⟩
    obtain ⟨x,hx,rfl⟩ := exists_residue z
    rw [map_residue u d hx, residue_eq d (map_base u hx) hy] at k
    exact ⟨x, ⟨hx,hz⟩, k⟩
  · rintro ⟨x,⟨hx,hz⟩,k⟩
    have hy : y ∈ base B := by simpa using (base B).sub_mem (map_base u hx) (floor_le B hd k)
    exact ⟨hy, residue d x, hz, by rw [map_residue u d hx, residue_eq d (map_base u hx) hy]; exact k⟩

theorem ofSb_range (hd : 0 ≤ d) (u : Mor A B) :
    ofSb ((win d).map u).range =
      push ((bd C).map u) (base A) ((base B).move (-d)) := by
  rw [← Mor.push_top, ofSb_push hd, ofSb_top]

theorem ofSb_pull (u : Mor A B) (S : Sb (win d B)) :
    ofSb (((win d).map u).pull S) =
      pull ((bd C).map u) (base A) (ofSb S) :=
  BL.ext fun x => by
    rw [mem_ofSb, Mor.mem_pull, mem_pull, run_bd, mem_ofSb]
    exact and_congr_right fun hx => by rw [map_residue u d hx, and_iff_right (map_base u hx)]

end BL

namespace Length
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)
variable {d : ℝ}

theorem bGap_ofSb (S : Sb (win d A)) :
    ℓ.bGap (ofSb S) ((base A).move (-d)) = ℓ.sb S := by
  have h := ℓ.layer_sb (baseLayer A d) ((baseLayer A d).lift_le S)
  erw [Layer.sb_lift] at h
  exact h.symm

theorem bGap_range (hd : 0 ≤ d) (u : Mor A B) :
    ℓ.bGap (push ((bd C).map u) (base A) ((base B).move (-d))) ((base B).move (-d)) =
      ℓ.rk ((win d).map u) := by
  rw [← ofSb_range hd, bGap_ofSb]; rfl

theorem bGap_push_chart (a : IsoA (bd C A') (bd C A)) (b : IsoA (bd C B') (bd C B))
    (hd : 0 ≤ d) {u : Mor A' B'} {f : Mor (bd C A) (bd C B)}
    {L : BL A} {M : BL B}
    (ha : act a (base _) = L) (hb : act b ((base _).move (-d)) = M)
    (hf : (bd C).map u = a.hom ≫ₐ f ≫ₐ b.inv) :
    ℓ.bGap (push f L M) M = ℓ.rk ((win d).map u) := by
  rw [← ha, ← hb, push_act_cod, push_act_dom, ← hf, bGap_act, ℓ.bGap_range hd]

theorem bGap_move_self (L : BL A) (d : ℝ) :
    ℓ.bGap L (L.move (-d)) = ℓ (win d L.model) := by
  have h := bGap_act L.chart ℓ (base _) ((base _).move (-d))
  simpa [ℓ.bGap_win] using h

theorem bGap_move_self' (ℓ : Length C ℝ) (L : BL A) (d : ℝ) :
    ℓ.bGap L (L.move (-d)) = ℓ (win d A) := by
  rcases le_total 0 d with h|h
  · have k : L.move (-d) ≤ L := by simpa using move_mono (le_refl L) (neg_nonpos.mpr h)
    rw [win_posWidth _ _ h, ← ℓ.bRank_sub_of_le k, bRank_move]
    simp
  · have k (P : BL A) : P ≤ P.move (-d) := by
      simpa using move_mono (le_refl P) (neg_nonneg.mpr h)
    rw [← ℓ.bGap_win, ℓ.bGap_of_le (k _), ℓ.bGap_of_le (k _)]

theorem win_iso (ℓ : Length C ℝ) (a : IsoA (bd C A) (bd C B)) (d : ℝ) :
    ℓ (win d A) = ℓ (win d B) := by
  rw [← ℓ.bGap_win A, ← bGap_act a, act_move, bGap_move_self']

end Length
end OAI.NumberTheory.Langlands
