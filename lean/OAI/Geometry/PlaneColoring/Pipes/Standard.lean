module
import Mathlib.Logic.Equiv.Fintype
public import OAI.Geometry.PlaneColoring.PipesToken
public import OAI.Geometry.PlaneColoring.Book.View

/-!
# Endpoints and standard signatures

Active edges have nodes at both ends. A node's signature can be
standardized: on crowns permute the sector cycle; on others use
the cardinalities of the palette and distinguished mark.
-/

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes
open Book

variable {H : Cover} {x : ℂ}

lemma Score.active_node [H.Good] (s : Score H) {a : Ang} (h : s.active x a) :
    H.Node (x + dir a) := by
  unfold Cover.Node
  rcases h with ⟨_, hh, (⟨b, hp⟩ | hp)⟩ | h
  · by_contra! small
    have eq b (hb : H.Blocker x (s.letter x a b)) :
        s.letter x a b = H.M (x + dir a) :=
      Finset.eq_of_subset_of_card_le (s.letter_subset ..) (by have := hb.card_ge; omega)
    have sub := hp.subset
    rw [eq b hp] at sub
    have eq' b : s.letter x a b = H.M (x + dir a) := by
      rcases (s.letter_mem x a b).singleton_or_blocker with ⟨c, hc, ec⟩ | hb
      · exact (hc (sub (s.letter_subset x a b (by simp [ec])))).elim
      · exact eq b hb
    exact hh ((eq' _).trans (eq' _).symm)
  · exact le_trans (by have := hp.card_ge; omega) hp.two_more
  · rcases h.1.card with e | e <;> omega

namespace Standard

/-- Place one nested pair of palettes on another. -/
lemma flag {m n p q : Palette} (hp : p ⊆ m) (hq : q ⊆ n)
    (hm : m.card = n.card) (hc : p.card = q.card) :
    ∃ f : Frame, f.pal m = n ∧ f.pal p = q := by
  let e : p ≃ q := Fintype.equivOfCardEq (by simpa)
  let d : ↥(m \ p) ≃ ↥(n \ q) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset hp, Finset.card_sdiff_of_subset hq, hm, hc])
  let i : m → Color := fun c =>
    if h : c.val ∈ p then (e ⟨_, h⟩).val
    else (d ⟨_, Finset.mem_sdiff.mpr ⟨c.property, h⟩⟩).val
  have inj : Function.Injective i := by
    intro a b
    unfold i
    split_ifs
    · exact fun h => Subtype.ext (congrArg (fun x : p => x.val) (e.injective (Subtype.ext h)))
    · exact fun h => (ne _ _ h).elim
    · exact fun h => (ne _ _ h.symm).elim
    · exact fun h => Subtype.ext (congrArg (fun x : ↥(m \ p) => x.val) (d.injective (Subtype.ext h)))
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair Subtype.val i Subtype.val_injective inj
  refine ⟨⟨σ, false⟩, Finset.eq_of_subset_of_card_le ?_ (by simp [hm]),
    Finset.eq_of_subset_of_card_le ?_ (by simp [hc])⟩
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    change σ x ∈ _
    rw [show σ x = i ⟨_, hx⟩ from h ⟨_, hx⟩]
    unfold i
    split
    · exact hq (Subtype.property _)
    · exact (Finset.mem_sdiff.mp (Subtype.property _)).1
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    change σ x ∈ _
    rw [show σ x = i ⟨_, hp hx⟩ from h ⟨_, hp hx⟩]
    unfold i
    rw [dite_eq_left hx]
    exact Subtype.property _
where
  ne (a : q) (b : ↥(n \ q)) : a.val ≠ b.val := fun e =>
    (Finset.mem_sdiff.mp b.property).2 (e ▸ a.property)

lemma mark_subset [H.Good] (x : ℂ) : H.mark x ⊆ H.M x := by
  classical
  intro c hc
  obtain ⟨_, _, p, h, hc⟩ := Finset.mem_filter.mp hc
  exact h.subset hc

lemma mark_small [H.Good] (h : (H.M x).card ≤ 3) : H.mark x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  classical
  intro c hc
  obtain ⟨_, _, p, hp, _⟩ := Finset.mem_filter.mp hc
  have := hp.two_more
  have := hp.card_ge
  omega

lemma mark_unique (hx : ¬ H.Crown x) (h : (H.M x).card = 4)
    {p : Palette} (hp : H.Blocker x p) : H.mark x = p := by
  ext c
  simp only [Cover.mark, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, q, hq, hc⟩
    have : q = p := by
      by_contra hne; exact hx (.inl ⟨h, q, p, hne, hq, hp⟩)
    rwa [← this]
  · exact fun hc => ⟨hx, p, hp, hc⟩

variable (s : Score H)

lemma noncrown [H.Good] [H.HasParity] (hx : ¬ H.Crown x) (hn : H.Node x) :
    ∃ (t : Ty) (f : Frame), (s.sig x).turn f = t.sig := by
  have cases : (H.M x).card = 3 ∨ (H.M x).card = 4 := by
    have h := Cover.HasParity.card_le H x
    have ne : (H.M x).card ≠ 5 := fun e => hx (.inr e)
    unfold Cover.Node at hn
    omega
  obtain ⟨t, ht, hm, hc⟩ : ∃ t : Ty, ¬ t.crown ∧
      (H.M x).card = t.sig.pal.card ∧ (H.mark x).card = t.sig.mark.card := by
    rcases cases with h | h
    · exact ⟨2, by decide, by rw [h]; decide, by rw [mark_small h.le]; decide⟩
    · obtain ⟨p, hp⟩ := Cover.HasParity.four_exists H x h
      refine ⟨3, by decide, by rw [h]; decide, ?_⟩
      rw [mark_unique hx h hp, hp.card]; decide
  have sub : ∀ t : Ty, t.sig.mark ⊆ t.sig.pal := by decide
  obtain ⟨f, hp, hq⟩ := flag (mark_subset _) (sub _) hm hc
  refine ⟨t, f, Sig.ext hp ?_ hq⟩
  funext i j
  simp [Sig.turn, Score.sig, Score.next, hx, Ty.sig, Ty.next, ht]

lemma crown (hx : H.Crown x) :
    ∃ (t : Ty) (f : Frame), (s.sig x).turn f = t.sig := by
  let S := s.sectors x hx
  obtain ⟨t, sub, cnt, mark, nxt⟩ : ∃ t : Ty,
      (∀ i ∈ t.sig.pal, i.val < S.n) ∧
      t.sig.pal.card = S.n ∧
      t.sig.mark = ∅ ∧
      (∀ i j, t.sig.next i j ↔
        i ∈ t.sig.pal ∧ j ∈ t.sig.pal ∧ (i.val : ℤ) + 1 ≡ j.val [ZMOD S.n]) := by
    rcases S.card with h | h <;> rw [h]
    · refine ⟨0, ?_⟩
      unfold Ty.sig
      decide +kernel
    · refine ⟨1, ?_⟩
      unfold Ty.sig
      decide +kernel
  let k (i : ↥t.sig.pal) := S.color i.val.val
  have ki : Function.Injective k := by
    intro i j e
    have hi := sub _ i.property
    have hj := sub _ j.property
    have : (i.val.val : ℤ) ≡ j.val.val [ZMOD S.n] := S.eq_iff.mp e
    unfold Int.ModEq at this
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact Subtype.ext (Fin.ext (by exact_mod_cast this))
  obtain ⟨σ, he⟩ := Equiv.Perm.exists_extending_pair k Subtype.val ki Subtype.val_injective
  let f : Frame := ⟨σ, false⟩
  have sy (i) (hi : i ∈ t.sig.pal) : σ.symm i = S.color i.val := by
    exact σ.symm_apply_eq.mpr (he ⟨_, hi⟩).symm
  have m : t.sig.pal = f.pal (H.M x) := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [cnt, Frame.pal_card, S.n_eq])
    intro i hi
    rw [Frame.mem_pal]
    change σ.symm i ∈ _
    rw [sy _ hi]
    exact S.mem _
  refine ⟨t, f, Sig.ext m.symm ?_ ?_⟩
  · have back {i a} (e : S.color a = σ.symm i) : i ∈ t.sig.pal := by
      rw [m, Frame.mem_pal]
      change σ.symm i ∈ _
      rw [← e]
      exact S.mem _
    funext i j
    apply propext
    change s.next x (σ.symm i) (σ.symm j) ↔ _
    rw [nxt]
    constructor
    · rintro ⟨_, a, (ei : S.color a = _), (ej : S.color (a + 1) = _)⟩
      have hi := back ei
      have hj := back ej
      refine ⟨hi, hj, ?_⟩
      rw [sy _ hi, S.eq_iff] at ei
      rw [sy _ hj, S.eq_iff] at ej
      exact (ei.symm.add_right 1).trans ej
    · rintro ⟨hi, hj, h⟩
      rw [sy _ hi, sy _ hj]
      exact ⟨hx, _, rfl, S.eq_iff.mpr h⟩
  · change f.pal (H.mark x) = _
    simp [mark, Cover.mark, hx]

end Standard

lemma Score.has_view [Sound] [H.Good] [H.HasParity] (s : Score H) (hn : H.Node x) :
    ∃ v : View s, v.x = x := by
  obtain ⟨t, f, h⟩ := (em (H.Crown x)).elim (Standard.crown s)
    (fun hx => Standard.noncrown s hx hn)
  obtain ⟨g, hg, rfl⟩ := Sound.frame_surj f
  exact ⟨⟨x, g, t, hn, hg, h⟩, rfl⟩

end OAI.Geometry.PlaneColoring.Pipes
