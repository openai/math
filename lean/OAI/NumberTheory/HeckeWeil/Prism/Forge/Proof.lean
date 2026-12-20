module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Blend
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Moving multiplexes and conclusion. -/

namespace Forge

open Feature
open scoped Classical

section
variable {S A : Type} [Zero S] {F G : Feature S A} {u : Finset S} {a : S}

lemma cross {x y} :
    (F.mux G u).v.rel a (.inl x) (.inr y) ↔
      a ∉ F.v.supp ∧ a ∉ G.v.supp ∧ a ≠ 0 ∧ a ∉ u := by
  change (a ∉ F.lamps G (insert 0 u)) ↔ _
  simp [lamps, and_assoc]
  tauto

end

open T

variable {A : Type}

lemma supp_run (p : Track A) (t : ℝ) :
    (p.run t).v.supp = Stops.run t '' p.v.supp :=
  p.v.supp_map _

lemma moves_mux {F G : ℝ → Feat A} (h : Moves F) (k : Moves G) (u) :
    Moves (fun t => (F t).mux (G t) u) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  let v := u.image fun a => (a, a)
  let H t := (p.spot t).mux (q.spot t) v
  refine ⟨⟨_, (H 0).v, (H 0).sep, fun t => (H t).s, fun t => (H t).hs,
    Sum.rec (fun x => p.aff x) (fun y => q.aff y), (H 0).val⟩,
    funext fun t => mk_view ?_⟩
  let S := (H 0).move (Stops.run t)
  let R := (p.run t).mux (q.run t) u
  intro a
  have diag (b : Site) : Stops.run t (b, b) = b := by dsimp [Stops.run]; module
  have c (x y) : S.v.rel a (.inl x) (.inr y) ↔ R.v.rel a (.inl x) (.inr y) := by
    change (∀ s, Stops.run t s = a → ((p.spot 0).mux _ v).v.rel s (.inl x) (.inr y)) ↔
      ((p.run t).mux _ u).v.rel a (.inl x) (.inr y)
    refine (forall_congr' fun _ => imp_congr_ctx Iff.rfl fun _ => cross).trans
      (Iff.trans ?_ cross.symm)
    rw [supp_run, supp_run]
    constructor
    · intro h
      obtain ⟨_, _, h0, hd⟩ := h _ (diag a)
      refine ⟨?_, ?_, fun e => h0 (by rw [e]; rfl), fun z => hd (Finset.mem_image_of_mem _ z)⟩
      · rintro ⟨s, hs, e⟩; exact (h s e).1 hs
      · rintro ⟨s, hs, e⟩; exact (h s e).2.1 hs
    · rintro ⟨hp, hq, h0, hd⟩ s e
      refine ⟨fun hs => hp ⟨_, hs, e⟩, fun hs => hq ⟨_, hs, e⟩, ?_, ?_⟩
      · rintro rfl; exact h0 (e.symm.trans (diag 0))
      · intro hs
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        exact hd (((diag b).symm.trans e) ▸ hb)
  change ∀ x y, S.v.rel a x y ↔ R.v.rel a x y
  rintro (x | x) (y | y)
  · refine Iff.trans ?_ mux_left.symm
    exact forall_congr' fun _ => imp_congr_ctx Iff.rfl fun _ => mux_left
  · exact c x y
  · exact ⟨fun h => R.v.symm ((c y x).mp (S.v.symm h)),
      fun h => S.v.symm ((c y x).mpr (R.v.symm h))⟩
  · refine Iff.trans ?_ mux_right.symm
    exact forall_congr' fun _ => imp_congr_ctx Iff.rfl fun _ => mux_right

variable {K R : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable [Finite R] [Nonempty R] [Quiet T] [SaleAPI] [Price.ScoreRules] [WidthAPI]

lemma blend_chord {F G : ℝ → Packet K R} (p : Moves F) (q : Moves G)
    {t} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r} (hr : 0 ≤ r)
    (a : (F 0).Lot T r) (b : (F 1).Lot T r) (c : (F t).Lot T r)
    (x : (G 0).Lot T r) (y : (G 1).Lot T r) (z : (G t).Lot T r)
    {m} (hm : Gibbs m) :
    (F t).blend (G t) P m r ≤
      (1 - t) * (F 0).blend (G 0) P m r + t * (F 1).blend (G 1) P m r := by
  exact blend_le fun u hu =>
    (book_chord (moves_mux p q u) ht (a.toStock.mux x.toStock _) (b.toStock.mux y.toStock _)
      (c.toStock.mux z.toStock _) hm).trans
      (add_le_add (mul_le_mul_of_nonneg_left (blend_mux hr a x hm hu).1 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (blend_mux hr b y hm hu).1 ht.1))

omit [Finite R] [Nonempty R] in
theorem blendRules : BlendRules P R where
  book_le_blend := book_le_blend
  blend_symm := blend_symm
  blend_shift := blend_shift
  blend_mono := blend_mono
  blend_triangle := blend_triangle
  blend_tensor := blend_tensor
  blend_rows := blend_rows
  blend_chord := blend_chord
  blend_mux hr f g _ hm _ ht := blend_mux hr f g hm ht
  blend_radius := blend_radius
  blend_self := blend_self
  blend_fee := blend_fee
  blend_fair := blend_fair

end Forge

open T

theorem forgeAPI [SaleAPI] [Price.ScoreRules] [WidthAPI] : ForgeAPI where
  book _ _ := Forge.bookRules
  blend _ _ := Forge.blendRules
  book_bounded f _ hm := Forge.book_bounded f hm
  blend_bounded hr f g _ hm := Forge.blend_bounded hr f g hm

end OAI.NumberTheory.HeckeWeil.Prism
