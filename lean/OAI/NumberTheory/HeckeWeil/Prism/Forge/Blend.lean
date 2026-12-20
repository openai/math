module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Stack
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Slices

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Passing to supremum over dishes. -/
namespace Forge

open Feature Bell
open T
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

variable {r : ℝ} {u t : Finset Site}

lemma empty_ok : ∀ a ∈ (∅ : Finset Site), ‖a‖ ≤ r := by simp

lemma blend_le {c} (h : ∀ t, (∀ a ∈ t, ‖a‖ ≤ r) → (F.mux G t).book P m ≤ c) :
    F.blend G P m r ≤ c := by
  have : Nonempty {t : Finset Site // ∀ a ∈ t, ‖a‖ ≤ r} := ⟨∅, empty_ok⟩
  exact ciSup_le fun t => h t.1 t.2

lemma width_dish [WidthAPI] (hr : 0 ≤ r) (hu : Dish r u) :
    width u * Real.log 2 ≤ 10 * r :=
  (mul_le_of_le_one_right (width_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])).trans
      (width_ball hr hu.2)

lemma local_tensor {H : Packet K S} (f : F.Local u) (h : H.Local u) :
    (F.tensor H).Local u :=
  (local_iff ..).mpr fun a ha _ _ => ⟨(local_iff ..).mp f a ha _ _, (local_iff ..).mp h a ha _ _⟩

variable [Finite R] [Nonempty R] [Quiet T] [SaleAPI] [Price.ScoreRules] [WidthAPI]

lemma book_enlarge (f : F.Stock T) (g : G.Stock T) (hm : Gibbs m) (h : t ⊆ u) :
    (F.mux G t).book P m ≤ (F.mux G u).book P m :=
  book_mono (f.mux g _) (f.mux g _) hm (mux_le h)

lemma blend_mux (hr : 0 ≤ r) (f : F.Lot T r) (g : G.Lot T r) (hm : Gibbs m)
    (ht : ∀ a ∈ t, ‖a‖ ≤ r) :
    (F.mux G t).book P m ≤ F.blend G P m r ∧
    F.blend G P m r ≤ (F.mux G t).book P m + 10 * r := by
  have b s (hs : ∀ a ∈ s, ‖a‖ ≤ r) :
      (F.mux G s).book P m ≤ (F.mux G t).book P m + 10 * r := by
    obtain ⟨u, hu, su, x, y⟩ := joint hr hs f.short g.short
    refine (book_enlarge f.toStock g.toStock hm su).trans ?_
    exact (book_cash (f.toStock.mux g.toStock _) (f.toStock.mux g.toStock t)
      hm (mux_addlamps hu.1 x y)).trans (add_le_add_right (width_dish hr hu) _)
  refine ⟨?_, blend_le b⟩
  unfold blend
  refine le_ciSup (f := fun s : {s : Finset Site // ∀ a ∈ s, ‖a‖ ≤ r} =>
    (F.mux G s).book P m) ⟨(F.mux G t).book P m + 10 * r, ?_⟩ ⟨t, ht⟩
  rintro _ ⟨s, rfl⟩
  exact b s s.2

lemma blend_le_joint (hr : 0 ≤ r) (f : F.Lot T r) (g : G.Lot T r) (hm : Gibbs m)
    {c} (h : ∀ u, Dish r u → F.Local u → G.Local u → (F.mux G u).book P m ≤ c) :
    F.blend G P m r ≤ c := by
  refine blend_le fun t ht => ?_
  obtain ⟨u, hu, tu, x, y⟩ := joint hr ht f.short g.short
  exact (book_enlarge f.toStock g.toStock hm tu).trans (h u hu x y)

lemma book_le_blend {F G : Packet K R} {r} (hr : 0 ≤ r)
    (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) :
    F.book P m ≤ F.blend G P m r := by
  exact (book_mono f.toStock (f.toStock.mux g.toStock _) hm mux_ge).trans
    (blend_mux hr f g hm empty_ok).1

lemma blend_symm {F G : Packet K R} (r) {m} (hm : Gibbs m)
    (f : F.Stock T) (g : G.Stock T) :
    F.blend G P m r = G.blend F P m r := by
  exact iSup_congr fun _ => book_congr (f.mux g _) (g.mux f _) hm mux_swap

lemma blend_shift {F G : Packet K R} {r} (hr : 0 ≤ r)
    (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) (c) :
    (F.shift c).blend (G.shift c) P m r = F.blend G P m r + c := by
  have e t : ((F.shift c).mux (G.shift c) t).book P m = (F.mux G t).book P m + c := by
    rw [← book_shift (f.toStock.mux g.toStock t) hm]
    exact book_congr ((f.toStock.shift _).mux (g.toStock.shift _) _)
      ((f.toStock.mux g.toStock _).shift _) hm
      (eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
        (by rintro (_ | _) <;> rfl) (fun _ => rfl))
  refine le_antisymm (blend_le fun t ht => ?_) (le_sub_iff_add_le.mp (blend_le fun t ht => ?_))
  · rw [e]
    exact add_le_add_left (blend_mux hr f g hm ht).1 _
  · rw [le_sub_iff_add_le, ← e]
    exact (blend_mux hr (f.shift _) (g.shift _) hm ht).1

lemma blend_self {F : Packet K R} {r} (hr : 0 ≤ r) (f : F.Lot T r) {m} (hm : Gibbs m) :
    F.blend F P m r ≤ F.book P m + 10 * r := by
  refine blend_le_joint hr f f hm fun _ hu x _ => ?_
  exact (book_cash (f.toStock.mux f.toStock _) f.toStock hm (mux_self hu.1 x).le).trans
    (add_le_add_right (width_dish hr hu) _)

lemma blend_radius {F G : Packet K R} {r} (hr : 0 ≤ r)
    (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) {s} (hs : r ≤ s) :
    F.blend G P m r ≤ F.blend G P m s ∧
      F.blend G P m s ≤ F.blend G P m r + 10 * s := by
  have w {t} := blend_mux (t := t) (P := P) (hr.trans hs) (f.mono hs) (g.mono hs) hm
  refine ⟨blend_le (fun t ht => (w fun a ha => (ht a ha).trans hs).1), ?_⟩
  exact (w empty_ok).2.trans (add_le_add_left (blend_mux hr f g hm empty_ok).1 _)

lemma blend_mono {F G U V : Packet K R} {r} (hr : 0 ≤ r)
    (f : F.Lot T r) (g : G.Lot T r) (u : U.Lot T r) (v : V.Lot T r)
    {m} (hm : Gibbs m) (a : bell P F ≤ bell P U) (b : bell P G ≤ bell P V) :
    F.blend G P m r ≤ U.blend V P m r := by
  refine blend_le_joint hr f g hm fun s hs f' g' => ?_
  obtain ⟨t, ht, st, u', v'⟩ := joint hr hs.2 u.short v.short
  refine (book_enlarge f.toStock g.toStock hm st).trans ?_
  exact (book_sieve f.toStock g.toStock u.toStock v.toStock ht.1
    (local_mono f' st) (local_mono g' st) u' v' hm a b).trans (blend_mux hr u v hm ht.2).1

lemma blend_triangle {F G H : Packet K R} {r} (hr : 0 ≤ r)
    (f : F.Lot T r) (g : G.Lot T r) (h : H.Lot T r) {m} (hm : Gibbs m) :
    F.blend H P m r + G.book P m ≤ F.blend G P m r + G.blend H P m r := by
  refine le_sub_iff_add_le.mp (blend_le_joint hr f h hm fun s hs f' h' => ?_)
  obtain ⟨t, ht, st, g', _⟩ := joint hr hs.2 g.short g.short
  refine (book_enlarge f.toStock h.toStock hm st).trans (le_sub_iff_add_le.mpr ?_)
  exact (Tri.dish_triangle ht.1 (local_mono f' st) g' (local_mono h' st)
    f.toStock g.toStock h.toStock hm).trans
      (add_le_add (blend_mux hr f g hm ht.2).1 (blend_mux hr g h hm ht.2).1)

lemma blend_fee {F G : Packet K R} {r} (hr : 0 ≤ r)
    (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) {J} (hJ : 0 ≤ J) :
    F.blend G P m r ≤ max (F.normFee P m J) (G.normFee P m J) +
      (J + 10 * r) * Real.log 2 := by
  exact blend_le_joint hr f g hm fun _ hu x y =>
    (book_le (f.toStock.mux g.toStock _) hm J).trans
      (mux_fee hr hu f.toStock g.toStock x y hJ _)

lemma blend_rows {F G : Packet K R} (f : F.Stock T) (g : G.Stock T)
    {m} (hm : Gibbs m) (r) {S : Type} (e : S ≃ R) :
    (F.rows e).blend (G.rows e) P (m ∘ e) r = F.blend G P m r := by
  have := Finite.of_equiv R e.symm
  have := e.nonempty
  unfold blend
  refine iSup_congr fun t => ?_
  rw [← book_rows (f.mux g t) hm e]
  exact book_congr ((f.rows e.injective).mux (g.rows e.injective) _)
    ((f.mux g _).rows e.injective) (hm.rows e)
    (eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
      (fun _ => rfl) (by rintro (_ | _) <;> rfl))

lemma blend_fair {F G : Packet K R} (f : F.Stock T) (g : G.Stock T) (r σ) :
    F.blend (G.shift (-σ)) P (fair R) r = F.gap G P r σ + F.vol P := by
  rw [gap, sub_add_cancel]
  exact iSup_congr fun _ => book_fair (f.mux (g.shift _) _)

lemma blend_bounded (hr : 0 ≤ r) (f : F.Lot T r) (g : G.Lot T r) (hm : Gibbs m) :
    OAI.NumberTheory.HeckeWeil.T.Bounded (fun P : Price Site T => F.blend G P m r) := by
  obtain ⟨C, hC⟩ := book_bounded (f.toStock.mux g.toStock ∅) hm
  refine ⟨C + 10 * r, fun P => ?_⟩
  obtain ⟨x, y⟩ := blend_mux (P := P) hr f g hm empty_ok
  have := abs_le.mp (hC P)
  rw [abs_le]
  constructor <;> linarith

lemma blend_tensor {S : Type} [Finite S] [Nonempty S] {F G : Packet K R} {H : Packet K S}
    {r} (hr : 0 ≤ r) (f : F.Lot T r) (g : G.Lot T r) (h : H.Lot T r)
    {m} (hm : Gibbs m) {n} (hn : Gibbs n) :
    (F.tensor H).blend (G.tensor H) P (fun i => m i.1 * n i.2) r =
      F.blend G P m r + H.book P n := by
  have step {t : Finset Site} (ht : Dish r t) (f' : F.Local t) (g' : G.Local t) (h' : H.Local t) :
      ((F.tensor H).mux (G.tensor H) t).book P (fun i => m i.1 * n i.2) =
        (F.mux G t).book P m + H.book P n := by
    rw [← book_tensor (f.toStock.mux g.toStock t) h.toStock hm hn]
    refine book_congr ((f.tensor h).toStock.mux (g.tensor h).toStock _)
      ((f.toStock.mux g.toStock _).tensor h.toStock) (hm.prod hn) ?_
    refine eq_congr (Equiv.sumProdDistrib ..).symm (Equiv.surjective _) ?_
      (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    intro a x y
    by_cases ha : a ∈ t
    · change _ ↔ (F.mux G t).v.rel _ _ _ ∧ _
      rw [mux_rel ha, mux_rel ha]
      cases x <;> cases y <;> first | rfl | exact (false_and _).symm.to_iff
    exact iff_of_true ((local_iff ..).mp ((local_tensor f' h').mux ht.1
      (local_tensor g' h')) a ha _ _)
      ((local_iff ..).mp (local_tensor (f'.mux ht.1 g') h') a ha _ _)
  -- Can work with common dish because larger dish only increases book.
  refine le_antisymm (blend_le fun t ht => ?_)
    (le_sub_iff_add_le.mp (blend_le_joint hr f g hm fun t ht f' g' => ?_))
  · obtain ⟨s, hs, ts, f', g'⟩ := joint hr ht f.short g.short
    obtain ⟨u, hu, su, h', _⟩ := joint hr hs.2 h.short h.short
    refine (book_enlarge (f.tensor h).toStock (g.tensor h).toStock (hm.prod hn)
      (ts.trans su)).trans ?_
    rw [step hu (local_mono f' su) (local_mono g' su) h']
    exact add_le_add_left (blend_mux hr f g hm hu.2).1 _
  · obtain ⟨u, hu, tu, h', _⟩ := joint hr ht.2 h.short h.short
    refine (book_enlarge f.toStock g.toStock hm tu).trans (le_sub_iff_add_le.mpr ?_)
    rw [← step hu (local_mono f' tu) (local_mono g' tu) h']
    exact (blend_mux hr (f.tensor h) (g.tensor h) (hm.prod hn) hu.2).1

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
