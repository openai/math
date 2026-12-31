module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile.Side
public import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Merging plates

We can recombine two spectators as a direct sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile

open CategoryTheory.Langlands

open scoped Ac
open bip

variable {C G : Ac.{0}} [Tensor C] [Tensor G] [Abel G] [Measured G] [TensorMeasured G]
variable (F : TFun C G) {I : C → Type} {H K : G} {A B : C}

/-- Direct sum of cuts. -/
def merge (p : Cut F H A) (q : Cut F K A) : Cut F (bip H K) A :=
  (tRight (F A)).prodSb p q

theorem merge_mono {p p' : Cut F H A} {q q' : Cut F K A} (hp : p ≤ p') (hq : q ≤ q') :
    merge F p q ≤ merge F p' q' :=
  (tRight _).prodSb_mono hp hq

variable (p p' : Cut F H A) (q q' : Cut F K A)

theorem merge_eq_sup :
    merge F p q = send F inl p ⊔ send F inr q :=
  (tRight _).prodSb_eq_sup ..

theorem back_inl_merge : back F inl (merge F p q) = p :=
  (tRight _).inl_pull_prodSb ..

theorem send_snd_merge : send F snd (merge F p q) = q :=
  (tRight _).snd_push_prodSb ..

theorem merge_inf :
    merge F (p ⊓ p') (q ⊓ q') = merge F p q ⊓ merge F p' q' :=
  (tRight _).prodSb_inf ..

theorem merge_sup :
    merge F (p ⊔ p') (q ⊔ q') = merge F p q ⊔ merge F p' q' :=
  (tRight _).prodSb_sup ..

theorem merge_top : merge F (⊤ : Cut F H A) (⊤ : Cut F K A) = ⊤ :=
  (tRight _).prodSb_top ..

theorem rk_merge : rk (merge F p q) = rk p + rk q :=
  (tRight _).len_prodSb (len G) ..

theorem map_merge (f : Mor A B) :
    (plates F _).map f (merge F p q) =
      merge F ((plates F _).map f p) ((plates F _).map f q) := by
  rw [merge_eq_sup, (plates F _).map_sup, merge_eq_sup, send_map, send_map]

theorem cyl_merge (B : C) :
    (ten F _).cyl B (merge F p q) =
      merge F ((ten F _).cyl B p) ((ten F _).cyl B q) := by
  rw [merge_eq_sup, TensorPP.cyl_sup, merge_eq_sup, send_cyl, send_cyl]

theorem lcyl_merge (B : C) :
    (ten F _).lcyl B (merge F p q) =
      merge F ((ten F _).lcyl B p) ((ten F _).lcyl B q) := by
  rw [TensorPP.lcyl, cyl_merge, map_merge]
  rfl

theorem rect_merge (x : Cut F H B) (y : Cut F K B) :
    (ten F _).rect (merge F p q) (merge F x y) =
      merge F ((ten F _).rect p x) ((ten F _).rect q y) := by
  simp only [TensorPP.rect, cyl_merge, lcyl_merge, merge_inf]

theorem merge_castIn (x : F.wireSys.pred A) :
    merge F (castIn F H x) (castIn F K x) = castIn F (bip H K) x := by
  apply le_antisymm
  · rw [merge_eq_sup, send_castIn, send_castIn]
    exact sup_le inf_le_left inf_le_left
  · change _ ≤ back F fst _ ⊓ back F snd _
    exact le_inf (Mor.push_le_iff.mp ((send_castIn ..).le.trans inf_le_left))
      (Mor.push_le_iff.mp ((send_castIn ..).le.trans inf_le_left))

variable (z : Cut F (bip H K) A)

theorem rk_split :
    rk z = rk (back F inl z) + rk (send F snd z) := by
  have ex := (tRight_exact (F A)) (bip.short_inl H K)
  rw [← rk_send F (bip.short_inl H K).monic, send_back]
  have eq : (inl ▷ₐ F A).range = back F (snd : Mor (bip H K) K) (A := A) ⊥ := by
    rw [back_bot]
    exact ex.exact.range
  rw [eq, add_comm, send_rank]

/-- Counting a mixed intersection by splits. -/
theorem rk_inf_merge_le :
    rk (z ⊓ merge F p q) ≤ rk (back F inl z ⊓ p) + rk (send F snd z ⊓ q) := by
  rw [rk_split]
  apply add_le_add <;> apply rk_mono <;> apply le_inf
  · exact back_mono _ _ inf_le_left
  · exact (back_mono _ _ inf_le_right).trans (back_inl_merge ..).le
  · exact send_mono _ _ inf_le_left
  · exact (send_mono _ _ inf_le_right).trans (send_snd_merge ..).le

/-- Similarly against a fresh wire. -/
theorem rk_rect_merge_le (z : Cut F (bip H K) B) :
    rk ((ten F _).rect z (merge F p q)) ≤
      rk ((ten F _).rect (back F inl z) p) + rk ((ten F _).rect (send F snd z) q) := by
  unfold TensorPP.rect
  rw [lcyl_merge, ← back_cyl, ← send_cyl]
  exact rk_inf_merge_le ..

variable {F p q} {r : Plan I} {s : Sheet F I H} {t : Sheet F I K}

theorem fits_merge (hp : Fits F r s p) (hq : Fits F r t q) :
    Fits F r (fun i => merge F (s i) (t i)) (merge F p q) := by
  intro B i
  rw [rect_merge, rk_merge, rk_merge, hp, hq, add_mul]

theorem Good.merge (hs : Good F r s) (ht : Good F r t) :
    Good F r (fun i => merge F (s i) (t i)) where
  top {A} := by rw [← merge_top]; exact fits_merge hs.top ht.top
  fits i := fits_merge (hs.fits i) (ht.fits i)
  flat z i := by
    rw [rk_split F z, add_mul]
    exact (rk_rect_merge_le ..).trans (add_le_add (hs.flat ..) (ht.flat ..))

/-- Combining two operations by merging. -/
theorem Advances.merge {L : G} {s : Sheet F I L}
    {f : ∀ {A}, Cut F L A → Cut F H A} {g : ∀ {A}, Cut F L A → Cut F K A}
    (hf : Advances F r s f) (hg : Advances F r s g) :
    Advances F r s (fun p => merge F (f p) (g p)) where
  sends u _ _ le := by rw [map_merge]; exact merge_mono _ (hf.sends u le) (hg.sends u le)
  cyl B x := by rw [cyl_merge, hf.cyl, hg.cyl]
  castIn x := by rw [hf.castIn, hg.castIn, merge_castIn]
  good := hf.good.merge hg.good
  fits hp := fits_merge (hf.fits hp) (hg.fits hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile
