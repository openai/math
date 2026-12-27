module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Carton


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

namespace Carton

variable {p : ℕ} {I J : Type} {U V X Z : C}
variable (B : Carton p I U)

variable {w : I → ℤ} {s : Set I}

/-- Bounded window. On such a window one recovers the original product
up to isogeny even with full weights. -/
def Safe (s : Set I) : Prop := ∃ d, ∀ i ∈ s, B.cap i ≤ d

lemma scaled_piece_le (w : I → ℤ) {d : ℤ} (bd : ∀ i ∈ s, w i ≤ d) :
    scale p d (B.piece w s) ≤ (B.rest s).push B.lay := by
  rw [scale_piece, rest_lay]
  exact B.piece_mono le_rfl (fun i hi => sub_nonpos.mpr (bd i hi))

lemma send_piece {g : B.Y ⟶ X} (hx : IsIso (p • 𝟙 X))
    {d : ℤ} (bd : ∀ i ∈ s, w i ≤ d) {T : Subobject X}
    (h : MapsTo (B.lay ≫ g) (B.rest s) T) :
    MapsTo g (B.piece w s) (scale p (-d) T) := by
  rw [MapsTo, ← scale_gc hx d, scale_push B.epiY (show TF p X from inferInstanceAs (Mono _))]
  exact (MapsTo.comp_push.mp h).mono_left (B.scaled_piece_le w bd)

lemma mask_image (s) : imageSubobject (B.mask s) ≤ B.span s := by
  simpa [MapsTo, push_top] using B.mask_span s Set.univ

/-- Lemma for bounded truncations. -/
lemma nib (hx : IsIso (p • 𝟙 X)) (f : U ⟶ X) (hs : B.Safe s) :
    ∃ g, B.lay ≫ g = B.blade s ≫ f ∧ MapsTo g (B.span sᶜ) ⊥ := by
  obtain ⟨n, bd⟩ : ∃ n : ℕ, ∀ i ∈ s, B.cap i ≤ n := by
    obtain ⟨d, h⟩ := hs
    exact ⟨d.toNat, fun i hi => (h i hi).trans (by omega)⟩
  let d : ℤ := n
  have h : imageSubobject ((B.zip ≫ B.mask s) ≫ pn B.invp d) ≤ imageSubobject B.lay := by
    rw [image_pn, image_comp, range_zip]
    apply (scale_mono p d (B.mask_shelf_piece s B.cap)).trans
    apply (B.scaled_piece_le _ bd).trans
    rw [rest_lay, range_lay]
    exact B.piece_le_shelf ..
  obtain ⟨a, ha⟩ := from_image h
  obtain ⟨b, hb⟩ := from_image (show imageSubobject B.lay ≤ imageSubobject B.zip by
    rw [range_lay, range_zip]; exact B.shelf_mono B.nonneg)
  let g := B.hull.desc ((Frac.isLocal_some_iff ..).mpr hx) (a ≫ f ≫ pn hx (-d))
  refine ⟨B.mask s ≫ g, ?_, ?_⟩
  · have he : (B.blade s ≫ b) ≫ a = p ^ n • B.blade s := by
      rw [← cancel_mono B.lay, assoc, ha, assoc, assoc, ← assoc b, hb, ← assoc,
        ← B.lay_mask, assoc, ← assoc (B.mask s), B.mask_fixed (B.mask_image s), ← assoc,
        B.lay_mask, pn_nat, comp_nsmul, comp_id, nsmul_comp]
    rw [← assoc, B.lay_mask, ← hb, ← assoc (B.blade s), assoc]
    dsimp only [g]
    rw [Frac.Hull.comp_desc, ← assoc, he, nsmul_comp, ← assoc, ← cancel_mono (pn hx d)]
    rw [nsmul_comp, assoc, pn_neg_pn, comp_id, pn_nat, comp_nsmul, comp_id]
  · apply (B.mask_span ..).comp
    simpa using MapsTo.bot g ⊥

/-- Uniqueness taking advantage of bounded windows. -/
lemma tail_ext (hx : IsIso (p • 𝟙 X)) {f g : B.Y ⟶ X} (h : B.lay ≫ f = B.lay ≫ g)
    {α : Type*} (T : α → Subobject X) (sep : ⨅ a, T a = ⊥)
    (ht : ∀ a, ∃ s, B.Safe s ∧ MapsTo (f - g) (B.piece B.cap sᶜ) (T a)) :
    f = g := by
  apply B.hull.ext ((Frac.isLocal_some_iff ..).mpr hx)
  rw [← sub_eq_zero, ← comp_sub, ← image_eq_bot_iff, image_comp, range_zip,
    ← le_bot_iff, ← sep]
  refine le_iInf fun a => ?_
  obtain ⟨s, ⟨d, hd⟩, H⟩ := ht a
  rw [B.shelf_split B.cap s, push_sup]
  refine sup_le ?_ H
  have q := B.send_piece hx hd (g := f - g) (T := ⊥) (by rw [comp_sub, h, sub_self]; exact MapsTo.zero ..)
  rw [show scale p (-d) (⊥ : Subobject X) = ⊥ from map_bot (scaleOrderIso hx _)] at q
  exact q.mono_right bot_le

variable (C' : Carton p J V)

/-- Stencil: P j contains all possible inputs for output j, even on
the full product (before weighting). -/
def Stencil (P : J → Set I) (f : U ⟶ V) : Prop :=
  ∀ j, MapsTo (f ≫ C'.π j) (B.rest (P j)ᶜ) ⊥

/-- Extension with stencil support. -/
structure Stamped (P : J → Set I) (f : U ⟶ V) (F : B.Y ⟶ C'.Y) : Prop where
  agree : B.lay ≫ F = f ≫ C'.lay
  vanish (j) : MapsTo (F ≫ C'.ρ j) (B.span (P j)ᶜ) ⊥

variable {B C'} {P : J → Set I} {f : U ⟶ V} {F : B.Y ⟶ C'.Y}

lemma row_cost {j : J} {g : B.Y ⟶ C'.Q j}
    (h : B.lay ≫ g = f ≫ C'.π j ≫ C'.up j) {m : Set I}
    (k : MapsTo g (B.span mᶜ) ⊥)
    {u : ℤ} (cost : ∀ i ∈ s, i ∈ m → w i ≤ u) :
    MapsTo g (B.piece w s) (C'.parcel j u) := by
  rw [show s = s ∩ m ∪ (s ∩ mᶜ) by grind, piece_union, MapsTo, push_sup]
  refine sup_le ?_ (k.mono ((B.piece_le_span ..).trans (B.span_mono Set.inter_subset_right)) bot_le)
  rw [parcel_eq]
  refine B.send_piece (C'.invq j) (fun i h => cost i h.1 h.2) ?_
  rw [h, ← assoc]
  exact (MapsTo.top ..).comp (by simp [MapsTo, push_top])

lemma Stamped.support (h : B.Stamped C' P f F) {t : Set J}
    (rule : ∀ j, ∀ i ∈ s, i ∈ P j → j ∈ t) :
    MapsTo F (B.span s) (C'.span t) :=
  C'.le_span.mpr fun j hj => by
    rw [← push_comp]
    exact (h.vanish j).mono_left (B.span_mono (fun i hi h => hj (rule j i hi h)))

lemma Stamped.cost (h : B.Stamped C' P f F) {u : J → ℤ}
    (rule : ∀ j, ∀ i ∈ s, i ∈ P j → w i ≤ u j) :
    MapsTo F (B.piece w s) (C'.shelf u) :=
  C'.le_shelf.mpr fun j => by
    rw [← push_comp]
    exact row_cost (f := f) (by rw [← assoc, h.agree, assoc, lay_ρ]) (h.vanish j) (rule j)

lemma Stamped.gain (h : B.Stamped C' P f F) {u : J → ℤ} {d : ℤ} {t : Set J}
    (support : ∀ j, ∀ i ∈ s, i ∈ P j → j ∈ t)
    (gain : ∀ j, ∀ i ∈ s, i ∈ P j → w i ≤ u j - d) :
    MapsTo F (B.piece w s) (scale p d (C'.piece u t)) := by
  rw [scale_piece]
  exact le_inf (h.cost gain) ((h.support support).mono_left (B.piece_le_span ..))

lemma Stencil.extend (h : B.Stencil C' P f) {d : ℤ}
    (cost : ∀ j, ∀ i ∈ P j, B.cap i ≤ C'.cap j + d) :
    ∃ F, B.Stamped C' P f F := by
  choose g agree van using fun j =>
    B.nib (C'.invq j) (f ≫ C'.π j ≫ C'.up j) ⟨_, cost j⟩
  have line j : B.lay ≫ g j = f ≫ C'.π j ≫ C'.up j := by
    have z : B.blade (P j)ᶜ ≫ f ≫ C'.π j = 0 := by
      rw [← image_eq_bot_iff, image_comp, range_blade]
      exact le_bot_iff.mp (h j)
    have e := reassoc_of% B.blade_add_compl (P j)
    specialize e (f ≫ C'.π j)
    rw [add_comp, z, add_zero] at e
    rw [agree, ← assoc f, ← assoc, e]
  have glued : ∃ y, ∀ j, y ≫ C'.ρ j = B.zip ≫ g j := by
    apply C'.realize (w := fun j => C'.cap j + d) ⟨d, fun _ => le_rfl⟩
    intro j
    rw [image_comp, range_zip, ← piece_univ]
    exact row_cost (line j) (van j) fun i _ => cost j i
  obtain ⟨y, hy⟩ := glued
  let F := B.hull.desc C'.loc y
  have row j : F ≫ C'.ρ j = g j := by
    apply B.hull.ext (Frac.isLocal_obj _ _)
    rw [← assoc, B.hull.comp_desc, hy]
  exact ⟨F, C'.ρ_ext fun j => by rw [assoc, assoc, row, line, lay_ρ],
    fun j => by rw [row]; exact van j⟩

end Carton

section
variable {p : ℕ} {X Y : C} {T : Subobject Y}

lemma all_iff {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y : C} {T : Subobject Y} {f : X ⟶ Y} :
    MapsTo f ⊤ T ↔ imageSubobject f ≤ T := by rw [MapsTo, push_top]

lemma scale_arrow (n : ℕ) (f : X ⟶ (T : C)) :
    MapsTo (f ≫ T.arrow) ⊤ (scale p n T) ↔ f ≫ Adic.mk (p ^ n) _ = 0 := by
  have h := scale_nat_push p n T.arrow ⊤
  rw [push_top, imageSubobject_mono, mk_arrow] at h
  rw [all_iff, image_comp, push_le_iff_le_pull, h, pull_push_of_mono,
    scale_nat_top, image_le_kernel_iff]

lemma meet_pow_bot (sep : Separated p (T : C)) :
    ⨅ n : ℕ, scale p n T = ⊥ := by
  let S := ⨅ n : ℕ, scale p n T
  have e : S ≤ T := (iInf_le _ 0).trans (by simp)
  have z : ofLE S T e = 0 := by
    apply sep.hom_ext
    intro n
    rw [zero_comp, ← scale_arrow, ofLE_arrow, all_iff, imageSubobject_mono, mk_arrow]
    exact iInf_le _ n
  apply le_bot_iff.mp
  exact le_of_comm 0 (by rw [zero_comp, ← ofLE_arrow e, z, zero_comp])

lemma meet_bot (sep : Separated p (T : C)) {α : Type*} {g : α → ℤ}
    (cof : ∀ n : ℤ, ∃ i, n ≤ g i) :
    ⨅ i, scale p (g i) T = ⊥ := by
  rw [← le_bot_iff, ← meet_pow_bot sep]
  exact le_iInf fun n => iInf_le_of_le _ (scale_anti _ (cof n).choose_spec _)

lemma converge (cp : Adic.Complete p (T : C)) {g : ℕ → ℤ}
    (mg : Monotone g) (cof : ∀ n : ℤ, ∃ i, n ≤ g i)
    (f : ℕ → (X ⟶ Y))
    (step : ∀ i, MapsTo (f (i + 1) - f i) ⊤ (scale p (g i) T)) :
    ∃ y, ∀ i, MapsTo (y - f i) ⊤ (scale p (g i) T) := by
  have cmp (n) {i j} (hi : n ≤ g i) (hj : n ≤ g j) :
      MapsTo (f j - f i) ⊤ (scale p n T) := by
    wlog h : i ≤ j generalizing i j
    · rw [← neg_sub]
      exact (this hj hi (le_of_not_ge h)).neg
    clear hj
    induction j, h using Nat.le_induction with
    | base => rw [sub_self]; exact MapsTo.zero ..
    | succ j h ih =>
      rw [← sub_add_sub_cancel _ (f j)]
      exact ((step j).mono_right (scale_anti p (hi.trans (mg h)) _)).add ih
  choose k hk using fun n : ℕ => cof n
  have lands n : imageSubobject (f (k n) - f (k 0)) ≤ imageSubobject T.arrow := by
    rw [imageSubobject_mono T.arrow, mk_arrow, ← all_iff]
    simpa using cmp _ (hk 0) ((by omega : (0 : ℕ) ≤ (n : ℤ)).trans (hk n))
  choose a ha using fun n => from_image (lands n)
  have success (b : X ⟶ (T : C)) (hb : ∀ n, b ≫ Adic.mk (p ^ n) _ = a n ≫ Adic.mk (p ^ n) _) :
      ∀ i, MapsTo ((b ≫ T.arrow) + f (k 0) - f i) ⊤ (scale p (g i) T) := by
    intro i
    let n := (g i).toNat
    have hn : g i ≤ n := Int.self_le_toNat _
    have h : MapsTo ((b - a n) ≫ T.arrow) ⊤ (scale p n T) := by
      rw [scale_arrow, sub_comp, hb, sub_self]
    rw [sub_comp, ha, sub_sub_eq_add_sub] at h
    rw [← sub_add_sub_cancel _ (f (k n))]
    exact (h.mono_right (scale_anti _ hn _)).add (cmp _ le_rfl (hn.trans (hk n)))
  refine ⟨_, success (cp.lift _ ?_) (cp.lift_mk (fun n => a n ≫ Adic.mk (p ^ n) _) _)⟩
  intro n m h
  have hi : MapsTo ((a m - a n) ≫ T.arrow) ⊤ (scale p n T) := by
    rw [sub_comp, ha, ha, sub_sub_sub_cancel_right]
    exact cmp _ (hk n) ((Int.ofNat_le.mpr h).trans (hk m))
  rw [scale_arrow, sub_comp, sub_eq_zero] at hi
  simpa using hi

end

namespace Carton

variable {p : ℕ} {I J : Type} {U V X Z : C}
variable (B : Carton p I U)

def attic (n : ℕ) : Set I := {i | (n : ℤ) ≤ B.cap i}

lemma attic_safe {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U : C} (B : Carton p I U) (n) : B.Safe (B.attic n)ᶜ :=
  ⟨n, fun _ h => le_of_not_ge h⟩

lemma rest_difference (s t : Set I) (h : s ⊆ t) :
    MapsTo (B.blade t - B.blade s) ⊤ (B.rest sᶜ) := by
  rw [all_iff, image_le_rest]
  intro i hi
  have : i ∈ s := by simpa using hi
  rw [sub_comp, B.blade_in (h this), B.blade_in this, sub_self]

/-- Extension with tail valuation gain. The hypothesis includes
decay on products, not just columns. -/
lemma prolong (hx : IsIso (p • 𝟙 X)) (T : Subobject X) (cp : Adic.Complete p (T : C))
    (g : ℕ → ℤ) (mg : Monotone g) (cof : ∀ n : ℤ, ∃ i, n ≤ g i) (f : U ⟶ X)
    (decay : ∀ n, MapsTo f (B.rest (B.attic n)) (scale p (n + g n) T)) :
    ∃ F, B.lay ≫ F = f ∧
      ∀ n, MapsTo F (B.piece B.cap (B.attic n)) (scale p (g n) T) := by
  choose v agree van using fun n => B.nib hx f (B.attic_safe n)
  simp only [compl_compl] at van
  have diff n : MapsTo (v (n + 1) - v n) (B.shelf B.cap) (scale p (g n) T) := by
    have h : B.attic (n + 1) ⊆ B.attic n :=
      fun i hi => le_trans (by simp : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)) hi
    rw [B.shelf_split B.cap (B.attic (n + 1)), MapsTo, push_sup]
    apply sup_le
    · exact ((van (n + 1)).sub ((van n).mono_left (B.span_mono h))).mono (B.piece_le_span ..) bot_le
    have lip : MapsTo (B.lay ≫ (v (n + 1) - v n)) ⊤ (scale p (n + g n) T) := by
      rw [comp_sub, agree, agree, ← sub_comp]
      have e := B.rest_difference _ _ (Set.compl_subset_compl.mpr h)
      rw [compl_compl] at e
      exact e.comp (decay n)
    have bd : ∀ i ∈ (B.attic (n + 1))ᶜ, B.cap i ≤ n := by
      intro i hi
      change ¬ ((n + 1 : ℕ) : ℤ) ≤ B.cap i at hi
      omega
    simpa only [MapsTo, scale_scale hx, neg_add_cancel_left]
      using B.send_piece hx bd (lip.mono_left le_top)
  obtain ⟨a, ha⟩ := converge cp mg cof (fun n => B.zip ≫ v n) fun n => by
    rw [← comp_sub, MapsTo.comp_push, push_top, range_zip]
    exact diff n
  let F := B.hull.desc ((Frac.isLocal_some_iff ..).mpr hx) a
  have err n : MapsTo (F - v n) (B.shelf B.cap) (scale p (g n) T) := by
    rw [← range_zip, ← push_top, ← MapsTo.comp_push, comp_sub, show B.zip ≫ F = a from B.hull.comp_desc ..]
    exact ha n
  refine ⟨F, ?_, ?_⟩
  · rw [← sub_eq_zero, ← image_eq_bot_iff, ← le_bot_iff, ← meet_bot cp.separated cof]
    refine le_iInf fun n => ?_
    rw [← all_iff, ← sub_add_sub_cancel _ (B.lay ≫ v n)]
    apply MapsTo.add
    · rw [← comp_sub, MapsTo.comp_push, push_top, range_lay]
      exact (err n).mono_left (B.shelf_mono B.nonneg)
    · have split := reassoc_of% B.blade_add_compl (B.attic n)
      specialize split f
      rw [add_comp] at split
      rw [agree, ← neg_sub, sub_eq_iff_eq_add.mpr split.symm]
      apply MapsTo.neg
      rw [MapsTo.comp_push, push_top, range_blade]
      exact (decay n).mono_right (scale_anti p (by omega) _)
  · intro n
    rw [← sub_add_cancel F (v n)]
    exact ((err n).mono_left (B.piece_le_shelf ..)).add ((van n).mono (B.piece_le_span ..) bot_le)

end Carton
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
