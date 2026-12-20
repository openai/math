module

public import OAI.NumberTheory.BSD.C03.Form.Lat

/-!
# The interval of lattices and cuts of the reduction

For duration `t`, `embed` identifies subobjects of `R t B` with lattices
between the base shifted by `-max t 0` and the base. We give:

* `v.embed t B`: embedding from subobjects of the reduction.
* `v.cut t B`: inverse to `embed`, clipped on input.
* `v.region t B`: the order isomorphism.
* `v.len_embed`: valuation of an embedded subobject.
* `v.integral_embed_iff`: criterion for integrality after modification.
* Compatibility with subdivision (suffix projection).
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace)

@[expose] public section

section

variable (t : ℝ) (B : A.Bundle)

/-- The transition's image is the observed form of a shift. -/
theorem observe_shift_neg_max :
    B.observe (v.shift (-max t 0) B.form) = v.ideal t B.obj := by
  let p := neg_nonpos.mpr (le_max_right t 0)
  let f : v.tw (-max t 0) B ⟶ᵦ B := ⟨v.enter p B.obj, B.fiber.id, v.gen_enter p B⟩
  have e := f.observe_eq_range (.refl _) rfl
  rw [Form.transport_refl, form_tw] at e
  exact e

private theorem low_le : v.shift (-max t 0) B.form ≤ B.form :=
  v.shift_le (neg_nonpos.mpr (le_max_right _ _)) _

private theorem low_observe_le (X : (v.R t B).Cut) :
    B.observe (v.shift (-max t 0) B.form) ≤ (v.proj t B.obj).comap X := by
  rw [observe_shift_neg_max, ← ker_proj]
  exact Hom.comap_mono _ bot_le

private theorem full_proj_comap (X : (v.R t B).Cut) :
    B.generic ((v.proj t B.obj).comap X) = ⊤ :=
  B.generic_eq_top_mono (B.generic_observe (v.low_le t B)) (v.low_observe_le t B X)

private theorem low_le_reflect (X : (v.R t B).Cut) :
    v.shift (-max t 0) B.form ≤ B.reflect _ (v.full_proj_comap t B X) := by
  rw [← Bundle.observe_le_observe (v.low_le t B) (B.reflect_le ..), Bundle.observe_reflect]
  exact v.low_observe_le t B X

end

end

/-- Embed the subobject lattice of the reduction into the lattices. -/
public def embed (t : ℝ) (B : A.Bundle) (X : (v.R t B).Cut) : v.Lat B where
  form := B.reflect _ (v.full_proj_comap t B X)
  near := ⟨_, 0, v.low_le_reflect t B X, by rw [v.shift_zero]; exact B.reflect_le ..⟩

/-- Local cut of a lattice after clipping to the interval of duration `t`. -/
public def cut (t : ℝ) (B : A.Bundle) (L : v.Lat B) : (v.R t B).Cut :=
  (v.proj t B.obj).map (B.observe (L ⊓ 0).form)

@[expose] public section

section

variable (t : ℝ) (B : A.Bundle)

@[simp] theorem embed_nonpos (X : (v.R t B).Cut) : v.embed t B X ≤ 0 :=
  B.reflect_le ..

theorem anchor_le_embed (X : (v.R t B).Cut) : anchor (-max t 0) ≤ v.embed t B X :=
  v.low_le_reflect t B X

@[simp] theorem observe_embed (X : (v.R t B).Cut) :
    B.observe (v.embed t B X).form = (v.proj t B.obj).comap X :=
  B.observe_reflect ..

@[simp] theorem cut_embed (X : (v.R t B).Cut) : v.cut t B (v.embed t B X) = X := by
  rw [cut, inf_eq_left.mpr (v.embed_nonpos t B X), observe_embed,
      Hom.map_comap_of_surjective (v.proj_surjective t B.obj)]

theorem embed_cut (L : v.Lat B) :
    v.embed t B (v.cut t B L) = (L ⊓ 0) ⊔ anchor (-max t 0) := by
  have hL : (L ⊓ 0).form ≤ B.form := (show L ⊓ 0 ≤ 0 from inf_le_right)
  have he : (v.embed t B (v.cut t B L)).form ≤ B.form := v.embed_nonpos ..
  have ha : (anchor (-max t 0) : v.Lat B).form ≤ B.form := v.low_le ..
  apply Lat.ext
  rw [Lat.form_sup, ← Bundle.observe_inj he (Form.join_le hL ha),
      observe_embed, Bundle.observe_join hL ha, Lat.form_anchor, observe_shift_neg_max,
      cut, Hom.comap_map, ker_proj, sup_comm]

theorem embed_cut_of_bounds (L : v.Lat B) (hl : anchor (-max t 0) ≤ L) (hu : L ≤ 0) :
    v.embed t B (v.cut t B L) = L := by
  rw [embed_cut, inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem cut_eq (L : v.Lat B) :
    v.cut t B L = (v.proj t B.obj).map (B.observe (L ⊓ 0).form) :=
  by rw [cut]

theorem cut_eq_of_nonpos {L : v.Lat B} (h : L ≤ 0) :
    v.cut t B L = (v.proj t B.obj).map (B.observe L.form) := by
  rw [cut_eq, inf_eq_left.mpr h]

theorem cut_mono : Monotone (v.cut t B) := by
  intro L M h
  rw [cut_eq, cut_eq]
  apply Hom.map_mono
  rw [Bundle.observe_le_observe
    (show (L ⊓ 0).form ≤ B.form from (show L ⊓ 0 ≤ 0 from inf_le_right))
    (show (M ⊓ 0).form ≤ B.form from (show M ⊓ 0 ≤ 0 from inf_le_right)), Lat.form_le]
  exact inf_le_inf_right _ h

theorem embed_mono : Monotone (v.embed t B) := by
  intro X Y h
  exact (Bundle.reflect_le_reflect _ _).mpr ((v.proj t B.obj).comap_mono h)

@[simp] theorem embed_le_embed {X Y : (v.R t B).Cut} :
    v.embed t B X ≤ v.embed t B Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => v.embed_mono t B h⟩
  simpa only [cut_embed] using v.cut_mono t B h

theorem embed_injective : Function.Injective (v.embed t B) :=
  (show Function.LeftInverse _ _ from v.cut_embed t B).injective

@[simp] theorem embed_inj {X Y : (v.R t B).Cut} :
    v.embed t B X = v.embed t B Y ↔ X = Y :=
  (v.embed_injective t B).eq_iff

/-- Order isomorphism between cuts of the reduction and lattices in the interval. -/
def region :
    (v.R t B).Cut ≃o Set.Icc (anchor (-max t 0)) (0 : v.Lat B) where
  toFun X := ⟨v.embed t B X, v.anchor_le_embed t B X, v.embed_nonpos t B X⟩
  invFun L := v.cut t B L
  left_inv := v.cut_embed t B
  right_inv L := Subtype.ext (v.embed_cut_of_bounds t B _ L.2.1 L.2.2)
  map_rel_iff' := v.embed_le_embed t B

@[simp] theorem region_apply (X : (v.R t B).Cut) :
    (v.region t B X : v.Lat B) = v.embed t B X := rfl

@[simp] theorem region_symm_apply (L : Set.Icc (anchor (-max t 0)) (0 : v.Lat B)) :
    (v.region t B).symm L = v.cut t B L := rfl

@[simp] theorem embed_inf (X Y : (v.R t B).Cut) :
    v.embed t B (X ⊓ Y) = v.embed t B X ⊓ v.embed t B Y :=
  congrArg Subtype.val ((v.region t B).map_inf X Y)

@[simp] theorem embed_sup (X Y : (v.R t B).Cut) :
    v.embed t B (X ⊔ Y) = v.embed t B X ⊔ v.embed t B Y :=
  congrArg Subtype.val ((v.region t B).map_sup X Y)

theorem cut_le_iff (L : v.Lat B) (X : (v.R t B).Cut) :
    v.cut t B L ≤ X ↔ L ⊓ 0 ≤ v.embed t B X := by
  rw [← v.embed_le_embed, embed_cut, sup_le_iff, and_iff_left (v.anchor_le_embed ..)]

theorem le_embed_iff (L : v.Lat B) (X : (v.R t B).Cut) :
    L ≤ v.embed t B X ↔ L ≤ 0 ∧ v.cut t B L ≤ X := by
  rw [cut_le_iff]
  refine ⟨fun h => ⟨h.trans (v.embed_nonpos ..), inf_le_left.trans h⟩, ?_⟩
  rintro ⟨h,g⟩
  rwa [inf_eq_left.mpr h] at g

theorem embed_le_iff (X : (v.R t B).Cut) (L : v.Lat B) :
    v.embed t B X ≤ L ↔ anchor (-max t 0) ≤ L ∧ X ≤ v.cut t B L := by
  rw [← v.embed_le_embed (X := X), embed_cut]
  constructor
  · exact fun h => ⟨(v.anchor_le_embed ..).trans h,
      (le_inf h (v.embed_nonpos ..)).trans le_sup_left⟩
  · exact fun ⟨h,g⟩ => g.trans (sup_le inf_le_left h)

@[simp] theorem embed_top : v.embed t B ⊤ = 0 :=
  le_antisymm (v.embed_nonpos ..) ((v.le_embed_iff ..).mpr ⟨le_rfl,le_top⟩)

@[simp] theorem embed_bot : v.embed t B ⊥ = anchor (-max t 0) :=
  le_antisymm ((v.embed_le_iff ..).mpr ⟨le_rfl,bot_le⟩) (v.anchor_le_embed ..)

theorem mass_embed (X : (v.R t B).Cut) :
    (v.embed t B X).form.mass = B.mass + (A.dlen X - v.n * max t 0 * B.rank) := by
  have h : (v.embed t B X).form ≤ B.form := v.embed_nonpos ..
  rw [← B.dlen_observe h, observe_embed, A.dlen_comap_of_surjective (v.proj_surjective t B.obj),
      ker_proj, ← observe_shift_neg_max, B.dlen_observe (v.low_le ..),
      v.mass_shift, Bundle.form_mass]
  unfold Bundle.rank
  ring

theorem len_embed (X : (v.R t B).Cut) :
    len (v.embed t B X) = A.dlen X / v.n - max t 0 * B.rank := by
  rw [Lat.len_def, mass_embed]
  have := v.n_ne_zero
  field_simp
  ring

theorem d1_embed (X Y : (v.R t B).Cut) :
    d1 (v.embed t B X) (v.embed t B Y) = A.ddist X Y / v.n := by
  unfold d1 gap ddist
  rw [← embed_inf, ← embed_inf, inf_comm Y, len_embed, len_embed, len_embed]
  rw [show A.dlen (X ⊔ Y) = A.dlen X + A.dlen Y - A.dlen (X ⊓ Y) from
    eq_sub_of_add_eq (A.dlen_mod _ _)]
  ring

end

section

variable (t : ℝ) {B D : A.Bundle}

/-- After modification by lattices in a reduction interval, an integral
map remains integral precisely when its reduction carries the source cut into
the target cut. -/
theorem integral_embed_iff (f : B ⟶ᵦ D) (X : (v.R t B).Cut) (Y : (v.R t D).Cut) :
    (v.embed t B X).Integral (v.embed t D Y) f.fiber ↔
      ((v.red t).map f.obj).map X ≤ Y := by
  have hX : (v.embed t B X).form ≤ B.form := v.embed_nonpos ..
  have hY : (v.embed t D Y).form ≤ D.form := v.embed_nonpos ..
  rw [Lat.Integral, f.integral_observe_iff hX hY, observe_embed, observe_embed,
      ← Hom.gc, ← Hom.comp_map, ← red_map_comp_proj, Hom.comp_map,
      Hom.map_comap_of_surjective (v.proj_surjective t B.obj)]

/-- If `f` is integral before and after modification, its reduction at
every duration carries source cut into target cut, even after clipping. -/
theorem map_cut_le (f : B ⟶ᵦ D) {L : v.Lat B} {M : v.Lat D}
    (h : L.Integral M f.fiber) :
    ((v.red t).map f.obj).map (v.cut t B L) ≤ v.cut t D M := by
  have h₀ : (0 : v.Lat B).Integral (0 : v.Lat D) f.fiber := f.formIntegral
  rw [← integral_embed_iff, embed_cut, embed_cut, Lat.sup_integral_iff]
  have h₁ : (L ⊓ 0).Integral (M ⊓ 0) f.fiber := by
    rw [Lat.integral_inf_iff]
    exact ⟨h.mono inf_le_left le_rfl,
      h₀.mono inf_le_right le_rfl⟩
  have h₂ : (anchor (-max t 0) : v.Lat B).Integral (anchor (-max t 0) : v.Lat D) f.fiber :=
    (Lat.integral_shift_shift _ _ _ _).mpr h₀
  exact ⟨h₁.mono le_rfl le_sup_left,
    h₂.mono le_rfl le_sup_right⟩

end

section

variable {s t : ℝ} (h : s ≤ t) (B : A.Bundle)

/-- The cuts of a lattice are compatible with shortening. -/
@[simp] theorem shorter_map_cut (L : v.Lat B) :
    (v.shorter h B.obj).map (v.cut t B L) = v.cut s B L := by
  rw [cut_eq, cut_eq, ← Hom.comp_map]
  rfl

theorem embed_shorter_map (X : (v.R t B).Cut) :
    v.embed s B ((v.shorter h B.obj).map X) = v.embed t B X ⊔ anchor (-max s 0) := by
  conv => lhs; rw [← v.cut_embed t B X]
  rw [shorter_map_cut, embed_cut, inf_eq_left.mpr (v.embed_nonpos ..)]

theorem embed_shorter_comap (X : (v.R s B).Cut) :
    v.embed t B ((v.shorter h B.obj).comap X) = v.embed s B X := by
  let L := v.embed t B ((v.shorter h B.obj).comap X)
  let M := v.embed s B X
  have hL : L.form ≤ B.form := v.embed_nonpos ..
  have hM : M.form ≤ B.form := v.embed_nonpos ..
  apply Lat.ext
  apply (Bundle.observe_inj hL hM).mp
  unfold L M
  rw [observe_embed, observe_embed]
  rfl

end

end
end OAI.NumberTheory.BSD.AC.BarePlace
