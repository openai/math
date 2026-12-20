module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pad
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-! # Names for axes

The formula for the width line is manifestly equivariant with respect
to renaming its support. `pull_width_rename` phrases this strictly
for any morphism implementing the corresponding axis change; outside
the support it can do anything.

Additionally `pull_width_pad` handles restriction to fewer axes:
rather than losing selected axes of a width line by forgetting them,
restricting the line along the remaining axes (at zero in dropped ones)
implements taking the corresponding subwidth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG AG.Space CategoryTheory

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {ι κ : Type} {c : ι → Color} {d : κ → Color}
  {W : HMat ι} {s : Finset ι}

/-! ## Injection on support -/

private theorem pull_widthTerm_eq
    {u : E.powX A d ⟶ E.powX A c}
    {V : HMat κ} {i j : ι} {k l : κ} (hc : c i = d k) (hc' : c j = d l)
    (he : i = j ↔ k = l)
    (hx : u ≫ E.axis A c i = E.axisAt A (c i) d k)
    (hy : u ≫ E.axis A c j = E.axisAt A (c j) d l)
    (h : W i j = V k l) :
    (E.widthTerm I c W i j).pull u = E.widthTerm I d V k l := by
  rcases eq_or_ne i j with rfl|hn
  · obtain rfl := he.mp rfl
    rw [widthTerm_diag, widthTerm_diag, Line.pull_zsmul, h, axisLine,
        ← Line.pull_comp, hx, hc, axisAt_self, axisLine]
  rw [widthTerm_off _ _ _ _ hn, widthTerm_off _ _ _ _ (mt he.mpr hn), h,
      pull_cross, hx, hy, hc, hc', axisAt_self, axisAt_self]

theorem pull_width_rename {u : E.powX A d ⟶ E.powX A c} {f : ι → κ}
    (h : W.On s) (hf : Set.InjOn f s) (hc : ∀ i ∈ s, d (f i) = c i)
    (hu : ∀ i ∈ s, u ≫ E.axis A c i = E.axisAt A (c i) d (f i)) :
    (E.width I c W).pull u = E.width I d (W.ren f) := by
  classical
  rw [E.width_of_on I c h, E.width_of_on I d (h.ren f), Line.pull_sum, Finset.sum_image hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Line.pull_sum, Finset.sum_image hf]
  exact Finset.sum_congr rfl fun j hj => E.pull_widthTerm_eq I
    (hc i hi).symm (hc j hj).symm ⟨congrArg f, hf hi hj⟩
    (hu i hi) (hu j hj) (h.ren_apply hf hi hj).symm

variable (c d)

theorem pull_width_axes_on {f : ι → κ} (h : W.On s) (hf : Set.InjOn f s) :
    (E.width I (d ∘ f) W).pull (E.axes A d f) = E.width I d (W.ren f) :=
  E.pull_width_rename I h hf (fun _ _ => rfl) fun i _ => (E.axisAt_self A d (f i)).symm

theorem pull_width_axes {f : ι → κ} (W : HMat ι) (hf : Function.Injective f) :
    (E.width I (d ∘ f) W).pull (E.axes A d f) = E.width I d (W.ren f) := by
  obtain ⟨s,h⟩ := W.exists_on
  exact E.pull_width_axes_on I d h hf.injOn

theorem lin_axis_selectOn (f : ι → κ) {i} (hi : i ∈ s) :
    E.lin I c d (QMat.selectOn s f) ≫ E.axis A c i =
      E.axisAt A (c i) d (f i) := by
  classical
  apply lin_axis_proj
  · simp [QMat.selectOn_apply, hi]
  · intro j hj; simp [QMat.selectOn_apply, Ne.symm hj]

theorem pull_width_selectOn {f : ι → κ} (h : W.On s)
    (hf : Set.InjOn f s) (hc : ∀ i ∈ s, d (f i) = c i) :
    (E.width I c W).pull (E.lin I c d (QMat.selectOn s f)) =
      E.width I d (W.pull (QMat.selectOn s f)) := by
  rw [← h.ren_eq]
  exact E.pull_width_rename I h hf hc fun i hi => E.lin_axis_selectOn I c d f hi

theorem pull_width_select [Finite ι] {f : ι → κ} (W : HMat ι)
    (hf : Function.Injective f) (hc : ∀ i, d (f i) = c i) :
    (E.width I c W).pull (E.lin I c d (QMat.select f)) =
      E.width I d (W.pull (QMat.select f)) := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [← HMat.ren_eq_pull]
  exact E.pull_width_rename I h hf.injOn (fun i _ => hc i)
    fun i _ => E.lin_axis_select I c d f i

theorem width_restr_of_on (h : W.On s) :
    (E.width I (c ∘ ((↑) : s → ι)) (W.restr s)).pull (E.axes A c ((↑) : s → ι)) = E.width I c W := by
  rw [E.pull_width_axes I c _ Subtype.val_injective, h.ren_restr_subtype]

/-! ## Padding -/

theorem pull_width_pad [Finite κ] {f : κ → ι} (W : HMat ι) (hf : Function.Injective f) :
    (E.width I c W).pull (E.pad A c f) = E.width I (c ∘ f) (W.select f) := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨s,h⟩ := W.exists_on
  let r := Finset.univ.image f
  have hn (i) (hi : i ∉ r) : i ∉ Set.range f := by simpa [r, Set.mem_range] using hi
  rw [E.width_of_on I c (h.mono (Finset.subset_union_left (s₂ := r))), width_fintype]
  simp only [Line.pull_sum]
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := r))]
  swap
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ =>
      E.pull_widthTerm_of_zero I W (.inl (E.pad_axis_of_notMem A c (hn i hi)))
  dsimp only [r]
  rw [Finset.sum_image hf.injOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := Finset.univ.image f))]
  swap
  · exact fun j _ hj => E.pull_widthTerm_of_zero I W (.inr (E.pad_axis_of_notMem A c (hn j hj)))
  rw [Finset.sum_image hf.injOn]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hx (k : κ) : E.pad A c f ≫ E.axis A c (f k) = E.axisAt A (c (f k)) (c ∘ f) k :=
    (E.pad_axis A c hf k).trans (E.axisAt_self ..).symm
  exact E.pull_widthTerm_eq I rfl rfl hf.eq_iff (hx k) (hx l) (W.select_apply ..).symm

theorem pull_width_select_adj [Finite κ] {f : κ → ι} (W : HMat ι)
    (hf : Function.Injective f) (hc : ∀ j, c (f j) = d j) :
    (E.width I c W).pull (E.lin I c d (QMat.select f).adj) =
      E.width I d (W.pull (QMat.select f).adj) := by
  rw [← show c ∘ f = d from funext hc, E.lin_select_adj I c hf, HMat.pull_adj]
  exact E.pull_width_pad I c W hf

theorem pull_width_diagId (W : HMat ι) (s : Finset ι) :
    (E.width I c W).pull (E.lin I c c (QMat.diagId s)) =
      E.width I c (W.pull (QMat.diagId s)) := by
  rw [lin_diagId, Line.pull_comp, E.pull_width_pad I c W Subtype.val_injective,
      E.pull_width_axes I c _ Subtype.val_injective, HMat.ren_eq_pull]
  exact congrArg (E.width I c) (W.restr_pull_pick s)

/-! ## Support of sections -/

theorem width_pull_eq {Y : Space A} (h : W.On s)
    {x y : Y ⟶ E.powX A c}
    (he : ∀ i ∈ s, x ≫ E.axis A c i = y ≫ E.axis A c i) :
    (E.width I c W).pull x = (E.width I c W).pull y := by
  rw [← E.width_restr_of_on I c h, ← Line.pull_comp, ← Line.pull_comp]
  exact congrArg _ (axes_ext fun i : s => he i i.property)

variable [(E.powX A c).ProperConnected] {v : (E.powX A c).Fn}

theorem width_sect_apply (h : W.On s) (hv : v ∈ (E.width I c W).sects)
    {R} {x y : E.powX A c R} (he : ∀ i ∈ s, x i = y i) : v x = v y := by
  rw [← E.width_restr_of_on I c h] at hv
  exact E.axes_sect_apply c Subtype.val_injective hv fun i => he i i.property

theorem width_sect_comap (h : W.On s) (hv : v ∈ (E.width I c W).sects)
    {Y : Space A} {x y : Y ⟶ E.powX A c}
    (he : ∀ i ∈ s, x ≫ E.axis A c i = y ≫ E.axis A c i) :
    x.comap v = y.comap v :=
  Fn.ext _ _ fun z => E.width_sect_apply I c h hv fun i hi =>
    congrArg (fun u => Hom.app u z) (he i hi)

theorem width_sect_diagId (h : W.On s) (hv : v ∈ (E.width I c W).sects) :
    (E.lin I c c (QMat.diagId s)).comap v = v := by
  rw [← E.width_restr_of_on I c h] at hv
  rw [lin_diagId]
  exact E.axes_sect c Subtype.val_injective hv

end OAI.NumberTheory.BSD.RADCOM.Curve
