module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Axes

/-!
Frame compatibility: spectators, commutation, filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Length.Complete C] {G : Grid (End X)}

variable [Fintype I] [Fintype J] (F : G.Frame I)

lemma Grid.Frame.geo_c : F.geo.c = fun i => G.size (F.kind i) := rfl

lemma Grid.Frame.commutes_proj (z : End X) (m)
    (h : ∀ i a, Commute z ((F.track i).high (m i) a)) (s) :
    Commute z (F.geo.proj m s) :=
  (F.geo.soft m).commutes (by
    intro i a
    rw [Geometry.glass_apply, F.proj_ax]
    apply h) s

lemma Grid.Frame.commutes_proj_of_reg (z : End X)
    (h : ∀ y ∈ G.reg F.axes, Commute z y) (m s) : Commute z (F.geo.proj m s) :=
  F.commutes_proj z m (fun i _ => h _ (F.reg_axis_le i (F.track_mem ..))) s

lemma Grid.Frame.cut_ax (i a) :
    F.geo.cut (BSD.P3.Radial.high (ax i) a) = diagonal (fun m => (F.track i).high (m i) a) := by
  rw [Geometry.cut_eq]
  exact congrArg diagonal (funext (fun m => F.proj_ax m i a))

lemma Grid.Frame.supported_cut_ax (i a) :
    F.Supported (F.geo.cut (BSD.P3.Radial.high (ax i) a)) := by
  rw [F.cut_ax, F.supported_iff]
  exact LM.entries_diagonal (fun _ => F.reg_axis_le i (F.track_mem ..))

lemma Grid.Frame.strip_eq (i a b) :
    F.strip i a b = F.geo.cut (slab (ax i) a b) := by
  rw [Frame.strip, Geometry.cut_eq]
  apply congrArg diagonal
  funext m
  rw [slab, sdiff_eq, Geometry.proj_inf, Geometry.proj_compl,
    F.proj_ax, F.proj_ax, Rail.part_eq]

lemma Grid.Frame.along_c (e : J ↪ I) :
    (F.along e).geo.c = F.geo.c ∘ e := rfl

lemma Grid.Frame.proj_pull (e : J ↪ I) (m : Cell I) (s : Zone J) :
    F.geo.proj m (s.pull (restrict e)) = (F.along e).geo.proj (m ∘ e) s := by
  have h : (F.geo.glass m).pull (restrict e) = (F.along e).geo.glass (m ∘ e) := by
    apply Glass.eq_of_ax ((F.along e).geo.soft _)
    intro j a
    rw [Glass.pull_apply, Geometry.glass_apply, Comb.pull_high, ax_comp_restrict,
      Geometry.glass_apply, F.proj_ax, Frame.proj_ax]
    rfl
  exact congrArg (fun P => P.cut s) h

lemma Grid.Frame.onAxes_cut (e : J ↪ I) (s : Zone J) :
    onAxes e ((F.along e).geo.cut s) = F.geo.cut (s.pull (restrict e)) := by
  rw [Geometry.cut_eq, Geometry.cut_eq, LM.onAxes_diagonal]
  exact congrArg diagonal (funext (fun m => (F.proj_pull e m s).symm))

/-- Frame-cut compatibility criterion with another geometry on the same cells,
allowing exponent change (for instance a rescaling). -/
lemma Grid.Frame.cut_of_pull (D : Geometry I X) (f : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (h : ∀ m i a, D.proj m (BSD.P3.Radial.high ((ax i).comp f) a) =
      (F.track i).high (m i) a) (s : Zone I) :
    F.geo.cut s = D.cut (s.pull f) := by
  rw [Geometry.cut_eq, Geometry.cut_eq]
  apply congrArg diagonal
  funext m
  have k : (D.glass m).pull f = F.geo.glass m :=
    Glass.eq_of_ax (F.geo.soft m) (by
      intro i a
      rw [Glass.pull_apply, Geometry.glass_apply, Comb.pull_high, h,
        Geometry.glass_apply, F.proj_ax])
  exact congrArg (fun P => P.cut s) k.symm

variable (e : J ↪ I)

lemma Grid.Frame.onAxes_high (f : Form J) (a) :
    onAxes e ((F.along e).geo.cut (BSD.P3.Radial.high f a)) =
      F.geo.cut (BSD.P3.Radial.high (f.comp (restrict e)) a) :=
  F.onAxes_cut e _

variable {M : LM J (End X)} {f : Form J} {d : ℝ}

lemma Grid.Frame.raises_onAxes_iff :
    F.geo.Raises (onAxes e M) (f.comp (restrict e)) d ↔ (F.along e).geo.Raises M f d := by
  simp only [Geometry.Raises, ← F.onAxes_high, ← map_mul, (LM.onAxes_injective e).eq_iff]

lemma Grid.Frame.slides_onAxes_iff :
    F.geo.Slides (onAxes e M) (f.comp (restrict e)) d ↔ (F.along e).geo.Slides M f d := by
  simp only [Geometry.Slides, ← F.onAxes_high, ← map_mul, (LM.onAxes_injective e).eq_iff]

lemma Grid.Frame.level_onAxes_iff :
    F.geo.Level (onAxes e M) (f.comp (restrict e)) ↔ (F.along e).geo.Level M f := by
  rw [← Geometry.slides_zero_iff, ← (F.along e).geo.slides_zero_iff, F.slides_onAxes_iff]

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

omit [Fintype J] in
lemma Grid.Frame.level_onAxes_of_commute {i} (hi : i ∉ Set.range e)
    (h : ∀ m n k a, Commute (M.entry m n) ((F.track i).high k a)) :
    F.geo.Level (onAxes e M) (ax i) := by
  rw [Geometry.level_entry]
  intro m n a
  rw [F.proj_ax, F.proj_ax, LM.entry_onAxes]
  split
  · rename_i k
    rw [k i hi]
    exact h _ _ _ _
  · simp

lemma Grid.Frame.level_spectator (h : (F.along e).Supported M)
    {i} (hi : i ∉ Set.range e) :
    F.geo.Level (onAxes e M) (ax i) :=
  F.level_onAxes_of_commute e hi (fun m n _ _ =>
    G.commute (F.off_along hi) _ (h m n) _ (F.track_mem ..))

omit [Fintype I] [Fintype J] in
@[simp] lemma coeff_restrict (f : Form J) (j) :
    coeff (f.comp (restrict e)) (e j) = coeff f j := by
  have : restrict e (Pi.single (e j) 1) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply]
  rw [coeff, LinearMap.comp_apply, this]
  rfl

variable {g : Form I}

omit [Fintype J] in
lemma Grid.Frame.level_diff (hs : ∀ i ∉ Set.range e, F.geo.Level (onAxes e M) (ax i))
    (hg : ∀ j, coeff g (e j) = coeff f j) :
    F.geo.Level (onAxes e M) (g - f.comp (restrict e)) :=
  Geometry.level_diff (fun i hi => hs i (by rintro ⟨j,rfl⟩; simp [hg] at hi))

lemma Grid.Frame.level_diff_of_supported (h : (F.along e).Supported M)
    (hg : ∀ j, coeff g (e j) = coeff f j) :
    F.geo.Level (onAxes e M) (g - f.comp (restrict e)) :=
  F.level_diff e (fun _ => F.level_spectator e h) hg

lemma Grid.Frame.raises_onAxes (h : (F.along e).Supported M)
    (hg : ∀ j, coeff g (e j) = coeff f j) :
    F.geo.Raises (onAxes e M) g d ↔ (F.along e).geo.Raises M f d :=
  (F.level_diff_of_supported e h hg).raises_iff.symm.trans (F.raises_onAxes_iff e)

lemma Grid.Frame.raises_onAxes_total (h : (F.along e).Supported M) :
    F.geo.Raises (onAxes e M) total d ↔ (F.along e).geo.Raises M total d :=
  F.raises_onAxes e h (by simp)

lemma Grid.Frame.slides_onAxes (h : (F.along e).Supported M)
    (hg : ∀ j, coeff g (e j) = coeff f j) :
    F.geo.Slides (onAxes e M) g d ↔ (F.along e).geo.Slides M f d :=
  (F.level_diff_of_supported e h hg).slides_iff.symm.trans (F.slides_onAxes_iff e)

lemma Grid.Frame.slides_onAxes_total (h : (F.along e).Supported M) :
    F.geo.Slides (onAxes e M) total d ↔ (F.along e).geo.Slides M total d :=
  F.slides_onAxes e h (by simp)

lemma Grid.Frame.level_onAxes (h : (F.along e).Supported M)
    (hg : ∀ j, coeff g (e j) = coeff f j) :
    F.geo.Level (onAxes e M) g ↔ (F.along e).geo.Level M f :=
  (F.level_diff_of_supported e h hg).level_iff.symm.trans (F.level_onAxes_iff e)

lemma Grid.Frame.level_onAxes_total (h : (F.along e).Supported M) :
    F.geo.Level (onAxes e M) total ↔ (F.along e).geo.Level M total :=
  F.level_onAxes e h (by simp)

lemma Grid.Frame.slice_cut (s : Zone J) (m) (u : Series I X) :
    Series.slice e m ((F.geo.cut (s.pull (restrict e))).act u) =
      ((F.along e).geo.cut s).act (Series.slice e m u) := by
  rw [← F.onAxes_cut, LM.slice_act_onAxes]

lemma Grid.Frame.slice_zone {s : Zone J} {u : Series I X} :
    (∀ᶠ x in F.geo.supp u, restrict e x ∈ s) ↔
      ∀ m, ∀ᶠ y in (F.along e).geo.supp (Series.slice e m u), y ∈ s := by
  change (∀ᶠ x in F.geo.supp u, x ∈ s.pull (restrict e)) ↔ _
  simp only [Geometry.zone, ← F.slice_cut]
  exact ⟨fun h _ => by rw [h], Series.slice_ext e⟩

lemma Grid.Frame.insert_zone {s : Zone J} {u : Series J X} {m} :
    (∀ᶠ x in F.geo.supp (Series.insert e m u), restrict e x ∈ s) ↔
      ∀ᶠ y in (F.along e).geo.supp u, y ∈ s := by
  rw [F.slice_zone]
  refine ⟨fun h => by simpa using h m, fun h n => ?_⟩
  rw [Series.slice_insert]
  split
  · exact h
  · simp

variable {N : LM I (End X)}

lemma Grid.Frame.raises_block :
    F.geo.Raises N (f.comp (restrict e)) d ↔
      ∀ i j, (F.along e).geo.Raises (N.block e i j) f d := by
  simp only [Geometry.Raises, ← F.onAxes_high]
  constructor
  · intro h i j t
    simpa only [LM.block_onAxes_mul, LM.block_mul_onAxes] using
      congrArg (fun x => x.block e i j) (h t)
  · intro h t
    apply LM.block_ext e
    intro i j
    rw [LM.block_onAxes_mul, LM.block_mul_onAxes]
    exact h i j t

lemma Grid.Frame.slides_block :
    F.geo.Slides N (f.comp (restrict e)) d ↔
      ∀ i j, (F.along e).geo.Slides (N.block e i j) f d := by
  simp only [Geometry.Slides, ← F.onAxes_high]
  constructor
  · intro h i j t
    simpa only [LM.block_onAxes_mul, LM.block_mul_onAxes] using
      congrArg (fun x => x.block e i j) (h t)
  · intro h t
    apply LM.block_ext e
    intro i j
    rw [LM.block_onAxes_mul, LM.block_mul_onAxes]
    exact h i j t

lemma Grid.Frame.level_block :
    F.geo.Level N (f.comp (restrict e)) ↔
      ∀ i j, (F.along e).geo.Level (N.block e i j) f := by
  simp only [← Geometry.slides_zero_iff, F.slides_block]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
