module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface

/-!
# Standard choice of cut and thickening

`X.cut s` and its immersion `X.cutι s` are not indexed by a line bundle: the
definitions make sense for any raw. `hs : L.Reg s` gives `hs.cut` proving that
this really is the hypersurface cut by `s`. Without such an assumption there
may be no such hypersurface; `cut` uses the largest quasi-coherent ideal contained
stalkwise in `(s)`.

* `X.cutLift` given raw vanishing; `X.cutIncl` given raw divisibility.
* `X.thick s n` abbreviates `X.cut (s^n)`; `X.thickι`, `X.thickIncl` (maps to
  higher thickness); `X.initThick` directly from `X.cut s`.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

/-- Largest quasi-coherent ideal contained in `(s)`. -/
def cutIdeal (s : X.Raw) : X.IdealSheafData :=
  ⨆ I : {I : X.IdealSheafData // ∀ x, I.stalk x ≤ Ideal.span {s x}}, I.val

theorem stalk_cutIdeal_le (s : X.Raw) (x : X) :
    (X.cutIdeal s).stalk x ≤ Ideal.span {s x} := by
  unfold cutIdeal
  rw [IdealSheafData.stalk_iSup]
  exact iSup_le fun I => I.2 x

theorem le_cutIdeal {s : X.Raw} {I : X.IdealSheafData}
    (h : ∀ x, I.stalk x ≤ Ideal.span {s x}) : I ≤ X.cutIdeal s :=
  le_iSup (f := Subtype.val) ⟨I, h⟩

def cut (s : X.Raw) : Scheme.{0} := (X.cutIdeal s).subscheme

def cutι (s : X.Raw) : X.cut s ⟶ X := (X.cutIdeal s).subschemeι

instance (s : X.Raw) : IsClosedImmersion (X.cutι s) :=
  inferInstanceAs (IsClosedImmersion (X.cutIdeal s).subschemeι)

theorem ker_cutι (s : X.Raw) : (X.cutι s).ker = X.cutIdeal s :=
  (X.cutIdeal s).ker_subschemeι

variable {s t : X.Raw} {Y : Scheme.{0}}

section
variable {X}
theorem Hom.IsHypersurface.cut {i : Y ⟶ X} (h : i.IsHypersurface s) :
    (X.cutι s).IsHypersurface s := by
  refine ⟨inferInstance, fun x => ?_⟩
  rw [ker_cutι]
  refine le_antisymm (X.stalk_cutIdeal_le s x) ?_
  rw [← h.stalk]
  exact IdealSheafData.stalk_mono (X.le_cutIdeal (fun x => (h.stalk x).le)) x
end

theorem _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.cut {X : Scheme.{0}} {s : X.Raw} {L : X.Line}
    (hs : L.Reg s) : (X.cutι s).IsHypersurface s := by
  obtain ⟨_, _, h⟩ := hs.exists_isHypersurface
  exact h.cut

/-- Lift a morphism to the cut given vanishing of the raw. -/
def cutLift (f : Y ⟶ X) (h : f.rawMap s = 0) : Y ⟶ X.cut s :=
  IsClosedImmersion.lift (X.cutι s) f (by
    rw [ker_cutι, f.le_ker_iff_stalk]
    intro y
    exact (X.stalk_cutIdeal_le s _).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr (congrFun h y)))

@[reassoc (attr := simp)]
theorem cutLift_ι (f : Y ⟶ X) (h : f.rawMap s = 0) :
    X.cutLift f h ≫ X.cutι s = f :=
  by unfold cutLift; rw [IsClosedImmersion.lift_fac]

theorem comap_cutIdeal_le {t : Y.Raw} (f : X ⟶ Y)
    (h : ∀ x, s x ∣ f.rawMap t x) :
    (Y.cutIdeal t).comap f ≤ X.cutIdeal s := by
  refine X.le_cutIdeal (fun x => ?_)
  rw [IdealSheafData.stalk_comap]
  refine (Ideal.map_mono (Y.stalk_cutIdeal_le t _)).trans ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact Ideal.span_singleton_le_span_singleton.mpr (h x)

def Hom.cutMap {X Y : Scheme.{0}} {s : X.Raw} {t : Y.Raw}
    (f : X ⟶ Y) (h : ∀ x, s x ∣ f.rawMap t x) : X.cut s ⟶ Y.cut t :=
  IdealSheafData.subschemeMap _ _ f
    (IdealSheafData.le_map_iff_comap_le.mpr (X.comap_cutIdeal_le f h))

@[reassoc (attr := simp)]
theorem Hom.cutMap_ι {X Y : Scheme.{0}} {s : X.Raw} {t : Y.Raw}
    (f : X ⟶ Y) (h : ∀ x, s x ∣ f.rawMap t x) :
    f.cutMap h ≫ Y.cutι t = X.cutι s ≫ f :=
  IdealSheafData.subschemeMap_subschemeι _ _ _ _

def cutIncl (h : ∀ x, s x ∣ t x) : X.cut s ⟶ X.cut t :=
  Hom.cutMap (𝟙 X) (by simpa using h)

@[reassoc (attr := simp)]
theorem cutIncl_ι (h : ∀ x, s x ∣ t x) :
    X.cutIncl h ≫ X.cutι t = X.cutι s := by simp [cutIncl]

instance (h : ∀ x, s x ∣ t x) : IsClosedImmersion (X.cutIncl h) := by
  have : IsClosedImmersion (X.cutIncl h ≫ X.cutι t) := by
    rw [cutIncl_ι]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (X.cutι t)

variable (s)

abbrev thick (n : ℕ) := X.cut (s ^ n)

abbrev thickι (n : ℕ) : X.thick s n ⟶ X := X.cutι (s ^ n)

abbrev thickIncl {m n : ℕ} (h : m ≤ n) : X.thick s m ⟶ X.thick s n :=
  X.cutIncl (by intro x; simp only [Pi.pow_apply]; exact pow_dvd_pow _ h)

abbrev initThick {n : ℕ} (h : 0 < n) : X.cut s ⟶ X.thick s n :=
  X.cutIncl (by intro x; simp only [Pi.pow_apply]; exact dvd_pow_self _ h.ne')

variable {X} {s}

theorem Hom.IsHypersurface.factor {i : Y ⟶ X} (h : i.IsHypersurface s)
    {Z : Scheme.{0}} {a : Y ⟶ Z} {b : Z ⟶ X} [Mono b] (e : a ≫ b = i) :
    a.IsHypersurface (b.rawMap s) :=
  h.pull (b := 𝟙 Y) (IsPullback.of_horiz_isIso_mono ⟨by rw [e, Category.id_comp]⟩)

theorem _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.thick {L : X.Line} (hs : L.Reg s) (n : ℕ) :
    (X.thickι s n).IsHypersurface (s ^ n) :=
  (hs.pow n).cut

end AlgebraicGeometry.Scheme
