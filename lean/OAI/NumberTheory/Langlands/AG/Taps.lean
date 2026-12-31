module

public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

/-!
# Quasi-finite descent interface for heights

A tap is a charted morphism quasi-finite
at a point through which there is a sufficiently large component.
Verdancy can be checked on families of taps on a normal space.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k}
variable {G : GD X} {t : Parameter G}

/-- A quasi-finite witness through the specified point. -/
def QFTap (f : Y ⟶ X) (x : X.Pt) : Prop :=
  Charted Y ∧ ∃ y : Y.Pt, ptMap f y = x ∧
    (∃ s : Set Y.Pt, IsOpen s ∧ y ∈ s ∧ (s ∩ ptMap f ⁻¹' {x}).Finite) ∧
    (∃ z ≤ y, ∀ w ≤ x, dimCl w ≤ dimCl z)

/-- A family with a tap through each special closed point. -/
def Taps (t : Parameter G) {ι : Type*} {Y : ι → Space k} (f : ∀ i, Y i ⟶ X) : Prop :=
  ∀ x : X.Pt, x ∈ t.sec.zeroSet → IsClosed {x} → ∃ i, QFTap (f i) x

/-- Height descent data condition for a family. -/
def VHeight.Compatible {ι : Type*} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}
    (g : ∀ i, VHeight (t.over (f i))) : Prop :=
  ∀ i j (A : ValEnv k) (y : Y i A.R) (z : Y j A.R),
    (f i).app y = (f j).app z → ∀ hy hz, g i A ⟨y, hy⟩ = g j A ⟨z, hz⟩

variable (k) in
class TapAPI : Prop where
  verdant {X : Space k} {G : GD X} {t : Parameter G} {h : VHeight t}
    (hx : Charted X) (hn : NormalP X) (hr : h.Regular)
    (H : ∀ x : X.Pt, x ∈ t.sec.zeroSet → IsClosed {x} →
      ∃ (Y : Space k) (f : Y ⟶ X), QFTap f x ∧ (h.over f).Verdant) : h.Verdant
  glue {X : Space k} {G : GD X} {t : Parameter G}
    {ι : Type 1} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}
    (hx : Charted X) (hn : NormalP X) (hf : Taps t f)
    (g : ∀ i, VHeight (t.over (f i))) (hr : ∀ i, (g i).Regular)
    (hc : VHeight.Compatible (f := f) g) :
    ∃! h : VHeight t, h.Regular ∧ ∀ i, h.over (f i) = g i

namespace Taps

variable [TapAPI k] {ι : Type*} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}

lemma verdant (hf : Taps t f) (hx : Charted X) (hn : NormalP X)
    {h : VHeight t} (hr : h.Regular) (hg : ∀ i, (h.over (f i)).Verdant) :
    h.Verdant := by
  refine TapAPI.verdant hx hn hr fun x xs xc => ?_
  obtain ⟨i, hi⟩ := hf x xs xc
  exact ⟨_, _, hi, hg i⟩

lemma glue (hf : Taps t f) (hx : Charted X) (hn : NormalP X)
    (g : ∀ i, VHeight (t.over (f i))) (hr : ∀ i, (g i).Regular)
    (hc : VHeight.Compatible (f := f) g) :
    ∃! h : VHeight t, h.Regular ∧ ∀ i, h.over (f i) = g i := by
  let a (i : ι) : Σ (Y : Space k) (f : Y ⟶ X), VHeight (t.over f) :=
    ⟨Y i, f i, g i⟩
  let F (i : Set.range a) : i.val.1 ⟶ X := i.val.2.1
  let G (i : Set.range a) : VHeight (t.over (F i)) := i.val.2.2
  have hF : Taps t F := by
    intro x xs xc
    obtain ⟨i, hi⟩ := hf x xs xc
    exact ⟨⟨_, i, rfl⟩, hi⟩
  have hGr : ∀ i, (G i).Regular := by
    rintro ⟨_, i, rfl⟩
    exact hr i
  have hGc : VHeight.Compatible (f := F) G := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact hc i j
  obtain ⟨h, ⟨hr', hw⟩, hu⟩ := TapAPI.glue hx hn hF G hGr hGc
  refine ⟨h, ⟨hr', fun i => hw ⟨_, i, rfl⟩⟩, fun z hz => hu _ ⟨hz.1, ?_⟩⟩
  rintro ⟨_, i, rfl⟩
  exact hz.2 i

lemma glue_verdant (hf : Taps t f) (hx : Charted X) (hn : NormalP X)
    (g : ∀ i, VHeight (t.over (f i))) (hv : ∀ i, (g i).Verdant)
    (hc : VHeight.Compatible (f := f) g) :
    ∃! h : VHeight t, h.Verdant ∧ ∀ i, h.over (f i) = g i := by
  obtain ⟨h, ⟨hr, hw⟩, hu⟩ := hf.glue hx hn g (fun i => (hv i).regular) hc
  refine ⟨h, ⟨hf.verdant hx hn hr (fun i => ?_), hw⟩,
    fun z hz => hu _ ⟨hz.1.regular, hz.2⟩⟩
  rw [hw]
  exact hv _

end Taps

end OAI.NumberTheory.Langlands.AG
