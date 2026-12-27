module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Venue.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank.Intervals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Gates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Trial

/-!
# Booking earnings

Clearing in the model support category, and tiles on boxes
and activated venues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory

namespace Setting

variable (s : Setting)

/-- Test on model-supported arrows. -/
abbrev scale : s.SA ⥤ s.E :=
  { s.report ⋙ s.H with
    obj := fun X => s.vault X.back.raw }

instance : s.scale.Additive := inferInstanceAs (s.report ⋙ s.H).Additive
instance : s.scale.Faithful := inferInstanceAs (s.report ⋙ s.H).Faithful


variable {I : Finset ℝ}

/-- Book a rational earning. -/
def book (X Y : s.SA) (live : (I : Set ℝ) ⊆ s.k.axes)
    {f : s.H.obj (s.report.obj X) ⟶ s.H.obj (s.report.obj Y)} (h : s.QEarns I f) :
    X ⟶ Y :=
  SWallet.hom h.get (h.over.support live)

lemma scale_book (X Y : s.SA) (live : (I : Set ℝ) ⊆ s.k.axes)
    {f : s.H.obj (s.report.obj X) ⟶ s.H.obj (s.report.obj Y)} (h : s.QEarns I f) :
    s.scale.map (s.book X Y live h) = f := h.paid

variable {s} {X Y : s.SA}

private theorem from_split {f : X ⟶ Y}
    {j : s.scale.obj Y ⟶ s.scale.obj X} (g : Y ⟶ X) (e : s.scale.map g = j)
    (eq : j ≫ s.scale.map f = 𝟙 _) :
    IsSplitEpi f :=
  ⟨⟨g,s.scale.map_injective (by rw [s.scale.map_comp,e,eq,s.scale.map_id])⟩⟩

theorem split_of (live : (I : Set ℝ) ⊆ s.k.axes) {f : X ⟶ Y}
    {j : s.H.obj (s.report.obj Y) ⟶ s.H.obj (s.report.obj X)} (h : s.QEarns I j)
    (eq : j ≫ s.scale.map f = 𝟙 _) :
    IsSplitEpi f :=
  from_split _ (s.scale_book _ _ live h) eq

theorem iso_of (live : (I : Set ℝ) ⊆ s.k.axes) {f : X ⟶ Y}
    {j : s.H.obj (s.report.obj Y) ⟶ s.H.obj (s.report.obj X)} (h : s.QEarns I j)
    (eq : j ≫ s.scale.map f = 𝟙 _)
    (rev : s.scale.map f ≫ j = 𝟙 _) :
    IsIso f := by
  refine ⟨s.book _ _ live h,s.scale.map_injective ?_,s.scale.map_injective ?_⟩
  · rw [s.scale.map_comp,s.scale_book,rev,s.scale.map_id]
  · rw [s.scale.map_comp,s.scale_book,eq,s.scale.map_id]

lemma duty_token (live : (I : Set ℝ) ⊆ s.k.axes)
    {f : ℕ → (s.vault X.back.raw ⟶ s.vault Y.back.raw)}
    (h : s.Token I f) :
    ∃ g : ℕ → (X ⟶ Y), s.duty.cheap g ∧ ∀ n, s.scale.map (g n) = f n := by
  obtain ⟨a,p,o,e⟩ := h
  refine ⟨fun n => SWallet.hom (s.cash.map (a n)) ((o n).q.support live), ?_, e⟩
  exact (s.W.goodMap_extend_iff.mpr p)

end Setting

variable {s : Setting} {I J K : Finset ℝ}

/-- Information on cells in an activated test: integral earnings. -/
structure Stamped (I : Finset ℝ) (X : s.SA) where
  mask : MCut s.k.Sky (s.scale.obj X)
  origin : s.k.o ∈ I
  live : (I : Set ℝ) ⊆ s.k.axes
  earns : ∀ {J}, J ⊆ I → ∀ c : s.k.Cell J, s.Earns I (mask.cut (s.k.region c))

namespace Stamped
variable {X Y : s.SA} (d : Stamped I X) (e : Stamped K Y)

def tile (i : J ⊆ I) (c : s.k.Cell J) : X ⟶ X :=
  s.book X X d.live (d.earns i c).q

lemma scale_tile (i : J ⊆ I) (c) :
    s.scale.map (d.tile i c) = d.mask.cut (s.k.region c) :=
  s.scale_book ..

lemma integral (i : J ⊆ I) (c) :
    ∃ f : X.back.raw ⟶ X.back.raw,
      s.cash.map f = s.report.map (d.tile i c) := by
  obtain ⟨f,_,eq⟩ := d.earns i c
  exact ⟨f,s.H.map_injective (eq.trans (d.scale_tile i c).symm)⟩

def tiles : Tiles s.k.toCalendar I X where
  cut := d.tile
  sum i := by
    apply s.scale.map_injective
    rw [s.scale.map_sum, s.scale.map_id, Finset.sum_congr rfl (fun _ _ => d.scale_tile i _)]
    exact d.mask.sum_fiber (s.k.measurable_region)
  monoL i j h c := by
    apply s.scale.map_injective
    rw [s.scale.map_comp,d.scale_tile,d.scale_tile]
    exact d.mask.of_superset (s.k.measurable_region _) (s.k.measurable_region _) (s.k.region_mono h c)
  monoR i j h c := by
    apply s.scale.map_injective
    rw [s.scale.map_comp,d.scale_tile,d.scale_tile]
    exact d.mask.of_subset (s.k.measurable_region _) (s.k.measurable_region _) (s.k.region_mono h c)
  disjoint i c b ne := by
    apply s.scale.map_injective
    rw [s.scale.map_comp,s.scale.map_zero,d.scale_tile,d.scale_tile]
    exact d.mask.of_disjoint (s.k.measurable_region _) (s.k.measurable_region _)
      (Set.disjoint_left.mpr fun _ a h => ne ((Eq.symm a).trans h))

lemma scale_cut (i : J ⊆ I) (c) :
    s.scale.map (d.tiles.cut i c) = d.mask.cut (s.k.region c) := d.scale_tile i c

lemma twine {f : X ⟶ Y} (h : ∀ ⦃U⦄, s.k.On I U →
    d.mask.cut U ≫ s.scale.map f = s.scale.map f ≫ e.mask.cut U) :
    d.tiles.Twine e.tiles f := by
  intro J i j c
  apply s.scale.map_injective
  rw [s.scale.map_comp,s.scale.map_comp,d.scale_cut,e.scale_cut]
  exact h ((s.k.on_region c).mono (Finset.insert_subset d.origin i))

lemma twine_of {f : X ⟶ Y}
    (h : d.mask.Twine e.mask (s.scale.map f)) :
    d.tiles.Twine e.tiles f :=
  d.twine e (fun _ u => h u.meas)

end Stamped

namespace Blank

variable {X : Scene s} {q : Motif} (A : Blank X q)

private lemma family {T : Type*} [Fintype T] {u : T → Set s.k.Sky}
    (m : ∀ i, MeasurableSet (u i))
    (h : ∀ i, s.Earns X.face (A.mask.cut (u i))) :
    s.Earns X.face (A.mask.cut (⋂ i, u i)) := by
  classical
  have f (l : Finset T) : s.Earns X.face (A.mask.cut (⋂ i ∈ l, u i)) := by
    induction l using Finset.induction with
    | empty => simpa using Setting.Earns.id A.id_over
    | @insert i l _ ih =>
      rw [Finset.set_biInter_insert,A.mask.inter (m i) (.iInter (fun _ => .iInter (fun _ => m _)))]
      exact (h i).comp ih
  simpa using f Finset.univ

lemma region (o : s.k.o ∈ X.face) (ι : I ⊆ X.face) (c : s.k.Cell I) :
    s.Earns X.face (A.mask.cut (s.k.region c)) := by
  have eq : s.k.region c = ⋂ i : I, s.k.theta i ⁻¹' s.k.range (c i) := by
    ext; simp [Calendar.mem_region]
  rw [eq]
  exact A.family (fun _ => s.k.measurable_theta _ measurableSet_Ico)
    (fun i => A.gate_bin (ι i.prop) o _)

abbrev stamp (o : s.k.o ∈ X.face) : Stamped X.face A.pocket where
  mask := A.mask
  origin := o
  live := X.live
  earns := A.region o

end Blank

namespace Venue

variable (S : Venue s.k)

abbrev stamp : Stamped S.whole S.coin.pocket where
  mask := S.vista
  origin := S.spare_mem
  live := S.house.live
  earns i c := S.door_in.comp ((S.hall.region S.spare_mem i c).comp S.door_out)

/-- Digit budget for negative relative phase. -/
lemma price (i : ℝ) (hi : i ∈ S.whole) :
    ∃ f : ℕ → (S.coin.pocket ⟶ S.coin.pocket), s.duty.cheap f ∧
      ∀ n, s.scale.map (f n) = S.vista.cut (s.k.rebate i ⁻¹' stripe .east (frame s.k) n) :=
  Setting.duty_token S.house.live
    (S.door_in.token.comp ((S.hall.rebate_token hi S.spare_mem).comp S.door_out.token))

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
