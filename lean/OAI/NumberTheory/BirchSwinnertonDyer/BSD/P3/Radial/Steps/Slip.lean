module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Strip


@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] {L : C} {ι : Type} [Fintype ι]

namespace Steps
variable (R : Steps ι L)

/-- Slot test on a total window with upper cutoff b. -/
def slip (e : Edge ι) (I : Band) (b : ℝ) : L ⟶ L := R.W e I ≫ R.P (high total b)ᶜ

variable {e : Edge ι} {I J K : Band} {a b : ℝ} {u v : El L}

/-- Two-interval interpolation on any total window. For a bounded-support input
in that window, unique congruent such element with leaf support in two prescribed
intervals. Congruence = same slot test. (Choosing the bands of positive widths,
order the two from left to right.) -/
def Interpolates : Prop :=
  ∀ (e : Edge ι) (I J K : Band), J.hi ≤ K.lo → I.width = J.width + K.width →
    ∀ (a b : ℝ) (u : El L), R.Bdd u → (∀ᶠ x in R.supp u, a ≤ total x ∧ total x < b) →
    ∃! v : El L, R.Bdd v ∧ (∀ᶠ x in R.supp v, a ≤ total x ∧ total x < b) ∧
      (∀ᶠ x in R.supp v, x e.i ∈ J ∨ x e.i ∈ K) ∧
      ap (R.slip e I b) v = ap (R.slip e I b) u

lemma slip_zero : ap (R.slip e I b) u = 0 ↔
    (∀ᶠ x in R.supp (ap (R.W e I) u), b ≤ total x) := by
  rw [slip, ap_comp, R.ap_compl, sub_eq_zero, R.high_iff, eq_comm]

lemma slip_shrink (hw : J.width ≤ I.width) (h : ap (R.slip e I b) u = 0) :
    ap (R.slip e J b) u = 0 := by
  rw [slip_zero, ← R.shrink e e I J (Or.inl rfl) hw, ap_comp]
  exact R.raises_total _ _ (R.slip_zero.mp h)

/-- Congruence independent of test interval. -/
lemma slip_iff (hw : I.width = J.width) :
    ap (R.slip e I b) v = ap (R.slip e I b) u ↔
    ap (R.slip e J b) v = ap (R.slip e J b) u := by
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := ap (R.slip e J b) v), ← map_sub]
  exact ⟨R.slip_shrink hw.ge, R.slip_shrink hw.le⟩

variable {R}

lemma lands (d : SideBox e) (h : ∀ᶠ x in R.supp u, x ∈ d.side) (I) :
    ap (R.P (d.strip I)) (ap (R.slip e I d.up) u) = ap (R.slip e I d.up) u := by
  rw [slip, ap_comp, ← R.zone]
  simp only [d.mem_strip, d.mem, eventually_and, eventually_all]
  refine ⟨⟨⟨R.ev_cut _ (R.raises_total _ _ (h.mono fun _ hx => (d.mem.mp hx).1.1)),
    R.cut_low ..⟩, ?_⟩, R.ev_cut _ (R.output ..)⟩
  intro i k
  rw [← eventually_and]
  exact R.ev_cut _ ((R.level_spec k u).range (h.mono fun _ hx => (d.mem.mp hx).2 i k))

lemma slip_on (d : SideBox e) (h : ∀ᶠ x in R.supp u, x ∈ d.side) (I) :
    ap (R.P (d.strip I)) (ap (R.W e I) u) = ap (R.slip e I d.up) u := by
  rw [← lands d h I, slip, ap_comp, ← ap_comp (R.P _), R.comp]
  rw [inf_eq_right.mpr (show d.strip I ≤ (high total d.up)ᶜ from
    fun _ hx => (d.mem.mp hx.1).1.2.not_ge)]

lemma window_side (e : Edge ι) (hu : R.Bdd u) (sp : ∀ᶠ x in R.supp u, a ≤ total x ∧ total x < b) :
    ∃ d : SideBox e, d.low = a ∧ d.up = b ∧ ∀ᶠ x in R.supp u, x ∈ d.side := by
  choose l r ok using fun i => hu.tight (ax i)
  let d : SideBox e := ⟨a, b, l, r⟩
  exact ⟨d, rfl, rfl, (sp.and (eventually_all.mpr ok)).mono fun _ hx =>
    d.mem.mpr ⟨hx.1, fun i _ => hx.2 i⟩⟩

private lemma unique_zero (s : R.Strips) (h : J.hi ≤ K.lo)
    (w : I.width = J.width + K.width)
    (hu : R.Bdd u) (sp : ∀ᶠ x in R.supp u, a ≤ total x ∧ total x < b)
    (two : ∀ᶠ x in R.supp u, x e.i ∈ J ∨ x e.i ∈ K)
    (k : ap (R.slip e I b) u = 0) : u = 0 := by
  obtain ⟨d, rfl, rfl, side⟩ := window_side e hu sp
  exact (s e _ d.isSide I J K h w.symm).inj _
    (R.zone.mp ((side.and two).mono fun _ => Edge.mem_two.mpr))
    ((slip_on d side I).trans k)

lemma interpolates_of_strips (s : R.Strips) : R.Interpolates := by
  intro e I J K h w a b u hu sp
  obtain ⟨d, rfl, rfl, side⟩ := window_side e hu sp
  obtain ⟨v, hv, k⟩ := (s e _ d.isSide I J K h w.symm).onto _ (lands d side I)
  have vb : R.Bdd v := ⟨_, d.isSide.both _ _, R.zone.mpr hv⟩
  obtain ⟨vs, vp⟩ := eventually_and.mp ((R.zone.mpr hv).mono fun _ => Edge.mem_two.mp)
  have vl := vs.mono fun _ hx => (d.mem.mp hx).1
  have ve := (slip_on d vs I).symm.trans k
  refine ⟨v, ⟨vb, vl, vp, ve⟩, ?_⟩
  rintro y ⟨yb, yl, yp, ye⟩
  exact sub_eq_zero.mp (unique_zero s h w (yb.sub vb)
    (R.ev_sub yl vl) (R.ev_sub yp vp) (by rw [map_sub, ye, ve, sub_self]))

/-- Two-interval interpolation in the filtered setting (on total windows). -/
theorem interpolates [LengthInf C] (R : Steps ι L)
    (h : 7 ≤ Fintype.card ι) (hr : R.Regular) (hs : R.CanScale) : R.Interpolates :=
  interpolates_of_strips (R.strips h hr hs)

end Steps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
