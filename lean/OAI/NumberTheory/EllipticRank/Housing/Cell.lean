module

public import OAI.NumberTheory.EllipticRank.Housing.Bounds
public import OAI.NumberTheory.EllipticRank.Housing.Region
public import OAI.NumberTheory.EllipticRank.Housing.Ops
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set

theorem zoneOf_eq {ι : Type} [Fintype ι] {P : Mom ι → Prop} {K : Sector ι}
    (h : ∀ p, p ∈ K.cone ↔ P p) :
    zoneOf P = K := by
  have hz : ∀ p, p ∈ (zoneOf P).cone ↔ P p := by
    have g : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p := ⟨K,h⟩
    unfold zoneOf
    rw [dite_eq_left g]
    exact g.choose_spec
  apply SetLike.ext
  intro s
  rw [← Sector.dir_mem_cone, hz, ← h, Sector.dir_mem_cone]

/-- Slope box center. -/
def Cell.center {d} (x : Cell d) : Slope (Axis d) := Sum.elim x.box.c x.tag

/-- Slope box widths. -/
def Cell.width (e : Env) (x : Cell e.d) (t : ℝ := 0) : Axis e.d → ℝ :=
  Sum.elim x.box.w (fun _ => (1-t)*e.eps)

variable {e : Env} {x : Cell e.d} {p : Momentum e.d} {s t : ℝ}

theorem cellCone_iff :
    CellCone e x p t ↔ 0 ≤ p none ∧
      ∀ i, |p (some i) - p none * x.center i| ≤ p none * x.width e t i / 2 := by
  simp only [mul_div_assoc]
  constructor
  · intro h
    exact ⟨h.r0, fun | .inl i => h.ball i | .inr i => h.tags i⟩
  · exact fun h => ⟨h.1, fun i => h.2 (.inr i), fun i => h.2 (.inl i)⟩

namespace Cell.Solid
variable (h : x.Solid) (v : e.Valid) (ht : t < 1)
include h v ht

theorem width_pos (i) : 0 < x.width e t i := by
  cases i with
  | inl i => exact h i
  | inr i => exact mul_pos (sub_pos.mpr ht) v.eps_pos

theorem sector :
    (cellSector e x t : Set (Slope (Axis e.d))) = rect x.center (x.width e t) := by
  have eq : cellSector e x t = Sector.ofRect x.center _ (h.width_pos v ht) := by
    apply zoneOf_eq
    intro q
    exact (Sector.cone_rect (Sector.coe_ofRect ..)).trans cellCone_iff.symm
  rw [eq, Sector.coe_ofRect]

theorem mem_sector {q : Slope (Axis e.d)} :
    q ∈ cellSector e x t ↔ ∀ i, |q i - x.center i| ≤ x.width e t i / 2 :=
  SetLike.mem_coe.symm.trans (Set.ext_iff.mp (h.sector v ht) q)

theorem center_mem : x.center ∈ cellSector e x t := by
  rw [h.mem_sector v ht]
  intro i
  rw [sub_self, abs_zero]
  exact div_nonneg (h.width_pos v ht i).le zero_le_two

theorem cone : p ∈ (cellSector e x t).cone ↔ CellCone e x p t :=
  (Sector.cone_rect (h.sector v ht)).trans cellCone_iff.symm

theorem volume :
    MeasureTheory.volume.real (cellSector e x t : Set (Slope (Axis e.d))) =
      x.box.vol * ((1-t)*e.eps)^6 := by
  rw [h.sector v ht, volume_rect _ _ (fun i => (h.width_pos v ht i).le)]
  simp [Axis, Cell.width, Rect.vol, Tag, Fintype.prod_sum_type]

end Cell.Solid

theorem CellCone.of_core (hp : CellCone e (x.core s) p t)
    (h : x.Solid) (v : e.Valid) (hs : 0 ≤ s) {u : ℝ} (htu : u ≤ t) :
    CellCone e x p u := by
  refine ⟨hp.r0, fun i => (hp.tags i).trans ?_, fun i => (hp.ball i).trans ?_⟩
  · have := hp.r0
    have := v.eps_pos
    gcongr
  · have := hp.r0
    gcongr
    change (1-s) * _ ≤ x.box.w i
    cash only [hs, h i]

theorem Cell.Solid.core_le (h : x.Solid) (v : e.Valid)
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    cellSector e (x.core s) t ≤ cellSector e x := by
  intro q hq
  rw [← Sector.dir_mem_cone] at hq ⊢
  rw [(h.core hs.2).cone v ht.2] at hq
  exact (h.cone v zero_lt_one).mpr (hq.of_core h v hs.1 ht.1)

namespace GoodCell

variable (hx : GoodCell e x) (v : e.Valid)
include hx v

theorem sector :
    (cellSector e x : Set (Slope (Axis e.d))) = rect x.center (x.width e 0) :=
  (hx.solid v).sector v zero_lt_one

theorem cone : p ∈ (cellSector e x).cone ↔ CellCone e x p :=
  (hx.solid v).cone v zero_lt_one

theorem guard_cone : p ∈ (cellSector e x e.guard).cone ↔ CellCone e x p e.guard :=
  (hx.solid v).cone v v.guard_lt

theorem guard_le : cellSector e x e.guard ≤ cellSector e x := by
  simpa only [Cell.core_zero] using
    (hx.solid v).core_le v ⟨le_refl _, zero_lt_one⟩ ⟨v.guard_pos.le, v.guard_lt⟩

variable {q : Slope (Axis e.d)}

theorem center_mem : x.center ∈ cellSector e x :=
  (hx.solid v).center_mem v zero_lt_one

theorem mem_ball (hq : q ∈ cellSector e x) (i) :
    |q (.inl i) - x.box.c i| ≤ x.box.w i / 2 :=
  ((hx.solid v).mem_sector v zero_lt_one).mp hq (.inl i)

theorem mem_tag (hq : q ∈ cellSector e x) (i) :
    |q (.inr i) - x.tag i| ≤ e.eps / 2 := by
  simpa [Cell.width, Cell.center] using
    ((hx.solid v).mem_sector v zero_lt_one).mp hq (.inr i)

theorem slope_tag (hq : q ∈ cellSector e x) (i) : |q (.inr i)| ≤ 2 * e.d := by
  have he : e.eps ≤ 1 := by housing v
  cash only [hx.mem_tag v hq i, hx.tag_bdd i, he, v.d_lo]

theorem slope_ball (hq : q ∈ cellSector e x) (i) : |q (.inl i) - x.z| ≤ 2 * e.dust := by
  cash only [hx.mem_ball v hq i, hx.near i, hx.hi i]

theorem slope_all (hq : q ∈ cellSector e x) (i) : |q i| ≤ 2 * e.M := by
  cases i with
  | inl i =>
    have hd : 2 * e.dust ≤ e.M := by housing v
    cash only [hd, hx.slope_ball v hq i, hx.z_hi, hx.z_pos v]
  | inr i => housing v [hx.slope_tag v hq i]

theorem center_far : ∃ i, e.s⁻¹ ^ 500 ≤ x.center i := by
  let j : Fin e.d := ⟨0,v.d_pos⟩
  refine ⟨.inl j, ?_⟩
  change _ ≤ x.box.c j
  housing v [hx.near j, hx.z_lo]

theorem center_bdd (i) : |x.center i| ≤ e.eps⁻¹ := by
  housing v [hx.slope_all v (hx.center_mem v) i]

theorem width_range (i) : x.width e 0 i ∈ Icc e.eps 1 := by
  cases i with
  | inl i =>
    change x.box.w i ∈ _
    constructor
    · housing v [hx.lo i]
    · housing v [hx.hi i]
  | inr i =>
    simp [Cell.width]
    housing v

theorem apart {y : Cell e.d} (hy : GoodCell e y) (ha : x.box.Apart y.box) :
    Disjoint (interior (cellSector e x : Set (Slope (Axis e.d))))
      (interior (cellSector e y : Set (Slope (Axis e.d)))) := by
  obtain ⟨i,h⟩ := ha
  rw [hx.sector v, hy.sector v, Set.disjoint_left]
  intro r h₁ h₂
  replace h₁ : |r (.inl i) - x.box.c i| < x.box.w i / 2 :=
    rect_interior.mp h₁ (.inl i)
  replace h₂ : |r (.inl i) - y.box.c i| < y.box.w i / 2 :=
    rect_interior.mp h₂ (.inl i)
  cash only [h₁,h₂,h]

end GoodCell

end OAI.NumberTheory.EllipticRank.Housing
