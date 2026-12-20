module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Over

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open BFlag

abbrev Axis := Option Side

lemma card_side : Nat.card Side = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_axis : Nat.card Axis = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

instance : Nonempty Side := ⟨.Y⟩

abbrev Plane (S : Scheme.{0}) := S ⨯ PSpace Axis

end Deformation

namespace BFlag

open Deformation

variable {X T : Scheme.{0}} (F : BFlag X)

def coord : Axis → X.Raw
  | none => F.x
  | some b => F.axis b

@[simp] theorem coord_none : F.coord none = F.x := rfl
@[simp] theorem coord_some (b) : F.coord (some b) = F.axis b := rfl

@[simp] theorem pull_coord (f : T ⟶ X) (i) : (F.pull f).coord i = f.rawMap (F.coord i) := by
  cases i <;> simp

theorem reg_coord (h : F.Hx = F.H) (i) : F.H.Reg (F.coord i) := by
  cases i with
  | none => rw [← h]; exact F.reg_x
  | some b => exact F.reg_axis _

end BFlag

namespace Deformation.Plane

open BFlag

private theorem normalize {R : Type} [CommRing R] [IsLocalRing R] (x y w : R)
    (h : IsUnit x ∨ IsUnit y ∨ IsUnit w) :
    ∃ c, IsUnit c ∧
      (IsUnit (c*y+c*w) → c*y+c*w = 1) ∧
      (¬ IsUnit (c*y+c*w) → IsUnit (c*y) → c*y = 1) ∧
      (¬ IsUnit (c*y+c*w) → ¬ IsUnit (c*y) → c*x = 1) := by
  simp only [← mul_add, IsUnit.mul_iff]
  by_cases hz : IsUnit (y+w)
  · exact ⟨_, hz.unit⁻¹.isUnit, fun _ => hz.unit.inv_mul,
      fun hn => (hn ⟨Units.isUnit _,hz⟩).elim,
      fun hn => (hn ⟨Units.isUnit _,hz⟩).elim⟩
  by_cases hy : IsUnit y
  · exact ⟨_, hy.unit⁻¹.isUnit, fun h => (hz h.2).elim, fun _ _ => hy.unit.inv_mul,
      fun _ hn => (hn ⟨Units.isUnit _,hy⟩).elim⟩
  have hx : IsUnit x := by
    refine h.resolve_right (fun a => ?_)
    have := a.resolve_left hy
    rw [← neg_add_cancel_left y w] at this
    have := ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add this).resolve_right hz).neg
    exact hy (by rwa [neg_neg] at this)
  exact ⟨_, hx.unit⁻¹.isUnit, fun h => (hz h.2).elim, fun _ h => (hy h.2).elim,
    fun _ _ => hx.unit.inv_mul⟩

theorem ex :
    ∃ F : BFlag (PSpace Axis), F.Hx = F.H ∧ PSpace.HasCoords (𝟙 _) F.coord := by
  choose c u hz hy hx using show ∀ p : PSpace Axis, _ from fun p =>
    normalize (PSpace.X none p) (PSpace.X (some .Y) p) (PSpace.X (some .W) p) (by
      obtain ⟨_ | (_ | _),h⟩ := (PSpace.generates_X Axis).exists_isUnit p
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h))
  let a : (PSpace Axis).Rawˣ := (Pi.isUnit_iff.mpr u).unit
  have hc := (PSpace.hasCoords_X (ι := Axis)).scale a
  have r := hc.generates.reg
  let F : BFlag (PSpace Axis) :=
    { Hx := hc.line
      H := hc.line
      x := _
      y := _
      w := _
      mark := fun _ _ => 0
      reg_x := r none
      reg_y := r (some .Y)
      reg_w := r (some .W)
      normalize_z := hz
      normalize_y := hy
      normalize_x := hx
      reg_mark := fun _ _ p _ => LineBundle.reg_zero _ p }
  have e : F.coord = (fun i => a.val * PSpace.X i) := by
    funext i; rcases i with _ | (_ | _) <;> rfl
  exact ⟨F,rfl,e.symm ▸ hc⟩

def abs : BFlag (PSpace Axis) :=
  { ex.choose with
    Hx := ex.choose.H
    mark := fun _ _ => 0
    reg_x := ex.choose_spec.1 ▸ ex.choose.reg_x
    reg_mark := fun _ _ p _ => LineBundle.reg_zero _ p }

def F (S : Scheme.{0}) : BFlag (Plane S) := abs.pull prod.snd

@[simp] theorem F_hx (S) : (F S).Hx = (F S).H := rfl

theorem coords (S) : PSpace.HasCoords prod.snd (F S).coord := by
  have : PSpace.HasCoords (𝟙 _) abs.coord := ex.choose_spec.2
  rw [F, show (abs.pull (prod.snd : Plane S ⟶ _)).coord = _ from
    funext (abs.pull_coord (prod.snd : Plane S ⟶ _))]
  simpa only [Category.comp_id] using this.comp (prod.snd : Plane S ⟶ _)

theorem iso_H (S) : (PSpace.relO1 S Axis).Isomorphic (F S).H :=
  (coords S).lineMap_isomorphic ((F S).reg_coord rfl)

variable {S T X Y Z : Scheme.{0}}

abbrev π (S) : Plane S ⟶ S := prod.fst

abbrev map (g : T ⟶ S) : Plane T ⟶ Plane S := prod.map g (𝟙 _)

theorem sq (g : T ⟶ S) : IsPullback (map g) (π T) (π S) g :=
  (IsPullback.of_prod_fst_with_id ..).flip

theorem map_F (g : T ⟶ S) : (F S).pull (map g) = F T := by
  rw [F, ← pull_comp, map, prod.map_snd, Category.comp_id]; rfl

abbrev flag (p : X ⟶ Plane S) : BFlag X := (F S).pull p

variable (p : X ⟶ Plane S)

theorem pull_flag (q : Y ⟶ Plane T) {a : Y ⟶ X} {g : T ⟶ S}
    (h : a ≫ p = q ≫ map g) : (flag p).pull a = flag q := by
  rw [flag, ← pull_comp, h, pull_comp, map_F]

theorem flag_coords : PSpace.HasCoords (p ≫ prod.snd) (flag p).coord := by
  rw [flag, show ((F S).pull p).coord = _ from funext ((F S).pull_coord p)]
  exact (coords S).comp p

abbrev SideLine (S : Scheme.{0}) := S ⨯ PSpace Side

theorem line_gen (S) :
    (PSpace.relO1 S Side).Generates (fun i : Axis => i.elim 0 (PSpace.relX S)) := by
  have h := PSpace.generates_relX S Side
  constructor
  · rintro (_|b)
    · exact LineBundle.reg_zero _
    · exact h.reg b
  · intro p
    obtain ⟨b,hb⟩ := h.exists_isUnit p
    exact ⟨some b,hb⟩

/-- Embedding of x = 0. -/
def line (S) : SideLine S ⟶ Plane S := prod.lift prod.fst (line_gen S).hom

@[reassoc (attr := simp)]
theorem line_π (S) : line S ≫ π S = prod.fst := prod.lift_fst ..

theorem eq_line (q : X ⟶ SideLine S) {c} (hc : PSpace.HasCoords (p ≫ prod.snd) c) :
    p = q ≫ line S ↔ p ≫ π S = q ≫ prod.fst ∧ c none = 0 ∧
      PSpace.HasCoords (q ≫ prod.snd) (fun b => c (some b)) := by
  rw [prod.hom_ext_iff, Category.assoc, line_π, Category.assoc,
    and_congr_right_iff]
  intro _
  rw [line, prod.lift_snd, eq_comm, ((line_gen S).hasCoords.comp q).eq_iff hc]
  simp only [PSpace.HasCoords, ← PSpace.rawMap_relX]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨by rw [← h]; simp, u, fun b => h (some b)⟩
  · rintro ⟨h,u,hu⟩
    exact ⟨u, by rintro (_|b); simp [h]; exact hu _⟩

instance (S) : Mono (line S) := by
  refine ⟨fun a b e => ?_⟩
  have h := flag_coords (a ≫ line S)
  obtain ⟨ea,_,ha⟩ := (eq_line _ _ h).mp rfl
  obtain ⟨eb,_,hb⟩ := (eq_line _ _ h).mp e
  exact prod.hom_ext (ea.symm.trans eb) (ha.unique hb)

abbrev side : (flag p).D 1 ⟶ SideLine S := (flag p).onLine (p ≫ π S) 1

theorem sq_line : IsPullback ((flag p).ι 1) (side p) p (line S) := by
  have hy := (flag p).reg_x.thick 1
  have e : (flag p).ι 1 ≫ p = side p ≫ line S := by
    have c := (flag_coords p).comp ((flag p).ι 1)
    rw [← Category.assoc] at c
    rw [pow_one] at hy
    rw [eq_line _ _ c, Category.assoc, side, onLine_fst]
    exact ⟨rfl, hy.eq_zero, onLine_hasCoords ..⟩
  refine .mk' e (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b w
  have c := (flag_coords p).comp a
  rw [← Category.assoc] at c
  have h : a.rawMap ((flag p).x ^ 1) = 0 := by
    rw [pow_one]
    exact ((eq_line _ _ c).mp w).2.1
  refine ⟨X.cutLift a h, X.cutLift_ι a h, ?_⟩
  rw [← cancel_mono (line S), Category.assoc, ← e, ← Category.assoc,
    X.cutLift_ι a h, w]

/-- The two specified points of the plane. -/
def corner (S) (b : Side) : S ⟶ Plane S := b.origin S ≫ line S

@[reassoc (attr := simp)]
theorem corner_π (S) (b) : corner S b ≫ π S = 𝟙 _ := by
  rw [corner, Category.assoc, line_π, Side.origin, prod.lift_fst]

theorem eq_corner (q : X ⟶ S) (b) {c} (hc : PSpace.HasCoords (p ≫ prod.snd) c) :
    p = q ≫ corner S b ↔ p ≫ π S = q ∧ c none = 0 ∧ c (some b) = 0 := by
  rw [corner, ← Category.assoc, eq_line _ _ hc, Category.assoc, Side.origin,
    prod.lift_fst, Category.comp_id, Category.assoc, prod.lift_snd]
  refine and_congr_right' (and_congr_right fun hx => ?_)
  constructor
  · intro h
    obtain ⟨u,hu⟩ := ((Side.coords b S).hasCoords.comp q).exists_scale h
    simpa using (hu b).symm
  · intro hb
    refine ((Side.coords b S).hasCoords.comp q).of_cross (fun x => ?_) ?_
    · obtain ⟨_|b,h⟩ := hc.exists_isUnit x
      · simp [hx] at h
      · exact ⟨b,h⟩
    · intro i j
      cases b <;> cases i <;> cases j <;> simp [hb]

theorem eq_corner_flag (q : X ⟶ S) (b) :
    p = q ≫ corner S b ↔ p ≫ π S = q ∧
      p.rawMap (F S).x = 0 ∧ p.rawMap ((F S).axis b) = 0 :=
  eq_corner _ _ _ ((coords S).comp p)

@[simp] theorem corner_x (S) (b) : (corner S b).rawMap (F S).x = 0 :=
  ((eq_corner_flag _ _ _).mp (Category.id_comp _).symm).2.1

@[simp] theorem corner_axis (S) (b) : (corner S b).rawMap ((F S).axis b) = 0 :=
  ((eq_corner_flag _ _ _).mp (Category.id_comp _).symm).2.2

@[simp] theorem corner_z (S) (b) : (corner S b).rawMap (F S).z = 1 := by
  rw [← pull_z]
  funext p
  apply z_one (b := b)
  · simp
  · simp

@[simp] theorem corner_other (S) (b) : (corner S b).rawMap ((F S).axis b.other) = 1 := by
  rw [← corner_z S b, show (F S).z = (F S).axis b + (F S).axis b.other by
    cases b; rfl; exact add_comm .., map_add, corner_axis, zero_add]

theorem _root_.OAI.NumberTheory.Transcendence.LineBundle.eq_one_of_reg_one {L : X.Line} (h : L.Reg 1) :
    L = 1 :=
  LineBundle.ext_unit fun x => ⟨1, h x, LineBundle.reg_one _ x, isUnit_one⟩

@[simp] theorem corner_H (S) (b) : (corner S b).lineMap (F S).H = 1 :=
  LineBundle.eq_one_of_reg_one (corner_z S b ▸ (F S).reg_z.pull (corner S b))

@[reassoc] theorem corner_map (g : T ⟶ S) (b) :
    corner T b ≫ map g = g ≫ corner S b := by
  rw [eq_corner_flag, Category.assoc, (sq g).w, corner_π_assoc,
    Scheme.Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply, ← pull_x, ← pull_axis,
    map_F, corner_x, corner_axis]
  exact ⟨rfl,rfl,rfl⟩

theorem sq_corner (b) :
    IsPullback ((flag p).κι b 1 1 ≫ (flag p).ι 1)
      ((flag p).κι b 1 1 ≫ (flag p).ι 1 ≫ p ≫ π S) p (corner S b) :=
  ((flag p).corner_pullback (p ≫ π S) b 1).paste_horiz (sq_line p)

end Deformation.Plane
end OAI.AlgebraicGeometry.FunctionFieldBSD
