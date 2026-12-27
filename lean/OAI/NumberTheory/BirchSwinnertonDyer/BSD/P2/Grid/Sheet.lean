module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore

/-!
# A sheet of equal profiles

Fix a presentation with arithmetic data.

* `sheet x a`: box with every arithmetic coordinate of width x, and
  specified marker widths a on every axis. All intervals starting at 0.
* `wire`, `canopy`: given a realization active on just one axis,
  the arithmetic wire obtained by replacing the arithmetic interval on
  that axis by a pole. Widths positive rational for jets and for entropy.
* Scores from lowering.

To evaluate a flag on an axis in a bigger realization, we just freeze
the other coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject

universe v u

namespace BSD.P2.Grid

open SharedCat Ops

/-! ## Widths -/

variable {I K : Type} {x y : ℝ}

section
variable {a b : K → ℚ}
def Wide (a : K → ℚ) : Prop := ∀ k, 0 < a k

def side (a : K → ℚ) : K → ℝ := fun k ↦ (a k : ℝ)

@[simp] lemma side_apply (a : K → ℚ) (k) : side a k = a k := rfl

@[simp] lemma side_zero : side (0 : K → ℚ) = 0 := by funext; simp

@[simp] lemma side_add (a b : K → ℚ) : side (a+b) = side a + side b := by funext; simp

@[simp] lemma side_le : side a ≤ side b ↔ a ≤ b :=
  forall_congr' fun _ ↦ Rat.cast_le

lemma side_nonneg (h : 0 ≤ a) : 0 ≤ side a := side_zero ▸ side_le.mpr h

lemma Wide.nonneg (h : Wide a) : 0 ≤ a := fun k ↦ (h k).le

lemma Wide.side_pos (h : Wide a) (k) : 0 < side a k := Rat.cast_pos.mpr (h k)

lemma Wide.mono (h : Wide a) (hle : a ≤ b) : Wide b := fun k ↦ (h k).trans_le (hle k)

lemma Wide.add (h : Wide a) (h' : 0 ≤ b) : Wide (a+b) := h.mono (le_add_of_nonneg_right h')

/-- Sheet on axes I. -/
def sheet (x : ℝ) (a : K → ℚ) : Box (Coord I K) :=
  Box.rows fun _ ↦ charge x (side a)

@[simp] lemma sheet_none (i : I) : sheet x a (i, none) = seg 0 x := rfl

@[simp] lemma sheet_some (i : I) (k) : sheet x a (i,some k) = seg 0 (a k) := rfl

@[simp] lemma sheet_row (i : I) : (sheet x a).row i = charge x (side a) := rfl

@[simp] lemma sheet_zero : sheet (I := I) 0 (0 : K → ℚ) = 0 := by
  simp only [sheet,side_zero,charge_zero]
  rfl

lemma sheet_mono (h : x ≤ y) (hab : a ≤ b) : sheet (I := I) x a ≤ sheet y b :=
  Box.rows_mono fun _ ↦ charge_mono h (side_le.mpr hab)

lemma sheet_add (hx : 0 ≤ x) (ha : 0 ≤ a) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    sheet (I := I) x a + sheet y b = sheet (x+y) (a+b) := by
  unfold sheet; rw [side_add,← charge_add_charge hx (side_nonneg ha) hy (side_nonneg hb)]; rfl

structure Page (I K : Type) where
  x : I → ℝ
  pos : ∀ i, 0 < x i
  a : I → K → ℚ
  wide : ∀ i, Wide (a i)

namespace Page

def box (π : Page I K) : Box (Coord I K) :=
  Box.rows fun i ↦ charge (π.x i) (side (π.a i))

@[simp] lemma box_none (π : Page I K) (i : I) :
    π.box (i,none) = seg 0 (π.x i) := rfl

@[simp] lemma box_some (π : Page I K) (i k) :
    π.box (i,some k) = seg 0 (π.a i k) := rfl

def uniform (I) (hx : 0 < x) (ha : Wide a) : Page I K where
  x _ := x
  pos _ := hx
  a _ := a
  wide _ := ha

@[simp] lemma box_uniform (hx : 0 < x) (ha : Wide a) :
    (uniform I hx ha).box = sheet x a := rfl

end Page

variable [Fintype K]

def area (a : K → ℚ) : ℝ := ∏ k, max (side a k) 0

lemma area_nonneg (a : K → ℚ) : 0 ≤ area a :=
  Finset.prod_nonneg fun _ _ ↦ le_max_right _ _

lemma area_eq (ha : 0 ≤ a) : area a = ∏ k, side a k :=
  Finset.prod_congr rfl fun k _ ↦ max_eq_left (side_nonneg ha k)

lemma Wide.area_pos (ha : Wide a) : 0 < area a := by
  rw [area_eq ha.nonneg]
  exact Finset.prod_pos fun k _ ↦ ha.side_pos k

lemma wide_of_pos (h : 0 < area a) : Wide a := by
  intro k
  by_contra! hk
  exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ k)
    (max_eq_right (Rat.cast_nonpos.mpr hk)))

lemma sheet_axis (i : I) : (sheet x a).volOn (axis i) = max x 0 * area a := by
  rw [Box.volOn_axis,sheet_row,charge_vol]; rfl

lemma sheet_axes (s : Finset I) : (sheet x a).volOn (axes s) = (max x 0 * area a)^s.card := by
  rw [Box.volOn_axes,← Finset.prod_const]
  simp [charge_vol,area]

lemma sheet_volume [Fintype I] : (sheet (I := I) x a).vol =
    (max x 0 * area a)^Fintype.card I := by
  simpa [Box.vol] using sheet_axes (x := x) (a := a) (Finset.univ : Finset I)

end

variable [Fintype K]
/-! ## Unary wires -/

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  {P : Presentation (Coord I K)} (r : Arithmetic P)
  {i : I} (M : Realization P (axis i) X)
  {p q : Pole} {a b : K → ℚ}

def wire (p : Pole) (a : K → ℚ) : Subobject X :=
  r.wire M.model i p (sheet 1 a)

def canopy (p : Pole) (a : K → ℚ) : Roof X :=
  ⟨wire r M p a,r.fin_wire M.model i p (sheet 1 a)⟩

@[simp] lemma canopy_cut : (canopy r M p a).cut = wire r M p a := rfl

lemma wire_mono (hp : p ≤ q) (ha : a ≤ b) : wire r M p a ≤ wire r M q b :=
  r.wire_compare M.model (by simp) hp (fun _ _ _ ↦ sheet_mono le_rfl ha _)

lemma wire_eq {B : Box (Coord I K)} (h : ∀ k, B (i,some k) = seg 0 (a k)) :
    wire r M p a = r.wire M.model i p B := by
  refine r.wire_box_congr _ ?_ p
  rintro ⟨j,k⟩ hj ne
  simp only [mem_axis] at hj
  subst j
  cases k
  · exact absurd rfl ne
  · exact (h _).symm

lemma wire_sheet (x : ℝ) : wire r M p a = r.wire M.model i p (sheet x a) :=
  wire_eq r M (fun _ ↦ rfl)

lemma wire_H : wire r M (x • Pole.H) a = M.W (sheet x a) := by
  rw [wire_sheet _ _ x]
  exact r.wire_H_of_eq M.model (by simp) rfl

@[simp] lemma rsize_wire :
    rsize (wire r M p a) = M.density * area a * max p.width 0 := by
  rw [wire_sheet _ _ p.width,Arithmetic.wire,
    show (sheet (I := I) p.width a).put (i,none) (seg 0 p.width) = _ from
      Box.put_self (A := sheet p.width a)]
  rw [← M.model_density]
  change M.model.size (M.model.push _ (M.model.W _)) = _
  rw [M.model.size_push (r.isUnit_τ M.model (by simp) _) (M.model.fin_W _),
    M.model.size_W,sheet_axis]
  ring

lemma wire_bot (h : p.width ≤ 0) : wire r M p a = ⊥ :=
  r.wire_bot M.model (by simp) h _

variable {D : Finset (Coord I K)}

section
variable [DecidableEq (Coord I K)] (M : Realization P D X) (hi : axis i ⊆ D)

lemma wire_freeze_eq {B : Box (Coord I K)} (h : ∀ k, B (i,some k) = seg 0 (a k)) :
    wire r (M.freeze hi B) p a = r.wire M.model i p B := by
  rw [wire_eq _ _ h, M.freeze_model, r.wire_freeze M.model (by simp), Box.mix_self]

lemma wire_freeze :
    wire r (M.freeze hi (sheet x a)) p a = r.wire M.model i p (sheet x a) :=
  wire_freeze_eq _ _ _ (fun _ ↦ rfl)

lemma canopy_freeze (π : Page I K) :
    canopy r (M.freeze hi π.box) (π.x i • Pole.H) (π.a i) = M.roof π.box := by
  apply Roof.ext
  rw [canopy_cut, wire_freeze_eq r M hi (π.box_some i)]
  exact r.wire_H_of_eq M.model (hi (by simp)) rfl

end

namespace Intertwines

variable {M : Realization P D X} {N : Realization P D Y} {f : X ⟶ Y}

omit [Fintype K] in
lemma comm_pole (h : Intertwines M N f) (hi : (i,none) ∈ D) (p) :
    (r.τ M.model i p : End X) ≫ f = f ≫ (r.τ N.model i p : End Y) :=
  h.comm_X (r.live_pole hi p)

omit [Fintype K] in
lemma push_model_wire (h : Intertwines M N f) (hi : (i,none) ∈ D) (p B) :
    push f (r.wire M.model i p B) ≤ r.wire N.model i p B := by
  simp only [Arithmetic.wire,Realization.model_gauge,Realization.model_W,subGauge_push]
  rw [← push_comp,h.comm_pole r hi,push_comp]
  exact push_mono _ (h.push_W _)

lemma push_wire {M : Realization P (axis i) X} {N : Realization P (axis i) Y}
    (h : Intertwines M N f) (p a) :
    push f (wire r M p a) ≤ wire r N p a :=
  h.push_model_wire r (by simp) p _

end Intertwines

/-! ## Pole flags -/


/-- Wire below a fixed pole. -/
structure Well (R : Roof X) (p : Pole) where
  W : Pole → Subobject X
  rate : ℝ
  mono : Monotone W
  top : W p = R.cut
  law {q : Pole} : q ≤ p → rsize (W q) = rate * q.width⁺

variable [SubobjectComplete C]

namespace Well

variable {R : Roof X} (F : Well R p) {d : Pole} (hd : 0 < d)

def drop (hd : 0 < d) (t : ℝ) : UnderRoof R :=
  ⟨F.W (p - t⁺ • d),
    (F.mono (sub_le_self _ (smul_nonneg (posPart_nonneg _) hd.le))).trans_eq F.top⟩

omit [SubobjectComplete C] in
@[simp] lemma drop_cut (t) : (F.drop hd t).cut = F.W (p - t⁺ • d) := rfl

open Filter Topology

lemma drop_size (t) : size (F.drop hd t) = F.rate * (p.width - t⁺ * d.width)⁺ := by
  rw [UnderRoof.size_eq, drop_cut, F.law
    (sub_le_self _ (smul_nonneg (posPart_nonneg _) hd.le)), Pole.width_sub, Pole.width_smul]

lemma zero : F.drop hd 0 = ⊤ := UnderRoof.ext (by simp [F.top])

lemma empty {t} (h : p.width / d.width ≤ t) : F.drop hd t = ⊥ := by
  have le : p.width ≤ t⁺ * d.width :=
    (div_le_iff₀ (Pole.width_pos hd)).mp (h.trans (le_posPart _))
  rw [← size_eq_zero, drop_size, posPart_eq_zero.mpr (sub_nonpos.mpr le), mul_zero]

def score (hd : 0 < d) : Score (UnderRoof R) where
  level := F.drop hd
  left t := by
    have anti : Antitone (F.drop hd) :=
      fun _ _ h ↦ F.mono (sub_le_sub_left (smul_le_smul_of_nonneg_right (posPart_mono h) hd.le) _)
    apply (le_iInf₂ fun _ h ↦ anti h.le).eq_or_lt.resolve_right
    intro e
    have c : Continuous (fun s ↦ size (F.drop hd s)) := by
      simp only [drop_size, posPart_def]
      fun_prop
    exact (size_strictMono e).not_ge
      (ge_of_tendsto (c.continuousWithinAt (s := Set.Iio t) (x := t))
        (eventually_mem_nhdsWithin.mono fun s hs ↦ size_mono (iInf₂_le s hs)))
  exhaustive := top_unique (le_iSup_of_le 0 (F.zero hd).ge)
  separates := bot_unique (iInf_le_of_le _ (F.empty hd le_rfl).le)

lemma const_le : Score.const 0 ≤ F.score hd :=
  (Score.const_le_iff _).mpr (F.zero hd)

lemma le_const : F.score hd ≤ Score.const (p.width / d.width) :=
  (Score.le_const_iff _).mpr (bot_unique (iSup₂_le fun _ h ↦ (F.empty hd h.le).le))

lemma bounded : (F.score hd).Bounded :=
  ⟨_,_,F.const_le hd,F.le_const hd⟩

end Well

variable (p a) {d : Pole}

def well : Well (canopy r M p a) p where
  W q := wire r M q a
  rate := M.density * area a
  mono _ _ h := wire_mono _ _ h le_rfl
  top := rfl
  law _ := rsize_wire ..

def depth (hd : 0 < d) := (well r M p a).score hd

@[simp] lemma depth_cut (hd : 0 < d) (t) :
    ((depth r M p a hd).level t).cut = wire r M (p - t⁺ • d) a := rfl

lemma depth_bounded (hd : 0 < d) : (depth r M p a hd).Bounded :=
  (well r M p a).bounded hd

end BSD.P2.Grid

namespace BSD.P2.Grid.Realization
open SharedCat Ops

variable {d : Type} {P : Presentation d} {D : Finset d}
variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X : C}

variable (M : Realization P D X)

lemma size_unit : rsize (M.W (Box.cube 1)) = M.density := by
  rw [M.size_W]
  simp [Box.volOn,Box.cube]

lemma ext_W_eval {M N : Realization P D X}
    (h : ∀ B, M.W B = N.W B) (e : M.eval = N.eval) : M = N := by
  have hd : M.density = N.density := by rw [← M.size_unit,h,N.size_unit]
  replace h := funext h
  cases M; cases N
  cases hd; cases h; cases e
  rfl

variable [DecidableEq d] {D₁ D₂ : Finset d}

lemma freeze_self (B) : M.freeze (Finset.Subset.rfl) B = M := by
  refine ext_W_eval (fun A ↦ ?_) rfl
  rw [freeze_W]
  exact le_antisymm (M.W_compare fun _ hi ↦ (Box.mix_mem hi).le)
    (M.W_compare fun _ hi ↦ (Box.mix_mem hi).ge)

lemma freeze_twice (h : D₁ ⊆ D) (h' : D₂ ⊆ D₁) (B C) :
    (M.freeze h B).freeze h' C = M.freeze (h'.trans h) (Box.mix D₁ C B) := by
  refine ext_W_eval (fun A ↦ ?_) rfl
  rw [freeze_W,freeze_W,freeze_W]
  apply congrArg M.W
  funext i
  by_cases hi : i ∈ D₂
  · simp [hi,h' hi]
  · by_cases hj : i ∈ D₁ <;> simp [hi,hj]

lemma freeze_freeze (h : D₁ ⊆ D) (h' : D₂ ⊆ D₁) (B) :
    (M.freeze h B).freeze h' B = M.freeze (h'.trans h) B := by
  rw [freeze_twice,Box.mix_self]

lemma intertwines_freeze (h : D₁ ⊆ D) {B C : Box d}
    (hle : ∀ i ∈ D, i ∉ D₁ → B i ≤ C i) :
    Intertwines (M.freeze h B) (M.freeze h C) (𝟙 X) where
  push_W A := by
    rw [push_id]
    refine M.W_compare fun i hi ↦ ?_
    by_cases h : i ∈ D₁
    · simp [h]
    · simpa only [Box.mix_notMem h] using hle i hi h
  comm_X _ := by simp

end BSD.P2.Grid.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
