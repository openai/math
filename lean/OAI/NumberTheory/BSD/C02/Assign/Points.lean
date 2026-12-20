module

public import OAI.NumberTheory.BSD.C02.Assign.Expand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign
open HeckeWeil G AR

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ}

local notation "F" => palette C ρ

namespace Stamp

variable (s : Stamp L A) (W : RowWeb I C)

def invariant : Set (s.Raw W) := {x | s.Good x}

theorem link_isometry (p : s.Link s) : Isometry (p.on (W := W)) :=
  Isometry.of_dist_eq (W.dist_move _ _)

theorem invariant_closed : IsClosed (s.invariant W) := by
  have : s.invariant W = ⋂ p : s.Link s, {x | p.on x = x} :=
    Set.ext fun _ => by rw [Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_iInter fun p => isClosed_eq (link_isometry _ _ p).continuous continuous_id

theorem invariant_convex :
    Transcendence.Schanuel.CAT.Geoconvex (s.invariant W) := by
  intro x hx y hy t p
  rw [(link_isometry _ _ p).map_chord, hx p, hy p]

/-- Canonical choice of expansion to the default stamp. -/
def total : s.Plan (front L A) := Classical.choice (Plan.exists_full s (full_front L A))

end Stamp

namespace Profile
open Stamp

variable {W : RowWeb I C}

/-- Enlarged points based at a profile. -/
structure Point [W.TrayData] [W.Trays] (_P : Profile L W) (A : F) where
  /-- Default raw coordinates. -/
  val : (front L A).Raw W
  val_good : (front L A).Good val

export Point (val val_good)

variable [W.TrayData] [W.Trays] {P : Profile L W} {s t : Stamp L A}

theorem ext {X Y : P.Point A} (h : val X = val Y) : X = Y := by
  cases X; cases Y; cases h; rfl

theorem range_val : Set.range (val : P.Point A → _) = (front L A).invariant W :=
  Set.ext fun _ => ⟨by rintro ⟨X,rfl⟩; exact X.val_good, fun h => ⟨⟨_,h⟩,rfl⟩⟩

instance : Zero (P.Point A) := ⟨⟨_,good_origin P _⟩⟩

instance : MetricSpace (P.Point A) :=
  MetricSpace.induced val (fun _ _ => ext) inferInstance

theorem isometry_val : Isometry (val : P.Point A → _) :=
  Isometry.of_dist_eq fun _ _ => rfl

instance : Cat (P.Point A) where
  comparison := Transcendence.Schanuel.CAT.Geoconvex.of_range
    (by rw [range_val]; exact invariant_convex _ _) isometry_val
  complete := isometry_val.isUniformInducing.completeSpace
    (by rw [range_val]; exact (invariant_closed ..).isComplete)

instance : LE (P.Point A) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (P.Point A) := ⟨fun x y => x.val < y.val⟩
instance : Min (P.Point A) := ⟨fun x y => ⟨_,x.val_good.inf y.val_good⟩⟩
instance : Max (P.Point A) := ⟨fun x y => ⟨_,x.val_good.sup y.val_good⟩⟩

instance : Lattice (P.Point A) :=
  Function.Injective.lattice val (fun _ _ => ext) .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : WBT (P.Point A) where
  len x := len x.val - len ((front L A).form P 0)
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := by
    change (len (x.val ⊓ y.val) - _) + (len (x.val ⊔ y.val) - _) =
      (len x.val - _) + (len y.val - _)
    rw [sub_add_sub_comm, len_val, ← sub_add_sub_comm]
  len_zero := sub_self _
  shift x r := ⟨_,x.val_good.shift r⟩
  rate := rate ((front L A).Raw W)
  rate_nonneg := rate_nonneg (X := (front L A).Raw W)
  shift_zero x := ext (shift_zero x.val)
  shift_shift x r t := ext (shift_shift x.val r t)
  len_shift x r := by
    change len (shift x.val r) - _ = len x.val - _ + _
    rw [len_shift, add_sub_right_comm]
  shift_mono r x y h := shift_mono r (show x.val ≤ y.val from h)
  monotone_shift x _ _ h := monotone_shift x.val h
  dist_sq_shift x y r := by
    change dist (shift x.val r) y.val ^ 2 = dist x.val y.val ^ 2 +
      2 * r * ((len x.val - _) - (len y.val - _)) + _
    rw [sub_sub_sub_cancel_right, dist_sq_shift]
  dist_sq_sort x y z w := dist_sq_sort x.val y.val z.val w.val

/-- `x` at stamp `s` represents point `X`. -/
structure Rep (s : Stamp L A) (x : s.Raw W) (X : P.Point A) : Prop where
  good : s.Good x
  eq : s.total.expand x = val X

def give (P : Profile L W) (s : Stamp L A) (x : s.Raw W) (h : s.Good x) : P.Point A :=
  ⟨_, s.total.good h⟩

theorem give_rep (P : Profile L W) (s : Stamp L A) (x : s.Raw W) (h : s.Good x) :
    Rep s x (P.give s x h) := ⟨h,rfl⟩

theorem val_rep (X : P.Point A) : Rep (front L A) (val X) X :=
  ⟨val_good X, (Plan.independent _ _ (val_good X)).trans (Plan.refl_expand _)⟩

namespace Rep

variable {x y : s.Raw W} {X Y : P.Point A}

theorem push_iff (p : s.Plan t) (h : s.Good x) : Rep t (p.expand x) X ↔ Rep s x X := by
  have e : t.total.expand (p.expand x) = s.total.expand x := by
    rw [← Plan.trans_expand]
    exact Plan.independent _ _ h
  exact ⟨fun hx => ⟨h, e.symm.trans hx.eq⟩, fun hx => ⟨p.good h, e.trans hx.eq⟩⟩

theorem push (hx : Rep s x X) (p : s.Plan t) : Rep t (p.expand x) X :=
  (push_iff p hx.good).mpr hx

theorem link (hx : Rep s x X) (p : s.Link t) : Rep t (p.on x) X := by
  rw [← Plan.single_expand]; exact hx.push _

theorem dist_eq (hx : Rep s x X) (hy : Rep s y Y) : dist X Y = dist x y :=
  calc
    _ = dist (val X) (val Y) := rfl
    _ = _ := by rw [← hx.eq, ← hy.eq, Plan.dist_expand]

theorem eq_iff (hx : Rep s x X) (hy : Rep s y Y) : X = Y ↔ x = y := by
  rw [← dist_eq_zero, dist_eq hx hy, dist_eq_zero]

theorem uniq (hx : Rep s x X) (hy : Rep s x Y) : X = Y :=
  (hx.eq_iff hy).mpr rfl

theorem congr (hx : Rep s x X) (hy : Rep s y Y) (e : x = y) : X = Y :=
  (hx.eq_iff hy).mpr e

theorem same (hx : Rep s x X) (hy : Rep s y X) : x = y :=
  (hx.eq_iff hy).mp rfl

theorem origin (P : Profile L W) (s : Stamp L A) : Rep s (s.form P 0) (0 : P.Point A) :=
  ⟨good_origin P s, Plan.expand_origin P _⟩

theorem inf (hx : Rep s x X) (hy : Rep s y Y) : Rep s (x ⊓ y) (X ⊓ Y) :=
  ⟨hx.good.inf hy.good, (Plan.expand_inf ..).trans (congrArg₂ _ hx.eq hy.eq)⟩

theorem le_iff (hx : Rep s x X) (hy : Rep s y Y) : X ≤ Y ↔ x ≤ y := by
  rw [← inf_eq_left, (hx.inf hy).eq_iff hx, inf_eq_left]

theorem sup (hx : Rep s x X) (hy : Rep s y Y) : Rep s (x ⊔ y) (X ⊔ Y) :=
  ⟨hx.good.sup hy.good, (Plan.expand_sup ..).trans (congrArg₂ _ hx.eq hy.eq)⟩

theorem shift (hx : Rep s x X) (r) : Rep s (shift x r) (shift X r) :=
  ⟨hx.good.shift r, (Plan.expand_shift ..).trans (congrArg (AR.shift · r) hx.eq)⟩

theorem len_eq (hx : Rep s x X) : len X = len x - len (s.form P 0) := by
  change len (val X) - len ((front L A).form P 0) = _
  rw [← hx.eq, ← s.total.expand_origin P, Plan.len_expand, Plan.len_expand]

end Rep

theorem exists_read (h : s.Full) (X : P.Point A) : ∃ x, Rep s x X :=
  ⟨_, (val_rep X).push (Classical.choice (Plan.exists_full _ h))⟩

/-- Read at any full stamp. -/
def read (h : s.Full) (X : P.Point A) : s.Raw W := (exists_read h X).choose

theorem read_rep (h : s.Full) (X : P.Point A) : Rep s (read h X) X :=
  (exists_read h X).choose_spec

theorem Rep.read_eq {x : s.Raw W} {X : P.Point A}
    (hx : Rep s x X) (h : s.Full) : read h X = x :=
  (read_rep h X).same hx

theorem read_isometry (P : Profile L W) (h : s.Full) :
    Isometry (read h : P.Point A → _) :=
  Isometry.of_dist_eq fun X Y => ((read_rep h X).dist_eq (read_rep h Y)).symm

/-! ## Gate and tensor -/

def act (g : A ⟶ᵍ B) (X : P.Point A) : P.Point B :=
  P.give ((front L A).gate g) (val X) ((val_good X).gate g)

def ten (X : P.Point A) (Y : P.Point B) : P.Point (A ▣ B) :=
  P.give ((front L A).prod (front L B)) (W.ten (val X) (val Y)) ((val_good X).prod (val_good Y))

theorem Rep.act {x : s.Raw W} {X : P.Point A} (hx : Rep s x X) (g : A ⟶ᵍ B) :
    Rep (s.gate g) x (act g X) := by
  apply (push_iff (s.total.gate g) (hx.good.gate g)).mp
  change Rep ((front L A).gate g) (s.total.expand x) _
  rw [hx.eq]
  exact give_rep _ _ _ _

theorem Rep.ten {t : Stamp L B} {x : s.Raw W} {y : t.Raw W}
    {X : P.Point A} {Y : P.Point B} (hx : Rep s x X) (hy : Rep t y Y) :
    Rep (s.prod t) (W.ten x y) (ten X Y) := by
  apply (push_iff (s.total.prod t.total) (hx.good.prod hy.good)).mp
  rw [Plan.prod_expand, hx.eq, hy.eq]
  exact give_rep _ _ _ _

end Profile

namespace Stamp

/-- Simplified chart for a plain register (no legs). -/
@[implicit_reducible] def plain (L : C.kind → Slot) (A : F) (e : A.rack.Iso 1) : Stamp L A :=
  complete A 1 e A.row A.allowed A.row (Row.prodUnit _)
    (fun _ =>
      { toFun := fun d => ⟨d,e⟩
        invFun := Tag.base
        left_inv := fun _ => rfl
        right_inv := fun _ =>
          Tag.ext rfl (Rack.Iso.ext fun i => Empty.elim (e.pos i)) })

theorem full_plain (L : C.kind → Slot) (A : F) (e : A.rack.Iso 1) :
    (plain L A e).Full :=
  full_complete _ _ _ _ _ _ _ _

theorem form_plain {W : RowWeb I C} (P : Profile L W) (e : A.rack.Iso 1)
    (x : W 1 A.row) : (plain L A e).form P x = x := by
  change W.reindex (Row.prodUnit _) (W.ltensor x (P.y 1)) = _
  rw [P.one]
  exact W.ltensor_unit x

namespace Link

variable {D E : palette C ρ}

private def par (s : Stamp L A) (t : Stamp L B) (g : A ⟶ᵍ D) (h : B ⟶ᵍ E) :
    ((s.prod t).gate (g ⊠ᵍ h)).Link ((s.gate g).prod (t.gate h)) where
  e := .refl _
  out := .refl _
  iso := .refl _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (_|_) <;> rfl))
  pack _ _ _ := rfl

private def swap (s : Stamp L A) (t : Stamp L B) :
    ((s.prod t).gate ((F).swap A B)).Link (t.prod s) where
  e := .swap s.n t.n
  out := Row.prodComm _ _
  iso := Row.prodComm _ _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (_|_) <;> rfl))
  pack _ _ _ := rfl

private def assoc (s : Stamp L A) (t : Stamp L B) (u : Stamp L D) :
    (((s.prod t).prod u).gate ((F).assoc A B D)).Link (s.prod (t.prod u)) where
  e := .assoc s.n t.n u.n
  out := Row.prodAssoc _ _ _
  iso := Row.prodAssoc _ _ _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (_|(_|_)) <;> rfl))
  pack _ _ _ := rfl

private def unitor (s : Stamp L A) :
    ((s.prod (plain L (F).unit (.refl 1))).gate ((F).unitor A)).Link s where
  e := .rightUnit s.n
  out := Row.prodUnit _
  iso := Row.prodUnit _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext fun _ => rfl)
  pack _ _ _ := rfl

end Link
end Stamp

namespace Profile
open Stamp

variable {W : RowWeb I C} [W.TrayData] [W.Trays] (P : Profile L W)

set_option backward.isDefEq.respectTransparency false in
theorem rep_plain_zero (A : F) (e : A.rack.Iso 1) :
    Rep (plain L A e) 0 (0 : P.Point A) := by
  have h := Rep.origin P (plain L A e)
  rw [form_plain] at h
  exact h

/-- The enlarged web. -/
@[implicit_reducible] def web (ρ : Roster I) : Web (palette C ρ) where
  Pt := P.Point
  act := act
  ten := ten
  act_id {A} x :=
    (val_rep x).uniq ((val_rep x).act ((palette C ρ).id A)) |>.symm
  act_seq g h x :=
    ((val_rep x).act (g ≫ᵍ h)).uniq (((val_rep x).act g).act h)
  act_par g h x y := by
    have xx := val_rep x; have yy := val_rep y
    exact (((xx.ten yy).act (g ⊠ᵍ h)).link (Link.par _ _ g h)).congr
      ((xx.act g).ten (yy.act h)) (W.move_refl _)
  act_swap x y := by
    have xx := val_rep x; have yy := val_rep y
    exact (((xx.ten yy).act _).link (Link.swap _ _)).congr (yy.ten xx) (W.move_swap _ _)
  act_assoc x y z := by
    have xx := val_rep x; have yy := val_rep y; have zz := val_rep z
    exact ((((xx.ten yy).ten zz).act _).link (Link.assoc _ _ _)).congr
      (xx.ten (yy.ten zz)) (W.move_assoc _ _ _)
  act_unitor x := by
    have xx := val_rep x
    have yy := rep_plain_zero P (palette C ρ).unit (.refl 1)
    exact (((xx.ten yy).act _).link (Link.unitor _)).congr xx (W.move_rightUnit _)
  act_zero {A _} g :=
    ((Rep.origin P (front L A)).act g).uniq (Rep.origin P ((front L A).gate g))
  dist_act g x y :=
    (((val_rep x).act g).dist_eq ((val_rep y).act g))
  ten_zero A B := by
    refine ((Rep.origin P (front L A)).ten (Rep.origin P (front L B))).congr
      (Rep.origin P _) ?_
    rw [← form_prod, W.ltensor_zero]
  dist_ten_r x y z :=
    (((val_rep x).ten (val_rep z)).dist_eq ((val_rep y).ten (val_rep z))).trans
      (W.dist_ten_r ..)

instance : CompleteCat (P.web ρ) where
  comparison A := Cat.comparison (X := P.Point A)
  complete A := Cat.complete (X := P.Point A)

instance : Lat (P.web ρ) where
  kit A := LatKit.of (P.Point A)
  rate_one A := W.rate_one (front L A).n.rack (front L A).row
  act_inf g x y := by
    have xx := val_rep x; have yy := val_rep y
    exact ((xx.inf yy).act g).uniq ((xx.act g).inf (yy.act g))
  act_shift g x r := by
    have xx := val_rep x
    exact ((xx.shift r).act g).uniq ((xx.act g).shift r)
  inf_ten x y z := by
    have xx := val_rep x; have yy := val_rep y; have zz := val_rep z
    exact ((xx.inf yy).ten zz).congr ((xx.ten zz).inf (yy.ten zz)) (W.inf_ten ..)
  sup_ten x y z := by
    have xx := val_rep x; have yy := val_rep y; have zz := val_rep z
    exact ((xx.sup yy).ten zz).congr ((xx.ten zz).sup (yy.ten zz)) (W.sup_ten ..)
  shift_ten x r y := by
    have xx := val_rep x; have yy := val_rep y
    exact ((xx.shift r).ten yy).congr ((xx.ten yy).shift r) (W.shift_ten ..)

instance [W.Orthogonal] : TrivialCenter (P.web ρ) where
  center {A} x h := by
    have xx := val_rep x
    have zz := Rep.origin P (front L A)
    have ll : len (val x) - len ((front L A).form P 0) = 0 := xx.len_eq.symm.trans h
    unfold Center size
    rw [← (P.web ρ).ten_zero A A]
    calc
      _ = dist (W.ten (val x) (val x))
            (W.ten ((front L A).form P 0) ((front L A).form P 0)) ^ 2 :=
        congrArg (· ^ 2) ((xx.ten xx).dist_eq (zz.ten zz))
      _ = 2 * dist (val x) ((front L A).form P 0) ^ 2 := by
        rw [RowWeb.Orthogonal.sq, ll, mul_zero, add_zero, two_mul]
      _ = _ := congrArg (fun t => 2 * t ^ 2) (xx.dist_eq zz).symm

end Profile
end OAI.NumberTheory.BSD.C02.Assign
