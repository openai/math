module

public import OAI.NumberTheory.BSD.C02.Mosaic.Exhaust
public import OAI.NumberTheory.BSD.C02.Mosaic.OnWeb
public import OAI.NumberTheory.BSD.C02.Mosaic.Pack

/-!
# Local references as tiles

Row points here are capped scores. We exhaust them by scalar
windows and use eventual semantics in a product of representations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open HeckeWeil.AR Atom Wire Filter
variable {F : Frame} [Copies F] (W : Web F) [Lat W] [Blocks W] {a b : Atom F}
    {s t : ℝ} {I : Slots}

namespace Scores

theorem diag_anchor (A : F) (I : Slots) (s : ℝ) :
    Win.diag I (anchor s : W A) = anchor s := stack_anchor ..

omit [Copies F] [Blocks W] in
theorem anchor_le (a : Atom F) (h : s ≤ t) :
    (anchor s : W a.reg) ≤ anchor t := monotone_shift _ h

abbrev box (h : s ≤ t) (a : Atom F) := Win.box (anchor_le W a h)

theorem mem (a : Atom F) (s t : ℝ) (x : W (reg I a)) :
    x ∈ Set.Icc (Win.diag I (anchor s)) (Win.diag I (anchor t)) ↔ InCap s t x := by
  rw [diag_anchor,diag_anchor]; rfl

theorem cap (h : s ≤ t) (x : box W h a I) : InCap s t x.val :=
  (mem ..).mp x.property

def iso (h : s ≤ t) (g : reg I a ⟶ᵍ reg I b) :
    box W h a I ≃o box W h b I where
  toFun x := ⟨g ▷ᵍ x.val, (mem ..).mpr ((cap W h x).gact _)⟩
  invFun y := ⟨g⁻¹ᵍ ▷ᵍ y.val,(mem ..).mpr ((cap W h y).gact _)⟩
  left_inv _ := Subtype.ext (W.inv_act ..)
  right_inv _ := Subtype.ext (W.act_inv ..)
  map_rel_iff' := le_act_iff ..

omit [Lat W] [Blocks W] in
theorem ctrl_refl (p : W (reg I a)) :
    F.ctrl I (fun _ => (Move.refl a).g) ▷ᵍ p = p := by
  simp [ctrl_id]

omit [Lat W] [Blocks W] in
theorem ctrl_trans' {c : Atom F} (u : I → Move a b) (v : I → Move b c) (p : W (reg I a)) :
    F.ctrl I (fun i => (v i).g) ▷ᵍ F.ctrl I (fun i => (u i).g) ▷ᵍ p =
    F.ctrl I (fun i => ((u i).trans (v i)).g) ▷ᵍ p := by
  rw [← Web.act_seq,ctrl_trans]; rfl

theorem ctrl_mix (u : Move a b) (g : I.GLQ) (p : W (reg I a)) :
    F.ctrl I (fun _ => u.g) ▷ᵍ mix I g p =
      mix I g (F.ctrl I (fun _ => u.g) ▷ᵍ p) := by
  rw [ctrl_const,Blocks.mix_act]

@[implicit_reducible]
def suite [Windows W] (h : s ≤ t) : Suite F where
  B := box W h
  linear _ := Win.box_linear _
  ctrl {_ _ I} u := iso W h (F.ctrl I (fun i => (u i).g))
  refl p := Subtype.ext (ctrl_refl _ p.val)
  trans u v p := Subtype.ext (ctrl_trans' _ u v p.val)
  perm v e p := Subtype.ext (ctrl_perm_array (fun j => (v j).g) e p.val)
  block u p := Subtype.ext (ctrl_block (fun i => (u i).g) (fun k => (p k).val))
  mix u g p := Subtype.ext (ctrl_mix _ u g p.val)

theorem block_cap (A : F) (I J : Slots) {p : I → W (arr J A)}
    (hp : ∀ i, Capped (p i)) : Capped (Win.block I J p) := by
  obtain ⟨s,h⟩ := (eventually_all.mpr (fun i => (hp i).eventually)).exists
  exact (inCap_stack I h).capped.gact _

theorem mix_cap (a : Atom F) (g : I.GLQ) (p : W (reg I a)) (hp : Capped p) :
    Capped (mix I g p) := by
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and hp.eventually).exists
  have e : -t ≤ t := (neg_nonpos.mpr ht).trans ht
  let q : box W e a I := ⟨p,(mem ..).mpr h⟩
  exact (cap W e ((box W e a).mix I g q)).capped

def bounded (A : F) : Sublattice (W A) where
  carrier := {p | Capped p}
  infClosed' := fun _ hp _ hq => Capped.inf hp hq
  supClosed' := fun _ hp _ hq => Capped.sup hp hq

abbrev row (a : Atom F) : Stack where
  Row I := bounded W (reg I a)
  perm e p := ⟨perm e _ ▷ᵍ p.val,Capped.gact p.property _⟩
  block {I J} p :=
    ⟨Win.block I J (fun i => (p i).val),block_cap _ _ _ _ (fun i => (p i).property)⟩

variable [Windows W]

def includeWindow (h : s ≤ t) (a : Atom F) :
    ((suite W h).tiles.row a).Hom (row W a) where
  app _ p := ⟨p.val,(cap W h p).capped⟩
  perm _ _ := rfl
  block _ := rfl

theorem cover (h : ∀ n : ℕ, -(n:ℝ) ≤ n) (p : row W a I) :
    ∀ᶠ n in atTop, p ∈ Set.range ((includeWindow W (h n) a).app I) := by
  have hp : Capped p.val := p.property
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hp.eventually] with n hn
  exact ⟨⟨p.val,(mem ..).mpr hn⟩,rfl⟩

@[implicit_reducible]
def exhaustion : Exhaustion F where
  row := row W
  ctrl {_ _ I} u p :=
    ⟨F.ctrl I (fun i => (u i).g) ▷ᵍ p.val, Capped.gact p.property _⟩
  mix {a I} g p := ⟨mix I g p.val, mix_cap W a g _ p.property⟩
  W n := suite W (show -(n:ℝ) ≤ n from
    (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _))
  incl _ := includeWindow W _
  inj _ _ _ _ _ h := Subtype.ext (without_expected_type congrArg Subtype.val h)
  inf _ _ := rfl
  sup _ _ := rfl
  incl_ctrl _ _ := rfl
  incl_mix _ _ := rfl
  covers p := cover W _ p

/-- Local reference tiles. -/
@[implicit_reducible]
def tiles := (exhaustion W).tiles

instance : (tiles W).Mixing := inferInstanceAs ((exhaustion W).tiles.Mixing)

@[implicit_reducible]
def onWeb : (tiles W).OnWeb W .score where
  score p := p.val
  inj h := Subtype.ext h
  cap p := p.property
  inf _ _ := rfl
  sup _ _ := rfl
  perm _ _ := rfl
  block _ := rfl
  ctrl _ _ := rfl
  mix _ _ := rfl
  op p q := ⟨ten p.val q.val, (Capped.gten p.property q.property).gact _⟩
  score_op _ _ := rfl
  one := ⟨0,capped_zero⟩
  score_one := rfl
  upper := by intro _ _ h; cases h

instance : (tiles W).Volume := (onWeb W).volume
instance : (tiles W).MixVol := (onWeb W).mixVol
instance : (tiles W).Tensor := (onWeb W).tensor

theorem rateRow (p : (tiles W).row a I) :
    (tiles W).rateRow p = (Shape.array I a).mass * len p.val := rfl

/-! ### Shift structure -/

variable {x y : Shape F}

def rowZero (a : Atom F) (I : Slots) : (tiles W).row a I := ⟨0,capped_zero⟩

def rowShift (s : ℝ) (p : (tiles W).row a I) : (tiles W).row a I :=
  ⟨shift p.val s,Capped.shift p.property _⟩

def zeroMap : (tiles W).Map (tiles W) where
  rowMap a := {
    app := fun I _ => rowZero W a I
    perm := fun _ _ => Subtype.ext (W.act_zero _).symm
    block := fun _ => Subtype.ext block_zero.symm
  }
  ctrl _ _ := Subtype.ext (W.act_zero _).symm

def shiftMap (s : ℝ) : (tiles W).Map (tiles W) where
  rowMap a := {
    app := fun _ => rowShift W s
    perm := fun _ _ => Subtype.ext (Lat.act_shift ..).symm
    block := fun {K I} p => Subtype.ext (by
      change shift (Win.block K I (fun k => (p k).val)) s =
          Win.block K I (fun k => shift (p k).val s)
      rw [Win.block,Win.block,Blocks.stack_shift,Lat.act_shift])
  }
  ctrl _ _ := Subtype.ext (Lat.act_shift ..).symm

theorem rateRow_zero : (tiles W).rateRow (rowZero W a I) = 0 := by
  simp [rateRow,rowZero]

theorem rateRow_shift (s : ℝ) (p : (tiles W).row a I) :
    (tiles W).rateRow (rowShift W s p) =
      (tiles W).rateRow p + (Shape.array I a).mass * s := by
  rw [rateRow,rateRow]
  change _ * len (shift p.val s) = _
  rw [len_shift,Lat.rate_one,one_mul,mul_add]

theorem len_shiftMap (s : ℝ) (p : (tiles W).Pt x) :
    len ((shiftMap W s).app p) = len p + x.mass * s := by
  rw [Tiles.len_view,Tiles.len_view]
  change ∑ i, (tiles W).rateRow (rowShift W s (p.view i)) = _
  simp only [rateRow_shift,Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← (Chart.base x).cover.mass]

instance : Zero ((tiles W).Pt x) := ⟨⟨fun _ => rowZero W _ _⟩⟩

instance : ShiftLat ((tiles W).Pt x) where
  shift p s := (shiftMap W s).app p
  rate := x.mass
  rate_nonneg := x.mass_pos.le
  shift_zero _ := Tiles.Pt.ext (funext fun _ => Subtype.ext (shift_zero _))
  shift_shift _ _ _ := Tiles.Pt.ext (funext fun _ => Subtype.ext (shift_shift ..))
  len_zero := by
    rw [Tiles.len_view]
    exact Finset.sum_eq_zero (fun _ _ => rateRow_zero W)
  len_shift p s := len_shiftMap W s p
  shift_mono s := fun _ _ h i => shift_mono s (h i)
  monotone_shift p := fun _ _ h i => monotone_shift (p.view i).val h

theorem capped (p : (tiles W).Pt x) : Capped p := by
  have h (i) := Capped.eventually (p.view i).property
  obtain ⟨s,k⟩ := (eventually_all.mpr h).exists
  exact ⟨-s,s,fun i => (k i).1,fun i => (k i).2⟩

theorem zeroMap_app (p : (tiles W).Pt x) : (zeroMap W).app p = 0 := rfl

theorem shiftMap_app (s : ℝ) (p : (tiles W).Pt x) : (shiftMap W s).app p = shift p s := rfl

theorem join_zero (C : Chart x) :
    (tiles W).join C (fun _ => rowZero W _ _) = 0 :=
  ((zeroMap W).join C (fun _ => rowZero W _ _)).symm

theorem join_shift (C : Chart x) (p : (tiles W).View C) (s : ℝ) :
    (tiles W).join C (fun i => rowShift W s (p i)) = shift ((tiles W).join C p) s :=
  ((shiftMap W s).join C p).symm

theorem single_zero :
    (tiles W).single (rowZero W a I) = 0 := join_zero W _

theorem single_shift (p : (tiles W).row a I) (s : ℝ) :
    (tiles W).single (rowShift W s p) = shift ((tiles W).single p) s := join_shift W _ _ _

@[simp] theorem pair_zero :
    (tiles W).pair (0 : (tiles W).Pt x) (0 : (tiles W).Pt y) = 0 :=
  ((zeroMap W).pair 0 0).symm

theorem pair_shift (p : (tiles W).Pt x) (q : (tiles W).Pt y) (s : ℝ) :
    (tiles W).pair (shift p s) (shift q s) = shift ((tiles W).pair p q) s :=
  ((shiftMap W s).pair p q).symm

theorem unit_zero : (tiles W).unit = 0 := single_zero W

@[simp] theorem box_zero :
    (tiles W).box (0 : (tiles W).Pt x) (0 : (tiles W).Pt y) = 0 := by
  rw [Tiles.box,← join_zero W ((Chart.base x).box (Chart.base y))]
  exact congrArg _ (funext fun _ => Subtype.ext ten_zero)

theorem box_shift (p : (tiles W).Pt x) (q : (tiles W).Pt y) (s t : ℝ) :
    (tiles W).box (shift p s) (shift q t) = shift ((tiles W).box p q) (s+t) := by
  rw [Tiles.box,Tiles.box,← join_shift]
  exact congrArg _ (funext fun _ => Subtype.ext (ten_shift ..))

theorem box_mono {p p' : (tiles W).Pt x} {q q' : (tiles W).Pt y} (hp : p ≤ p') (hq : q ≤ q') :
    (tiles W).box p q ≤ (tiles W).box p' q' := by
  rw [Tiles.box,Tiles.box,Tiles.join_le]
  exact fun i => ten_mono (hp i.1) (hq i.2)

variable {ι : Type} [Fintype ι] {r : ι → Shape F} {d : ∀ i, Shape.Inc (r i) x}

@[simp] theorem pack_zero (hd : Shape.Cover d) :
    (tiles W).pack hd (fun _ => 0) = 0 :=
  ((zeroMap W).pack hd (fun _ => 0)).symm

theorem pack_shift (hd : Shape.Cover d) (p : ∀ i, (tiles W).Pt (r i)) (s : ℝ) :
    (tiles W).pack hd (fun i => shift (p i) s) = shift ((tiles W).pack hd p) s :=
  ((shiftMap W s).pack hd p).symm

end Scores
end OAI.NumberTheory.BSD.C02.Mosaic
