module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Swing

/-!
# Laminate implementation

Two gauge choices at each packet, dressing special cells. For plates at
the scalar floor we use the wheel gauge (comb of unary gauges and plain
spectators), and likewise for a literal single-axis step. For the primary
at a literal single-axis step we similarly join the unary gauge to the
plain spectators. Otherwise we can just use the pocket gauges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open Log P2 SharedCat LegTwist Gear
open P3.Stars

namespace Slab

/-- Unary leg of thickness `j`. -/
def pack (I : Slab) (j : ℕ) : Cut Leg := j • (⟨I.leg, I.leg_nonneg⟩ : Cut Leg)

@[simp] theorem val_pack (I : Slab) (j) : (I.pack j).val = j • I.leg := rfl

@[simp] theorem legCut_pack (I : Slab) (j) (x : ℝ) :
    legCut x (I.pack j) = j • I.cut x :=
  Subtype.ext (map_nsmul (oneLeg x) _ _)

end Slab

namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary) (j : ℕ)

theorem isPlain : C.Plain D.box := ⟨D.axes, D.nonneg⟩

def meterShade (t : Set ℝ) : Backdrop C where
  toLens := D.toLens
  box := D.box.trim t
  axes := (D.isPlain.trim t).live
  nonneg := (D.isPlain.trim t).2

def meter (f : Finset ℝ) (s : ℝ → Slab) : Wheel C where
  base := D.box
  face := f
  cut x := (s x).pack j

theorem meter_foot (f s) : (D.meter j f s).foot = D.foot f := rfl

abbrev protoCell (p : Packet) (w : Wrd ℝ) : TCell :=
  ⟨w, p.cuts j, D.rect⟩

private theorem pocket0 (p w) :
    (D.pocket j p w 0).cell = D.protoCell j p w := by
  rw [pocket_cell, Packet.pole_zero, add_zero]

theorem meter_cell (A : Plate) :
    (D.meter j A.face A.slab).cell = D.protoCell j (.cell A) 1 := by
  refine TCell.ext rfl ?_ rfl
  simp [Wheel.cell, meter, Plate.cuts]

theorem meter_good {f} (hf : Here C f) (s) :
    (D.meter j f s).cell.Good C (D.meter j f s).foot := by
  rcases f.eq_empty_or_nonempty with rfl | hf'
  · rw [meter_foot, foot_empty]
    exact D.isPlain.valid.good
  · let A : Plate := ⟨f, hf', s⟩
    rw [show D.meter j f s = D.meter j A.face A.slab by rfl, meter_cell, ← pocket0]
    exact (D.valid_pocket j (p := .cell A) hf 0).good

theorem meter_valid {f} (hf : Here C f) (s) :
    (D.meter j f s).Valid :=
  ⟨D.isPlain, hf, fun t =>
    (D.meterShade t).meter_good j
      (f := ((D.meter j f s).trim t).face)
      (by rw [Here, Wheel.face_trim]; exact Set.inter_subset_left.trans hf) s⟩

open Classical in
/-- Scalar dressing before fitting to the floor cell. -/
def cool : Packet → Dress C
  | .cell A => (D.meter j A.face A.slab).gear
  | .step s I =>
    if s = Aster.single s.root then (D.meter j {s.root} (fun _ => I)).gear
    else D.pocket j (.step s I) 1 0

theorem cool_single (x I) :
    D.cool j (.step (Aster.single x) I) = (D.meter j {x} (fun _ => I)).gear := by
  rw [cool, ite_eq_left (by rfl)]; rfl

abbrev unis (x : ℝ) (I : Slab) : Packet := .step (Aster.single x) I

theorem cuts_unis (x I) :
    (unis x I).cuts j = {j • I.cut x} := by
  rw [unis, Packet.step_cuts, uniformCuts_single]; rfl

theorem meter_cell_unis (x I) :
    (D.meter j {x} (fun _ => I)).cell = D.protoCell j (unis x I) 1 := by
  refine TCell.ext rfl ?_ rfl
  change _ = (unis x I).cuts j
  rw [cuts_unis]
  simp [Wheel.cell, meter]


theorem cool_ok (p) :
    (D.cool j p).cell = D.protoCell j p 1 ∧
    (D.cool j p).support = D.foot p.face ∧
    (Here C p.face → (D.cool j p).Valid) := by
  cases p with
  | cell A =>
    rw [cool, Wheel.cell_gear, meter_cell, Wheel.support_gear]
    exact ⟨rfl, rfl, fun h => (D.meter_valid j (f := A.face) h _).gear⟩
  | step s I =>
    by_cases h : s = Aster.single s.root
    · rw [h, cool_single, Wheel.cell_gear, meter_cell_unis, Wheel.support_gear]
      exact ⟨rfl, rfl, fun k => (D.meter_valid j (f := {s.root}) k _).gear⟩
    · rw [cool, ite_eq_right h, pocket0]
      exact ⟨rfl, rfl, fun k => D.valid_pocket j k _⟩


/-- Plain spectators away from x. -/
abbrev rim (x) := C.plain (D.box.trim {x}ᶜ)

theorem rim_valid (x) : (D.rim x).Valid := (D.isPlain.trim _).valid

theorem rim_support (x) : (D.rim x).support = D.live ∩ {x}ᶜ := Box.live_trim ..

theorem rim_disjoint (x) : Disjoint {x} (D.rim x).support := by
  rw [rim_support]
  exact disjoint_compl_right.mono_right Set.inter_subset_right

theorem rim_union (x) : {x} ∪ (D.rim x).support = D.foot {x} := by
  rw [rim_support, foot, Finset.coe_singleton]
  ext y
  by_cases e : y = x <;> simp [e]

abbrev copper (C : Context) (Y : Primary) (x : ℝ) (I : Slab) (d : Pole) : Dress C :=
  Rotor.slot C x d (.ins (.plus Y) () I.hi) (I.pack Y.height)

private theorem rect_shift (x) (g : Pole) :
    D.rect + unary x g =
      (rectangle (Box.single x (D.base x + g) : C.R.Rect).pole).boxplus C.R.ref
        (rectangle (D.box.trim {x}ᶜ).pole) := by
  rw [boxplus_eq]
  change rectangle D.base + rectangle (unitVec x g) =
    _ + (_ - (rectangle (fun _ => C.R.ref) : TT ℝ))
  rw [← map_add, ← map_sub, ← map_add]
  apply congrArg
  funext y
  by_cases e : y = x <;> simp [e, base]

private theorem cuff_attach (x I a) :
    (D.cuff Y (unis x I) I.hi a).cell =
      (copper C Y x I (D.base x + Pole.uniform a)).cell.attach C.R.ref (D.rim x).cell := by
  refine TCell.ext rfl ?_ (D.rect_shift ..)
  change (unis x I).cuts Y.height = {legCut x (I.pack Y.height)} + 0
  rw [cuts_unis, Slab.legCut_pack, add_zero]

theorem cuff_peel {x} (hx : x ∈ C.model.axes) (I a) :
    Dress.Peel (copper C Y x I (D.base x + Pole.uniform a)) (D.rim x)
      (D.cuff Y (unis x I) I.hi a) :=
  ⟨Rotor.valid_slot _ _ _ hx, D.rim_valid x, D.valid_cuff Y
      (p := unis x I) (show Here C {x} by simpa [Here]) _ _,
    D.rim_disjoint x, rfl, D.cuff_attach ..⟩

def solder (x : ℝ) (I : Slab) : Dress C := (copper C Y x I (D.base x)).join (D.rim x)

theorem solder_cell (x I) :
    (D.solder Y x I).cell = (D.cuff Y (unis x I) I.hi 0).cell := by
  rw [cuff_attach, Pole.uniform_zero, add_zero]
  rfl

theorem solder_split {x} (hx : x ∈ C.model.axes) (I) :
    Dress.Split (copper C Y x I (D.base x)) (D.rim x) (D.solder Y x I) := by
  have p := D.cuff_peel Y hx I 0
  rw [Pole.uniform_zero, add_zero] at p
  apply p.x.split_join p.y p.disjoint p.scalar
  change TCell.Good _ C ({x} ∪ _)
  rw [rim_union, ← p.cell]
  exact p.z.good

open Classical in
def heated (p : Packet) : Dress C :=
  if p = unis p.root p.slab then D.solder Y p.root p.slab else D.cuff Y p p.slab.hi 0

theorem heated_single (x I) : D.heated Y (unis x I) = D.solder Y x I := by
  rw [heated, ite_eq_left (by rfl)]; rfl

abbrev hotCell (p : Packet) : TCell :=
  D.protoCell Y.height p (p.ins Y p.slab.hi)

theorem heated_ok (p) :
    (D.heated Y p).cell = D.hotCell Y p ∧
    (D.heated Y p).support = D.foot p.face ∧
    (Here C p.face → (D.heated Y p).Valid) := by
  by_cases h : p = unis p.root p.slab
  · rw [h, heated_single, solder_cell]
    exact ⟨D.pocket0 .., D.rim_union _, fun hp =>
      (D.solder_split Y (hp ((unis p.root p.slab).root_mem)) _).z⟩
  · rw [heated, ite_eq_right h]
    exact ⟨D.pocket0 .., rfl, fun hp => D.valid_cuff Y hp _ _⟩

end Backdrop

namespace Laminate

/-- Both gauge choices and their identification. -/
structure Load where
  base {C : Context} (D : Backdrop C) (j : ℕ) (p : Packet) :
    Gauge ((D.protoCell j p 1).raw C (D.foot p.face))
  base_eq {C : Context} (D : Backdrop C) (j : ℕ) (p : Packet) :
    Dress.mk _ _ (base D j p) = D.cool j p
  hot {C : Context} (D : Backdrop C) (Y : Primary) (p : Packet) :
    Gauge ((D.hotCell Y p).raw C (D.foot p.face))
  hot_eq {C : Context} (D : Backdrop C) (Y : Primary) (p : Packet) :
    Dress.mk _ _ (hot D Y p) = D.heated Y p

noncomputable opaque load : Load := {
  base D j p := ((D.cool j p).fit (D.protoCell j p 1) (D.foot p.face)).basis
  base_eq D j p := Dress.fit_eq (D.cool_ok j p).1 (D.cool_ok j p).2.1
  hot D Y p := ((D.heated Y p).fit (D.hotCell Y p) (D.foot p.face)).basis
  hot_eq D Y p := Dress.fit_eq (D.heated_ok Y p).1 (D.heated_ok Y p).2.1
}

variable {C : Context} (D : Backdrop C) (Y : Primary) (j : ℕ) {p : Packet}

theorem base_valid (hp : Here C p.face) :
    (Dress.mk _ _ (load.base D j p)).Valid :=
  (load.base_eq D j p).symm ▸ (D.cool_ok j p).2.2 hp

theorem hot_valid (hp : Here C p.face) :
    (Dress.mk _ _ (load.hot D Y p)).Valid :=
  (load.hot_eq D Y p).symm ▸ (D.heated_ok Y p).2.2 hp

end Laminate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
