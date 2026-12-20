module
public import OAI.NumberTheory.BSD.C11.Mural.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

/-! # Basic API for framed grading -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

omit [Finite ι] in
theorem Net.vol_cell (N : Net ι X.Cut) (i : ι) : (N.cell i).vol = N.wt i :=
  (Cut.vol_interval ..).trans (gap_of_ge (N.lo_le_hi i))

theorem Net.vol_obj (N : Net ι X.Cut) : N.obj.vol = X.vol := by
  let := Fintype.ofFinite ι
  rw [Net.obj, vol_pi, Finset.sum_congr rfl (fun i _ => N.vol_cell i),
    N.sum_wt_top, Cut.len_bot, sub_zero]
  rfl

namespace Mural

variable (m : Mural ι X Y)

include m in
theorem vol_eq : X.vol = Y.vol :=
  m.net.vol_obj.symm.trans m.iso.vol_eq

/-! ## Splitting coordinates -/

@[simp] theorem read_slot (i : ι) (x : m.net.cell i) : m.read i (m.slot i x) = x := by
  simp [read, slot, Iso.hom_apply]

@[simp] theorem read_slot_ne {i j : ι} (h : i ≠ j) (x : m.net.cell j) :
    m.read i (m.slot j x) = 0 := by
  simp [read, slot, Iso.hom_apply, h]

theorem slot_injective (i : ι) : Function.Injective (m.slot i) :=
  Function.LeftInverse.injective (m.read_slot i)

@[simp] theorem pin_slot (i : ι) (x : m.net.cell i) : m.pin i (m.slot i x) = m.slot i x :=
  by simp [pin]

@[simp] theorem pin_slot_ne {i j : ι} (h : i ≠ j) (x : m.net.cell j) :
    m.pin i (m.slot j x) = 0 := by simp [pin, h]

theorem slot_mem_piece (i : ι) (x : m.net.cell i) : m.slot i x ∈ m.piece i :=
  Hom.mem_range.mpr ⟨x,rfl⟩

theorem pin_of_mem {i : ι} {y : Y} (hy : y ∈ m.piece i) : m.pin i y = y := by
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  exact m.pin_slot _ _

theorem pin_of_ne {i j : ι} (h : i ≠ j) {y : Y} (hy : y ∈ m.piece j) :
    m.pin i y = 0 := by
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  exact m.pin_slot_ne h _

theorem pin_mem_piece (i : ι) (y : Y) : m.pin i y ∈ m.piece i :=
  m.slot_mem_piece i _

theorem ortho : Ortho m.pin :=
  ⟨fun i => Hom.ext fun _ => m.pin_slot i _,
   fun h => Hom.ext fun _ => m.pin_slot_ne h _⟩

theorem range_pin (i : ι) : (m.pin i).range = m.piece i := by
  refine le_antisymm (Hom.map_le.mpr fun _ _ => m.pin_mem_piece _ _) ?_
  exact fun _ hy => Hom.mem_range.mpr ⟨_, m.pin_of_mem hy⟩

theorem len_piece (i : ι) : len (m.piece i) = m.net.wt i :=
  (Hom.len_map_of_injective (m.slot_injective i) ⊤).trans (m.net.vol_cell i)

theorem sum_slot [Fintype ι] (x : m.net.obj) : ∑ i, m.slot i (x i) = m.iso x := by
  classical
  exact (map_sum m.iso (fun i => single _ i (x i)) _).symm.trans
    (congrArg m.iso (sum_single x))

theorem sum_pin_apply [Fintype ι] (y : Y) : ∑ i, m.pin i y = y :=
  (m.sum_slot (m.iso.symm y)).trans (m.iso.apply_symm_apply y)

theorem sum_pin [Fintype ι] : ∑ i, m.pin i = 1 := by
  ext; simp [sum_pin_apply]

theorem ext_piece {Z : C.Obj} {f g : Y ⟶ₒ Z}
    (h : ∀ i, ∀ y ∈ m.piece i, f y = g y) : f = g := by
  let := Fintype.ofFinite ι
  ext y
  rw [← m.sum_pin_apply y, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _ (m.pin_mem_piece ..)

theorem iSup_piece [C.Full] : ⨆ i, m.piece i = ⊤ := by
  let := Fintype.ofFinite ι
  refine top_unique (Ortho.le_of_map_le m.sum_pin fun i => ?_)
  rw [Hom.map_top, m.range_pin]
  exact le_iSup m.piece i

/-! ## Painting graphs -/

theorem paint_mem_piece (i : ι) (x) : m.paint i x ∈ m.piece i :=
  m.slot_mem_piece _ _

theorem range_paint (i : ι) : (m.paint i).range = m.piece i := by
  rw [paint, Hom.range, Hom.comp_map, Hom.map_top,
    Hom.range_eq_top.mpr (Cut.cls_surjective _ _)]
  rfl

@[simp] theorem paint_eq_zero (i : ι) (x) :
    m.paint i x = 0 ↔ (m.net.hi i).incl x ∈ m.net.lo i := by
  rw [paint, Hom.comp_apply, show (0 : Y) = m.slot i 0 from (map_zero _).symm,
    (slot_injective ..).eq_iff, Cut.cls_eq_zero]

theorem ink_paint (i : ι) (t) : m.Ink i ((m.net.hi i).incl t) (m.paint i t) :=
  ⟨t,rfl,rfl⟩

theorem dom_ink {i : ι} {x : X} : (∃ y, m.Ink i x y) ↔ x ∈ m.net.hi i :=
  ⟨by rintro ⟨_,t,rfl,_⟩; exact t.2, fun hx => ⟨_,m.ink_paint i ⟨x,hx⟩⟩⟩

theorem range_ink {i : ι} {y : Y} : (∃ x, m.Ink i x y) ↔ y ∈ m.piece i := by
  rw [← range_paint, Hom.mem_range]
  exact ⟨by rintro ⟨_,t,_,rfl⟩; exact ⟨t,rfl⟩, by rintro ⟨t,rfl⟩; exact ⟨_,m.ink_paint i t⟩⟩

theorem ker_ink {i : ι} {x : X} : m.Ink i x 0 ↔ x ∈ m.net.lo i := by
  constructor
  · rintro ⟨t,rfl,h⟩
    exact (m.paint_eq_zero i t).mp h
  · exact fun hx => ⟨⟨x,m.net.lo_le_hi i hx⟩,rfl,(m.paint_eq_zero i _).mpr hx⟩

@[simp] theorem ink_zero (i : ι) : m.Ink i 0 0 :=
  m.ker_ink.mpr (Cut.zero_mem _)

namespace Ink
variable {m} {i : ι} {x x' : X} {y y' : Y}

theorem mem_hi (h : m.Ink i x y) : x ∈ m.net.hi i := m.dom_ink.mp ⟨_,h⟩
theorem mem_piece (h : m.Ink i x y) : y ∈ m.piece i := m.range_ink.mp ⟨_,h⟩

theorem unique (h : m.Ink i x y) (h' : m.Ink i x y') : y = y' := by
  rcases h with ⟨t,rfl,rfl⟩
  rcases h' with ⟨s,e,rfl⟩
  rw [(m.net.hi i).incl_injective e]

theorem add (h : m.Ink i x y) (h' : m.Ink i x' y') :
    m.Ink i (x + x') (y + y') := by
  rcases h with ⟨t,rfl,rfl⟩
  rcases h' with ⟨s,rfl,rfl⟩
  exact ⟨_, map_add _ t s, map_add _ t s⟩

theorem sub (h : m.Ink i x y) (h' : m.Ink i x' y') :
    m.Ink i (x - x') (y - y') := by
  rcases h with ⟨t,rfl,rfl⟩
  rcases h' with ⟨s,rfl,rfl⟩
  exact ⟨_, map_sub _ t s, map_sub _ t s⟩

end Ink

theorem ext {m n : Mural ι X Y} (h : ∀ i x y, m.Ink i x y ↔ n.Ink i x y) :
    m = n := by
  have en : m.net = n.net := Net.hi_ext fun i => Cut.ext fun x =>
    (m.dom_ink).symm.trans ((exists_congr (h i x)).trans n.dom_ink)
  obtain ⟨N,g⟩ := m
  obtain ⟨_,k⟩ := n
  cases en
  let m : Mural ι X Y := ⟨N,g⟩
  let n : Mural ι X Y := ⟨N,k⟩
  let := Fintype.ofFinite ι
  refine congrArg (Mural.mk N) (Iso.ext fun x => ?_)
  change m.iso x = n.iso x
  rw [← m.sum_slot, ← n.sum_slot]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨t,ht⟩ := (N.lo i).cls_surjective (N.hi i) (x i)
  rw [← ht]
  exact ((h _ _ _).mp (m.ink_paint i t)).unique (n.ink_paint i t)

/-! ## Canonical action at one cell -/

theorem mem_apply {i : ι} {y : Y} {U : X.Cut} :
    y ∈ m.apply i U ↔ ∃ x ∈ U, m.Ink i x y := by
  rw [apply, Hom.mem_map]
  exact ⟨by rintro ⟨t,h,rfl⟩; exact ⟨_,h,m.ink_paint i t⟩,
         by rintro ⟨_,h,t,rfl,rfl⟩; exact ⟨t,h,rfl⟩⟩

theorem mem_back {i : ι} {x : X} {V : Y.Cut} :
    x ∈ m.back i V ↔ ∃ y ∈ V, m.Ink i x y := by
  rw [back, Hom.mem_map]
  exact ⟨by rintro ⟨t,h,rfl⟩; exact ⟨_,h,m.ink_paint i t⟩,
         by rintro ⟨_,h,t,rfl,rfl⟩; exact ⟨t,h,rfl⟩⟩

theorem apply_eq (i : ι) (U) :
    m.apply i U = (m.slot i).map ((m.net.lo i).part (m.net.hi i) U) :=
  Hom.comp_map ..

theorem back_eq (i : ι) (V) :
    m.back i V = (m.net.lo i).pre (m.net.hi i) ((m.slot i).comap V) := rfl

@[gcongr] theorem apply_mono (i : ι) : Monotone (m.apply i) :=
  (m.paint i).map_mono.comp (m.net.hi i).incl.comap_mono

@[gcongr] theorem back_mono (i : ι) : Monotone (m.back i) :=
  (m.net.hi i).incl.map_mono.comp (m.paint i).comap_mono

theorem apply_le (i : ι) (U) (V) :
    m.apply i U ≤ V ↔ m.net.hi i ⊓ U ≤ m.back i V := by
  rw [apply_eq, back_eq, Hom.gc, Cut.part_le]

theorem back_apply (i : ι) (U) :
    m.back i (m.apply i U) = m.net.lo i ⊔ (m.net.hi i ⊓ U) := by
  rw [apply_eq, back_eq, Hom.comap_map_of_injective (slot_injective _ _),
      Cut.pre_part, inf_eq_right.mpr (m.net.lo_le_hi i)]

@[simp] theorem back_apply_cell (i : ι) (U : m.net.Cell i) :
    m.back i (m.apply i U) = U := by
  rw [back_apply, inf_eq_right.mpr U.2.2, sup_eq_right.mpr U.2.1]

theorem apply_back (i : ι) (V) : m.apply i (m.back i V) = m.piece i ⊓ V := by
  rw [apply_eq, back_eq, Cut.part_pre, Hom.map_comap]; rfl

@[simp] theorem back_top (i : ι) : m.back i ⊤ = m.net.hi i := by
  rw [back_eq, Hom.comap_top, Cut.pre_top]

@[simp] theorem back_bot (i : ι) : m.back i ⊥ = m.net.lo i := by
  rw [back_eq, Hom.comap_bot, Hom.ker_eq_bot.mpr (m.slot_injective i),
    Cut.pre_bot, inf_eq_right.mpr (m.net.lo_le_hi i)]

theorem lo_le_back (i : ι) (V) : m.net.lo i ≤ m.back i V :=
  (m.back_bot i).ge.trans (m.back_mono i bot_le)

theorem back_le_hi (i : ι) (V) : m.back i V ≤ m.net.hi i :=
  (m.back_mono i le_top).trans (m.back_top i).le

@[simp] theorem apply_hi (i : ι) : m.apply i (m.net.hi i) = m.piece i := by
  simpa using m.apply_back i ⊤

@[simp] theorem apply_top (i : ι) : m.apply i ⊤ = m.piece i := by
  rw [apply, Hom.comap_top, Hom.map_top, range_paint]

@[simp] theorem apply_lo (i : ι) : m.apply i (m.net.lo i) = ⊥ := by
  simpa using m.apply_back i ⊥

@[simp] theorem apply_bot (i : ι) : m.apply i ⊥ = ⊥ :=
  le_bot_iff.mp ((m.apply_mono i bot_le).trans (m.apply_lo i).le)

theorem apply_le_piece (i : ι) (U) : m.apply i U ≤ m.piece i :=
  (m.apply_mono i le_top).trans (m.apply_top i).le

theorem len_apply (i : ι) (U) :
    len (m.apply i U) = gap (m.net.hi i ⊓ U) (m.net.lo i) := by
  rw [apply_eq, Hom.len_map_of_injective (slot_injective _ _), Cut.len_part]

theorem len_piece_inf (i : ι) (V) :
    len (m.piece i ⊓ V) = len (m.back i V) - len (m.net.lo i) := by
  rw [← apply_back, len_apply, inf_eq_right.mpr (back_le_hi ..), gap_of_ge (lo_le_back ..)]

theorem back_inf (i : ι) (U V) : m.back i (U ⊓ V) = m.back i U ⊓ m.back i V := by
  simp only [back_eq, Hom.comap_inf, Cut.pre_inf]

@[fun_prop] theorem continuous_back [C.Full] (i : ι) : Continuous (m.back i) := by
  unfold back; fun_prop

@[fun_prop] theorem continuous_apply [C.Full] (i : ι) : Continuous (m.apply i) := by
  unfold apply; fun_prop

/-! ## Split cuts -/

@[simp] theorem split_bot : m.Split ⊥ := fun _ => Hom.Stable.bot
@[simp] theorem split_top : m.Split ⊤ := fun _ => Hom.Stable.top

theorem isClosed_split [C.Full] : IsClosed {V | m.Split V} := by
  unfold Split
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (m.pin i).isClosed_stable

theorem split_of_le_piece {i : ι} {V} (h : V ≤ m.piece i) : m.Split V := by
  refine fun j => Hom.map_le.mpr fun y hy => ?_
  rcases eq_or_ne j i with rfl | he
  · rwa [m.pin_of_mem (h hy)]
  · rw [m.pin_of_ne he (h hy)]; exact V.zero_mem

@[simp] theorem split_piece (i : ι) : m.Split (m.piece i) :=
  m.split_of_le_piece le_rfl

@[simp] theorem split_apply (i : ι) (U) : m.Split (m.apply i U) :=
  m.split_of_le_piece (m.apply_le_piece i U)

namespace Split
variable {m} {U V : Y.Cut}

theorem stable (h : m.Split U) (i : ι) : (m.pin i).Stable U := h i

theorem inf (h : m.Split U) (h' : m.Split V) : m.Split (U ⊓ V) :=
  fun i => (h.stable i).inf (h'.stable i)

theorem sup (h : m.Split U) (h' : m.Split V) : m.Split (U ⊔ V) :=
  fun i => (h.stable i).sup (h'.stable i)

theorem iSup [C.Full] {J : Sort*} {f : J → Y.Cut} (h : ∀ j, m.Split (f j)) :
    m.Split (⨆ j, f j) := fun i => Hom.Stable.iSup fun j => h j i

theorem map_pin (h : m.Split U) (i : ι) :
    (m.pin i).map U = m.piece i ⊓ U := by
  rw [Hom.map_eq_inf (m.ortho.sq i) (h i), range_pin, inf_comm]

theorem apply_back (h : m.Split U) (i : ι) :
    m.apply i (m.back i U) = (m.pin i).map U := by rw [h.map_pin, m.apply_back]

theorem len_pin (h : m.Split U) (i : ι) :
    len ((m.pin i).map U) = len (m.back i U) - len (m.net.lo i) := by
  rw [h.map_pin, len_piece_inf]

theorem len_eq_sum [Fintype ι] (h : m.Split U) :
    len U = ∑ i, (len (m.back i U) - len (m.net.lo i)) := by
  simpa only [h.len_pin] using m.ortho.len_eq_sum m.sum_pin h

theorem comap_slot (h : m.Split U) (i : ι) :
    (m.slot i).comap U = (m.read i).map U :=
  le_antisymm (fun x hx => Hom.mem_map.mpr ⟨_,hx,m.read_slot i x⟩)
    (Hom.map_le.mpr fun _ hx => (h.stable i).mem hx)

theorem back_sup (h : m.Split U) (h' : m.Split V) (i : ι) :
    m.back i (U ⊔ V) = m.back i U ⊔ m.back i V := by
  rw [back_eq, back_eq, back_eq, (h.sup h').comap_slot, h.comap_slot, h'.comap_slot,
    Hom.map_sup, Cut.pre_sup]

theorem le_iff (h : m.Split U) :
    U ≤ V ↔ ∀ i, m.back i U ≤ m.back i V := by
  let := Fintype.ofFinite ι
  refine ⟨fun hu i => m.back_mono i hu,
    fun he => Ortho.le_of_map_le m.sum_pin fun i => ?_⟩
  rw [← h.apply_back, m.apply_le]
  exact inf_le_right.trans (he i)

theorem ext (h : m.Split U) (h' : m.Split V)
    (he : ∀ i, m.back i U = m.back i V) : U = V :=
  le_antisymm (h.le_iff.mpr fun i => (he i).le)
    (h'.le_iff.mpr fun i => (he i).ge)

end Split

/-! ## Packing cells -/

variable [C.Full]

def unpack (V : Y.Cut) : m.net.Gr :=
  WProd.mk fun i => ⟨m.back i V, m.lo_le_back i V, m.back_le_hi i V⟩

@[simp] theorem unpack_val (V : Y.Cut) (i : ι) : (m.unpack V i).val = m.back i V := rfl

theorem pack_gc : GaloisConnection m.pack m.unpack := by
  intro x V
  rw [pack, iSup_le_iff]
  refine forall_congr' fun i => ?_
  rw [apply_le, inf_eq_right.mpr (x i).2.2]
  rfl

@[gcongr] theorem pack_mono : Monotone m.pack := m.pack_gc.monotone_l

@[gcongr] theorem unpack_mono : Monotone m.unpack := m.pack_gc.monotone_u

@[simp] theorem split_pack (x : m.net.Gr) : m.Split (m.pack x) :=
  Split.iSup fun _ => m.split_apply _ _

theorem map_pin_pack (x : m.net.Gr) (i : ι) :
    (m.pin i).map (m.pack x) = m.apply i (x i) := by
  have h (j : ι) : (m.pin j).map (m.apply j (x j)) = m.apply j (x j) := by
    rw [(m.split_apply _ _).map_pin, inf_eq_right.mpr (m.apply_le_piece _ _)]
  simpa only [h, pack] using m.ortho.map_iSup_map (fun j => m.apply j (x j)) i

@[simp] theorem back_pack (x : m.net.Gr) (i : ι) : m.back i (m.pack x) = (x i).val := by
  have h := congrArg (m.back i) (m.map_pin_pack x i)
  rwa [← (m.split_pack x).apply_back, back_apply_cell, back_apply,
    inf_eq_right.mpr (back_le_hi _ _ _), sup_eq_right.mpr (lo_le_back _ _ _)] at h

@[simp] theorem unpack_pack (x : m.net.Gr) : m.unpack (m.pack x) = x := by
  exact WProd.ext fun i => Subtype.ext (m.back_pack x i)

theorem pack_injective : Function.Injective m.pack :=
  Function.LeftInverse.injective m.unpack_pack

theorem Split.pack_unpack {m : Mural ι X Y} {V} (h : m.Split V) :
    m.pack (m.unpack V) = V := by
  let := Fintype.ofFinite ι
  simp only [pack, unpack_val, h.apply_back]
  exact Ortho.iSup_map m.sum_pin h

@[simp] theorem pack_top : m.pack ⊤ = ⊤ := by
  simpa only [m.pack_gc.u_top] using m.split_top.pack_unpack

@[simp] theorem pack_bot : m.pack ⊥ = ⊥ := m.pack_gc.l_bot

theorem pack_sup (x y) : m.pack (x ⊔ y) = m.pack x ⊔ m.pack y := m.pack_gc.l_sup

theorem pack_inf (x y) : m.pack (x ⊓ y) = m.pack x ⊓ m.pack y := by
  simpa only [m.pack_gc.u_inf, unpack_pack] using
    ((m.split_pack x).inf (m.split_pack y)).pack_unpack

theorem len_pack [Fintype ι] (x) : len (m.pack x) = len x := by
  rw [(m.split_pack x).len_eq_sum, WProd.len_eq]
  simp only [back_pack, one_mul]
  rfl

theorem pack_embed [Fintype ι] : ShaFiniteness.Embed 1 m.pack where
  nonneg := zero_le_one
  mono := m.pack_mono
  top := m.pack_top
  len_eq x := by rw [one_mul, len_pack]
  inf := m.pack_inf

@[gcongr] theorem linear_mono : Monotone m.linear :=
  m.pack_mono.comp m.net.linear_mono

@[simp] theorem split_linear (U) : m.Split (m.linear U) := m.split_pack _

theorem back_linear (i : ι) (U) :
    m.back i (m.linear U) = (m.net (Net.prior i) ⊔ U) ⊓ m.net.hi i :=
  m.back_pack _ _

end Mural
end OAI.NumberTheory.BSD
