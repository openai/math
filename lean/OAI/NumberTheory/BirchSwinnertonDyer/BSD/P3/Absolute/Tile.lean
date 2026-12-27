module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory

namespace BSD.P3.Absolute

open P2 Phase WeilGroup

structure Coloring where
  Color : Type
  [gp : Group Color]
  [fin : Finite Color]
  paint : GQ →* Color
  loc : IsLocallyConstant paint
  surj : Function.Surjective paint

attribute [instance] Coloring.gp Coloring.fin

@[ext] structure Tile (p : Nat.Primes) (W : Coloring) where
  tick : ℤ
  color : W.Color

namespace Coloring

variable (W : Coloring)

def dye : TimeAxis →* W.Color where
  toFun z := W.paint z.g
  map_one' := map_one W.paint
  map_mul' _ _ := map_mul W.paint _ _

lemma dye_apply (z : TimeAxis) : W.dye z = W.paint z.g := rfl

theorem lc : IsLocallyConstant W.dye := W.loc.comp_continuous TimeType.continuous_g

/-- A coarsening. -/
structure Push (V : Coloring) where
  send : W.Color →* V.Color
  eq : ∀ g, send (W.paint g) = V.paint g

def Push.id : W.Push W where
  send := MonoidHom.id _
  eq _ := rfl

namespace Push
variable {W V U : Coloring} (f : W.Push V)

@[simp] lemma dye (z) : f.send (W.dye z) = V.dye z := f.eq z.g

def trans (g : V.Push U) : W.Push U where
  send := g.send.comp f.send
  eq x := by rw [MonoidHom.comp_apply, f.eq, g.eq]

instance : Subsingleton (W.Push V) where
  allEq f g := by
    have h : f.send = g.send := by
      ext c
      obtain ⟨_,rfl⟩ := W.surj c
      rw [f.eq,g.eq]
    cases f; cases g; cases h; rfl

end Push

/-- Deck kernel at this colour quotient. -/
def kernel (p : Nat.Primes) : Subgroup (WeilGroup p) :=
  degree.ker ⊓ (W.dye.comp deck.toMonoidHom).ker

variable {p : Nat.Primes}

theorem mem_kernel {w : WeilGroup p} :
    w ∈ W.kernel p ↔ w.deg = 0 ∧ W.dye (deck w) = 1 := Iff.rfl

lemma compact_kernel : IsCompact (W.kernel p : Set (WeilGroup p)) :=
  (isCompact_deg 0).inter_right ((W.lc.isClopen_fiber _).isClosed.preimage deck.continuous)

lemma open_kernel : IsOpen (W.kernel p : Set (WeilGroup p)) :=
  (isOpen_deg 0).inter ((W.lc.isClopen_fiber _).isOpen.preimage deck.continuous)

end Coloring

namespace Tile

def span (p : Nat.Primes) := period p / 1024

lemma span_pos (p : Nat.Primes) : 0 < span p := div_pos (period_pos _) (by norm_num)
lemma period_eq (p : Nat.Primes) : period p = 1024 * span p := by unfold span; ring

variable {p : Nat.Primes} {W V U : Coloring}
  (A B : Tile p W)

instance : Inhabited (Tile p W) := ⟨⟨0,1⟩⟩

instance : Countable (Tile p W) :=
  Function.Injective.countable (f := fun A => (A.tick,A.color))
    (fun _ _ e => Tile.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

def lo := A.tick * span p
def hi := A.lo + span p

lemma hi_eq : A.hi = A.lo + span p := rfl
lemma lo_lt : A.lo < A.hi := lt_add_of_pos_right _ (span_pos _)
lemma hi_lt : A.hi < A.lo + period p := by
  rw [hi_eq, period_eq]; linarith [span_pos p]

def slab   := {x : TimeAxis | x.t ∈ Icc A.lo A.hi ∧ W.dye x = A.color}
def body   := {x : TimeAxis | x.t ∈ Ico A.lo A.hi ∧ W.dye x = A.color}
def heart  := {x : TimeAxis | x.t ∈ Ioo A.lo A.hi ∧ W.dye x = A.color}
def hull   := of p '' A.slab
def sector := of p '' A.body
def vivid  := of p '' A.heart

lemma body_sub : A.body ⊆ A.slab := fun _ h => ⟨Ico_subset_Icc_self h.1,h.2⟩
lemma heart_sub : A.heart ⊆ A.body := fun _ h => ⟨Ioo_subset_Ico_self h.1,h.2⟩
lemma sector_sub : A.sector ⊆ A.hull := image_mono A.body_sub
lemma vivid_sub : A.vivid ⊆ A.sector := image_mono A.heart_sub

lemma compact_slab : IsCompact A.slab :=
  ((isProperMap_fst_of_compactSpace.comp TimeType.homeo.isProperMap).isCompact_preimage
    isCompact_Icc).inter_right (W.lc.isClopen_fiber _).isClosed

lemma open_heart : IsOpen A.heart :=
  (isOpen_Ioo.preimage TimeType.continuous_t).inter (W.lc.isClopen_fiber _).isOpen

lemma heart_nonempty : A.heart.Nonempty :=
  let ⟨t,ht⟩ := nonempty_Ioo.mpr A.lo_lt
  let ⟨g,hg⟩ := W.surj A.color
  ⟨⟨t,g⟩,ht,hg⟩

lemma compact_hull : IsCompact A.hull := A.compact_slab.image continuous_of
lemma closed_hull : IsClosed A.hull := A.compact_hull.isClosed

lemma open_vivid : IsOpen A.vivid := isOpenQuotientMap_of.isOpenMap _ A.open_heart

lemma vivid_nonempty : A.vivid.Nonempty := A.heart_nonempty.image _

lemma sector_nonempty : A.sector.Nonempty := A.vivid_nonempty.mono A.vivid_sub

variable {x y z : TimeAxis} {w : WeilGroup p} {q : Phase p}

lemma epoch (hx : x ∈ A.slab) : x.t ∈ Ico A.lo (A.lo + period p) :=
  ⟨hx.1.1,hx.1.2.trans_lt A.hi_lt⟩

lemma time_eq (hx : x ∈ A.slab) : timeFrom A.lo (of p x) = x.t :=
  timeFrom_of_eq (A.epoch hx)

lemma sector_eq : A.sector = A.hull ∩ (timeFrom A.lo ⁻¹' Iio A.hi) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,A.body_sub hx,rfl⟩, show timeFrom _ _ < _ from
      (A.time_eq (A.body_sub hx)).trans_lt hx.1.2⟩
  · rintro ⟨⟨x,hx,rfl⟩,ht⟩
    exact ⟨x,⟨⟨hx.1.1,(A.time_eq hx).symm.trans_lt ht⟩,hx.2⟩,rfl⟩

@[measurability]
lemma measurable_sector : MeasurableSet A.sector := by
  rw [A.sector_eq]
  exact A.closed_hull.measurableSet.inter (measurableSet_Iio.preimage (measurable_timeFrom _))

def enclosing (p : Nat.Primes) (W : Coloring) (x : TimeAxis) : Tile p W :=
  ⟨⌊x.t / span p⌋,W.dye x⟩

lemma mem_body : x ∈ A.body ↔ enclosing p W x = A := by
  rw [Tile.ext_iff]
  simp [body,lo,hi,enclosing,Int.floor_eq_iff,le_div_iff₀ (span_pos _),
    div_lt_iff₀ (span_pos _),add_mul]

section shift

def shift (w : WeilGroup p) : Tile p W where
  tick := A.tick + w.deg * 1024
  color := A.color * W.dye (deck w)

@[simp] lemma shift_one : A.shift 1 = A := by ext <;> simp [shift]

lemma shift_mul (w v) : A.shift (w * v) = (A.shift w).shift v := by
  ext <;> simp [shift,add_mul,add_assoc,mul_assoc]

@[simp] lemma shift_shift_inv (w) : (A.shift w).shift w⁻¹ = A := by rw [← shift_mul]; simp
@[simp] lemma shift_inv_shift (w) : (A.shift w⁻¹).shift w = A := by rw [← shift_mul]; simp

@[simp] lemma shift_color (w) : (A.shift w).color = A.color * W.dye (deck w) := rfl

@[simp] lemma shift_lo (w) : (A.shift w).lo = A.lo + w.deg * period p := by
  simp [lo,shift,period_eq]; ring

@[simp] lemma shift_hi (w) : (A.shift w).hi = A.hi + w.deg * period p := by
  rw [hi_eq, shift_lo, hi_eq]; ring

lemma shift_eq : A.shift w = A ↔ w ∈ W.kernel p := by
  rw [W.mem_kernel, Tile.ext_iff]
  simp [shift]

lemma mul_slab_iff (hx : x ∈ A.slab) :
    x * deck w ∈ A.slab ↔ w ∈ W.kernel p := by
  rw [W.mem_kernel]
  constructor
  · intro hy
    exact ⟨deg_eq_zero_of_mem (A.epoch hx) (A.epoch hy), by simpa [hx.2] using hy.2⟩
  · rintro ⟨hd,hc⟩
    simpa [slab, hd, hc] using hx

lemma same_phase (hx : x ∈ A.slab) (hy : y ∈ A.slab) (h : of p x = of p y) :
    ∃ w ∈ W.kernel p, y = x * deck w :=
  let ⟨w,e⟩ := of_eq.mp h
  ⟨w,(A.mul_slab_iff hx).mp (e ▸ hy),e⟩

private lemma deck_image {S T : Set TimeAxis} (w : WeilGroup p)
    (h : ∀ {x}, x * deck w ∈ S ↔ x ∈ T) :
    of p '' S = of p '' T := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.mp (by simpa), of_mul_deck x w⁻¹⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.mpr hx, of_mul_deck x w⟩

@[simp] lemma shift_slab : x * deck w ∈ (A.shift w).slab ↔ x ∈ A.slab := by simp [slab]

@[simp] lemma shift_hull (w) : (A.shift w).hull = A.hull :=
  deck_image w A.shift_slab

@[simp] lemma shift_body : x * deck w ∈ (A.shift w).body ↔ x ∈ A.body := by simp [body]

@[simp] lemma shift_sector (w) : (A.shift w).sector = A.sector :=
  deck_image w A.shift_body

@[simp] lemma shift_heart : x * deck w ∈ (A.shift w).heart ↔ x ∈ A.heart := by simp [heart]

@[simp] lemma shift_vivid (w) : (A.shift w).vivid = A.vivid :=
  deck_image w A.shift_heart

variable {A B}

lemma related (ha : q ∈ A.sector) (hb : q ∈ B.sector) : ∃ w, A.shift w = B := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,e⟩ := hb
  obtain ⟨w,rfl⟩ := of_eq.mp e.symm
  exact ⟨w,((A.shift w).mem_body.mp (A.shift_body.mpr hx)).symm.trans (B.mem_body.mp hy)⟩

lemma sector_inj : A.sector = B.sector ↔ ∃ w, A.shift w = B := by
  constructor
  · intro e; obtain ⟨_,h⟩ := A.sector_nonempty; exact related h (e ▸ h)
  · rintro ⟨w,rfl⟩; simp

end shift

section push
variable (f : W.Push V)

def push : Tile p V where
  tick := A.tick
  color := f.send A.color

@[simp] lemma push_lo : (A.push f).lo = A.lo := rfl
@[simp] lemma push_hi : (A.push f).hi = A.hi := rfl
@[simp] lemma push_color : (A.push f).color = f.send A.color := rfl

lemma shift_push (w) : (A.shift w).push f = (A.push f).shift w :=
  Tile.ext rfl (by simp)

@[simp] lemma push_id : A.push (.id W) = A := rfl

lemma push_trans (g : V.Push U) : A.push (f.trans g) = (A.push f).push g := rfl

lemma push_slab : A.slab ⊆ (A.push f).slab :=
  fun _ h => ⟨h.1,by rw [← f.dye,h.2,push_color]⟩

lemma push_hull : A.hull ⊆ (A.push f).hull := image_mono (A.push_slab f)

lemma push_body : A.body ⊆ (A.push f).body :=
  fun _ h => ⟨h.1,by rw [← f.dye,h.2,push_color]⟩

lemma push_sector : A.sector ⊆ (A.push f).sector := image_mono (A.push_body f)

lemma push_heart : A.heart ⊆ (A.push f).heart :=
  fun _ h => ⟨h.1,by rw [← f.dye,h.2,push_color]⟩

lemma push_vivid : A.vivid ⊆ (A.push f).vivid := image_mono (A.push_heart f)

end push

section near

/-- Relative labels close to the direct window for a tile pair. -/
def window (r : ℝ) : Set TimeAxis :=
  {z | |z.t - (A.lo - B.lo)| ≤ r ∧ W.dye z = A.color / B.color}

lemma closed_window (r) : IsClosed (A.window B r) :=
  (isClosed_le (TimeType.continuous_t.sub continuous_const).abs continuous_const).inter
    (W.lc.isClopen_fiber _).isClosed

@[simp] lemma shift_window (w r) :
    (A.shift w).window (B.shift w) r = A.window B r := by
  simp [window]

variable {A B} {C : Tile p W} {r s : ℝ}

lemma window_mono (h : r ≤ s) : A.window B r ⊆ A.window B s :=
  fun _ k => ⟨k.1.trans h,k.2⟩

lemma push_window (f : W.Push V) : A.window B r ⊆ (A.push f).window (B.push f) r :=
  fun _ k => ⟨k.1,by rw [← f.dye,k.2,map_div,push_color,push_color]⟩

lemma window_mul (hx : x ∈ A.window B r) (hy : y ∈ B.window C s) :
    x*y ∈ A.window C (r+s) := by
  refine ⟨?_,by simp [hx.2,hy.2]⟩
  rw [TimeType.mul_t, show x.t + y.t - (A.lo - C.lo) =
    (x.t - (A.lo - B.lo)) + (y.t - (B.lo - C.lo)) by ring]
  exact le_trans (abs_add_le _ _) (add_le_add hx.1 hy.1)

lemma window_inv (hx : x ∈ A.window B r) : x⁻¹ ∈ B.window A r := by
  refine ⟨?_,by simp [hx.2]⟩
  rw [TimeType.inv_t, ← abs_neg]
  convert hx.1 using 2; ring

lemma one_window : 1 ∈ A.window A 0 := by simp [window]

lemma direct_window (hx : x ∈ A.slab) (hy : y ∈ B.slab) :
    x / y ∈ A.window B (span p) := by
  refine ⟨?_,by simp [hx.2,hy.2]⟩
  rw [TimeType.div_t, abs_le]
  constructor <;> linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2,A.hi_eq,B.hi_eq]

lemma eq_shift_of_one (hw : 1 ∈ (A.shift w).window A r) (hr : r < period p) :
    A.shift w = A := by
  rw [shift_eq, W.mem_kernel]
  have hc : W.dye (deck w) = 1 := by simpa [div_eq_one] using hw.2.symm
  refine ⟨?_,hc⟩
  have h := hw.1.trans_lt hr
  simp only [TimeType.one_t, shift_lo, add_sub_cancel_left, zero_sub, abs_neg, abs_mul,
    abs_of_pos (period_pos p)] at h
  have k : |(w.deg:ℝ)| < 1 :=
    (mul_lt_mul_iff_left₀ (period_pos p)).mp (by simpa)
  have : |w.deg| < 1 := by exact_mod_cast k
  rw [abs_lt] at this; omega

lemma window_rigid (h : A.sector = C.sector)
    (ha : z ∈ A.window B r) (hc : z ∈ C.window B s) (hr : r+s < period p) :
    A = C := by
  obtain ⟨w,rfl⟩ := sector_inj.mp h.symm
  apply eq_shift_of_one _ hr
  simpa using window_mul ha (window_inv hc)

lemma align (h : of p x ∈ A.hull) : ∃ w, x ∈ (A.shift w).slab := by
  obtain ⟨_,hy,e⟩ := h
  obtain ⟨w,rfl⟩ := of_eq.mp e
  exact ⟨w,A.shift_slab.mpr hy⟩

lemma window_force (h : z ∈ A.window B r) (hr : r+span p < period p)
    (hy : y ∈ B.slab) (hz : z • of p y ∈ A.hull) :
    z * y ∈ A.slab := by
  obtain ⟨w,hx⟩ := align (x := z*y) hz
  rw [window_rigid (A.shift_sector w).symm h (by simpa using direct_window hx hy) hr]
  exact hx

end near
end Tile

/-- Finite index for the sector splitting. -/
def Slice (p : Nat.Primes) (W : Coloring) :=
  ↥(range (Tile.sector (p := p) (W := W)))

variable {p : Nat.Primes} {W V U : Coloring}

def Tile.slice (A : Tile p W) : Slice p W := ⟨A.sector, A, rfl⟩

namespace Slice
variable (α β : Slice p W)

def set : Set (Phase p) := α.val

@[simp] lemma slice_set (A : Tile p W) : A.slice.set = A.sector := rfl

@[ext] lemma ext (h : α.set = β.set) : α = β := Subtype.ext h

instance : Inhabited (Slice p W) := ⟨Tile.slice default⟩

def tile : Tile p W := Classical.choose α.property

@[simp] lemma tile_sector : α.tile.sector = α.set := Classical.choose_spec α.property
@[simp] lemma tile_slice : α.tile.slice = α := ext _ _ α.tile_sector

lemma surj : Function.Surjective (Tile.slice (p := p) (W := W)) :=
  fun α => ⟨_,α.tile_slice⟩

lemma measurable : MeasurableSet α.set := α.tile_sector ▸ α.tile.measurable_sector
lemma nonempty : α.set.Nonempty := α.tile_sector ▸ α.tile.sector_nonempty

lemma cover (q : Phase p) : ∃ α : Slice p W, q ∈ α.set := by
  obtain ⟨x,rfl⟩ := of_surjective q
  exact ⟨(Tile.enclosing p W x).slice,x,(Tile.mem_body _).mpr rfl,rfl⟩

lemma unique {α β : Slice p W} {q} (ha : q ∈ α.set) (hb : q ∈ β.set) : α = β := by
  obtain ⟨_,rfl⟩ := surj α
  obtain ⟨_,rfl⟩ := surj β
  exact ext _ _ (Tile.sector_inj.mpr (Tile.related ha hb))

lemma disjoint {α β : Slice p W} (h : α ≠ β) : Disjoint α.set β.set :=
  disjoint_left.mpr fun _ ha hb => h (unique ha hb)

open Tile in
instance : Finite (Slice p W) := by
  apply Finite.of_surjective
    (fun z : Ico (0:ℤ) 1024 × W.Color => (Tile.mk z.1.1 z.2).slice)
  intro α
  obtain ⟨q,hq⟩ := α.nonempty
  obtain ⟨x,⟨ha,hb⟩,rfl⟩ := exists_of_mem q 0
  let A := enclosing p W x
  refine ⟨(⟨A.tick,?_⟩,A.color), unique (α := A.slice) ⟨x,A.mem_body.mpr rfl,rfl⟩ hq⟩
  refine ⟨Int.floor_nonneg.mpr (div_nonneg ha (span_pos _).le),
    Int.floor_lt.mpr ((div_lt_iff₀ (span_pos _)).mpr ?_)⟩
  simpa [period_eq] using hb

def push (f : W.Push V) : Slice p V := (α.tile.push f).slice

lemma subset_push (f : W.Push V) : α.set ⊆ (α.push f).set :=
  α.tile_sector ▸ α.tile.push_sector f

@[simp] lemma push_id : α.push (.id W) = α := α.tile_slice

lemma push_trans (f : W.Push V) (g : V.Push U) :
    α.push (f.trans g) = (α.push f).push g :=
  let ⟨_,hx⟩ := α.nonempty
  unique (α.subset_push _ hx) ((α.push f).subset_push _ (α.subset_push _ hx))

end Slice

namespace Tile
variable (A : Tile p W)

@[simp] lemma shift_slice (w) : (A.shift w).slice = A.slice :=
  Slice.ext _ _ (A.shift_sector w)

lemma slice_inj {A B : Tile p W} :
    A.slice = B.slice ↔ ∃ w, A.shift w = B := by
  rw [← sector_inj]
  exact ⟨fun h => congrArg Slice.set h, fun h => Slice.ext _ _ h⟩

@[simp] lemma push_slice (f : W.Push V) : (A.push f).slice = A.slice.push f :=
  let ⟨_,hq⟩ := A.slice.nonempty
  Slice.unique (A.push_sector f hq) (A.slice.subset_push _ hq)

end Tile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
