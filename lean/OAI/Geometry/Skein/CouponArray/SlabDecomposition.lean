import OAI.Geometry.Skein.CouponArray.SlotFamilies

/-!
A slab decomposition records the local wires and their compatibility at the ends.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

def basisVector (k : Fin 2) : Plane := PiLp.single 2 k 1

def aligned (k : Fin 2) (y y' : Diagram.Plane) : Prop :=
  ∀ m, m ≠ k → y m = y' m

lemma aligned_iff (a : Homothety Diagram.Plane) (k : Fin 2) (y y' : Diagram.Plane) :
    aligned k (a.f y) (a.f y') ↔ aligned k y y' := by
  apply forall_congr'; intro m
  apply imp_congr_right; intro _
  change a.c m + a.r * y m = a.c m + a.r * y' m ↔ _
  rw [add_right_inj, mul_right_inj' a.pos.ne']

structure InjectiveProjection (k : Fin 2) (t : WireFrame) (U : Set Diagram.Plane) (z : ℝ) :
    Prop where
  direction_ne_zero : ∀ y ∈ U, t (y, z) ≠ 0 → t (y, z) (basisVector k, 0) ≠ 0
  unique : ∀ y ∈ U, ∀ y' ∈ U, t (y, z) ≠ 0 → t (y', z) ≠ 0 → aligned k y y' → y = y'

def HasInjectiveProjection (t : WireFrame) (U : Set Diagram.Plane) (V : Set ℝ) :=
  ∃ k, ∀ z ∈ V, InjectiveProjection k t U z

def intersectingSlots (s : DiagramData) (V : Set ℝ) :=
  {g ∈ s.slots | ∃ z ∈ V, z ∈ g.box.strip.closedBall}

structure SlabCover (atomic : Prop) (s : DiagramData) (V : Set ℝ)
    (D : Set (LittleDisk Diagram.Plane)) :
    Prop where
  cover : ∀ z ∈ V, ∀ y, s.wire (y, z) ≠ 0 → ∃ d ∈ D, y ∈ d.openBall
  owns : ∀ g ∈ intersectingSlots s V, g.box.disk ∈ D
  inj : InjOn (fun g => g.box.disk) (intersectingSlots s V)
  collarWires : ∀ g ∈ intersectingSlots s V, EqOn s.wire g.collarWires (g.box.disk.closedBall ×ˢ V)
  hasInjectiveProjection : atomic → ∀ d ∈ D, HasInjectiveProjection s.wire d.closedBall V

lemma warp_d (a : ProductScale) (x u : BoxCoordinates) :
    derivAt smoothBox smoothBox a.f x u = (a.horizontal.r • u.1, a.vertical.r • u.2) := by
  have y : SmoothAt smoothPlane smoothPlane a.horizontal.f x.1 := a.horizontal.smoothAt _
  have z : SmoothAt R R a.vertical.f x.2 := a.vertical.smoothAt _
  have f : SmoothAt smoothBox smoothPlane Prod.fst x := smoothAt_fst
  have g : SmoothAt smoothBox R Prod.snd x := smoothAt_snd
  erw [(y.comp f).d_pair (z.comp g), y.d_comp f, z.d_comp g, d_fst, d_snd,
    a.horizontal.d_eq, a.vertical.d_eq]
  rfl

lemma push_value (a : ProductScale) (t : WireFrame) (x : BoxCoordinates) (v : Diagram.Plane) :
    a.push t (a.f x) (v, 0) = a⁻¹.horizontal.r • t x (v, 0) := by
  change t (a⁻¹.f (a.f x)) (derivAt smoothBox smoothBox a⁻¹.f _ _) = _
  rw [ProductScale.inv_cancel, warp_d]
  rw [← map_smul]
  exact congrArg _ (Prod.ext rfl ((smul_zero _).trans (smul_zero _).symm))

section

variable {t u : WireFrame} {V V' : Set ℝ} {U U' : Set Diagram.Plane} (a : ProductScale)

lemma hasInjectiveProjection_push
    (f : MapsTo a.horizontal.f U U') (h : MapsTo a.vertical.f V V')
    (e : ∀ z ∈ V, ∀ y ∈ U, u (a.f (y, z)) = a.push t (a.f (y, z))) :
    HasInjectiveProjection u U' V' → HasInjectiveProjection t U V := by
  rintro ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro z hz
  have ne (y) (hy : y ∈ U) (hy' : t (y, z) ≠ 0) :
      u (a.horizontal.f y, a.vertical.f z) ≠ 0 := by
    change u (a.f (y, z)) ≠ _
    rw [e z hz y hy, Ne, ProductScale.push_eq_zero_iff, ProductScale.inv_cancel]
    exact hy'
  constructor
  · intro y hy w l
    apply (hk _ (h hz)).direction_ne_zero _ (f hy) (ne _ hy w)
    change u (a.f (y, z)) _ = _
    rw [e z hz y hy, push_value, l, smul_zero]
  · exact fun y hy y' hy' w w' al => a.horizontal.inj
      ((hk _ (h hz)).unique _ (f hy) _ (f hy') (ne _ hy w) (ne _ hy' w')
        ((aligned_iff ..).mpr al))

lemma hasInjectiveProjection_push_iff
    (f : ∀ y, a.horizontal.f y ∈ U' ↔ y ∈ U)
    (h : ∀ z, a.vertical.f z ∈ V' ↔ z ∈ V)
    (e : ∀ z ∈ V, ∀ y ∈ U, u (a.f (y, z)) = a.push t (a.f (y, z))) :
    HasInjectiveProjection u U' V' ↔ HasInjectiveProjection t U V := by
  have fi : MapsTo a⁻¹.horizontal.f U' U := by
    intro y hy; change a.horizontal⁻¹.f y ∈ _
    rw [← f, Homothety.f_inv]; exact hy
  have hi : MapsTo a⁻¹.vertical.f V' V := by
    intro z hz; change a.vertical⁻¹.f z ∈ _
    rw [← h, Homothety.f_inv]; exact hz
  constructor
  · exact hasInjectiveProjection_push a (fun y => (f y).mpr) (fun z => (h z).mpr) e
  · apply hasInjectiveProjection_push a⁻¹ fi hi
    intro z hz y hy
    have g : a.push t (y, z) = u (y, z) := by
      nth_rw 1 [← a.f_inv (y, z)]
      change a.push t (a.f (a⁻¹.horizontal.f y, a⁻¹.vertical.f z)) = _
      rw [← e _ (hi hz) _ (fi hy)]
      exact congrArg u (a.f_inv (y, z))
    apply (a.cancel (x := (y, z)) (t := t) (u := a⁻¹.push u)).mp
    rw [← ProductScale.push_mul, mul_inv_cancel, ProductScale.push_one]
    exact g

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma body_bundle (a b : LittleDisk E) (x) : a.f x ∈ (a*b).closedBall ↔ x ∈ b.closedBall := by
  rw [LittleDisk.closedBall_mul, Homothety.inv_cancel]

lemma core_bundle (a b : LittleDisk E) (x) : a.f x ∈ (a*b).openBall ↔ x ∈ b.openBall := by
  rw [LittleDisk.openBall_mul, Homothety.inv_cancel]

end

structure SlabDecomposition {I : Type}
    (v : DiagramData) (V : Set ℝ) (D : Set (LittleDisk Diagram.Plane))
    (s : I → DiagramData) (U : Set ℝ) (C : I → Set (LittleDisk Diagram.Plane))
      (r : I → Diagram.BoxPlacement) : Prop where
  side : ∀ i z y, (s i).wire (y, z) ≠ 0 → ‖y‖ < 1
  slab (i z) : (r i).strip.f z ∈ V ↔ z ∈ U
  sep : Pairwise (fun i j => Disjoint (r i).disk.closedBall (r j).disk.closedBall)
  disks (d) : d ∈ D ↔ ∃ i, ∃ c ∈ C i, (r i).disk * c = d
  intersectingSlots_eq (g) :
    g ∈ intersectingSlots v V ↔ ∃ i, ∃ a ∈ intersectingSlots (s i) U, Slot.put (r i) a = g
  inside (i) : EqOn v.wire ((r i).productScale.push (s i).wire) ((r i).disk.closedBall ×ˢ V)
  outside : ∀ z ∈ V, ∀ y, v.wire (y, z) ≠ 0 → ∃ i, y ∈ (r i).disk.closedBall

namespace SlabDecomposition
variable {I : Type} {v : DiagramData} {s : I → DiagramData} {V U : Set ℝ}
  {D : Set (LittleDisk Diagram.Plane)} {C : I → Set (LittleDisk Diagram.Plane)}
    {r : I → Diagram.BoxPlacement}
variable (G : SlabDecomposition v V D s U C r)
include G

lemma back (i) {z} (hz : z ∈ V) :
    (r i).strip.toHomothety⁻¹.f z ∈ U := by
  rw [← G.slab i, Homothety.f_inv]
  exact hz

lemma equal {i j} {y}
    (p : y ∈ (r i).disk.closedBall) (q : y ∈ (r j).disk.closedBall) : i = j :=
  by_contra fun ne => disjoint_left.mp (G.sep ne) p q

lemma split {i j} {a b} (h : (r i).disk * a = (r j).disk * b) : i = j :=
  have p := Homothety.center ((r i).disk * a).toHomothety
  G.equal (LittleDisk.nest_closedBall _ _ p) (LittleDisk.nest_closedBall _ _ (by rw [← h]; exact p))

lemma member (i) (a) :
    (r i).disk * a ∈ D ↔ a ∈ C i := by
  rw [G.disks]
  constructor
  · rintro ⟨j, b, hb, e⟩
    obtain rfl := G.split e
    obtain rfl := mul_left_cancel e
    exact hb
  · exact fun ha => ⟨i, a, ha, rfl⟩

lemma hasInjectiveProjection (i) (a) :
    HasInjectiveProjection v.wire ((r i).disk * a).closedBall V ↔ HasInjectiveProjection
      (s i).wire a.closedBall U :=
  hasInjectiveProjection_push_iff (r i).productScale (body_bundle _ _) (G.slab i)
    (fun _ hz _ hy => G.inside i
      ⟨LittleDisk.nest_closedBall _ _ ((body_bundle ..).mpr hy), (G.slab i _).mpr hz⟩)

lemma collarWires (i) (a : Slot) :
    EqOn v.wire (Slot.put (r i) a).collarWires
        ((Slot.put (r i) a).box.disk.closedBall ×ˢ V) ↔
      EqOn (s i).wire a.collarWires (a.box.disk.closedBall ×ˢ U) := by
  rw [Slot.collarWires_put]
  change EqOn _ _ (((r i).disk * a.box.disk).closedBall ×ˢ V) ↔ _
  constructor
  · intro h x hx
    let y := (r i).productScale.f x
    have hy : y ∈ ((r i).disk * a.box.disk).closedBall ×ˢ V :=
      ⟨(body_bundle ..).mpr hx.1, (G.slab i _).mpr hx.2⟩
    have e := h hy
    rw [G.inside i ⟨LittleDisk.nest_closedBall _ _ hy.1, hy.2⟩, ProductScale.cancel] at e
    rwa [show (r i).productScale⁻¹.f y = x from (r i).productScale.inv_cancel x] at e
  · intro h y hy
    rw [G.inside i ⟨LittleDisk.nest_closedBall _ _ hy.1, hy.2⟩, ProductScale.cancel]
    exact h ⟨(LittleDisk.closedBall_mul ..).mp hy.1, G.back i hy.2⟩

lemma wire (i) (y z)
    (hy : y ∈ (r i).disk.closedBall) (hz : z ∈ V) :
    v.wire (y, z) ≠ 0 ↔
    (s i).wire ((r i).disk.toHomothety⁻¹.f y, (r i).strip.toHomothety⁻¹.f z) ≠ 0 := by
  rw [G.inside i (show (y, z) ∈ _ from ⟨hy, hz⟩), Ne, ProductScale.push_eq_zero_iff]
  rw [show (r i).productScale⁻¹.f (y, z) =
     ((r i).disk.toHomothety⁻¹.f y, (r i).strip.toHomothety⁻¹.f z) from rfl]

lemma put_member (i) (a : Slot) :
    (Slot.put (r i) a).box.disk ∈ D ↔ a.box.disk ∈ C i := by
  rw [show (Slot.put (r i) a).box.disk = (r i).disk * a.box.disk from rfl]
  exact G.member _ _

lemma transmit {atomic} (h : ∀ i, SlabCover atomic (s i) U (C i)) :
    SlabCover atomic v V D where
  cover := by
    intro z hz y w
    obtain ⟨i, hy⟩ := G.outside z hz y w
    rw [G.wire i _ _ hy hz] at w
    obtain ⟨a, ha, l⟩ := (h i).cover _ (G.back i hz) ((r i).disk.toHomothety⁻¹.f y) w
    exact ⟨_, (G.member i a).mpr ha, (LittleDisk.openBall_mul ..).mpr l⟩
  owns := by
    intro g hg
    obtain ⟨i, a, ha, rfl⟩ := (G.intersectingSlots_eq g).mp hg
    exact (G.put_member i a).mpr ((h i).owns a ha)
  inj := by
    intro g hg k hk e
    obtain ⟨i, a, ha, rfl⟩ := (G.intersectingSlots_eq g).mp hg
    obtain ⟨j, b, hb, rfl⟩ := (G.intersectingSlots_eq k).mp hk
    change (r i).disk * a.box.disk = (r j).disk * b.box.disk at e
    obtain rfl := G.split e
    rw [(h i).inj ha hb (mul_left_cancel e)]
  collarWires := by
    intro g hg
    obtain ⟨i, a, ha, rfl⟩ := (G.intersectingSlots_eq g).mp hg
    exact (G.collarWires i a).mpr ((h i).collarWires a ha)
  hasInjectiveProjection := by
    intro test d hd
    obtain ⟨i, c, hc, rfl⟩ := (G.disks d).mp hd
    exact (G.hasInjectiveProjection i c).mpr ((h i).hasInjectiveProjection test c hc)

lemma reflect {atomic} (h : SlabCover atomic v V D) (i) :
    SlabCover atomic (s i) U (C i) := by
  have guest {a} (ha : a ∈ intersectingSlots (s i) U) :
      Slot.put (r i) a ∈ intersectingSlots v V := (G.intersectingSlots_eq _).mpr ⟨i, a, ha, rfl⟩
  refine ⟨?_, fun a ha => (G.put_member i a).mp (h.owns _ (guest ha)), ?_,
    fun a ha => (G.collarWires i a).mp (h.collarWires _ (guest ha)),
    fun test d hd => (G.hasInjectiveProjection i d).mp (h.hasInjectiveProjection test _ ((G.member i d).mpr hd))⟩
  · intro z hz y w
    have p := (G.slab i z).mpr hz
    have q := ((r i).disk.closedBall_f y).mpr (G.side i z y w).le
    have ne : v.wire ((r i).disk.f y, (r i).strip.f z) ≠ 0 := by
      rw [G.wire i _ _ q p, Homothety.inv_cancel, Homothety.inv_cancel]
      exact w
    obtain ⟨d, hd, k⟩ := h.cover _ p ((r i).disk.f y) ne
    obtain ⟨j, c, hc, rfl⟩ := (G.disks d).mp hd
    obtain rfl := G.equal q (LittleDisk.nest_closedBall _ _ (openBall_subset_closedBall k))
    exact ⟨c, hc, (core_bundle ..).mp k⟩
  · intro a ha b hb e
    apply Slot.put_inj (r i)
    exact h.inj (guest ha) (guest hb) (congrArg ((r i).disk * ·) e)

lemma iff (atomic) :
    SlabCover atomic v V D ↔ ∀ i, SlabCover atomic (s i) U (C i) :=
  ⟨G.reflect, G.transmit⟩

end SlabDecomposition

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
