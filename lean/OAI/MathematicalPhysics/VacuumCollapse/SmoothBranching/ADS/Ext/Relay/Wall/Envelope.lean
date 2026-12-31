module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Teapot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Verification of the wall sleeves and trench service

Verification of `Teapot` through the staging contract, via the address book.
See ADS `rgeo` and `rattach`.

Most importantly, scores and derivatives are used through viewer moves,
possibly with fine analytic fees; and they track changing charts,
even between years. Here we show in particular:
* drift at the fine relaying price within an ensemble;
* looser but global sliding of readings, through viewer, year, space
  and time;
* step and wet readings, joint with viewer;
* exact symmetry of readings, using staging.

Also the proofs needed for `Wall.TrenchLease`.
The common receipt is `Envelope.Check`, with staging licenses through one
year, including a fee right up to nomination. With the actual casting
and province staging this suffices for `brewed`, getting `Tea`.
`supplied` and `joined` treat the trenches (also need to know
where prefixes lie: `Route`).

Step, drift and slide all begin by translating back to frame coordinates.
It's here that the two pace fees (Cartesian and radius) come into their own.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Envelope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Stage Set Filter
open ZoomCalc.Cart (size)
open Room (Pin)
open Hall (radius spatialPart)

variable [Request] [Design] [Forecast] [Block] [Factory] [Grain] [AddressBook]

local notation "p" => K.real Grain.p
local notation "st" => Factory.studio

open scoped KArith
open Cup

variable [Zoom]

section Sleeves

section
variable (b : Brochure) (w : Copy)

/-- Lookup for one hemisphere. -/
def wing (e : Bool) (x : Pin) :=
  AddressBook.print.seal p b.hall.s e ((st).chart b w e x.1) x.2

theorem split_wing (e : Bool) (x : Pin) :
    read b w x = wing b w e x + wing b w (!e) x := by
  cases e
  · rfl
  · rw [add_comm]
    rfl

end

section
omit [Request] [Design] [Forecast] [Block] [Factory] [AddressBook]

theorem to_band {z} (m : z ∈ Course.sheet p) : z ∈ band p :=
  ⟨⟨by karith [m.1.1, p_pos], by karith [m.1.2, p_pos]⟩, by karith [m.2]⟩

theorem p_le : p ≤ 1 := p_tiny.trans (by karith)

theorem drop {j k : ℕ} (e : k ≤ j) : p^j ≤ p^k :=
  pow_le_pow_of_le_one p_pos.le p_le e

omit [Grain] in theorem flip_pole (e : Bool) (t : K) :
    unflip (!e) t = -unflip e t := by cases e <;> simp [unflip]

end

abbrev wage (b : Brochure) := b.slip.x * c 95

/-- What we need to verify the actual readouts. -/
structure Check (D : ℝ) (b : Brochure) : Prop where
  f : Firing D b
  book : Address.Book AddressBook.print Grain.p
  fit (w e v) : Address.Fit p b.hall.s w ((st).chart b w e v)
  arm (w e) : Arm st b w e
  compare (w v u) : Compare st b b w v u
  hemisphere {w e z x} : z ∈ Course.sheet p → pose b w e z x → 1 ≤ unflip e (x.2 3)
  nom (v x) : Hol (Function.uncurry b.nom) (disc (wage b) (v,x))

namespace Check

variable {D : ℝ} {b : Brochure} (h : Check D b)
variable {w : Copy} {x y : Pin} {e : Bool} {z : Param K}
include h

theorem d : b.hall.d ∈ Ioc 0 p := ⟨h.f.coins.d.pos, h.f.small⟩

theorem span (w e v) :
    Address.Span AddressBook.print p b.hall.s e ((st).chart b w e v) :=
  h.book.span (h.fit ..) _

theorem sweep (w e) :
    Address.Sweep AddressBook.print p b.hall.s e ((st).chart b w e) :=
  h.book.sweep (h.fit w e) _

section
variable (m : z ∈ Course.sheet p) (q : pose b w e z x)
include m q

theorem frame :
    Address.frame b.hall.s e x.2 = (st).chart b w e x.1 z := by
  rw [← q]
  exact ((h.span ..).pose m).frame_eq

theorem lens : Address.Lens b.hall.s e x.2 := by
  rw [← q]
  exact ((h.span ..).pose m).lens

theorem lookup : wing b w e x = Address.formula p (z.1 1) z.2 := by
  unfold wing
  rw [← q]
  exact ((h.span ..).pose m).lookup

end

theorem find (k : wing b w e x ≠ 0) :
    ∃ z ∈ Course.sheet p, pose b w e z x ∧
      (0.1 ≤ (wing b w e x).1 → (wing b w e x).2 = (z.1 1, z.2)) := by
  obtain ⟨z, m, q⟩ := (h.span ..).find k
  refine ⟨z, h.book.core_sheet m, q, ?_⟩
  unfold wing
  rw [← q]
  exact fun a => ((h.span ..).pose (h.book.core_sheet m)).signal (by karith [a])

/-! ## Separation -/

theorem split (a : 0 ≤ unflip e (x.2 3)) :
    read b w x = wing b w e x := by
  have : wing b w (!e) x = 0 := by
    by_contra k
    obtain ⟨_, m, q, -⟩ := h.find k
    have t := h.hemisphere m q
    rw [flip_pole] at t
    karith [a, t]
  rw [split_wing b w e, this, add_zero]

theorem one (m : z ∈ Course.sheet p) (q : pose b w e z x) :
    read b w x = wing b w e x :=
  h.split (zero_le_one.trans (h.hemisphere m q))

theorem ahead (m : z ∈ Course.sheet p) (q : pose b w e z x) (d : High 0 (y-x)) :
    read b w y = wing b w e y := by
  have a : High 0 (y.2 3-x.2 3) := d.snd.apply 3
  have v := a.abs_lt_mon
  rw [mon_zero] at v
  have r := h.hemisphere m q
  apply h.split
  cases e
  · change 0 ≤ y.2 3; change 1 ≤ x.2 3 at r
    karith [r, (abs_lt.mp v).1]
  · change 0 ≤ -y.2 3; change 1 ≤ -x.2 3 at r
    karith [r, (abs_lt.mp v).2]

theorem decoded (a : 0.1 ≤ (read b w x).1) :
    ∃ e z, pose b w e z x ∧ (read b w x).2 = (z.1 1, z.2) := by
  have : ∃ e, 0 ≤ unflip e (x.2 3) :=
    (le_total 0 _).elim (fun t => ⟨false, t⟩) fun t => ⟨true, neg_nonneg.mpr t⟩
  obtain ⟨e, v⟩ := this
  rw [h.split v] at a ⊢
  obtain ⟨z, -, q, k⟩ := h.find (e := e) (x := x) (by
    intro d
    rw [d] at a
    change (0.1 : K) ≤ 0 at a
    karith [a])
  exact ⟨e, z, q, k a⟩

theorem filled (m : z ∈ Address.inset p) (q : pose b w e z x) :
    read b w x = (1, z.1 1, z.2) := by
  have r := h.book.core_sheet (h.book.inset_core m)
  rw [h.one r q]
  unfold wing
  rw [← q]
  exact ((h.span ..).pose r).full m

/-! ## Symmetry

A half's lookup is built from the chart, and will have a pose
whenever nonzero. Stage comparisons give exact transport of
pose labels (`portrait`). This deals with both support and
value because lookup there is given by the pose formula in
angle and angular time (both preserved).
-/

section
omit h [Request] [Design] [Forecast] [Block] [Factory] [AddressBook]

omit [Grain] in theorem slide_coord (t a) (z : Param K) :
    (slide t a z).1 1 = z.1 1 ∧ (slide t a z).2 = z.2 := by
  simp [slide, axis]

theorem slide_sheet (t a) (z : Param K) :
    slide t a z ∈ Course.sheet p ↔ z ∈ Course.sheet p := by
  simp only [Course.sheet, mem_ofPred_eq, (slide_coord t a z).1, (slide_coord t a z).2]

omit [Grain] in theorem slide_onto (t a : K) : Function.Surjective (slide t a) :=
  fun z => ⟨_, sub_add_cancel z _⟩
end

open Rotate

section
variable {i : Iso} {j : Bool} {u v t a : K} (sight : Sighting e j i t a)
variable (honor : ∀ x, b.nom u (i.pos x) = i.m * b.nom v x * i.m.transpose)
include sight honor

theorem portrait (m : z ∈ Course.sheet p) (x : Pt K) :
    pose b w j (slide t a z) (u, i.pos x) ↔ pose b w e z (v, x) := by
  have k := mem_of_mem_nhdsZ ((h.compare w v u).follow sight (to_band m)
    (fun _ _ => Eventually.of_forall honor))
  change (st).chart b w j u (slide t a z) = sway t a ((st).chart b w e v z) at k
  have f : Function.LeftInverse i.symm.pos i.pos := i.pos_symm_pos
  simp only [pose, Studio.place, Course.place, k, ← sight b.hall.s, f.injective.eq_iff]

theorem seen (x : Pt K) : wing b w j (u, i.pos x) = wing b w e (v, x) := by
  by_cases g : ∃ z, z ∈ Course.sheet p ∧ pose b w e z (v, x)
  · obtain ⟨z, m, q⟩ := g
    have q' := (h.portrait sight honor m x).mpr q
    rw [h.lookup m q, h.lookup ((slide_sheet _ _ _).mpr m) q',
      (slide_coord ..).1, (slide_coord ..).2]
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  · by_contra k
    obtain ⟨z, m, q, -⟩ := h.find k
    obtain ⟨z, rfl⟩ := slide_onto t a z
    rw [slide_sheet] at m
    exact g ⟨z, m, (h.portrait sight honor m x).mp q⟩
  · by_contra k
    obtain ⟨z, m, q, -⟩ := h.find k
    exact g ⟨z, m, q⟩
end

theorem az {u v t a : K}
    (honor : ∀ x, b.nom u ((Iso.az t a).pos x) =
      (Iso.az t a).m * b.nom v x * (Iso.az t a).m.transpose)
    (x : Pt K) :
    read b w (u, (Iso.az t a).pos x) = read b w (v, x) := by
  rw [split_wing b w false, split_wing b w false]
  exact congrArg₂ (· + ·) (h.seen (Sighting.az _ _ _) honor x)
    (h.seen (Sighting.az _ _ _) honor x)

theorem echo {u v t} (n : Wallet.Tick b v u t) (x) :
    read b w (u, AxK.shiftT t x) = read b w (v, x) := by
  rw [← Iso.pos_az_shift]
  apply h.az
  intro y
  rw [Iso.pos_az_shift, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one, one_mul,
    mul_one, n.nom]

theorem rot (n : Wallet.Still b) (v a x) :
    read b w (v, AxK.rot a x) = read b w (v, x) := by
  rw [← Iso.pos_az_rot]
  apply h.az
  intro y
  rw [Iso.pos_az_rot, Iso.m_az, Iso.azMat_eq_rotM]
  exact (n.toric _ _).axial _

theorem rev [AxK.Theory] (n : Wallet.Still b) (v x) :
    read b w (v, AxK.rev x) = read b w (v, x) := by
  have u (x) : Iso.rev.pos x = flip true x := by
    rw [Iso.pos_rev]
    funext i; fin_cases i <;> rfl
  have k (e : Bool) : wing b w (!e) (v, Iso.rev.pos x) = wing b w e (v, x) := by
    apply h.seen (Sighting.rev e u)
    intro y
    rw [Iso.pos_rev, Iso.m_rev, AxK.transpose_revM]
    exact n.rev _ _
  rw [← Iso.pos_rev, split_wing b w true, split_wing b w false]
  exact congrArg₂ (· + ·) (k false) (k true)

/-! ## Global sliding

The looser comparison estimate lets us simultaneously change viewer,
year and time freely, and spatial point locally.
-/

section
omit h [Forecast] [Factory] [AddressBook]

private theorem loose {δ d : K} (n : 0 ≤ δ) (u : δ ≤ p^30) (d₀ : d ∈ Ioc 0 p) :
    20*δ + d^(s 630) ≤ p^25 ∧
    (20*δ + d^(s 630)) / p^6 ≤ δ/p^10 + d^(s 628) := by
  have i : 30 ≤ s 630 := by exact_mod_cast (show 30 ≤ (s 630 : ℝ) by eprice [])
  have j : s 628 + 6 ≤ s 630 := by
    exact_mod_cast (show (s 628 : ℝ) + 6 ≤ s 630 by eprice [])
  have d1 := d₀.2.trans p_le
  constructor
  · have f := (pow_le_pow_left₀ d₀.1.le d₀.2 (s 630)).trans (drop i)
    have k := mul_le_mul_of_nonneg_left
      (show p ≤ 1/21 by karith [p_tiny]) (pow_nonneg p_pos.le 25)
    karith [f, k, u, drop (show 26 ≤ 30 by decide)]
  · rw [add_div]
    refine add_le_add ((div_le_div_iff₀ (pow_pos p_pos _) (pow_pos p_pos _)).mpr ?_)
      ((div_le_iff₀ (pow_pos p_pos _)).mpr ?_)
    · have k := mul_le_mul_of_nonneg_left
        (show p ≤ 1/20 by karith [p_tiny]) (pow_nonneg p_pos.le 6)
      rw [mul_comm 20, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by karith [k, drop (show 7 ≤ 10 by decide)]) n
    · refine (pow_le_pow_of_le_one d₀.1.le d1 j).trans ?_
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d₀.1.le d₀.2 _) (pow_nonneg d₀.1.le _)

end

section
variable [GenericAPI.SizeTheory]

omit h [Request] [Design] [Forecast] [Block] [Factory] [AddressBook] [Grain] in
theorem clock_motion {h : Hall K} {e} {x y : Pt K} {δ : K} (a : Address.Lens h.s e x)
    (small : δ ≤ 1) (spat : size (spatialPart (y-x)) ≤ δ) (rad : |h.R y-h.R x| ≤ δ) :
    size (Address.frame h.s e y - Address.frame h.s e x -
      (unflip e (y 0 - x 0), 0, 0)) ≤ 20*δ := by
  let z := ktx (x 0) (ksp y)
  have c : ksp z = ksp y := by funext; simp [ksp, z, ktx]
  have r : AxK.srad z = AxK.srad y := by rw [AxK.srad, c]; rfl
  have f : ksp (flip e z) = ksp (flip e y) := by
    cases e
    · exact c
    · funext i; fin_cases i <;> rfl
  have u : flip e y 0 - unflip e (y 0 - x 0) = flip e z 0 := by
    have t : z 0 = x 0 := rfl
    cases e <;> simp [flip, unflip, t]
    karith
  have eq : Address.frame h.s e y - (unflip e (y 0 - x 0), 0, 0) =
      Address.frame h.s e z := by
    apply Prod.ext u
    exact Prod.ext (by simp [Address.frame, f, r]) (by simp [Address.frame, r])
  rw [sub_right_comm, eq]
  have n := (abs_nonneg _).trans rad
  have sz : size (z-x) ≤ δ := by
    refine Cart.size_le_iff.mpr ⟨n, ?_⟩
    rintro ⟨i, ⟨⟩⟩
    change |z i-x i| ≤ δ
    cases i using Fin.cases
    · change |x 0 - x 0| ≤ δ; simpa using n
    · rename_i i
      change |ksp z i-x _| ≤ δ
      rw [c]
      exact (Cart.size_le_iff.mp spat).2 ⟨i, ()⟩
  have m := a.motion (y := z) (by rw [r]; exact rad.trans small)
  rw [r] at m
  refine m.trans ?_
  change 10 * (_ + |h.R y-h.R x|) ≤ _
  karith [sz, rad]

theorem slide {b' : Brochure} (h' : Check D b') (same : b'.hall = b.hall)
    (c : ∀ v u, Compare st b b' w v u) : Slide b b' w := by
  refine ⟨?_⟩
  intro e z x y δ m q u spat rad
  have sheet := m.mouth.sheet
  let t := unflip e (y.2 0 - x.2 0)
  have n := (abs_nonneg _).trans rad
  have shift := clock_motion (h.lens sheet q) (u.trans (pow_le_one₀ p_pos.le p_le)) spat rad
  rw [h.frame sheet q] at shift
  have next := ((c x.1 y.1).drift e t).pos z (to_band sheet)
  let f := Address.frame b'.hall.s e y.2 - (st).chart b' w e y.1 (later t z)
  have bound : size f ≤ 20*δ + b.hall.d^(s 630) := by
    have sum := add_le_add shift next
    simp only [Course.later] at sum
    have k := (Cart.size_add_le _ _).trans sum
    rw [sub_right_comm, sub_add_sub_cancel, sub_sub_sub_cancel_right] at k
    dsimp only [f]
    rwa [same]
  have z₀ : later t z ∈ Course.sheet p := by
    rw [← slide_time, slide_sheet]
    exact sheet
  obtain ⟨small, rate⟩ := loose n u h.d
  obtain ⟨z', q', k⟩ := ((h'.span ..).pose z₀).motion (bound.trans small)
  have k' := k.trans (div_le_div_of_nonneg_right bound (pow_nonneg p_pos.le _))
  refine ⟨z', ?_, q', k'.trans rate⟩
  obtain ⟨a, r⟩ := later_coord_le (k'.trans ((div_le_iff₀ (pow_pos p_pos _)).mpr
    (show _ ≤ p^2 * p^6 by rw [← pow_add]; exact small.trans (drop (by decide)))))
  exact m.shift a r

/-! ## Fine motion

In other motions we don't have to compensate clocks; just check
that the new residual in frame coordinates keeps the price. Then
by inverse estimate that's preserved on label change (`move`).
-/

omit h [Request] [Design] [Forecast] [Block] [Factory] [AddressBook]
  [GenericAPI.SizeTheory] in
private theorem low_pow (n) : Low 0 (p^n) := by simpa using p_low.pow n

section
omit h [Request] [Design] [Forecast] [Block] [Factory] [AddressBook]

theorem move {s : K} {a : Course K} {f : Address.Printer}
    (m : Address.Pose f p s e a z) {x}
    (v : High 0 (Address.frame s e x - a z)) :
    ∃ z', a.place s e z' = x ∧
      (∀ T, High T (Address.frame s e x - a z) → High T (z'-z)) ∧
      (∀ T, Price T (Address.frame s e x - a z) → Price T (z'-z)) := by
  have r := (Cart.high_size.mpr v).abs_lt (low_pow 25)
  rw [abs_of_nonneg (pow_nonneg p_pos.le _)] at r
  obtain ⟨z', q, k⟩ := m.motion ((le_abs_self _).trans r.le)
  have k' := ((abs_of_nonneg (Cart.size_nonneg _)).le.trans k).trans (le_abs_self _)
  refine ⟨z', q,
    fun _ d => Cart.high_size.mp ((((Cart.high_size.mpr d).div (low_pow 6)).of_abs_le k').mono ?_),
    fun _ d => Cart.price_size.mp ((((Cart.price_size.mpr d).div (low_pow 6)).of_abs_le k').mono ?_)⟩
    <;> simp

end

theorem tracking {T} (m : z ∈ Course.sheet p) (q : pose b w e z x)
    (n : 0 ≤ T) (d : pace b.hall T x y) :
    High T (Address.frame b.hall.s e y.2-Address.frame b.hall.s e x.2) := by
  have a : High T (b.hall.R y.2-b.hall.R x.2) := stride_R b.hall x y ▸ d.2
  have r := (a.mono n).abs_lt_mon
  rw [mon_zero] at r
  have t := (Price.ofNat 10).mul_high ((Cart.high_size.mpr d.1.snd).add a.abs)
  apply Cart.high_size.mp
  rw [zero_add] at t
  apply t.of_abs_le
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  exact ((h.lens m q).motion r.le).trans (le_abs_self _)

theorem step {T} (m : bite z) (q : pose b w e z x)
    (n : 0 ≤ T) (d : pace b.hall T x y) :
    ∃ z', mouth z' ∧ pose b w e z' y ∧ High T (z'-z) := by
  have r := m.mouth.sheet
  have v := h.tracking r q n d
  rw [h.frame r q] at v
  have a : High T (x.1-y.1) := d.1.fst.sub_symm
  have thin := (a.mono n).abs_lt_mon
  rw [mon_zero] at thin
  have motion : High T ((st).chart b w e x.1 z - (st).chart b w e y.1 z) := by
    apply Cart.high_size.mp (a.of_abs_le ?_)
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact (((h.arm w e).lips thin.le).pos z (to_band r)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h.d.1.le (h.d.2.trans p_le)))
  have diff := v.add motion
  rw [sub_add_sub_cancel] at diff
  obtain ⟨z', q', k, -⟩ := move ((h.span ..).pose r) (diff.mono n)
  exact ⟨z', m.high ((k T diff).mono n), q', k T diff⟩

theorem drift {b'} (h' : Check D b') (same : b'.hall = b.hall)
    (m : bite z) (q : pose b w e z x)
    {T} (n : 0 < T) (d : Price T ((st).chart b w e x.1 z - (st).chart b' w e x.1 z)) :
    ∃ z', mouth z' ∧ pose b' w e z' x ∧ Price T (z'-z) := by
  have v : Address.frame b'.hall.s e x.2 = _ := same.symm ▸ h.frame m.mouth.sheet q
  rw [← v] at d
  obtain ⟨z', q', -, k⟩ := move ((h'.span ..).pose m.mouth.sheet) (d.high n)
  exact ⟨z', m.high ((k T d).high n), q', k T d⟩

end

/-! ## Hot cup

Buy analytic discs for sleeves, globally using staging rights to
the nomination; also locally when we have them through prefixes.
Use this to verify the raw writes too (including normals).
-/

omit h [Factory] [AddressBook] [Grain] [Block] in
theorem nonneg (b) : 0 ≤ wage b := by eprice [b.slip.pos]

theorem fee {T v} (m : z ∈ Course.sheet p) (n : 0 ≤ T)
    (a : paid b w T e v z) :
    Address.Fee ((st).chart b w e) T v z :=
  (h.arm w e).wet n (to_band m) a

theorem global (w e v z) (m : z ∈ Course.sheet p) :
    Address.Fee ((st).chart b w e) (wage b) v z :=
  h.fee m (nonneg _) (fun _ _ => h.nom ..)

theorem spin : 0 ≤ D * T.sVal := mul_nonneg h.f.scale (by eprice [])

theorem clean (w e v z) (m : z ∈ Course.sheet p) :
    Hol ((st).chart b w e v) (disc (cost b) z) := by
  apply (h.global w e v z m).1.comp ((Hol.const v).pair Hol.id)
  intro y dy
  rw [disc_prod]
  exact ⟨mem_disc_self, dy.mono ((le_add_of_nonneg_right h.spin).trans h.f.nominal)⟩

theorem width (e x) : Hol (wing b w e) (disc (cost b) x) :=
  ((h.sweep w e).width (nonneg b) h.spin h.f.spin.low (h.global w e) x).mono
    (fun _ d => d.mono h.f.nominal)

theorem lifts (e) : Lifts (wing b w e) :=
  (h.sweep w e).lifts (h.arm w e).lifts

theorem models {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l → ∀ e,
    Models (fun x => wing b w e (v, x))
      (AddressBook.print.sealRaw (spot b.print) Grain.p b.print.hall.s e
        ((st).chartRaw b.print l w e)) := by
  intro a e
  exact (h.span w e v).link ((h.arm w e).link a)
    (.real _) h.f.gauge_reads.s h.f.reads (.mon _) (Firing.cost_pos _)

theorem damp [GenericAPI.SizeTheory] {T} (m : mouth z) (q : pose b w e z x) (n : 0 ≤ T)
    (a : paid b w T e x.1 z) : Hol (read b w) {y | pace b.hall T x y} := by
  have k := (h.sweep ..).wet (h.book.inset_core m.inset) n (h.fee m.sheet n a)
  rw [show ((st).chart b w e x.1).place b.hall.s e z = x.2 from q] at k
  have wet : Hol (wing b w e) {y | pace b.hall T x y} :=
    k.mono (fun _ d => ⟨d.1.fst, h.tracking m.sheet q n d⟩)
  exact wet.congr (fun _ d => (h.ahead m.sheet q (d.1.mono n)).symm)

theorem hol (x) : Hol (read b w) (disc (cost b) x) :=
  (h.width false x).add (h.width true x)

theorem wash (v x) : Hol (fun y => read b w (v, y)) (disc (cost b) x) := by
  apply (h.hol (v, x)).comp ((Hol.const v).pair Hol.id)
  intro y d
  rw [disc_prod]
  exact ⟨mem_disc_self, d⟩

theorem rises : Lifts (read b w) :=
  (h.lifts false).add (h.lifts true)

end Check

variable [PiecerAll]

abbrev poured := Piecer.piece .wall = (st).piece addon

section
variable {D : ℝ} {b : Brochure} {w : Copy} (h : Check D b)
variable (claim : poured)

omit [Zoom] in
theorem poured.raw (claim : poured) (r l w) :
    (Piecer.piece .wall).sleeveRaw r l w.slot = addon.raw r l w := by
  rw [claim]
  simp only [Studio.piece, Copy.ofSlot_slot]

include claim h

theorem ink (w) : silk b w =
    fun v => Paint.ink (gauge b) w (fun x => read b w (v, x)) := by
  funext v
  rw [silk, Wallet.silk, claim]
  simp only [Studio.piece, Copy.ofSlot_slot, addon, gaugeK_eq h.f.gauge_reads]
  rfl

variable [TransferTheory] [FilterTheory]

theorem link {v} {l : Hy (Ledger ℝ)} (a : (b.ledger v).Link l) :
    (silk b w v).Link ((Piecer.piece .wall).sleeveRaw b.print l w.slot) := by
  rw [ink h claim]
  simp only [claim.raw, addon]
  refine h.f.gauge_reads.sleeve _ h.f.fine h.f.reads (.mon _) (Firing.cost_pos _) ?_ (h.wash v)
  intro x hx y hy
  exact (h.models a false hx hy).add (h.models a true hx hy)

theorem hot [GenericAPI.SizeTheory] [AxK.Theory] : Hot b w where
  fine := h.f.fine
  decoded := h.decoded
  full := h.filled
  width := h.hol
  lifts := h.rises
  wet := h.damp
  step := h.step
  echo := h.echo
  rot := h.rot
  rev := h.rev
  ink := ink h claim _
  wash := by
    rw [ink h claim]
    exact h.f.gauge_reads.wash _ h.f.fine (Firing.cost_pos _) h.rises h.wash
  link := link h claim

end

/-! ## Through a province -/

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] {P : Province}

omit [AddressBook] [PiecerAll] in
theorem timed (l : Lease st P) {g : Ensemble} (hg : g.OK P) (w e v d d')
    {z} (m : z ∈ band p) :
    Price (period g) ((st).chart (g.day d).b w e v z - (st).chart (g.day d').b w e v z) := by
  have k : Price (period g) ((st).chart g.y.b w e v z - (st).chart g.z.b w e v z) := by
    cases h : g.pair
    · rw [hg.solo (by simp [h]), sub_self]
      exact .zero
    exact (l.close hg h w e v).pos z m
  cases d <;> cases d'
  · rw [sub_self]; exact .zero
  · exact k
  · exact k.sub_symm
  · rw [sub_self]; exact .zero

theorem brewed [TransferTheory] [FilterTheory] [GenericAPI.SizeTheory] [AxK.Theory]
    (l : Lease st P) (claim : poured)
    (a : ∀ {x : Stagebill}, x.OK P → Check Calendar.dw x.b) : Tea P where
  lease := l
  firing h := (a h).f
  hot h w := hot (a h) claim
  slide h k w :=
    (a h).slide (a k) (k.hall.trans h.hall.symm) (l.compare h k w)
  drift {g} hg w := by
    refine ⟨?_⟩
    intro d d' e z x m q
    have h := hg.day d
    have k := hg.day d'
    exact (a h).drift (a k) (k.hall.trans h.hall.symm) m q
      ((a hg.y).f.toTailored.wide_pos.trans (a hg.y).f.coupon)
      (timed l hg w e x.1 d d' (to_band m.mouth.sheet))

end Sleeves

/-! ## Sending through the trench: echo

Wiring the address book also gives our trench data. We'll pay for it
through our receipt. First a symmetry argument supporting echo needs
both in the lease and in recovering through nomination agreement.

Pose one of the two copies in trench. If the nomination matches
another, with time translation, on germs through the prefixes of this
pose, then this copy's trench data matches. Indeed the formula for
the data only needs the pose germ; one can apply the generic
via-pose drift estimate directly at δ zero.
-/

open scoped Matrix

namespace Echo
open Rotate

def date (t : K) : Pt K := ![t,0,0,0]

section
omit [Request] [Design] [Forecast] [Block] [Factory] [AddressBook] [Grain]

theorem zero : date 0 = 0 := by funext i; fin_cases i <;> rfl

theorem time (x : Pt K) (t) :
    (Iso.az t 0).pos x = x + date t := by
  rw [Iso.pos_az_shift]
  funext i
  fin_cases i
  · rfl
  all_goals exact (add_zero _).symm

theorem y (x : Pt K) (t) : Pole.y (x + date t) = Pole.y x := by
  simp [Pole.y, date]

theorem add {x : Pt K} (n : x ∈ Pole.trench) (t) : x + date t ∈ Pole.trench := by
  unfold Pole.trench Pole.a
  simp only [mem_ofPred_eq, y, Pi.add_apply, show date t 1 = 0 from rfl, add_zero]
  exact n

theorem level (P) (x : Pt K) (t) :
    Address.level P (x + date t) = Address.level P x + (t,0,0) := by
  simp only [Address.level, y]
  simp [date, Prod.mk_add_mk]

theorem unflip_sign (e : Bool) (t : K) :
    unflip e (Pole.bitSign e * t) = t := by cases e <;> simp [Pole.bitSign, unflip]

end

omit [AddressBook] in
theorem follow {b b' : Brochure} {w : Copy} {e : Bool} {v v' t : K}
    (c : Compare st b b' w v v') {z}
    (m : z ∈ Course.sheet p)
    (g : ∀ y ∈ route w z, ∀ᶠ x in nhdsZ ((st).place b w e v y),
      b'.nom v' (x + date (Pole.bitSign e * t)) = b.nom v x) :
    ∀ᶠ u in nhdsZ z,
      (st).chart b' w e v' (Wall.slide t 0 u) = (st).chart b w e v u + (t,0,0) := by
  have v := Sighting.az e (Pole.bitSign e * t) 0
  rw [unflip_sign, show unflip e 0 = 0 by cases e <;> simp [unflip]] at v
  simp only [← sway_time]
  apply c.follow v (to_band m)
  simpa only [time, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one, one_mul, mul_one]

section
omit [Request] [Design] [Forecast] [Block] [Factory] [AddressBook]

variable [ArcTheory] {w : Copy} {e : Bool} {s t : K} {a a' : Course K} {f : Address.Printer}
variable {x : Pt K} {z : Param K} (book : Address.Page f p)
variable (fit : Address.Fit p s w a) (fit' : Address.Fit p s w a')
variable (m : z ∈ Course.sheet p)
variable (g : ∀ᶠ u in nhdsZ z, a' (slide t 0 u) = a u + (t,0,0))

include fit m g

theorem dif (v) : difZ a' (slide t 0 z) v = difZ a z v := by
  have h : HolAt a z := by
    obtain ⟨_, _, ha, -⟩ := fit.2.2
    obtain ⟨r, k⟩ := ha.temper
    exact ⟨r, k z (to_band m)⟩
  have u := h.difZ_add (HolAt.const (t,0,0)) v
  rw [difZ_const, add_zero] at u
  rw [← u]
  exact difZ_congr_line (((limZ_line z v).tendsto.eventually g).mono fun _ eq => by
    unfold slide; rw [add_right_comm]; exact eq)

variable [GenericAPI.SizeTheory]
include book fit'

theorem point (n : x ∈ Pole.trench) (q : Address.inlet p s e a x z) :
    f.sparks p w a' (x + date t) = f.sparks p w a x := by
  have v := (book.transmit fit e).through n m q
  symm
  apply sub_eq_zero.mp
  apply Cart.size_eq_zero.mp
  refine le_antisymm ?_ (Cart.size_nonneg _)
  rw [← zero_div (p^30)]
  refine (book.drift fit fit' e).via n (add n t) m
    ((Check.slide_sheet t 0 z).mpr m) q (pow_nonneg p_pos.le _) ?_ ?_ ?_ ?_
  · rw [y, sub_self, Cart.size_zero]
  · rw [(Check.slide_coord ..).1, sub_self, abs_zero]
  · rw [of_eventually_nhdsZ g, level, v.state, sub_self, Cart.size_zero]
  · intro u _
    rw [dif fit m g, sub_self, Cart.size_zero]

end

omit [Request] [Design] [Forecast] [Block] [Factory] [AddressBook] in
theorem inset_sheet {z z' : Param K} (h : z ∈ Address.inset p) (d : High 0 (z'-z)) :
    z' ∈ Course.sheet p := by
  have a : |z'.1 1-z.1 1| ≤ p^2 := high_thin (d.fst.apply 1)
  have t : |z'.2-z.2| ≤ p^2 := high_thin d.snd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · karith [h.1.1, (abs_le.mp a).1, p_thin, p_pos]
  · karith [h.1.2, (abs_le.mp a).2, p_thin, p_pos]
  · karith [h.2, abs_sub_abs_le_abs_sub z'.2 z.2, t, p_thin, p_tiny]

end Echo

/-- Two nominations agree on germs through all launch prefixes.
Near a trench query the corresponding readings agree too:
agreement of courses near a pose suffices, since
nearby queries are covered by these poses (`move`). -/
theorem sparks_germ [ArcTheory] [GenericAPI.SizeTheory]
    {b b' : Brochure} {w : Copy} {e : Bool} {v v' : K}
    (book : Address.Book AddressBook.print Grain.p)
    (fit : Address.Fit p b.hall.s w ((st).chart b w e v))
    (fit' : Address.Fit p b.hall.s w ((st).chart b' w e v'))
    (c : Compare st b b' w v v') {x z}
    (n : ∀ᶠ y in nhdsZ x, y ∈ Pole.trench)
    (l : ContAtZ ((Address.cape p b.hall.s e).cart Pole.gloss) x)
    (m : z ∈ Course.sheet p)
    (q : Address.inlet p b.hall.s e ((st).chart b w e v) x z)
    (g : ∀ y ∈ route w z, b.nom v =ᶠ[nhdsZ ((st).place b w e v y)] b'.nom v') :
    AddressBook.print.sparks p w ((st).chart b w e v) =ᶠ[nhdsZ x]
      AddressBook.print.sparks p w ((st).chart b' w e v') := by
  obtain ⟨r, k⟩ := eventually_nhdsZ_iff.mp (eventually_eventually_nhdsZ
    (Echo.follow (e := e) (t := 0) c m (fun y hy => (g y hy).mono fun _ he => by
      rw [mul_zero, Echo.zero, add_zero]; exact he.symm)))
  have s := (book.span fit e).pose m
  have a := ((book.transmit fit e).through (of_eventually_nhdsZ n) m q).inset
  have u : ContAtZ (Address.frame b.hall.s e) ((Address.cape p b.hall.s e).cart Pole.gloss x) :=
    q ▸ HolAt.contAtZ ⟨0, s.lens.hol⟩
  filter_upwards [n, (u.comp l).tendsto.eventually (eventually_high_nhdsZ (max r 0))] with y ny d
  rw [← q, s.frame_eq] at d
  have t := d.mono (le_max_right _ _)
  obtain ⟨z', q', h, -⟩ := Check.move s t
  have k' := k z' ((h _ d).price.mono (le_max_left _ _))
  have v' := Echo.point book fit fit' (Echo.inset_sheet a (h _ t)) k' ny q'
  rw [Echo.zero, add_zero] at v'
  exact v'.symm

/-! ## Supplying the trench

The fields coming out through `Teapot` are precisely those of the
address book, so for basic properties can be used directly. For
echo and expensive width estimates, we also have to watch where
the prefix lies.
-/

section

open Pole (fields)

def Route (b : Brochure) : Prop :=
  ∀ {w e v z x}, x ∈ Pole.trench → z ∈ Course.sheet p →
    Address.inlet p b.hall.s e ((st).chart b w e v) x z →
    ∀ y ∈ route w z,
    let X := (st).place b w e v y
    (2.1 ≤ |X 3|) ∧
    (x ∈ Pole.alley → ∃ u ∈ Pole.trench, Pole.a u ≤ 0.4 ∧
      X = (Address.cape p b.hall.s e).cart Pole.gloss u)

section
omit [Request] [Design] [Forecast] [Block] [Factory] [AddressBook]

theorem cape (h : Hall K) (e) : Pole.cape h e = Address.cape p h.s e := by
  simp [Pole.cape, Address.cape]

omit [Grain] in
theorem through {x : Pt K} (h : 2.1 ≤ |x 3|) :
    ∀ᶠ y in nhdsZ x, 2 ≤ |y 3| :=
  (eventually_high_nhdsZ 0).mono fun y d => by
    have t := (d.apply 3).sub_symm.abs_lt (ExactPrice.real (show (1/10 : ℝ) ≠ 0 by norm_num)).low
    rw [map_div₀, map_one, map_ofNat, abs_of_pos (show (0 : K) < 1/10 by karith)] at t
    karith [abs_sub_abs_le_abs_sub (x 3) (y 3), h, t]

end

variable [PiecerAll] [Aperture] [Vista] [Bell] [Rider] [Pole.Intake] [Teapot]

theorem fields_eq (b e m) :
    fields b e m = fun x => AddressBook.print.sparks p (Address.copy m)
      ((st).chart b (Address.copy m) e x.1) x.2 := by
  funext x
  simp only [fields, Pole.supply, Teapot.intake]
  rfl

namespace Check
variable {D : ℝ} {b : Brochure} (h : Check D b)
include h

theorem good (e v) : (Pole.supply b e v).Good (Pole.cape b.hall e) := by
  rw [Pole.supply, Teapot.intake, cape]
  exact h.book.cable (fun w => h.fit w e v) e

theorem wires (e) {v} {l : Hy (Ledger ℝ)} (a : (b.ledger v).Link l) :
    (Pole.supply b e v).Link (Pole.Intake.raw b.print l e) := by
  simp only [Pole.supply, Teapot.intake, Teapot.raw]
  exact h.book.cableLink (fun w => h.fit w e v) (Firing.cost_pos _) (h.clean · e v)
    (fun w => (h.arm w e).link a) (.real _) h.f.reads (.mon _)

theorem rises_fields (e m) :
    LiftsOn (fields b e m) {x | x.2 ∈ Pole.trench} := by
  rw [fields_eq]
  exact (h.book.current (h.fit _ e) e).lifts (h.clean _ e) (h.arm ..).lifts

variable {e : Bool} {v t : K} {x : Pt K} {T : ℝ}

theorem wet_fields (n : 0 ≤ T) (m) (hx : x ∈ Pole.trench)
    (pay : ∀ z ∈ Course.sheet p,
      Address.inlet p b.hall.s e ((st).chart b (Address.copy m) e v) x z →
      paid b (Address.copy m) T e v z) :
    Hol (fields b e m) (disc T (v,x)) := by
  obtain ⟨z, a, q⟩ := (h.book.transmit (h.fit (Address.copy m) e v) e).enter hx
  have s := h.book.core_sheet (h.book.inset_core a)
  rw [fields_eq]
  exact (h.book.current (h.fit _ e) e).wet hx s q n (h.fee s n (pay z s q))

section
variable (r : Route b)
include r

theorem wet_trench (n : 0 ≤ T)
    (pay : ∀ x : Pt K, 2 ≤ |x 3| → Hol (Function.uncurry b.nom) (disc T (v,x)))
    (m) (hx : x ∈ Pole.trench) :
    Hol (fields b e m) (disc T (v,x)) :=
  h.wet_fields n m hx (fun _ s q y hy => pay _
    (le_trans (by karith) (r hx s q y hy).1))

theorem wet_alley (n : 0 ≤ T) (pay : Pole.bathed b e v T)
    (m) (ha : x ∈ Pole.alley) :
    Hol (fields b e m) (disc T (v,x)) := by
  have hx : x ∈ Pole.trench :=
    ⟨by karith [ha.1], by karith [ha.2.1], by karith [ha.2.2]⟩
  apply h.wet_fields n m hx
  intro z s q y hy
  obtain ⟨u, hu, du, eq⟩ := (r hx s q y hy).2 ha
  rw [eq, ← cape]
  exact pay u hu du

theorem echo_fields [ArcTheory] [GenericAPI.SizeTheory] {v'}
    (nom : ∀ x : Pt K, 2 ≤ |x 3| →
      b.nom v' (x + Echo.date (Pole.bitSign e * t)) = b.nom v x)
    (m) (hx : x ∈ Pole.trench) :
    fields b e m (v', x + Echo.date t) = fields b e m (v,x) := by
  obtain ⟨z, a, q⟩ := (h.book.transmit (h.fit (Address.copy m) e v) e).enter hx
  have s := h.book.core_sheet (h.book.inset_core a)
  rw [fields_eq]
  refine Echo.point h.book (h.fit ..) (h.fit ..) s
    (Echo.follow (h.compare ..) s ?_) hx q
  exact fun y hy => (through (r hx s q y hy).1).mono (fun z hz => nom z hz)

end

/-! ## Field drift

Pay by through-chart comparisons, not by differentiating in
the trench data. Even the fine comparison through years follows
from this.
-/

variable {b' : Brochure} (h' : Check D b') (same : b'.hall = b.hall)

section
include h' same

theorem motion (hx : x ∈ Pole.trench) (m) {v' u} (small : u ∈ Icc (0 : K) 1)
    (a : ((st).chart b (Address.copy m) e v).Dist p ((st).chart b' (Address.copy m) e v')
      (b.hall.d ^ s 630 * u)) :
    size (fields b e m (v,x) - fields b' e m (v',x)) ≤ b.hall.d ^ s 620 * u := by
  rw [fields_eq, fields_eq]
  have d := h.d
  have d1 := d.2.trans p_le
  have t : b.hall.d ^ s 630 ≤ b.hall.d ^ s 620 * p ^ 30 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ d.1.le d.2 30) (pow_nonneg d.1.le (s 620)))
    rw [← pow_add]
    exact pow_le_pow_of_le_one d.1.le d1 (by
      exact_mod_cast (show (s 620 : ℝ) + 30 ≤ s 630 by eprice []))
  refine ((h.book.drift (h.fit ..) (same ▸ h'.fit ..) e).dist hx ?_ a).trans ?_
  · exact (mul_le_of_le_one_right (pow_nonneg d.1.le _) small.2).trans
      (t.trans (mul_le_of_le_one_left (pow_nonneg p_pos.le _) (pow_le_one₀ d.1.le d1)))
  · apply (div_le_iff₀ (pow_pos p_pos _)).mpr
    rw [mul_right_comm _ u (p ^ 30)]
    exact mul_le_mul_of_nonneg_right t small.1

theorem change (hx : x ∈ Pole.trench) (m) {v'}
    (c : Compare st b b' (Address.copy m) v v') :
    size (fields b e m (v,x) - fields b' e m (v',x)) ≤ b.hall.d ^ s 620 := by
  rw [← mul_one (b.hall.d ^ s 620)]
  apply h.motion h' same hx m ⟨zero_le_one, le_rfl⟩
  have a (f : Course K) : f.later 0 = f := by
    funext z
    simp only [Course.later, later, zero_smul, add_zero]
    exact sub_zero _
  simpa only [mul_one, a] using c.drift e 0

theorem close_fields (hx : x ∈ Pole.trench) (m)
    (a : ((st).chart b (Address.copy m) e v).Close p ((st).chart b' (Address.copy m) e v) T) :
    Price T (fields b e m (v,x) - fields b' e m (v,x)) := by
  rw [fields_eq, fields_eq]
  exact (h.book.drift (h.fit ..) (same ▸ h'.fit ..) e).close hx a

end

theorem supplied [ArcTheory] [GenericAPI.SizeTheory] (r : Route b) (e) : Pole.Supplied b e where
  good := h.good e
  link := h.wires e
  lifts := h.rises_fields e
  wet n f m _ := h.wet_trench r n f m
  small n f m _ := h.wet_alley r n f m
  lips {v v'} m {_} hx := by
    rcases le_total |v-v'| 1 with a|a
    · rw [min_eq_right a]
      exact h.motion h rfl hx m ⟨abs_nonneg _, a⟩ ((h.arm ..).lips a)
    · rw [min_eq_left a, mul_one]
      exact h.change h rfl hx m (h.compare ..)
  echo f m _ := h.echo_fields r f m

end Check

variable [AlmanacTables] [Desk] [Calendar]

theorem joined {P : Province} (l : Lease st P)
    (a : ∀ {x : Stagebill}, x.OK P → Check Calendar.dw x.b)
    {g : Ensemble} (hg : g.OK P) (e) :
    Pole.Joined g.coupon e where
  diff m v {_} hx :=
    (a hg.y).change (a hg.z) (hg.z.hall.trans hg.y.hall.symm) hx m (l.compare hg.y hg.z _ v v)
  price m v {x} hx := by
    change Price (period g) (fields g.y.b e m (v,x) - fields g.z.b e m (v,x))
    cases h : g.pair
    · rw [hg.solo (by simp [h]), sub_self]
      exact .zero
    · exact (a hg.y).close_fields (a hg.z) (hg.z.hall.trans hg.y.hall.symm) hx m
        (l.close hg h _ _ v)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Envelope
