module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Heights in chart pairs

We collect the rank, freshness and softness facts needed for the last two
geometric arguments: pricing via the fresh section, and paying via band
ranks. In particular `SoftBook` names a family of regularized active gauges
on cuts (for application, infimal convolution with a multiple of rank distance).

§ Restriction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

open Langlands

variable {S : Space} {T : Stage G ℝ S}

/-- A chart pair on separate wires. -/
structure Panel (T : Stage G ℝ S) where
  p : Chart G ℝ
  q : Chart G ℝ
  ne : p.wire ≠ q.wire

namespace Panel

variable (P : Panel T)

abbrev d := P.p.width
abbrev e := P.q.width

def cut (X Y : MP G ℝ) : Panel T :=
  ⟨P.p.cut X, P.q.cut Y, P.ne⟩

def Fresh (i : ℝ) : Prop :=
  P.p.Fresh i ∧ P.q.Fresh i

structure At (i d e : ℝ) : Prop where
  fresh : P.Fresh i
  left : P.d = d
  right : P.e = e

abbrev box := T.slots.box P.p P.q

/-- Denominator of a cut panel. -/
def den (X Y : MP G ℝ) : Cut S := (P.cut X Y).box.lo

/-- Simultaneous row sum. -/
abbrev sum (i : ℝ) (f g : Profile G) : Cut S := P.den (.single i f) (.single i g)

abbrev band (k : Profile G) := T.slots.tri P.p P.q k

abbrev hit (i : ℝ) (f g k : Profile G) : Cut S := P.band k ⊓ P.sum i f g

abbrev span (i : ℝ) (f g k : Profile G) : Cut S := P.band k ⊔ P.sum i f g

end Panel

/-- Basic rank structure and flatness. -/
structure Geometry (T : Stage G ℝ S) : Prop where
  panel (i d e : ℝ) : ∃ P : Panel T, P.At i d e
  dim (P : Panel T) : P.box.rk = max P.d 0 * max P.e 0
  has_den (P : Panel T) (X Y) : P.box.Has (P.den X Y)
  den_sup (P : Panel T) (X Y X' Y') :
    P.den (X ⊔ X') (Y ⊔ Y') = P.den X Y ⊔ P.den X' Y'
  has_band (P : Panel T) (k) : P.box.Has (P.band k)
  band_cut (P : Panel T) (X Y k) :
    (P.cut X Y).band k = P.band k ⊔ P.den X Y
  flat {i} {P : Panel T} : P.Fresh i → (T.gauge i).Flat P.box.lo
  flat_band {i} {P : Panel T} : P.Fresh i → ∀ k, (T.gauge i).Flat (P.band k)

/-- We transport prices between fresh panels via flat isomorphisms;
encoded here only through the resulting equality. -/
structure SoftBook (T : Stage G ℝ S) where
  fee : ℝ → ℝ → Cut S → ℝ
  nonneg (i) {r} (hr : 0 ≤ r) (U) : 0 ≤ fee i r U
  mono (i) {r r'} (hr : 0 ≤ r) (hle : r ≤ r') (U) :
    fee i r U ≤ fee i r' U
  recover (i U) : (T.gauge i).cut U =
    ⨆ (r : ℝ) (_ : 0 ≤ r), ENNReal.ofReal (fee i r U)
  lip (i) {r} (hr : 0 ≤ r) (U V) :
    fee i r U ≤ fee i r V + r * (U.gap V + V.gap U)
  submod (i) {r} (hr : 0 ≤ r) (U V) :
    fee i r (U ⊔ V) + fee i r (U ⊓ V) ≤ fee i r U + fee i r V
  span_eq {P P' : Panel T} {i r d e} (hr : 0 ≤ r)
      (h : P.At i d e) (h' : P'.At i d e) (f g k) :
    fee i r (P.span i f g k) = fee i r (P'.span i f g k)
  hit_eq {P P' : Panel T} {i r d e} (hr : 0 ≤ r)
      (h : P.At i d e) (h' : P'.At i d e) (f g k) :
    fee i r (P.hit i f g k) = fee i r (P'.hit i f g k)
  passive {i} (P : Panel T) (hp : P.Fresh i)
      (Z : MP G ℝ) {F : MP G ℝ} (hf : F.Fresh i)
      {r} (hr : 0 ≤ r) :
    fee i r (P.den Z F) =
      max (P.e - F.mass) 0 * fee i r (T.slots.slot P.p Z)

/-- The horizontal surjection of a section. We use this, flatness
and killing the triangle. See `FreshSection`. -/
structure Arrow (P P' : Panel T) (a : Cut S) : Prop where
  hom : a.Hom P.box P'.box
  epic : a.ran = P'.box.hi
  image (X Y) : a.image (P.den X Y) ≤ P'.den X Y

def FreshSection (T : Stage G ℝ S) : Prop :=
  ∀ {k : Profile G} {x y D E : ℝ}, Wide T.slots.number k x y →
    x < D → y < E → ∀ i : ℝ, ∃ (P P' : Panel T) (a : Cut S),
      Arrow P P' a ∧ P.band k ≤ a.ker ∧
      P.At i D E ∧ P'.At i (D-x) (E-y) ∧ (T.gauge i).Flat a

section

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {X Y : MP G ℝ} {i j : ℝ}

lemma fresh_add (hx : X.Fresh i) (hy : Y.Fresh i) : (X+Y).Fresh i := by
  intro k hk
  exact (Finset.mem_union.mp (Finsupp.support_add hk)).elim (hx k) (hy k)

lemma fresh_single (hj : j < i) (f : Profile G) : (Finsupp.single j f).Fresh i := by
  intro k hk
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hk)]

lemma add_single (h : X i = 0) (f : Profile G) :
    X + Finsupp.single i f = X ⊔ Finsupp.single i f := by
  ext k : 1
  change X k + Finsupp.single i f k = X k ⊔ Finsupp.single i f k
  by_cases hi : k = i
  · rw [hi, h, zero_add, sup_of_le_right zero_le]
  · rw [Finsupp.single_eq_of_ne hi, add_zero, sup_of_le_left zero_le]

lemma add_single_fresh (h : X.Fresh i) (f : Profile G) :
    X + Finsupp.single i f = X ⊔ Finsupp.single i f :=
  add_single (by by_contra hc; exact lt_irrefl i (h i (Finsupp.mem_support_iff.mpr hc))) f

end

namespace Panel

variable (P : Panel T)

lemma den_cut (X Y X' Y') :
    (P.cut X Y).den X' Y' = P.den (X + X') (Y + Y') := by
  simp [den, box, cut, Chart.cut_cut]

lemma den_zero : P.den 0 0 = P.box.lo := by simp [den, box, cut]

lemma hi_cut (X Y) : (P.cut X Y).box.hi = P.box.hi := rfl

lemma d_cut (X Y) : (P.cut X Y).d = P.d - X.mass := by
  simp [cut,d,Chart.width, MP.mass_add, ← sub_sub]

lemma e_cut (X Y) : (P.cut X Y).e = P.e - Y.mass := by
  simp [cut,e,Chart.width, MP.mass_add, ← sub_sub]

variable {P} {i d e : ℝ} {X Y : MP G ℝ}

lemma Fresh.cut (h : P.Fresh i) (hx : X.Fresh i) (hy : Y.Fresh i) :
    (P.cut X Y).Fresh i := ⟨fresh_add h.1 hx, fresh_add h.2 hy⟩

lemma At.cut (h : P.At i d e) (hx : X.Fresh i) (hy : Y.Fresh i) :
    (P.cut X Y).At i (d-X.mass) (e-Y.mass) :=
  ⟨h.fresh.cut hx hy, by rw [d_cut, h.left], by rw [e_cut, h.right]⟩

lemma At.cut_to (h : P.At i d e) (hx : X.Fresh i) (hy : Y.Fresh i)
    {d' e'} (hxd : X.mass = d-d') (hye : Y.mass = e-e') : (P.cut X Y).At i d' e' := by
  simpa [hxd,hye] using h.cut hx hy

end Panel

lemma exists_fresh [T2Space G] {m : ℝ} (hm : 0 ≤ m) (i : ℝ) :
    ∃ X : MP G ℝ, X.Fresh i ∧ X.mass = m := by
  obtain ⟨f,-,hf⟩ := exists_jordan_mass (G := G) hm
  exact ⟨_, fresh_single (sub_lt_self i one_pos) f, (MP.mass_single _ f).trans hf⟩

namespace Geometry

variable (w : Geometry T) (P : Panel T)
include w

lemma den_mono {X Y X' Y'} (hx : X ≤ X') (hy : Y ≤ Y') : P.den X Y ≤ P.den X' Y' := by
  simpa [sup_of_le_right hx, sup_of_le_right hy, eq_comm] using w.den_sup P X Y X' Y'

lemma gap_den (X Y) : P.box.hi.gap (P.den X Y) =
    max (P.d - X.mass) 0 * max (P.e - Y.mass) 0 := by
  have h := ((P.cut X Y).box.rk_eq_gap.symm.trans (w.dim _))
  rwa [Panel.d_cut, Panel.e_cut] at h

/-- Fix an arbitrary fresh pair for each width, defining the height table. -/
def choose (w : Geometry T) (i d e : ℝ) : Panel T := (w.panel i d e).choose

lemma choose_at (i d e : ℝ) : (w.choose i d e).At i d e :=
  (w.panel i d e).choose_spec

def table (f g : Profile G) : Table G :=
  fun i d e k => (T.gauge i).cut ((w.choose i d e).hit i f g k)

end Geometry

namespace SoftBook

variable (h : SoftBook T) (w : Geometry T) {P : Panel T} {i d e : ℝ}
include h

lemma le (i : ℝ) {r} (hr : 0 ≤ r) (U) :
    ENNReal.ofReal (h.fee i r U) ≤ (T.gauge i).cut U := by
  rw [h.recover]
  exact le_iSup₂_of_le r hr le_rfl

lemma fee_flat {r} (hr : 0 ≤ r) {U} (hu : (T.gauge i).Flat U) : h.fee i r U = 0 := by
  refine le_antisymm ?_ (h.nonneg _ hr _)
  simpa [hu.eq] using h.le i hr U

lemma inf_le {r} (hr : 0 ≤ r) {U} (hu : (T.gauge i).Flat U) (V) :
    h.fee i r (V ⊓ U) ≤ h.fee i r V := by
  linarith [h.nonneg i hr (V ⊔ U), h.fee_flat hr hu, h.submod i hr V U]

lemma sup_le {r} (hr : 0 ≤ r) {U} (hu : (T.gauge i).Flat U) (V) :
    h.fee i r (V ⊔ U) ≤ h.fee i r V := by
  linarith [h.nonneg i hr (V ⊓ U), h.fee_flat hr hu, h.submod i hr V U]

lemma span (hp : P.At i d e) {Q : Panel T} (hq : Q.At i d e) (f g k) :
    (T.gauge i).cut (P.span i f g k) = (T.gauge i).cut (Q.span i f g k) := by
  simp only [h.recover]
  exact iSup_congr fun _ => iSup_congr fun hr => by rw [h.span_eq hr hp hq]

lemma meet_eq (hp : P.At i d e) (f g k) :
    w.table f g i d e k = (T.gauge i).cut (P.hit i f g k) := by
  simp only [Geometry.table, h.recover]
  exact iSup_congr fun _ => iSup_congr fun hr => by rw [h.hit_eq hr (w.choose_at ..) hp]

end SoftBook
end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
