module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Airfield
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee.Daytrip
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swing

/-!
# One way to obtain clearance

Assume cabins can compare by ascending matinees at a common sufficiently
high pair of shutters. Each slot has a relation of clean glowing viewer changes,
from old to new. Old atom finds new if we grow in this slot, and on the
other slot new atom finds old. Need swivel-compatible kernels for any pair
of such viewer changes. This will issue the bridle needed for mixed pairing;
we invert on one slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open scoped Ac
namespace Air
variable [Db.Law]
    {A : Air g K} {e : A.Spool}
    {M : Type} [GeneralizedBooleanAlgebra M] {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}

open _root_.CategoryTheory
set_option backward.isDefEq.lazyProjDelta false

variable {x x' : Swatch g} {i i' : A.Pad}

/-- Turn from old fitment to new, at shutter r. Each connection
shines and is clean. -/
structure Vane (f : Fitment e x i) (f' : Fitment e x' i') (r : ℚ) where
  movie : Matinee (A.obj x i).seed (A.obj x' i').seed
  flow : ∀ j k, IsoA ((A.f.see mainU) ((f.album r).wire j))
    ((A.f.see mainU) ((f'.album r).wire k)) → Prop
  glows ⦃j k δ⦄ : flow j k δ → (f.album r).Glows (f'.album r) movie j k δ
  clean ⦃j k δ⦄ : flow j k δ → GlowClean e.d (A.f.zone mainU) δ.hom

namespace Vane

variable {f : Fitment e x i} {f' : Fitment e x' i'} {r : ℚ} (v : Vane f f' r)

def Ahead : Prop := ∀ j, ∃ k δ, v.flow j k δ
def Astern : Prop := ∀ k, ∃ j δ, v.flow j k δ

/-- Represents a DG arrow. -/
abbrev On (a : (A.obj x i).venue.C ⟶ (A.obj x' i').venue.C) : Prop :=
  v.movie.On a

abbrev Climbs (vista : Vista g K) (z' : Swatch g) : Prop :=
  v.On (A.gov.ascent A.D vista (x.palette mainU) (x'.palette mainU) (z'.palette mainU) i i')

lemma clean_inv {j k δ} (h : v.flow j k δ) :
    GlowClean e.d (A.f.zone mainU) δ.symm.hom :=
  fun _ => (v.clean h _).inv_left

end Vane

namespace Cabin

variable {w' : Coord g} (c : Cabin e M w) (d : Cabin e M w')

/-- Synchronous comparison. -/
structure Veer (r : ℚ) where
  old : c.lo ≤ r
  new : d.lo ≤ r
  front : Vane c.front d.front r
  back : Vane c.back d.back r
  mass ⦃j j' δ k k' ε⦄ : back.flow j j' δ → front.flow k k' ε →
    (c.deal old old).mass j k = (d.deal new new).mass j' k'
  turn ⦃j j' δ k k' ε⦄ : back.flow j j' δ → front.flow k k' ε → ∀ ω, Swivel e.d δ ε
    ((A.f.see mainU).sub ((c.deal old old).ker j k ω))
    ((A.f.see mainU).sub ((d.deal new new).ker j' k' ω))

def Veer.Up {c d} {r} (v : Veer (w := w) (w' := w') (e := e) (M := M) c d r)
    (vista : Vista g K) : Prop :=
  v.front.Climbs vista w'.xy ∧ v.back.Climbs vista w'.xy

def Clockwise (vista : Vista g K) : Prop :=
  ∃ r, ∃ v : Veer c d r, v.Up vista ∧ v.front.Ahead ∧ v.back.Astern

def Counterclockwise (vista : Vista g K) : Prop :=
  ∃ r, ∃ v : Veer c d r, v.Up vista ∧ v.front.Astern ∧ v.back.Ahead

end Cabin

/-! ## Wage credentials -/
variable {r : ℚ} {f : Fitment e x i} {f' : Fitment e x' i'}

abbrev Gloves (f : Fitment e x i) (f' : Fitment e x' i') (r : ℚ)
    (o : A.Feed X) (p : Pole g K) (vista : Vista g K)
    (z z' : Swatch g) (j j' : A.Pad)
    (m : Matinee (A.obj x i).seed (A.obj x' i').seed) : Prop :=
  Shifter m.play ∧ ∀ a : Arch (f.hall r).toHouse (f'.hall r).toHouse, a.send = m.play →
    (f.track r o p vista z j).Reins (f'.track r o p vista z' j') a

variable {v : Vane f f' r} {o : A.Feed X} {vista : Vista g K}
    {z z' : Swatch g} {j j' : A.Pad} {slot : ℕ}

private lemma gloves_of
    {m : Matinee (A.obj x i).seed (A.obj x' i').seed}
    {g' : (A.obj x i).venue.C ⟶ (A.obj x' i').venue.C}
    (on : m.On g') (fair : o.wages.Fair) (t : Trial A.gov vista slot x' z' i' j')
    (pull : ∀ u, g'.pull (o.wide p vista x' z' i' j' u) = o.wide p vista x z i j u) :
    Gloves f f' r o p vista z z' j j' m := by
  refine ⟨on.shifter,fun a eq u => ?_⟩
  change o.wide _ _ _ _ _ _ u = _ ∘ a.obj
  unfold Arch.obj
  erw [eq]
  exact ((on.pull (Payroll.wide_charge fair t _ _ _ u)).trans (pull u)).symm

lemma Vane.gloves [Theme.GrowLaw] {fuel : Fuel}
    (up : v.Climbs vista z')
    (wind : A.gov.Crosswind A.D fuel vista)
    (t : Trial A.gov vista slot x z i j)
    (t' : Trial A.gov vista slot x' z' i' j')
    (le : x ≤ x') (larger : z ≤ z')
    (fair : o.wages.Fair) (p : Pole g K) :
    Gloves f f' r o p vista z z' j j' v.movie ∧
      ∃ n, Matinee.Returns n v.movie ∧ Gloves f' f r o p vista z' z j' j n := by
  let g' : (A.obj x i).venue.C ⟶ (A.obj x' i').venue.C := A.gov.ascent A.D vista (x.palette mainU) (x'.palette mainU) (z'.palette mainU) i i'
  have on : v.movie.On g' := up
  have l := Swatch.mono le mainU
  have l' := Swatch.mono larger mainU
  have : IsIso g' := wind.climb t t' l l'
  have live (u) : g'.pull (o.wide p vista x' z' i' j' u) = o.wide p vista x z i j u :=
    wind.climb_wage fair t t' l l' ..
  obtain ⟨_,back,k⟩ := on.retreat
  refine ⟨gloves_of on fair t' live, _,k,gloves_of back fair t (fun u => ?_)⟩
  erw [← live]
  exact IsCharge.inv_pull (C := (A.obj x' i').venue.C) (Payroll.wide_charge fair t' _ _ _ _) g'

namespace Cabin

variable {w' : Coord g} {c : Cabin e M w} {d : Cabin e M w'} [Theme.GrowLaw]
    {Yf : A.Feed Y} {Xf : A.Feed X} {a : Pilot q p} {b : Spark g} {s : Droit} {Ω : M}
    (pre : Preflight Yf Xf b a)
    (desc : Latch e.d) (duel : Duel A.bank e.A)
    (cok : c.Warm Yf Xf b a s Ω)
    (dok : d.Warm Yf Xf b a s Ω)
    (le : w ≤ w')
include pre desc duel cok dok le

lemma Clockwise.crosses (h : c.Clockwise d a.v) :
    c.Crosses Yf Xf a d := by
  obtain ⟨_,wind⟩ := pre.wind
  obtain ⟨_,r,⟨x,y⟩,ahead,ast⟩ := h
  have both := Coord.xy_mono le
  obtain ⟨-,n,t,n'⟩ := Vane.gloves x wind cok.license.front dok.license.front le.1 both pre.fairX p
  have g := (Vane.gloves y wind cok.license.back dok.license.back le.2 both pre.fairY q).1
  choose u α ex using ahead
  choose v β ey using ast
  refine ⟨_,r.old,r.new,?_⟩
  obtain ⟨_,credit,⟨_,ey,cy⟩,⟨_,ex,cx⟩⟩ := swing
    (lhs := c.back.setup _) (lhs' := d.back.setup _)
    (rhs := c.front.setup _) (rhs' := d.front.setup _)
    (c.deal r.old r.old) (d.deal r.new r.new)
    desc duel (cok.play.valid r.old r.old).credit
    (f := r.back.movie) (g := n) g.1 n'.1 v u β (fun j => (α j).symm)
    (fun _ => ⟨r.back.glows (ey _),r.back.clean (ey _)⟩)
    (fun _ => ⟨(r.front.glows (ex _)).back t,r.front.clean_inv (ex _)⟩)
    (fun _ _ => r.mass (ey _) (ex _)) (fun _ _ => r.turn (ey _) (ex _))
  exact ⟨_,credit,⟨_,g.2 _ ey,cy⟩,⟨_,n'.2 _ ex,cx⟩⟩

lemma Counterclockwise.crosses (h : c.Counterclockwise d a.v) :
    d.Crosses Yf Xf a c := by
  obtain ⟨_,wind⟩ := pre.wind
  obtain ⟨_,r,⟨x,y⟩,ast,ahead⟩ := h
  have both := Coord.xy_mono le
  obtain ⟨-,n,t,n'⟩ := Vane.gloves y wind cok.license.back dok.license.back le.2 both pre.fairY q
  have g := (Vane.gloves x wind cok.license.front dok.license.front le.1 both pre.fairX p).1
  choose u α ex using ast
  choose v β ey using ahead
  refine ⟨_,r.new,r.old,?_⟩
  obtain ⟨_,credit,⟨_,ey,cy⟩,⟨_,ex,cx⟩⟩ := swing
    (lhs := d.back.setup _) (lhs' := c.back.setup _)
    (rhs := d.front.setup _) (rhs' := c.front.setup _)
    (d.deal r.new r.new) (c.deal r.old r.old)
    desc duel (dok.play.valid r.new r.new).credit
    (f := n) (g := r.front.movie) n'.1 g.1 v u (fun j => (β j).symm) α
    (fun _ => ⟨(r.back.glows (ey _)).back t,r.back.clean_inv (ey _)⟩)
    (fun _ => ⟨r.front.glows (ex _),r.front.clean (ex _)⟩)
    (fun _ _ => (r.mass (ey _) (ex _)).symm)
    (fun _ _ _ => (r.turn (ey _) (ex _) _).symm)
  exact ⟨_,credit,⟨_,n'.2 _ ey,cy⟩,⟨_,g.2 _ ex,cx⟩⟩

end Cabin

namespace Fieldbook

def Rotates (bks : Fieldbook e M) (vista : Vista g K) : Prop :=
  ∀ ⦃w w'⦄ ⦃c : Cabin e M w⦄ ⦃d : Cabin e M w'⦄, w ≤ w' → bks.booked c → bks.booked d →
    (w.rhs = w'.rhs → c.Clockwise d vista) ∧
    (w.lhs = w'.lhs → c.Counterclockwise d vista)

lemma Rotates.clearance [Theme.GrowLaw] {bks : Fieldbook e M}
    {Yf : A.Feed Y} {Xf : A.Feed X} {a : Pilot q p} {b : Spark g} {s : Droit} {Ω : M}
    (h : bks.Rotates a.v)
    (pre : Preflight Yf Xf b a)
    (desc : Latch e.d) (duel : Duel A.bank e.A)
    (heat : bks.Heated Yf Xf b a s Ω) : bks.Clearance Yf Xf a := by
  intro _ _ _ _ le l r
  obtain ⟨x,y⟩ := h le l r
  exact ⟨fun g => (x g).crosses pre desc duel (heat l) (heat r) le,
    fun g => (y g).crosses pre desc duel (heat l) (heat r) le⟩

end Fieldbook
end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
