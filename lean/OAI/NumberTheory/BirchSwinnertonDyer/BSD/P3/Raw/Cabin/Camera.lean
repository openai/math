module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Title
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Grants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic

/-!
# Reading high moves

Here we specify additional features of the cabin inscription. Along
with elementary restrictions, we need the formulas for cleared shifts
and for reading to bands. These will serve both the projective spark
(cylindrical wire) proof and the decoding at all tops.

These are high formulas: we work where the source and destination
folios are concentrated and could in fact be using represented
sections in window coefficients. The destination where denominators
are cleared, though, need not be high, nor be a particular kind
of top.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4

variable {C : Context} (b : Cabin C)

structure Shot where
  D : Sheet C
  a : Spokes
  t : ℝ
  pos : 0 < t
  arithmetic : a.Arithmetic
  room : b.Room D
  face : ↑a.face ⊆ b.range

abbrev Covers.shot {b : Cabin C} {D a} (h : b.Covers D a) : b.Shot :=
  ⟨D,a,1,zero_lt_one,h.valid.arithmetic,h.room,h.face⟩

variable {b}

namespace Shot
variable (x : b.Shot)

abbrev ribbon : Ribbon := ⟨x.a,x.D,1,x.t⟩

abbrev wire := x.ribbon.wire C
abbrev wide := x.ribbon.wide C
abbrev High (p) := x.wide.High p

lemma root : x.a.root ∈ b.range := x.face x.a.root_mem

lemma axes : x.ribbon.axes C ⊆ b.range :=
  Set.union_subset x.face x.room

lemma valid : x.ribbon.Valid C where
  finite := b.block.finite.subset x.axes
  subset := x.axes.trans b.block.subset
  arithmetic := x.arithmetic
  spectator i _ := (x.D.width_pos i).le
  pos := x.pos

lemma grants : x.D.Grants x.ribbon := ⟨x.valid,rfl,rfl⟩

end Shot

variable {D : Sheet C}

lemma Room.engrave_rect (h : b.Room D) : b.engrave (b.rect D) = LegTwist.rectangle D := by
  rw [engrave_apply,LegTwist.inflate_plain]
  change _ = LegTwist.plain (Twist.rectangle D)
  refine congrArg _ (Twist.ext ?_ ?_)
  · funext i
    by_cases m : i ∈ b.range
    · obtain ⟨i,rfl⟩ := m; rw [Twist.pole_inflate]; rfl
    · rw [Twist.pole_inflate_outside _ _ _ m]
      exact (by_contra (fun e => m (h (show D i ≠ C.R.ref from e)))).symm
  · simp [rect]

lemma Room.caption (h : b.Room D) : b.Caption (b.cover D) D.lampDress :=
  ⟨D.valid_lampDress,h, TCell.ext rfl rfl h.engrave_rect⟩

namespace Shot
variable (x : b.Shot)

lemma seams :
    ((b.spokes x.a).map b.engrave.cut : Multiset (Cut (TT ℝ))) = x.ribbon.cuts := by
  unfold spokes
  rw [List.map_map,← Multiset.map_coe, Finset.coe_toList]
  apply Multiset.map_congr rfl
  intro i hi
  have hi' : i ∈ b.range := x.face (Finset.mem_of_mem_erase hi)
  apply Subtype.ext
  change b.engrave.lin (Twist.pair _ _ _) = LegTwist.plain (Twist.pair i x.a.root _)
  rw [engrave_lin,LegTwist.extend_plain,Twist.extend_pair, b.k_axis hi', b.k_axis x.root]

abbrev upper (p : Ceiling) := b.upper x.D x.a p
abbrev slice (v : Place ℚ) (k l : ℝ) := b.slice x.D x.a v k l

lemma unary (a : Pole) :
    b.engrave.lin (Twist.unary (b.axis x.a.root) a) = LegTwist.unary x.a.root a := by
  rw [engrave_lin,LegTwist.extend_plain,Twist.extend_unary,b.k_axis x.root]
  rfl

lemma top (p : Ceiling) :
    b.engrave (x.upper p).d = x.ribbon.twist + x.wire.pole p := by
  change b.engrave (b.rect _ + Twist.unary _ _) = _
  rw [TMap.add,x.room.engrave_rect,x.unary]
  rfl

lemma captionE {p} (hp : x.High p) : b.Caption (x.upper p) (x.wire.dressE p) :=
  ⟨x.valid.dressE hp,x.axes,TCell.ext rfl x.seams (x.top _)⟩

lemma captionB (v k l) : b.Caption (x.slice v k l) (x.wire.dressB v k l) := by
  refine ⟨x.valid.dressB ..,x.axes,TCell.ext rfl ?_ ?_⟩
  · have e : b.engrave.cut (b.stamp x.a (Cabin.mark v (l-k))) = x.wire.mark v k l :=
      Subtype.ext (x.unary _)
    exact congrArg₂ Multiset.cons e x.seams
  · refine (x.top _).trans ?_
    unfold TreeWireData.pole
    rw [Pole.uniform_single]
    rfl

end Shot

variable (M : ModuleCat.{0} ℤ)
variable {x y : b.Shot}

namespace Inscriber

variable (i : b.Inscriber)

def play {s t : Folio b.T} {D E : Dress C} (c : b.Caption s D) (e : b.Caption t E)
    (a : D.raw ⟶ E.raw) : s.val (b.studio M) ⟶ t.val (b.studio M) :=
  (i.iso c M).hom ≫ (C.R.eval.obj M).map a ≫ (i.iso e M).inv

lemma play_res {s t} {D E} (c : b.Caption s D) (e : b.Caption t E) (h : s ≤ t) :
    i.play M c e (D.res E) = Folio.restrict (b.studio M) h := by
  rw [play,← Category.assoc, ← i.res c e h, Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma play_comp {s t u} {D E H} (c : b.Caption s D) (e : b.Caption t E) (k : b.Caption u H)
    (a f) :
    i.play M c k (a ≫ f) = i.play M c e a ≫ i.play M e k f := by simp [play]

lemma play_inj {s t} {D E} (c : b.Caption s D) (e : b.Caption t E)
    [(C.R.eval.obj M).Faithful] : Function.Injective (i.play M c e) := by
  intro f g h
  rwa [play,play,cancel_epi,cancel_mono,(C.R.eval.obj M).map_injective.eq_iff] at h

end Inscriber

namespace Shot

structure Change (x y : b.Shot) : Prop where
  inc : x.D ≤ y.D
  shrink : x.a ≤ y.a

abbrev step (x y : b.Shot) := Ribbon.res C x.ribbon y.ribbon
abbrev fee (x y : b.Shot) := x.a.shiftFee y.a

lemma Change.fits (h : Change x y) : (step x y).Fits (fee x y) :=
  Ribbon.scalar_fits x.valid y.valid h.shrink h.inc

/-- Adjust the degree. -/
abbrev liftTo (s : Folio b.T) (J : b.T) : Folio b.T := ⟨s.ps,J⟩

/-- A dressed arrow pays after clearance to J. -/
def Prints (i : b.Inscriber)
    {s t} {D E} (c : b.Caption s D) (e : b.Caption t E)
    (a : D.raw ⟶ E.raw) : Prop :=
  ∀ (J : b.T), s.d ≤ J → t.d ≤ J →
  ∀ (u : Folio.Sends (b.studio M) s (liftTo t J))
    (w : Folio.Sends (b.studio M) t (liftTo t J)),
    i.play M c e a ≫ w.res = u.res

end Shot
open Shot

variable (b)

/-- Inscription with clearing formulas. -/
structure Camera extends b.Inscriber where
  killed (M : ModuleCat.{0} ℤ) {x y : b.Shot} (h : x.Change y) :
    ∀ p ∈ b.spokes x.a, QSlot.Killed (QSlot (b.studio M) (b.spokes y.a)) p
  step (M : ModuleCat.{0} ℤ) {x y : b.Shot} (h : x.Change y)
      {p q} (hp : x.High p) (hq : y.High q) (l : (fee x y).pay p ≤ q) :
    Prints M toInscriber (x.captionE hp) (y.captionE hq) ((Shot.step x y).onE hp hq (h.fits.allows l))

  read (M : ModuleCat.{0} ℤ) (x : b.Shot) {p} (hp : x.High p)
      (v : Place ℚ) (k l : ℝ) (hk : k ≤ -p v) (lo : Finsupp.single v (-k) ≤ p) :
    Prints M toInscriber (x.captionE hp) (x.captionB v k l) (x.wide.read v l hp hk)

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
