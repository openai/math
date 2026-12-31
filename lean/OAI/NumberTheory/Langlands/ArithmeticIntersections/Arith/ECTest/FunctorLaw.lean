module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.Detection
public import OAI.NumberTheory.Langlands.AF.TensorCarries
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFExact

/-!
# Detection of the two tensor functors
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest

open Token
open scoped Ac

open Filter

namespace Raw

variable (d : Raw) (s : Side)

/-- Functor laws, including exactness. -/
structure ValidAF : Prop where
  aid (X) : d.arr s (aid X) = aid _
  seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    d.arr s (f ≫ₐ g) = d.arr s f ≫ₐ d.arr s g
  add {X Y} (f g : Mor X Y) :
    d.arr s (f + g) = d.arr s f + d.arr s g
  exact {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA f g → ShortExactA (d.arr s f) (d.arr s g)

@[instance_reducible]
def af (h : d.ValidAF s) : AF (s.cat d.R) (s.cat d.S) where
  obj := d.obj s
  map := d.arr s
  map_aid := h.aid
  map_seq := h.seq
  map_add := h.add

theorem exact (h : d.ValidAF s) : (d.af s h).Exact := fun _ _ _ _ _ => h.exact _ _

end Raw

@[instance_reducible]
def F {R S} (m : Map R S) (s : Side) := (s.functor m).toAF

@[instance_reducible]
def monoidal {R S} (m : Map R S) (s : Side) : (F m s).Monoidal :=
  (s.functor m).monoidal

theorem faithful {R S} (m : Map R S) (s : Side) : (F m s).Faithful := by
  cases s
  · exact m.faithfulC
  · exact m.faithfulG


theorem transfer_eq {R S} (m : Map R S) (s : Side)
    {X Y : s.cat R} {X' Y' : s.cat S}
    {i : IsoA (F m s X) X'} {j : IsoA (F m s Y) Y'}
    {f g : Mor X Y} {f' g' : Mor X' Y'}
    (hf : (F m s).Carries i j f f')
    (hg : (F m s).Carries i j g g') {r : Prop} :
    Transfer r (f = g) (f' = g') := of_iff (hf.eq_iff hg (faithful m s)).symm

theorem eventual_af (s : Side) : ∀ᶠ d in probing, d.ValidAF s := by
  have a : ∀ᶠ d in probing, ∀ X, d.arr s (aid X) = aid _ := by
    apply probe (fun _ => objects s fun X => arrows s X X fun f => last (f = aid X))
    simp only [objects_iff, arrows_iff, last_iff]
    constructor
    · intro R S m _ X f
      exact transfer_eq m s ((F m s).carries_map _) ((F m s).carries_aid _)
    · intro d h X
      exact (h X _).go rfl
  have b : ∀ᶠ d in probing, ∀ X Y Z (f : Mor X Y) (g : Mor Y Z),
      d.arr s (f ≫ₐ g) = d.arr s f ≫ₐ d.arr s g := by
    apply probe (fun _ => objects s fun X => objects s fun Y => objects s fun Z =>
      arrows s X Y fun f => arrows s Y Z fun g => arrows s X Z fun h => last (h = f ≫ₐ g))
    simp only [objects_iff, arrows_iff, last_iff]
    constructor
    · intro R S m _ X Y Z f g h
      let T := F m s
      exact transfer_eq m s (T.carries_map h) ((T.carries_map f).seq (T.carries_map g))
    · intro d h X Y Z f g
      exact (h X Y Z f g _).go rfl
  have c : ∀ᶠ d in probing, ∀ X Y (f g : Mor X Y),
      d.arr s (f + g) = d.arr s f + d.arr s g := by
    apply probe (fun _ => objects s fun X => objects s fun Y =>
      arrows s X Y fun f => arrows s X Y fun g => arrows s X Y fun h => last (h = f + g))
    simp only [objects_iff, arrows_iff, last_iff]
    constructor
    · intro R S m _ X Y f g h
      let T := F m s
      exact transfer_eq m s (T.carries_map h) ((T.carries_map f).add (T.carries_map g))
    · intro d h X Y f g
      exact (h X Y f g _).go rfl
  have e : ∀ᶠ d in probing, ∀ X Y Z (f : Mor X Y) (g : Mor Y Z),
      ShortExactA f g → ShortExactA (d.arr s f) (d.arr s g) := by
    apply probe (fun _ => objects s fun X => objects s fun Y => objects s fun Z =>
      arrows s X Y fun f => arrows s Y Z fun g => last (ShortExactA f g))
    simp only [objects_iff, arrows_iff, last_iff]
    constructor
    · intro R S m _ X Y Z f g
      have he : (F m s).Exact := by cases s; exact m.exactC; exact m.exactG
      exact of_iff ⟨fun h => he h, (faithful m s).of_map_shortExact⟩
    · exact fun _ h X Y Z f g => (h X Y Z f g).go
  filter_upwards [a, b, c, e] with _ a b c e using ⟨a, b _ _ _, c _ _, e _ _ _⟩

/-! ## Tensor compatibility -/

/-- Multiplication witnesses transport as commuting squares. -/
theorem carries_mul {R S} (m : Map R S) (s : Side)
    {X Y Z} (i : IsoA (X ⊗ₒ Y) Z) :
    (F m s).Carries ((monoidal m s).cmul (.refl _) (.refl _)) (.refl _)
      i.hom ((raw m).mul s i).hom := by
  let T := F m s
  let e := (monoidal m s).mul X Y
  change T.map i.hom ≫ₐ aid _ = (e.inv ≫ₐ aid _ ⊗ₐ aid _) ≫ₐ e.hom ≫ₐ T.map i.hom
  simp

theorem carries_unit {R S} (m : Map R S) (s : Side)
    {X} (i : IsoA (tUnit _) X) :
    (F m s).Carries (monoidal m s).unit.symm (.refl _)
      i.hom ((raw m).unit s i).hom := by
  let T := F m s
  let e := (monoidal m s).unit
  change T.map i.hom ≫ₐ aid _ = e.inv ≫ₐ e.hom ≫ₐ T.map i.hom
  simp

abbrev Raw.μ (d : Raw) (s : Side) (X Y : s.cat d.R) := d.mul s (.refl (X ⊗ₒ Y))
abbrev Raw.ε (d : Raw) (s : Side) := d.unit s (.refl _)

variable (s : Side)

private theorem assoc :
    ∀ᶠ d in probing, ∀ X Y Z,
      (d.μ s X Y).hom ▷ₐ d.obj s Z ≫ₐ (d.μ s _ _).hom ≫ₐ d.arr s (tAssoc X Y Z).hom =
        (tAssoc ..).hom ≫ₐ d.obj s X ◁ₐ (d.μ s Y Z).hom ≫ₐ (d.μ s _ _).hom := by
  apply probe (fun _ => objects s fun X => objects s fun Y => objects s fun Z =>
    objects s fun L => objects s fun P => objects s fun V => objects s fun W =>
    muls s X Y L fun i => muls s Y Z P fun j =>
    muls s L Z V fun k => muls s X P W fun l =>
    arrows s V W fun f => last
      (i.hom ▷ₐ Z ≫ₐ k.hom ≫ₐ f =
        (tAssoc X Y Z).hom ≫ₐ X ◁ₐ j.hom ≫ₐ l.hom))
  simp only [objects_iff, muls_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ X Y Z _ _ _ _ i j k l f
    let T := F m s
    let M := monoidal m s
    have hz := T.carries_aid (.refl (T Z))
    have hx := T.carries_aid (.refl (T X))
    have a := (carries_mul m s i).tensor M.toSemMonoidal hz
    have b := hx.tensor M.toSemMonoidal (carries_mul m s j)
    have c := M.carries_assoc (.refl (T X)) (.refl (T Y)) (.refl (T Z))
    exact transfer_eq m s (a.seq ((carries_mul m s k).seq (T.carries_map f)))
      (c.seq (b.seq (carries_mul m s l)))
  · intro d h X Y Z
    exact (h X Y Z _ _ _ _ (.refl _) (.refl _) (.refl _) (.refl _) _).go (by simp)

private theorem natural :
    ∀ᶠ d in probing, ∀ X X' Y Y' (f : Mor X X') (g : Mor Y Y'),
      d.arr s f ⊗ₐ d.arr s g ≫ₐ (d.μ s _ _).hom =
        (d.μ s _ _).hom ≫ₐ d.arr s (f ⊗ₐ g) := by
  apply probe (fun _ => objects s fun X => objects s fun X' =>
    objects s fun Y => objects s fun Y' => objects s fun Z => objects s fun Z' =>
    muls s X Y Z fun i => muls s X' Y' Z' fun j =>
    arrows s X X' fun f => arrows s Y Y' fun g => arrows s Z Z' fun h =>
    last (f ⊗ₐ g ≫ₐ j.hom = i.hom ≫ₐ h))
  simp only [objects_iff, muls_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ _ _ _ _ _ _ i j f g h
    let T := F m s
    have t := (T.carries_map f).tensor (monoidal m s).toSemMonoidal (T.carries_map g)
    exact transfer_eq m s (t.seq (carries_mul m s j)) ((carries_mul m s i).seq (T.carries_map h))
  · intro d h X X' Y Y' f g
    exact (h _ _ _ _ _ _ (.refl _) (.refl _) f g _).go (by simp)

private theorem braid :
    ∀ᶠ d in probing, ∀ X Y,
      (d.μ s X Y).hom ≫ₐ d.arr s (tBraid X Y).hom =
        (tBraid ..).hom ≫ₐ (d.μ s Y X).hom := by
  apply probe (fun _ => objects s fun X => objects s fun Y =>
    objects s fun P => objects s fun Q =>
    muls s X Y P fun i => muls s Y X Q fun j =>
    arrows s P Q fun f => last (i.hom ≫ₐ f = (tBraid X Y).hom ≫ₐ j.hom))
  simp only [objects_iff, muls_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ X Y _ _ i j f
    let T := F m s
    have b := (monoidal m s).carries_braid (.refl (T X)) (.refl (T Y))
    exact transfer_eq m s ((carries_mul m s i).seq (T.carries_map f)) (b.seq (carries_mul m s j))
  · intro d h X Y
    exact (h X Y _ _ (.refl _) (.refl _) _).go (by simp)

private theorem lunit :
    ∀ᶠ d in probing, ∀ X,
      (d.ε s).hom ▷ₐ d.obj s X ≫ₐ (d.μ s _ _).hom ≫ₐ d.arr s (tLUnit X).hom =
        (tLUnit _).hom := by
  apply probe (fun _ => objects s fun X => objects s fun U => objects s fun P =>
    units s U fun i => muls s U X P fun j =>
    arrows s P X fun f => last (i.hom ▷ₐ X ≫ₐ j.hom ≫ₐ f = (tLUnit X).hom))
  simp only [objects_iff, units_iff, muls_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ X _ _ i j f
    let T := F m s
    let M := monoidal m s
    have hx := T.carries_aid (.refl (T X))
    have a := (carries_unit m s i).tensor M.toSemMonoidal hx
    exact transfer_eq m s (a.seq ((carries_mul m s j).seq (T.carries_map f)))
      (M.carries_lunit (.refl _))
  · intro d h X
    exact (h X _ _ (.refl _) (.refl _) _).go (by simp)

private theorem runit :
    ∀ᶠ d in probing, ∀ X,
      d.obj s X ◁ₐ (d.ε s).hom ≫ₐ (d.μ s _ _).hom ≫ₐ d.arr s (tRUnit X).hom =
        (tRUnit _).hom := by
  apply probe (fun _ => objects s fun X => objects s fun U => objects s fun P =>
    units s U fun i => muls s X U P fun j =>
    arrows s P X fun f => last (X ◁ₐ i.hom ≫ₐ j.hom ≫ₐ f = (tRUnit X).hom))
  simp only [objects_iff, units_iff, muls_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ X _ _ i j f
    let T := F m s
    let M := monoidal m s
    have hx := T.carries_aid (.refl (T X))
    have a := hx.tensor M.toSemMonoidal (carries_unit m s i)
    exact transfer_eq m s (a.seq ((carries_mul m s j).seq (T.carries_map f)))
      (M.carries_runit (.refl _))
  · intro d h X
    exact (h X _ _ (.refl _) (.refl _) _).go (by simp)

namespace Raw

variable (d : Raw) (s : Side)

/-- Valid tensor map for a side. -/
structure Laws : Prop extends d.ValidAF s where
  mul_nat {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    d.arr s f ⊗ₐ d.arr s g ≫ₐ (d.μ s _ _).hom =
      (d.μ s _ _).hom ≫ₐ d.arr s (f ⊗ₐ g)
  assoc (X Y Z) :
    (d.μ s X Y).hom ▷ₐ d.obj s Z ≫ₐ (d.μ s _ _).hom ≫ₐ d.arr s (tAssoc X Y Z).hom =
      (tAssoc ..).hom ≫ₐ d.obj s X ◁ₐ (d.μ s Y Z).hom ≫ₐ (d.μ s _ _).hom
  braid (X Y) :
    (d.μ s X Y).hom ≫ₐ d.arr s (tBraid X Y).hom =
      (tBraid ..).hom ≫ₐ (d.μ s Y X).hom
  lunit (X) :
    (d.ε s).hom ▷ₐ d.obj s X ≫ₐ (d.μ s _ _).hom ≫ₐ d.arr s (tLUnit X).hom =
      (tLUnit _).hom
  runit (X) :
    d.obj s X ◁ₐ (d.ε s).hom ≫ₐ (d.μ s _ _).hom ≫ₐ d.arr s (tRUnit X).hom =
      (tRUnit _).hom

@[instance_reducible]
def monoidal (h : d.Laws s) : (d.af s h.toValidAF).Monoidal :=
  { h with
    mul := d.μ s
    unit := d.ε s }

end Raw

theorem eventual_laws : ∀ᶠ d in probing, d.Laws s := by
  filter_upwards [eventual_af s, natural s, assoc s, braid s, lunit s, runit s] with
    d af nat a b l r
  exact ⟨af, nat _ _ _ _, a, b, l, r⟩

theorem canonical_mul : ∀ᶠ d in probing, ∀ X Y Z (i : IsoA (X ⊗ₒ Y) Z),
    (d.μ s X Y).hom ≫ₐ d.arr s i.hom = (d.mul s i).hom := by
  apply probe (fun _ => objects s fun X => objects s fun Y =>
    objects s fun P => objects s fun Z =>
    muls s X Y P fun j => muls s X Y Z fun i =>
    arrows s P Z fun f => last (j.hom ≫ₐ f = i.hom))
  simp only [objects_iff, muls_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ _ _ _ _ j i f
    exact transfer_eq m s ((carries_mul m s j).seq ((F m s).carries_map f)) (carries_mul m s i)
  · intro d h X Y Z i
    exact (h X Y _ Z (.refl _) i i.hom).go (by simp)

theorem canonical_unit : ∀ᶠ d in probing, ∀ X (i : IsoA (tUnit _) X),
    (d.ε s).hom ≫ₐ d.arr s i.hom = (d.unit s i).hom := by
  apply probe (fun _ => objects s fun P => objects s fun X =>
    units s P fun j => units s X fun i =>
    arrows s P X fun f => last (j.hom ≫ₐ f = i.hom))
  simp only [objects_iff, units_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ _ _ j i f
    exact transfer_eq m s ((carries_unit m s j).seq ((F m s).carries_map f)) (carries_unit m s i)
  · intro d h X i
    exact (h _ X (.refl _) i i.hom).go (by simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest
