module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.FunctorLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import Mathlib.Analysis.Real.Cardinality

/-!
# Detection of arithmetic maps (before strength)
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest

open Token
open scoped Ac

open Filter Cardinal

variable {R S : Arith}

/-- Fiber comparison (direction suitable for carries). -/
@[instance_reducible] def φ (m : Map R S) (X : R.C) :
    IsoA (m.g (R.η X)) (S.η (m.c X)) := (m.fiber.app X).symm

theorem carries_fiber (m : Map R S) {X P} (i : IsoA (R.η X) P) :
    m.g.Carries (φ m X) (.refl _) i.hom ((raw m).fiber i).hom := by
  change _ ≫ₐ aid _ = (φ m X).hom ≫ₐ (φ m X).inv ≫ₐ m.g.map i.hom
  simp

private theorem via_inv {C D : Ac} {F : AF C D}
    {X Y : C} {X' Y' : D} {i : IsoA (F X) X'} {j : IsoA (F Y) Y'}
    {f : Mor X Y} {f' : Mor X' Y'}
    (h : f' ≫ₐ j.inv = i.inv ≫ₐ F.map f) :
    F.Carries i j f f' := by
  unfold AF.Carries
  apply j.inv_isIso.cancel_right.mp
  simp [h]

theorem carries_eta (m : Map R S) {X Y} (f : Mor X Y) :
    m.g.Carries (φ m X) (φ m Y) (R.η.map f) (S.η.map (m.c.map f)) :=
  via_inv (m.fiber.natural f)


theorem carries_eta_mul (m : Map R S) {X Y Z} (i : IsoA (X ⊗ₒ Y) Z) :
    m.g.Carries (m.tg.cmul (φ m X) (φ m Y)) (φ m Z)
      ((R.ηT.mul X Y).hom ≫ₐ R.η.map i.hom)
      ((S.ηT.mul _ _).hom ≫ₐ S.η.map ((raw m).mul .c i).hom) := by
  change m.g.Carries _ _ _
    ((S.ηT.mul _ _).hom ≫ₐ S.η.map ((m.tc.mul _ _).hom ≫ₐ m.c.map i.hom))
  rw [S.η.map_seq, ← Mor.seq_assoc]
  refine AF.Carries.seq ?_ (carries_eta m i.hom)
  apply via_inv
  change _ = ((m.fiber.app _).hom ⊗ₐ (m.fiber.app _).hom ≫ₐ (m.tg.mul _ _).hom) ≫ₐ _
  rw [Mor.seq_assoc, Mor.seq_assoc]
  exact m.fiber_mul X Y

theorem carries_eta_unit (m : Map R S) {X} (i : IsoA (tUnit _) X) :
    m.g.Carries m.tg.unit.symm (φ m X)
      (R.ηT.unit.hom ≫ₐ R.η.map i.hom)
      (S.ηT.unit.hom ≫ₐ S.η.map ((raw m).unit .c i).hom) := by
  change m.g.Carries _ _ _
    (S.ηT.unit.hom ≫ₐ S.η.map (m.tc.unit.hom ≫ₐ m.c.map i.hom))
  rw [S.η.map_seq, ← Mor.seq_assoc]
  refine AF.Carries.seq ?_ (carries_eta m i.hom)
  apply via_inv
  rw [Mor.seq_assoc]
  exact m.fiber_unit

abbrev Raw.ν (d : Raw) (X : d.R.C) := d.fiber (X := X) (.refl _)

theorem fiber_natural : ∀ᶠ d in probing, ∀ X Y (f : Mor X Y),
    d.S.η.map (d.arr .c f) ≫ₐ (d.ν Y).hom =
      (d.ν X).hom ≫ₐ d.arr .g (d.R.η.map f) := by
  apply probe (fun R =>
    objects .c fun X => objects .c fun Y => objects .g fun P => objects .g fun Q =>
    fibers X P fun i => fibers Y Q fun j =>
    arrows .c X Y fun f => arrows .g P Q fun g =>
    last (R.η.map f ≫ₐ j.hom = i.hom ≫ₐ g))
  simp only [objects_iff, fibers_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ _ _ _ _ i j f g
    exact transfer_eq m .g ((carries_eta m f).seq (carries_fiber m j))
      ((carries_fiber m i).seq (m.g.carries_map g))
  · intro d h X Y f
    exact (h X Y _ _ (.refl _) (.refl _) f _).go (by simp)

theorem fiber_mul : ∀ᶠ d in probing, ∀ X Y,
    (d.S.ηT.mul _ _).hom ≫ₐ d.S.η.map (d.μ .c X Y).hom ≫ₐ (d.ν _).hom =
      (d.ν X).hom ⊗ₐ (d.ν Y).hom ≫ₐ (d.mul .g (d.R.ηT.mul X Y)).hom := by
  apply probe (fun R =>
    objects .c fun X => objects .c fun Y => objects .c fun Z =>
    objects .g fun P => objects .g fun Q => objects .g fun W =>
    fibers X P fun x => fibers Y Q fun y => fibers Z W fun z =>
    muls .c X Y Z fun i => muls .g P Q W fun j =>
    last (((R.ηT.mul X Y).hom ≫ₐ R.η.map i.hom) ≫ₐ z.hom =
      x.hom ⊗ₐ y.hom ≫ₐ j.hom))
  simp only [objects_iff, fibers_iff, muls_iff, last_iff]
  constructor
  · intro R S m _ _ _ _ _ _ _ x y z i j
    have t := (carries_fiber m x).tensor m.tg.toSemMonoidal (carries_fiber m y)
    exact transfer_eq m .g ((carries_eta_mul m i).seq (carries_fiber m z)) (t.seq (carries_mul m .g j))
  · intro d h X Y
    rw [← Mor.seq_assoc]
    exact (h X Y _ _ _ _ (.refl _) (.refl _) (.refl _) (.refl _) _).go (by simp)

theorem fiber_unit : ∀ᶠ d in probing,
    d.S.ηT.unit.hom ≫ₐ d.S.η.map (d.ε .c).hom ≫ₐ (d.ν _).hom =
      (d.unit .g d.R.ηT.unit).hom := by
  apply probe (fun R =>
    objects .c fun X => objects .g fun P => fibers X P fun x =>
    units .c X fun i => units .g P fun j =>
    last ((R.ηT.unit.hom ≫ₐ R.η.map i.hom) ≫ₐ x.hom = j.hom))
  simp only [objects_iff, fibers_iff, units_iff, last_iff]
  constructor
  · intro R S m _ _ _ x i j
    exact transfer_eq m .g ((carries_eta_unit m i).seq (carries_fiber m x))
      (carries_unit m .g j)
  · intro d h
    rw [← Mor.seq_assoc]
    exact (h _ _ (.refl _) (.refl _) _).go (by simp)

theorem canonical_fiber : ∀ᶠ d in probing, ∀ X P (i : IsoA (d.R.η X) P),
    (d.ν X).hom ≫ₐ d.arr .g i.hom = (d.fiber i).hom := by
  apply probe (fun _ =>
    objects .c fun X => objects .g fun Q => objects .g fun P =>
    fibers X Q fun j => fibers X P fun i =>
    arrows .g Q P fun f => last (j.hom ≫ₐ f = i.hom))
  simp only [objects_iff, fibers_iff, arrows_iff, last_iff]
  constructor
  · intro R S m _ _ _ _ j i f
    exact transfer_eq m .g ((carries_fiber m j).seq (m.g.carries_map f)) (carries_fiber m i)
  · intro d h X P i
    exact (h X _ P (.refl _) i i.hom).go (by simp)

theorem preserves_bundle : ∀ᶠ d in probing, ∀ X : d.R.C, IsBundle X → IsBundle (d.obj .c X) := by
  apply probe (fun _ => objects .c fun X => last (IsBundle X))
  simp only [objects_iff, last_iff]
  constructor
  · intro R S m _ X
    change Transfer _ (IsBundle X) (IsBundle (m.c X))
    exact of_iff ⟨fun _ => inferInstance, fun _ => m.isBundle_of_c X⟩
  · exact fun _ h X => (h X).go

private theorem preserves_real (s : Side) (p : ∀ R, s.cat R → ℝ)
    (hp : ∀ {R S} (m : Map R S) X, p S ((raw m).obj s X) = p R X) :
    ∀ᶠ d in probing, ∀ X, p d.S (d.obj s X) = p d.R X := by
  have h : ∀ᶠ d in probing, ∀ (r : ℝ) X, p d.R X = r → p d.S (d.obj s X) = r := by
    apply combine mk_real.le
    intro r
    apply probe (fun R => objects s fun X => last (p R X = r))
    simp only [objects_iff, last_iff]
    exact ⟨fun m _ X => of_iff (eq_iff_eq_cancel_right.mpr (hp m X).symm),
      fun _ h X => (h X).go⟩
  exact h.mono fun _ v X => v _ X rfl

theorem eventual_map : ∀ᶠ c in rough, ∃ m : Map c.R c.S, m.token = c.f := by
  apply of_typed
  filter_upwards [
    combineSide eventual_laws, preserves_bundle,
    preserves_real .c Arith.deg (fun m => m.deg_eq),
    preserves_real .g Arith.rank (fun m => m.rank_eq),
    fiber_natural, fiber_mul, fiber_unit, canonical_fiber,
    combineSide canonical_mul, combineSide canonical_unit] with d laws b deg rank nat f u k l v
  have fm (X Y) := (f X Y).trans (congrArg (_ ≫ₐ ·) (l .g _ _ _ _).symm)
  let m : Map d.R d.S := {
    c := d.af .c (laws .c).toValidAF
    g := d.af .g (laws .g).toValidAF
    exactC := d.exact .c _
    exactG := d.exact .g _
    tc := d.monoidal .c (laws .c)
    tg := d.monoidal .g (laws .g)
    fiber := ⟨d.ν, nat _ _⟩
    fiber_mul := fm
    fiber_unit := u.trans (v .g _ _).symm
    isBundle := fun {X} h => b X h
    rank_eq := rank
    deg_eq := deg
  }
  refine ⟨m, ?_⟩
  change m.token = d.token
  funext t
  cases t with
  | obj s => cases s <;> rfl
  | arr s => cases s <;> rfl
  | mul s i =>
    have h := l s _ _ _ i
    cases s <;> exact congrArg (Token.mul _) (IsoA.ext h)
  | unit s i =>
    have h := v s _ i
    cases s <;> exact congrArg (Token.unit _) (IsoA.ext h)
  | fiber i => exact congrArg Token.fiber (IsoA.ext (k _ _ i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest
