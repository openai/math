module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display.DisplayCoherence
public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueSite
public import OAI.NumberTheory.Langlands.EquivDefs

/-!
# Equivalence from wires
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display

open scoped Ac

variable {O : Type} [CommRing O]
variable {C : Venue O} {D : Draft O} (S : Display C D)

def pick (X : C) : S.Wire X := (S.every X).some

section
variable {u : S.site.Frame} {x y z w : S.site.venue u}

-- Stamps in D for calculation.
def dot (x : S.site.venue u) : D.R := spot x
def ink (f : Mor x y) : D.R := stamp f
theorem ink_inj : Function.Injective (S.ink : Mor x y → _) := stamp_inj

theorem ink_seq (f : Mor x y) (g : Mor y z) : S.ink (f ≫ₐ g) = S.ink g * S.ink f := rfl
theorem ink_t (f : Mor x y) (g : Mor z w) :
    S.ink (f ⊗ₐ g) = D.t (S.ink f) (S.ink g) := rfl

variable {X Y : C}

def write (i : S.Wire X) (j : S.Wire Y)
    (hx : S.dot x = S.draw i i (aid X)) (hy : S.dot y = S.draw j j (aid Y))
    (f : Mor X Y) : Mor x y :=
  ⟨S.draw i j f,
    by change S.dot y * _ = _; rw [hy, mul, Mor.seq_aid],
    by change _ * S.dot x = _; rw [hx, mul, Mor.aid_seq]⟩

/-- Canonical isomorphism between two wires for the same object. -/
def switch (i j : S.Wire X)
    (hx : S.dot x = S.draw i i (aid X)) (hy : S.dot y = S.draw j j (aid X)) :
    IsoA x y where
  hom := S.write i j hx hy (aid X)
  inv := S.write j i hy hx (aid X)
  hom_inv := S.ink_inj ((S.mul ..).trans (by rw [Mor.aid_seq, ← hx]; rfl))
  inv_hom := S.ink_inj ((S.mul ..).trans (by rw [Mor.aid_seq, ← hy]; rfl))

end

variable (u : S.site.Frame)

def functor : AF C (S.site.venue u) where
  obj X := ⟨S.draw (S.pick X) (S.pick X) (aid X), S.obj _⟩
  map f := S.write (S.pick _) (S.pick _) rfl rfl f
  map_aid _ := rfl
  map_add _ _ := S.ink_inj (S.add ..)
  map_seq _ _ := S.ink_inj (S.mul ..).symm

def eta : IsoA (tUnit (S.site.venue u)) (S.functor u (tUnit C)) :=
  S.switch S.one (S.pick _) S.unit.symm rfl

def mu (X Y) : IsoA (S.functor u X ⊗ₒ S.functor u Y) (S.functor u (X ⊗ₒ Y)) :=
  S.switch (S.join (S.pick X) (S.pick Y)) (S.pick _)
    ((S.tensor (S.pick X) (S.pick X) (S.pick Y) (S.pick Y) (aid X) (aid Y)).trans
      (by rw [tMap_aid])) rfl

theorem ink_map {X Y} (f : Mor X Y) :
    S.ink ((S.functor u).map f) = S.draw (S.pick X) (S.pick Y) f := rfl

theorem ink_aid (X) :
    S.ink (aid (S.functor u X)) = S.draw (S.pick X) (S.pick X) (aid X) := rfl

theorem ink_eta :
    S.ink (S.eta u).hom = S.draw S.one (S.pick _) (aid _) := rfl

theorem ink_mu (X Y) :
    S.ink (S.mu u X Y).hom = S.draw (S.join (S.pick X) (S.pick Y)) (S.pick _) (aid _) := rfl

theorem ink_l (X) :
    S.ink (tLUnit (S.functor u X)).hom =
    S.draw (S.join S.one (S.pick X)) (S.pick X) (tLUnit _).hom :=
  S.L_draw _

theorem ink_r (X) :
    S.ink (tRUnit (S.functor u X)).hom =
    S.draw (S.join (S.pick X) S.one) (S.pick X) (tRUnit _).hom :=
  S.R_draw _

theorem ink_b (X Y) :
    S.ink (tBraid (S.functor u X) (S.functor u Y)).hom =
    S.draw (S.join (S.pick X) (S.pick Y)) (S.join (S.pick Y) (S.pick X)) (tBraid _ _).hom :=
  S.B_draw ..

theorem ink_a (X Y Z) :
    S.ink (tAssoc (S.functor u X) (S.functor u Y) (S.functor u Z)).hom =
    S.draw (S.join (S.join (S.pick X) (S.pick Y)) (S.pick Z))
      (S.join (S.pick X) (S.join (S.pick Y) (S.pick Z))) (tAssoc _ _ _).hom :=
  S.A_draw ..

/-- Equivalence, using arbitrary wire choices. -/
def tfun : TFun C (S.site.venue u) where
  toAF := S.functor u
  unit := S.eta u
  mul := S.mu u
  mul_nat _ _ := S.ink_inj (by
    simp only [ink_seq, ink_t, ink_map, ink_mu, tensor, mul, Mor.seq_aid, Mor.aid_seq])
  braid _ _ := S.ink_inj (by
    simp only [ink_seq, ink_mu, ink_map, ink_b, mul, Mor.seq_aid, Mor.aid_seq])
  assoc _ _ _ := S.ink_inj (by
    simp only [ink_seq, ink_t, ink_aid, ink_map, ink_mu, ink_a, tensor, tMap_aid, mul,
      Mor.seq_aid, Mor.aid_seq])
  lunit _ := S.ink_inj (by
    simp only [ink_seq, ink_t, ink_aid, ink_map, ink_eta, ink_mu, ink_l, tensor, tMap_aid, mul,
      Mor.aid_seq])
  runit _ := S.ink_inj (by
    simp only [ink_seq, ink_t, ink_aid, ink_map, ink_eta, ink_mu, ink_r, tensor, tMap_aid, mul,
      Mor.aid_seq])

theorem linear : VLinear (S.tfun u) :=
  fun _ _ _ _ => S.ink_inj (S.scale ..)

theorem equiv : (S.tfun u).IsEquiv where
  full X Y h := by
    obtain ⟨f, hf⟩ := S.full (S.pick X) (S.pick Y) (S.ink h) (spot_stamp h) (stamp_spot h)
    exact ⟨f, S.ink_inj hf⟩
  faithful X Y _ _ h := S.inj (S.pick X) (S.pick Y) (congrArg S.ink h)
  essSurj y := by
    obtain ⟨X, i, hi⟩ := S.covers (spot_obj y)
    exact ⟨X, ⟨S.switch (S.pick X) i rfl hi.symm⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display
