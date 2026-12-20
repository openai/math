module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Coh
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Split
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.PowX
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare

/-!
# Axial divisor steps in width RR

We isolate a few elliptic inputs still to be provided:

* polarized (projective) and origin Cartier (#23),
* pullback by prime-to-char scalar injective on H,
  and existence of nontrivial doubles (#29).

We specialize Euler characteristic divisor rule and pullback injectivity
for finite powers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

/-- Elliptic geometry inputs. -/
class EllInput : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A] :
    (E.X A).Projective

  cartier (E : Curve) {F : Type} [Field F] [E.Smooth F] (Y : Space F) :
    ((E.X F).prod Y).Cartier ((fst ..).comap (E.sz F))

  injective {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {ι : Type} [Finite ι] {c : ι → Color}
    (L : Line (E.powX F c)) (n : ℤ) (hn : (n:F) ≠ 0) (q : ℕ) :
    Function.Injective (L.Hpull (n • 𝟙 _) q)

  nonzero_double (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    ∃ b : pt F ⟶ E.X F, (2 : ℕ) • b ≠ 0

attribute [local instance] EllInput.projective

lemma power_projective [Coh] [EllInput] (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective :=
  Coh.projective_pi _

-- powX abbrev, avoid instance; use letI locally.
variable {ι : Type} (E : Curve) {F : Type} [Field F] (c : ι → Color)

abbrev coord (j : ι) : Curve := (c j).curve E
abbrev tailColor (j : ι) : {i // i ≠ j} → Color := fun i => c i

/-- Insert a constant in one coordinate. -/
def insertAxis (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.powX F (tailColor c j) ⟶ E.powX F c :=
  piInsert (fun i => (coord E c i).X F) j (toPt _ ≫ b)

lemma insertAxis_self (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    insertAxis E c j b ≫ E.axis F c j = toPt _ ≫ b :=
  Hom.ext _ _ fun x => piInsert_same (fun i => (coord E c i).X F) j (toPt _ ≫ b) x

lemma insertAxis_ne (j : ι) (b : pt F ⟶ (coord E c j).X F) {i} (hi : i ≠ j) :
    insertAxis E c j b ≫ E.axis F c i = E.axis F (tailColor c j) ⟨i,hi⟩ :=
  Hom.ext _ _ fun x => piInsert_ne (fun i => (coord E c i).X F) j (toPt _ ≫ b) x hi

variable [E.Smooth F]

/-- Line of an axial divisor x_j = b. -/
def wall (j : ι) (b : pt F ⟶ (coord E c j).X F) : Line (E.powX F c) :=
  ((coord E c j).theta F).pull (E.axis F c j - toPt _ ≫ b)

lemma wall_zero (j : ι) : wall (F := F) E c j 0 = E.axisLine F c j := by
  rw [wall, Hom.comp_zero, sub_zero]; rfl

variable [Coh] [EllInput] [Finite ι] {E c}

/-- Divisor Euler rule specialized. -/
lemma euler_axis (L : Line (E.powX F c)) (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    L.euler = (L - wall E c j b).euler + (L.pull (insertAxis E c j b)).euler := by
  have := power_projective E F c
  have := power_projective E F (tailColor c j)
  let X := fun i => (coord E c i).X F
  let t : piRest X j ⟶ X j := toPt _ ≫ b
  let s : (E.powX F c).Fn := (piDiff X j t).comap ((coord E c j).sz F)
  have hs : s ∈ (wall E c j b).sects :=
    ((coord E c j).theta F).comap_mem (piDiff X j t) ((coord E c j).sz_mem F)
  exact Coh.euler_divisor L _ hs
    (cartier_piDiff X j t (EllInput.cartier _ _)) (insertAxis E c j b)
    (fun h => injective_piInsert X j t h) (piDiff_cuts X j t (fun y => Curve.Proj.z_eq_zero y))

variable [IsAlgClosed F]

/-- Concentration descent via two maps composing to a good scalar. -/
lemma concentrated_pull (L : Line (E.powX F c)) (f g : E.powX F c ⟶ E.powX F c)
    (n : ℤ) (hn : (n:F) ≠ 0) (hc : g ≫ f = n • 𝟙 _)
    {q : ℕ} (h : (L.pull f).Concentrated q) :
    L.Concentrated q := by
  have := power_projective E F c
  intro i hi
  exact Coh.of_pull L f g (hc.symm ▸ EllInput.injective L n hn i) (h i hi)

omit [Coh] in
/-- Vanishing in a given degree descends under doubling. -/
lemma subsingleton_double (L : Line (E.powX F c)) {q : ℕ}
    (h : Subsingleton ((L.pull (2 • 𝟙 _)).H q)) :
    Subsingleton (L.H q) := by
  have hi := EllInput.injective L (Int.ofNat 2)
    (by simpa using (Curve.Smooth.two (E := E) (R := F)).ne_zero) q
  rw [Int.ofNat_eq_natCast, natCast_zsmul] at hi
  exact hi.subsingleton

end OAI.NumberTheory.BSD.RADCOM.RRAux
