module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Dial
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.PriceBand

/-!
# Lite: sensor spokes and spike

Single object `spike` (column cone). Follows isomorphically through exact
functors preserving the input (warm wire W, sensor arrows/spokes, play
keys), independently of charges or prices. Thus travels through sectors:
follow forward, then backwards along iso arrows. Price and charge need
match only at endpoints for the score comparison.

`relay_zero`: via triangle of actors with W coherence, spike silent for
plays from a silent station, without needing a full sensor there.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open CategoryTheory
open scoped Ac

/-- Sensor arrows. -/
structure Spokes (Λ : Type) {C : TriCat.{0}} (W : C) where
  J : Λ → C
  u : ∀ i, W ⟶ J i

variable {Λ : Type} {C D : TriCat.{0}} {W : C}

/-- Sensor data assessed as a panel. -/
def Spokes.panel (A : Spokes Λ W) (p : Price C) (y : C → ℂ) {E : Type}
    (play : E → (W ⟶ W)) : SSP.Panel Λ E where
  C := C
  price := p
  y := y
  W := C.pack W
  J i := C.pack (A.J i)
  u i := C.packMor (A.u i)
  play x := C.packMor (play x)

def Spokes.push (A : Spokes Λ W) (F : C ⥤ D) {W' : D} (i : F.obj W ≅ W') : Spokes Λ W' where
  J l := F.obj (A.J l)
  u l := i.inv ≫ F.map (A.u l)

def Spokes.Follows (A : Spokes Λ W) {W' : D} (B : Spokes Λ W') (F : C ⥤ D)
    (i : F.obj W ≅ W') : Prop :=
  ∀ l, ∃ j : F.obj (A.J l) ≅ B.J l, F.map (A.u l) ≫ j.hom = i.hom ≫ B.u l

variable [Finite Λ]

def Spokes.column (A : Spokes Λ W) (x : Λ → (W ⟶ W)) :
    W ⟶ C.unpack (bipro (fun l => C.pack (A.J l))) :=
  (bipro.lift (A := C.pack W) (X := fun l => C.pack (A.J l)) (fun l => C.packMor (x l ≫ A.u l))).untri

def Spokes.spike (A : Spokes Λ W) (x : Λ → (W ⟶ W)) : C :=
  C.coneObj (A.column x)

theorem panel_score (A : Spokes Λ W) (p : Price C) (y : C → ℂ) {E : Type}
    (play : E → (W ⟶ W)) (x : Λ → E) :
    (A.panel p y play).score x = SSP.measure p y (A.spike (play ∘ x)) := rfl

lemma Spokes.Follows.spike {W' : D} {A : Spokes Λ W} {B : Spokes Λ W'}
    {F : C ⥤ D} {i : F.obj W ≅ W'} (h : A.Follows B F i)
    (f : TriCat.Exact F)
    {x : Λ → (W ⟶ W)} {y : Λ → (W' ⟶ W')}
    (p : ∀ l, F.map (x l) ≫ i.hom = i.hom ≫ y l) :
    Nonempty (F.obj (A.spike x) ≅ B.spike y) := by
  choose j hj using h
  let J := fun l => C.pack (A.J l)
  let J' := fun l => D.pack (B.J l)
  let v (l) : Mor (C.pack W) (J l) := C.packMor (x l ≫ A.u l)
  let v' (l) : Mor (D.pack W') (J' l) := D.packMor (y l ≫ B.u l)
  let G := f.af
  let k (l) : IsoA (G (J l)) (J' l) := ⟨(j l).hom, (j l).inv, (j l).hom_inv_id, (j l).inv_hom_id⟩
  let t := (G.biproIso J).trans (bipro.iso k)
  have eq : F.map (A.column x) ≫ t.untri.hom = i.hom ≫ B.column y := by
    let m : Mor (G (C.pack W)) (D.pack W') := i.hom
    change G.map (bipro.lift v) ≫ₐ ((G.biproIso J).hom ≫ₐ bipro.map (fun l => (k l).hom)) =
      m ≫ₐ bipro.lift v'
    rw [← Mor.seq_assoc, G.biproIso_lift, bipro.lift_map, bipro.seq_lift]
    apply congrArg bipro.lift
    funext l
    change F.map (x l ≫ A.u l) ≫ (j l).hom = i.hom ≫ y l ≫ B.u l
    rw [F.map_comp, Category.assoc, hj, ← Category.assoc, p, Category.assoc]
  let e : F.obj (C.unpack (bipro J)) ≅ _ := t.untri
  obtain ⟨g, a⟩ := C.coneObj_tri (A.column x)
  obtain ⟨_, b⟩ := D.coneObj_tri (B.column y)
  have z : D.tri (B.column y) (e.inv ≫ F.map g) :=
    (f a).of_iso i e (.refl _) eq
  exact ⟨(z.cone_iso b).choose⟩

variable {P : Price C} {Q : Price D} {x : C → ℂ} {y : D → ℂ}

lemma measure_iso (g : IsCharge x) {X Y : C} (i : X ≅ Y) :
    SSP.measure P x X = SSP.measure P x Y := by
  unfold SSP.measure
  simp_rw [P.mass_iso i, g.iso i, P.bandHigh_iso g _ _ i]

lemma measure_display {F : C ⥤ D} (d : P.Display Q F) (g : IsCharge y)
    (h : ∀ X, y (F.obj X) = x X) {X : C} {Y : D} (i : F.obj X ≅ Y) :
    SSP.measure Q y Y = SSP.measure P x X := by
  rw [← measure_iso g i]
  unfold SSP.measure
  rw [d.mass, h]
  congr 1
  funext b
  congr 1
  rw [Q.bandHigh_eq, P.bandHigh_eq]
  exact intervalIntegral.integral_congr fun t _ =>
    (g.iso (d.upper t X).some).trans (h _)

lemma measure_zero (X : C) : (SSP.measure P 0 X).2 = 0 := by
  ext b : 1
  simp [SSP.measure, Price.bandHigh_eq]

/-! Relay. Sensor comes across a direct flight, agreeing with a two-step via
an enlarged level on W. But play keys need only come from the second step. -/

variable {B : TriCat.{0}} {W₁ : B} {W₂ : D}
    {F : C ⥤ B} {G : B ⥤ D} {H : C ⥤ D}
    {A : Spokes Λ W} {A' : Spokes Λ W₂}
    {i : F.obj W ≅ W₁} {j : G.obj W₁ ≅ W₂} {k : H.obj W ≅ W₂}

omit [Finite Λ] in
theorem Spokes.Follows.relay
    (h : A.Follows A' H k) (t : H ≅ F ⋙ G)
    (r : t.hom.app W ≫ G.map i.hom ≫ j.hom = k.hom) :
    (A.push F i).Follows A' G j := by
  intro l
  obtain ⟨s, hs⟩ := h l
  refine ⟨(t.symm.app (A.J l)) ≪≫ s, ?_⟩
  change G.map (i.inv ≫ F.map (A.u l)) ≫ t.inv.app _ ≫ s.hom = _
  rw [G.map_comp, Category.assoc]
  have hn : G.map (F.map (A.u l)) ≫ t.inv.app _ = t.inv.app _ ≫ H.map (A.u l) :=
    t.inv.naturality _
  erw [← Category.assoc _ (t.inv.app (A.J l)), hn, Category.assoc, hs, ← r]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc (t.app W), Iso.inv_hom_id_assoc (G.mapIso i)]

theorem relay_zero {P₁ : Price B} (h : A.Follows A' H k) (t : H ≅ F ⋙ G)
    (r : t.hom.app W ≫ G.map i.hom ≫ j.hom = k.hom)
    (d : P₁.Display Q G)
    {x₁ : Λ → (W₁ ⟶ W₁)} {x₂ : Λ → (W₂ ⟶ W₂)}
    (p : ∀ l, G.map (x₁ l) ≫ j.hom = j.hom ≫ x₂ l)
    (g : IsCharge y) (z : ∀ X, y (G.obj X) = 0) :
    (SSP.measure Q y (A'.spike x₂)).2 = 0 := by
  obtain ⟨e⟩ := (h.relay t r).spike d.exact p
  rw [measure_display (x := 0) d g z e]
  exact measure_zero _
