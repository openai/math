module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Nimbus

/-!
# Detection at sent cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}


section

omit [Serre.Available] [Db.Law]
variable [PrismLaw] {M : Metal} {P Q X Y : (M.probe d).Obj}
  {a b' : Brand (M.probe d).Obj}

lemma test_corner (price : M.Good) (l : (M.portrait d).Lit X) (l' : (M.portrait d).Lit Y)
    (ha : Fits a P X) (hb : Fits b' Q Y) {f : P ⟶ Q} {g : X ⟶ Y}
    (eq : ∀ᶠ t in probeHigh d,
      Across (vertex (corner d t.level) a) (vertex (corner d t.level) b')
        (atV f (corner d t.level)) (atV g (corner d t.level))) :
    Across a b' f g := by
  obtain ⟨h,e⟩ := ha.reach hb f
  have : g = h := (PrismLaw.clean d price).faithful l l' g h
    (eq.mono fun t r => r.unique (e.vertex _))
  exact this.symm ▸ e

end

/-- Ink pointer to a boosted vertex. -/
def well (a : Aperture z F d) (A : Dock z F L) (m : S.Move)
    (v : z.Y F L) (X : x.Spool) (t : Line ℚ d) :=
  added p (x.t (X ⊗ₒ a.page v t)) *
  push (plain p) (trail (a.ink A m v X t))


abbrev Cider (a : Aperture z F d) (A : Dock z F L) (m : S.Move) :=
  Hue (rainbow p) A.cell ((turret p d).j.comp (a.lamp A m))

variable (A) (m : S.Move)

def lakes : Chords p ⟨A,B,η⟩ :=
  fun i => ⟨love i⟩
where
  love i v {X Y} (f : (rainbow p).arr X Y) := lake p W m i v f

variable {p A m} {a : Aperture z F d}

lemma well_fits (h : a.Inked A m) {v : z.Y F L} (X) {t} (s : a.Sees v t) :
    (well p a A m v X t).Fits
      ((rainbow p).wearing (X ⊗ₒ a.page v t))
      (((turret p d).j.ob ((a.lamp A m).ob (A.cell v X))).ob (corner d t.level)) :=
  ((addMark p).fits _).trans ((trail_fits _ (h.iso v X t s)).push (plain p))

def Fragrant (c : Cider p a A m) : Prop :=
  ∀ v ⦃X Y⦄ (f : (rainbow p).arr X Y), ∀ᶠ t in probeHigh d,
    Across (well p a A m v X t) (well p a A m v Y t)
      (printWire (rainbow p) ((rainbow p).A.wr f (a.page v t)))
      (atV (c.act v f) (corner d t.level))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
