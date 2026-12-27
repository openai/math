module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Extras
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.RestrictedLevels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Level


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false
open CategoryTheory Limits Filter Laurent TopologicalSpace

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

namespace Disk

/-- The two disk realizations, with substitution. -/
structure Current (S : Storm D) (i : Index)
    (d : Closed) (U : Opens ℂ) (g : ℂ → ℂ) where
  /-- Substituted germ realization of entire series. -/
  lane : S.C.C ⥤ (S.W i).Q.Δ
  [add_lane : lane.Additive]
  same (X : S.C.C) : ((S.germ i).O d).obj X ≅ lane.obj X
  acts (p : Chart d) (hp : p.plate.set ⊆ U) {X Y : S.C.C} (f : X ⟶ Y) :
    (S.germ i).ActsAt p (after p g (fun b => S.C.shift f b.c b.r))
      ((same X).hom ≫ lane.map f ≫ (same Y).inv)
  /-- Substituted growth realization (level union, as in Storm). -/
  union : D.Obj ⥤ (S.W i).Q.Δ
  [add_union : union.Additive]
  enter (X : D.Obj) (s : Speed) : lane.obj (deck S.C D X) ⟶ union.obj X
  cone (X s t h) : lane.map (S.lift X s t h) ≫ enter X t = enter X s
  colimit (X) (Z : (S.W i).Q.Δ) (a : Speed → (lane.obj (deck S.C D X) ⟶ Z))
      (ha : ∀ s t h, lane.map (S.lift X s t h) ≫ a t = a s) :
    ∃! b, ∀ s, enter X s ≫ b = a s
  promotes {X Y : D.Obj} (f : X ⟶ Y) (s : Speed) :
    ∀ᶠ t in atTop, ∃ k, Levels S.C D f s t k ∧
      enter X s ≫ union.map f = lane.map k ≫ enter Y t

attribute [instance] Current.add_lane Current.add_union

structure Currents (D : Dock B) extends Storm D where
  atSubstitution (i : Index) {d : Closed} {U : Opens ℂ} {g : ℂ → ℂ}
    (_ : Substitution d U g) : Current toStorm i d U g

theorem FixedPair.deck_eq {C : Canvas B} {Q : Pair D} {q} {A : BPair C.C}
    (h : FixedPair Q C q A) (n) : A.R n = deck C D (Q.R n) := by
  rw [deck, ← h.lanes, C.base.symm_apply_apply]

variable {S : Storm D} {i : Index} {d : Closed} {U : Opens ℂ} {g : ℂ → ℂ}

/-- Comparison by level inclusions: fixed → growth for square-root levels;
growth → fixed for exponential levels. Disk Euler formula. -/
def Computes (T : Current S i d U g) (Q : Pair D) (μ : Mass) (m : ℕ) : Prop :=
  let l := μ.integral (countZeros g d)
  Counts d U g μ ∧
  (∀ (v : Speed) A (h : FixedPair Q S.C (fun _ => Dock.stretch v) A),
    Reads (S.W i) A T.lane l ∧
    ∃ (k : A.Reading T.lane) (c : Q.Reading T.union) (e : HomotopyEquiv k.chain c.chain),
      let j (n) := T.lane.map (eqToHom (h.deck_eq n)) ≫ T.enter (Q.R n) v
      ∀ n, (k.chart n).inv ≫ e.hom.f (n+1) ≫ (c.chart n).hom = biprod.map (j n) (j (n+1))) ∧
  (∀ s, LinearSchedule m s → (∃ p : ℕ, ∀ n : ℤ, (s n)⁻¹ ≤ (2 + |(n : ℝ)|)^p) →
    ∀ A (h : FixedPair Q S.C (fun n x => s n * x) A),
      Reads (S.W i) A T.lane l ∧
      ∃ (k : A.Reading T.lane) (c : Q.Reading T.union) (e : HomotopyEquiv c.chain k.chain)
        (j : ∀ n, T.union.obj (Q.R n) ⟶ T.lane.obj (A.R n)),
        (∀ n, (c.chart n).inv ≫ e.hom.f (n+1) ≫ (k.chart n).hom = biprod.map (j n) (j (n+1))) ∧
        ∀ n (v : Speed), ∃ b,
          Gauged (Dock.stretch v) (fun x => s n * x)
            (S.C.base.apply_symm_apply _) (h.lanes n) (𝟙 (Q.R n)) b ∧
          T.enter (Q.R n) v ≫ j n = T.lane.map b)

def Charted (S : Currents D) : Prop :=
  Records S.toStorm ∧ Extras D ∧ Recenter S.C ∧ RestrictedLevels S.C D ∧
  ∀ Q : Pair D, Q.Jumps → (∃ A, FixedLevels Q S.C A) ∧ ∃ μ m,
    Curvature Q.potential μ ∧
    ∀ (i : Index) (d : Closed) (U : Opens ℂ) (g : ℂ → ℂ) (hg : Substitution d U g),
      Computes (S.atSubstitution i hg) Q μ m

end Disk

def ChartResult (D : Dock B) : Prop :=
  ∃ S : Disk.Currents D, Disk.Charted S

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
