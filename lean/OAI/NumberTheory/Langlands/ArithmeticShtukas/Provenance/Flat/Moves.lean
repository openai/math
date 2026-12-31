module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat.Algebra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.PlaybackPins
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Ensemble

/-!
# Eliminating denominators in the movement characterization

In a case where elimination works, we can characterize the
motion literally on generators alongside the price criterion.
A denominator-free move. Applies to shifts between rank venues.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
open LatticeModifications PIT Emission _root_.CategoryTheory Supply Filter

variable {K : Ac.{0}} [Tensor K] {I : Type}

section
variable {x y : Lot K I} (b : x.U.Branch y.U) (W : Correspondences x y)

/-- The edge itself matches: test against the identity peg. -/
def Matches {c d} (f : x.Arrow c d) (g : y.Arrow (rep b.base c) (rep b.base d)) : Prop :=
  ∀ᶠ i in x.U.f, W i (c.atom i) (d.atom i) (f.shoot i)
    (b.slice (fun i j => (y.rod j).peg (c.atom i)) (idPeg y (rep b.base c)) i)
    (b.slice (fun i j => (y.rod j).entry (c.atom i) (d.atom i)) g.shoot i)

structure Outputs : Prop where
  grown (c : x.core.V) : y.hedge.Grown (y.grain (rep b.base c.val))
  edge (c d : x.core.V) (f : x.Arrow c.val d.val) : ∃ g, Matches b W f g

variable {b W}

abbrev Outputs.image (e : Outputs b W) (c : x.core.V) : y.core.V :=
  ⟨_,e.grown c⟩

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]

structure Exhibits (e : Outputs b W)
    (X : (x.core.seeds eff).Rep C) (Y : (y.core.seeds eff).Rep C) where
  iso (c : x.core.V) (a : D) : X.obj (c,a) ≅ Y.obj (e.image c,a)
  horizontal (c d : x.core.V) (f : x.Arrow c.val d.val) (g) (a : D) :
    Matches b W f g →
      (iso c a).inv ≫ horiz X c d f a ≫ (iso d a).hom =
        horiz Y (e.image c) (e.image d) g a
  vertical (c : x.core.V) {a a' : D} (r : (relief eff).edge a a') :
    (iso c a).inv ≫ vert X c r ≫ (iso c a').hom = vert Y (e.image c) r

variable {ι : Type} {L : Lab ι}

variable (b W) in
/-- Criterion: price-respecting, with all matching outputs on seeds. -/
structure Moves (m : Seal.Mode) (A : Screen x eff L) (B : Screen y eff L)
    (r : ℝ) (F : (A.sec m).C ⟶ (B.sec m).C) : Prop where
  shows : A.scene.Runs m (B.sec m).P.price r F
  outputs : Outputs b W
  exhibits : Nonempty (Exhibits outputs ((A.key m).post F.h) (B.key m))

lemma outputs (e : Enables b W) (h : Available b W) : Outputs b W where
  grown := e.grown
  edge c d f := by
    obtain ⟨g,hg⟩ := h c d f
    exact ⟨g.num, by unfold Matches; rw [← hg]; exact g.matchesEntry⟩

/-- In the target, the identity peg is a legal edge valued at the
identity. -/
def Unital (Y : (y.core.seeds eff).Rep C) : Prop :=
  ∀ (c : y.core.V) (a : D), ∃ g : y.Arrow c.val c.val,
    g.shoot = y.pure (idPeg y _) ∧ horiz Y c c g a = 𝟙 _

section
variable {X X' : (x.core.seeds eff).Rep C} {Y : (y.core.seeds eff).Rep C}
variable {e : Enables b W} {o : Outputs b W}
variable (h : Unital Y) (u : Relays e X Y)

private def restrict : Exhibits o X Y where
  iso := u.iso
  vertical := u.vertical
  horizontal c d f g a m := by
    obtain ⟨⟨_,k⟩,rfl,z⟩ := h (e.toSeed c) a
    have t := (u.horizontal c d f ⟨_,k,g,m⟩ a).2
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) z.symm).trans t)

private def extend (v : Exhibits o X' Y) : Relays e X' Y where
  iso := v.iso
  vertical := v.vertical
  horizontal c d f g a := by
    obtain ⟨g',m⟩ := o.edge c d f
    rw [v.horizontal c d f g' a m, ← (restrict (o := o) h u).horizontal c d f g' a m]
    exact u.horizontal c d f g a

end

lemma pins_of_available {m : Seal.Mode} {A : Screen x eff L} {B : Screen y eff L}
    {r : ℝ} {F : (A.sec m).C ⟶ (B.sec m).C}
    (h : Pins (Transmits b W m A B r) F) (av : Available b W) (ky : Unital (B.key m)) :
    Pins (Moves b W m A B r) F := by
  obtain ⟨u⟩ := h.1.matchesSeeds
  exact ⟨⟨h.1.shows, outputs h.1.enables av, ⟨restrict ky u⟩⟩, fun _ g =>
    h.2 _ ⟨g.shows, h.1.enables, g.exhibits.map (extend ky u)⟩⟩

end

variable {E : Costumer K}
variable {S T : Theme I}
variable {x : Costume.Yearly E S} {v : ∀ i, (x i).View}
variable {y : Costume.Yearly E T} {w : ∀ i, (y i).View}
variable {Z : ∀ i, Chime (x i) (v i) y w}
variable [Serre.Available.{0}]
variable {U : UFrame I} {k : Shift (x.years v) (.id U) (y.years w)}
variable {p : (x.years v).Buttons} {q : (y.years w).Buttons} {s : ℕ → ℕ}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable (mode : Seal.Mode) [BareLaw] [UniqueLaw]

lemma pins_moves_aux (h : k.Air p q s F m n r) (z : Ensemble Z k)
    (d : ∀ i, DetectsIso (y i) (w i)) (u : Unital (((y.years w).screen U F n).key mode)) :
    Pins
      (Moves (.id U) (fun i => score Z i (m i) n)
        mode ((x.years v).screen U F m) ((y.years w).screen U F n) r)
      ((bareDepot K mode).emit k F m n) := by
  have a := pins_transmission mode h z.passes
  refine pins_of_available a (available rfl (fun _ => rfl) ?_ a.1.enables) u
  exact z.mono fun i t => telegram_stable _ _ _ i t.1 (d i) _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
