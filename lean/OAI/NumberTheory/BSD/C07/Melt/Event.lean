module
public import OAI.NumberTheory.BSD.C07.Melt.Fridge
public import OAI.NumberTheory.BSD.C07.Melt.Garden
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C14.Box.PointDefs

/-!
# One trial

Data of a pencil test and its success events at a width.
We write its matrix (occupying a single branch of four summands)
using the *composite* pencil. While a single positive pencil step
may not be easy to write with split sections, a complementary step
brings us back to diagonal widths and its result can be so written.
Only this composite data is used to define the events.

Concretely, with the primal objects as inputs, on one summand of
four copies we have

    four   -- two positive pencil rows -->   one
           -- two complementary pencil columns -->   four.

`flash` is a coefficient of that full composite; `burst` applies a row
to the whole space, first projecting to the branch.

`hit` at finite level: dual image (dual to the kernel of the
matrix), intersected with a cone. At the endpoint: just the dual image.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC.Point
open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] {X Y N : A.Bundle} (P : A.Point)

/-- Pull a dual cut back via an isomorphism. -/
def tug (e : X ≅ᵦ Y) (y : (P.obj Y).DCut) : (P.obj X).DCut :=
  (P.map e.hom).dmap y

/-- Cylindrical lift from one factor of a tensor decomposition. -/
def hoist (e : X ≅ᵦ Y ⊗ᵦ N) (y : (P.obj Y).DCut) : (P.obj X).DCut :=
  P.tug e (P.dbox _ _ y ⊤)

end OAI.NumberTheory.BSD.AC.Point

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage Obj AC

open RankCircuits.EC (Geo)

abbrev Colr := Bool × Bool

variable {ι : Type}

namespace Dial

variable (d : Dial)

def hotAQ : ℚ := (1 + 2 * δ) * d.aq

lemma hotAQ_pos : 0 < d.hotAQ := by
  have := δ_pos
  exact mul_pos (by positivity) d.aq_pos

open Classical

def hot (i : ι) (a : ι → ℚ) : ι → ℚ :=
  Function.update a i d.hotAQ

@[simp] lemma hot_self (i : ι) (a : ι → ℚ) :
    d.hot i a i = d.hotAQ := Function.update_self ..

@[simp] lemma hot_of_ne {i j : ι} (hne : j ≠ i) (a : ι → ℚ) :
    d.hot i a j = a j := Function.update_of_ne hne ..

lemma hot_pos (i : ι) {a : ι → ℚ} (ha : ∀ j, 0 < a j) :
    ∀ j, 0 < d.hot i a j := by
  intro j
  rcases eq_or_ne j i with rfl|hne
  · rw [hot_self]
    exact d.hotAQ_pos
  · rw [hot_of_ne d hne]
    exact ha _

end Dial

abbrev Dial.water (d : Dial) (S : ArithSys) : S.A.Bundle :=
  horizObj S.coord (fun _ : Unit => d.cq)

structure Recipe (S : ArithSys) (E : Geo) (d : Dial) where
  v : Sig → S.A.Bundle
  flask : Sig → S.A.Bundle
  card (k : Sig) (α β : Colr) :
    List ((geoMarkAlg E .E).Lbl Unit × (d.water S ⊗ᵦ v k ⟶ᵦ flask k))

namespace Recipe

variable {S : ArithSys} {E : Geo} {d : Dial} (R : Recipe S E d)

structure Valid : Prop where
  neutral (k) : (R.v k).Neutral
  rank (k) : (R.v k).rank = 2
  flask (k) : (R.flask k).Neutral
  wt (k α β) : ∀ t ∈ R.card k α β,
    t.1.wt = .diag (fun _ => d.hotAQ - d.aq)

abbrev spices (p : Sig × Colr) := R.v p.1
abbrev aux := Bundle.pi R.spices
abbrev fuel := d.water S ⊗ᵦ R.aux
abbrev leg (k : Sig) := d.water S ⊗ᵦ R.v k

def proj (k : Sig) (β : Colr) : R.fuel ⟶ᵦ R.leg k :=
  (d.water S).id ⊗ₕᵦ Bundle.eval R.spices (k,β)

variable [RFClosed]

variable [Finite ι] (T : Thermos S E ι)
    (i : ι) (τ : Dyad) (a : ι → ℚ) (B : Box) (w : ℝ)
    (P : S.A.Point)

abbrev X := T.Y a B w ⊗ᵦ R.fuel

def flashD (k : Sig) (α β : Colr) :
    (T.X a).rten (R.leg k) ⟶ᴰ
    (T.X (d.hot i a)).rten (R.flask k) :=
  ((R.card k α β).map fun t =>
    (T.mark i t.1 a (d.hot i a)).rten t.2).sum

def burstD (k : Sig) (α : Colr) :
    (T.X a).rten R.fuel ⟶ᴰ
    (T.X (d.hot i a)).rten (R.flask k) :=
  ∑ β : Colr, R.flashD T i a k α β ∘ᴰ
    (T.X a).id.rten (R.proj k β)

abbrev flash (k : Sig) (α β : Colr) :
    T.Y a B w ⊗ᵦ R.leg k ⟶ᵦ
    T.Y (d.hot i a) B w ⊗ᵦ R.flask k :=
  (R.flashD T i a k α β).slot B w

abbrev burst (k : Sig) (α : Colr) :
    R.X T a B w ⟶ᵦ T.Y (d.hot i a) B w ⊗ᵦ R.flask k :=
  (R.burstD T i a k α).slot B w

theorem flash_expand (k α β) :
    R.flash T i a B w k α β =
    ((R.card k α β).map fun t =>
      (T.mark i t.1 a (d.hot i a)).slot B w ⊗ₕᵦ t.2).sum := by
  unfold flash flashD
  induction (R.card k α β) <;> simp [*]

theorem burst_expand (k α) :
    R.burst T i a B w k α =
    ∑ β : Colr, R.flash T i a B w k α β ∘ᵦ
      (T.Y a B w).id ⊗ₕᵦ R.proj k β := by
  unfold burst burstD flash
  simp

/-- Endpoint event (dual kernel). -/
def sparkAt (k : Sig) : (P.obj (R.X T a B w)).DCut :=
  ⨆ α, (P.map (R.burst T i a B w k α)).drange

abbrev board (d : Dial) := T.pkt.board B w (.diag a) (fun _ : Unit => d.cq)

/-- Amplify a board event to the trial ambient. -/
def sprayAt (x : (P.obj (board T a B w d).obj).DCut) :
    (P.obj (R.X T a B w)).DCut :=
  P.hoist ((T.Y a B w).assoc _ _).symm x

def fogAt (e : ℝ) : (P.obj (R.X T a B w)).DCut :=
  R.sprayAt T a B w P ((board T a B w d).diagAt P (.axis i) () τ d.ell e)

def hitAt : Wing (P.obj (R.X T a B w)).DCut
  | none, k => R.sparkAt T i a B w P k
  | some e, k => R.sparkAt T i a B w P k ⊓ R.fogAt T i τ a B w P e

abbrev hit : Wing (R.X T a B w).DCut :=
  R.hitAt T i τ a B w S.A.genPoint

@[simp] theorem hitAt_none (k) :
    R.hitAt T i τ a B w P none k = R.sparkAt T i a B w P k := rfl

theorem hitAt_some (e : ℝ) (k) :
    R.hitAt T i τ a B w P e k =
    R.sparkAt T i a B w P k ⊓ R.fogAt T i τ a B w P e := rfl

end Recipe

/-! ## Frozen trial

A trial at a distinguished slot-decomposition of an arbitrary RDiag.
Underlying active recipe and thermos are parameters.
-/

variable [RFClosed]
variable {S : ArithSys} {E : Geo} {d : Dial} [Finite ι]

structure Nook (T : Thermos S E ι) (R : Recipe S E d)
    (X : RDiag S.A (goodPrimes E)) where
  i : ι
  τ : Dyad
  a : ι → ℚ
  iso : X ≅ᴰ (T.X a).rten R.fuel

variable {T : Thermos S E ι}
    {X : RDiag S.A (goodPrimes E)}

namespace Nook

variable {R : Recipe S E d} (n : Nook T R X)

structure Basic (m : PktMode) (c K : ℝ) : Prop where
  therm : T.Valid m c K
  recipe : R.Valid
  pos : ∀ j, 0 < n.a j
  val : n.a n.i = d.aq

variable (B : Box) (w : ℝ) (P : S.A.Point)

abbrev slot : X.slot B w ≅ᵦ R.X T n.a B w :=
  n.iso.slot B w

def pushAt (x : (P.obj (T.Y n.a B w)).DCut) : (P.obj (X.slot B w)).DCut :=
  P.hoist (n.slot B w) x

def wingAt : Wing (P.obj (X.slot B w)).DCut := fun e k =>
  P.tug (n.slot B w) (R.hitAt T n.i n.τ n.a B w P e k)

abbrev push : (T.Y n.a B w).DCut → (X.slot B w).DCut :=
  n.pushAt B w S.A.genPoint

abbrev wing : Wing (X.slot B w).DCut :=
  n.wingAt B w S.A.genPoint

end Nook

/-- Raw trial without prior freezing (used for temporary calibration). -/
def Nook.bare (T : Thermos S E ι) (R : Recipe S E d)
    (i : ι) (τ : Dyad) (a : ι → ℚ) :
    Nook T R ((T.X a).rten R.fuel) :=
  ⟨i,τ,a,.refl _⟩

/-- Frozen trial from a thaw. -/
def Ice.nook {κ : Type} [Finite κ] {U : Thermos S E κ} {p : Plug ι κ}
    (R : Recipe S E d) (ice : Ice T U p d.aq R.fuel) (τ : Dyad) (a : ι → ℚ) :
    Nook U R (T.X a) :=
  ⟨p.peg,τ,p.pad d.aq a,ice.iso a⟩

end OAI.NumberTheory.BSD.C07.Trial
