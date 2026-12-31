module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Yoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Swivel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Slides
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Flash
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CXMap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass

/-!
# A flag on the bench

Here is the statement we'll prove to pass markers through the vertical
seam to recovery.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Scale Gait

variable {R : Rates K} {D : Cadre K} {S : Finset (Place ℚ)}
variable {d : Type} {dye : D.Pigment}

section
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace Flag

variable {W : D.Swivel dye} {Z : Zoom D.E} {I : Batch} {ℓ : LieQuotient K}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
  {H : Type} [Fintype H]

/-- Read a column value at an active axis, in terms of the operators of the flag. -/
def Read (f : Flag D S d) (B : Braid D dye)
    (bat : Battery (W.aura Z) R ℓ S I)
    (b : Bard K d J) (t : B.Slides Z I)
    (x : ℕ) (u : (D.baseline S).Rollup ((W.aura Z).dust I).X J x) : Prop :=
  ∀ (k : ℕ → ℕ), swift k →
  ∀ (tf : (W.aura Z).Tableau ((D.baseline S).Page I x k)
      (fun n _ => rect ((D.baseline S).page x (k n))))
    (lift : Z.Obj (fun n => I n → (D.piano 0).Full))
    (pages : Fin b.wide → ((W.aura Z).dust I).X.W ((D.baseline S).Page I x k)),
  (B.drum Z I).Rep 1 (Z.flock (fun n _ => (D.piano 0).proj (mg n)) lift) t →
  (∀ j, (bat.a.rubbing I.alloySize tf).Rep Flash
    (Z.flock (fun n _ => (D.tower ((D.baseline S).page x (k n))).proj (mg n))
      (Z.flock (fun n _ => f.pole x (b.mark j) (k n) (flash n)) lift)) (pages j)) →
  (D.baseline S).peek x k u = CX.cxMap (b.ins.map (MUL.coefSteady (bat.a.coef I))) _
    (fun j => (D.baseline S).codec ((W.aura Z).dust I).X x ((D.baseline S).stripe I k) (pages j))

/-- Batched test. Columns are linear on scalar slides. -/
structure Bench (f : Flag D S d) (B : Braid D dye)
    (bat : Battery (W.aura Z) R ℓ S I) (rot : Rotor K p J)
    (A : Finset ℕ) (y : H → Bard K d J) where
  col : H → B.Slides Z I →ₗ[Z.target.R] (∀ x, (D.baseline S).Rollup ((W.aura Z).dust I).X J x)
  lines (i t) : (D.baseline S).Lines (bat.fleet.roll rot) A 0.06 (col i t)
  off (i t) {x} (hx : x ∉ A) : col i t x = 0
  read (i t) {x} (hx : x ∈ A) : f.Read B bat (y i) t x (col i t x)
  indep (single : ∀ n, Subsingleton (I n)) {x} (hx : x ∈ A)
    (t : H → B.Slides Z I) (h : ∑ i, col i (t i) x = 0) (i : H) :
    Z.target.h {t i} {0} = 0

end Flag

/-- Can pass every bench test (in one epoch). -/
def Flag.Benched (f : Flag D S d) (R : Rates K)
    (B : Braid D dye) (χ : Chime K d) (z : ℕ) : Prop :=
  ∀ {W : D.Swivel dye} {Z : Zoom D.E} {I : Batch} {ℓ : LieQuotient K}
    (bat : Battery (W.aura Z) R ℓ S I)
    {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J},
    Sailing rot ℓ → rot.rate = 1 / 2 →
    ∀ {A : Finset ℕ}, (∀ x ∈ A, D.b x = 1) → z ∉ A →
    ∀ {H : Type} [Fintype H] {y : H → Bard K d J}, Yoke.Sound y χ rot.U →
    Nonempty (f.Bench B bat rot A y)

end

/-- The operator flag is chosen before specifying an epoch. -/
def FlagAPI (R : Rates K) : Prop :=
  ∀ {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
    {d : Type} [Fintype d] {χ : Chime K d} (_ : Song B χ R),
    D.Equipped R → dye.OK →
    ∀ {S : Finset (Place ℚ)}, (D.baseline S).Valid → Place.infinite default ∈ S →
    ∀ {z : ℕ}, D.b z = 1 →
    ∃ f : Flag D S d, f.Flown B ∧ (∀ [Epoch ()], f.Benched R B χ z)

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
