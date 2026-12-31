module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Motion.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing

/-!
# Intermediate: reading at one Lie quotient
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Capstone.Motion

open Studio Gait Concerto Amp Pixel _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (R : Rates K) (S : Finset (Place ℚ)) (d : Desk K)
  {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)

abbrev note (x : ℕ) (b : Band) : ACloud T.target (Packet d B T x) :=
  ((scalar R S d B T).standard.atRate b).tune x

variable (ℓ : LieQuotient K)

/-- An additive observation at a vertex. -/
structure Observation (x : ℕ) (l : Label K) (H : Type) [AddCommGroup H] where
  val (f : TimeGroup K → ℝ) : Packet d B T x → H
  plus {f g} (lf : Letter ℓ f) (lg : Letter ℓ g) (u) :
    val (f + g) u = val f u + val g u
  same {f g} (lf : Letter ℓ f) (lg : Letter ℓ g) (h : ∀ z, 0 < l.e z → f z = g z) (u) :
    val f u = val g u
  add {b : Band} {r s u v}
    (hu : u ∈ (note R S d B T x b).ball r)
    (hv : v ∈ (note R S d B T x b).ball s) (f) :
    val f (u + v) = val f u + val f v
  scale {b : Band} {r} {u : (note R S d B T x b).tame}
    (hu : u.val ∈ (note R S d B T x b).ball r)
    {f} (lf : Letter ℓ f) (c) :
    val f (((note R S d B T x b).action c) u).val = val (f * fun _ => c) u.val

variable (x y : ℕ) (l : Label K)

section

variable {R S d B T ℓ x y l}
variable {J : Type} [Fintype J] {H : Type} [AddCommGroup H]

def Matched (X : Observation R S d B T ℓ x l H) (Y : Observation R S d B T ℓ y l H)
    (r : Echo.Radar K J) (u : (d.concerto B T r).Stream x) (v : (d.concerto B T r).Stream y) :
    Prop :=
  ∀ (i : J) f, Letter ℓ f →
    X.val f (fun k _ => u k i) = ∑ j, Y.val (f * fun z => r.X z i j) (fun k _ => v k j)

end

/-- Readings good simultaneously for all coefficients seen at a Lie quotient,
and all bands. -/
structure Film where
  H : Type
  [group : AddCommGroup H]
  X : Observation R S d B T ℓ x l H
  Y : Observation R S d B T ℓ y l H
  service {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K 2 J}
    (sa : Sailing rot ℓ) : (d.tactus B T (rot.radar R S)).Service
  agrees {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K 2 J}
    (sa : Sailing rot ℓ) {b : Band} {r u v}
    (hu : u ∈ (((d.concerto B T (rot.radar R S)).atRate b).tune x).ball r)
    (hv : v ∈ (((d.concerto B T (rot.radar R S)).atRate b).tune y).ball r) :
    (d.orchestra B T (rot.radar R S)).Eqn x y l u v ↔ Matched X Y (rot.radar R S) u v

attribute [instance] Film.group

variable {R S d B T ℓ x y l}

theorem Film.tame (ne : x ≠ y) (valid : l.Valid) (F : Film R S d B T ℓ x y l)
    {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K 2 J}
    (sa : Sailing rot ℓ) {b : Band} {u v}
    (hu : u ∈ (((d.concerto B T (rot.radar R S)).atRate b).tune x).tame)
    (hv : v ∈ (((d.concerto B T (rot.radar R S)).atRate b).tune y).tame) :
    (d.orchestra B T (rot.radar R S)).Eqn x y l u v ↔
      ∀ᶠ m in free T.target, Matched F.X F.Y (rot.radar R S) (m • u) (m • v) := by
  refine ((F.service sa).horizontal_local b ⟨ne,valid⟩ hu hv).trans ?_
  constructor
  · intro h
    filter_upwards [h] with m ⟨h,_,hu,hv⟩
    exact (F.agrees sa hu hv).mp h
  · intro h
    filter_upwards [free_pair hu hv, h] with m ⟨_,hu,hv⟩ h
    exact ⟨(F.agrees sa hu hv).mpr h, _, hu,hv⟩

section Product

variable {ι : Type} {H : ι → Type} [∀ i, AddCommGroup (H i)]

/-- Product, to combine observations across epochs, forks etc. -/
def Observation.all (X : ∀ i, Observation R S d B T ℓ x l (H i)) :
    Observation R S d B T ℓ x l (∀ i, H i) where
  val f u i := (X i).val f u
  plus lf lg u := funext fun i => (X i).plus lf lg u
  same lf lg h u := funext fun i => (X i).same lf lg h u
  add hu hv f := funext fun i => (X i).add hu hv f
  scale hu _ lf c := funext fun i => (X i).scale hu lf c

lemma matched_all {X : ∀ i, Observation R S d B T ℓ x l (H i)}
    {Y : ∀ i, Observation R S d B T ℓ y l (H i)} {J : Type} [Fintype J]
    {r : Echo.Radar K J} {u v} :
    Matched (.all X) (.all Y) r u v ↔ ∀ i, Matched (X i) (Y i) r u v := by
  simp only [Matched,funext_iff,Finset.sum_apply]
  exact ⟨fun h i j f lf => h j f lf i, fun h j f lf i => h i j f lf⟩

end Product
