module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconOpenAPI

/-!
# A sharper ticket from Beacon

Instead of just "test vanishes on P iff it vanishes on X", we get
the two test results matched by the catalyst graph under scalar
linear equivalences on slot cohomology commuting with all cost-zero
operators. In particular, matrix-operator tests on chosen rows are
also transported to the catalyst graph.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Scale Studio _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch} {E : Point} {U P X : Hull E I G} {D ι : Type}

/-- Compatibility of an equivalence with fee-zero operators. -/
def Transparent {s : Set (HD I G)} {d e : HD I G} {i j : ℤ}
    (φ : P.co s d i ≃ₗ[E.R] P.co s e j) : Prop :=
  ∀ (o : P.F.Op P.F s 0) a,
    φ ((o.diag d).H i a) = (o.diag e).H j (φ a)

variable [Fintype ι]
local notation "J" => (D × ι) × D

def LinkedTests (p : Panel G) (S : Finset (Place ℚ)) (π : I.Blocks)
    (m : Dock U P X) (rp : Roll P.F (D × ι)) (rx : Roll X.F (D × ι))
    (x y : ℕ) {s : Set (HD I G)} {d : HD I G}
    (u : J → P.co s d 1) (v : J → X.co s d 1) : Prop :=
  x ≠ y ∧ ∃ T e, Fanout p x y T s ∧ Angle p x y 1 T e ∧
    (standard p S π m rp rx x y).Connect s e 2 ∧
    ∃ (φ : P.co s d 1 ≃ₗ[E.R] P.co s e 2)
      (ψ : X.co s d 1 ≃ₗ[E.R] X.co s e 2),
      Transparent φ ∧ Transparent ψ ∧
      (φ ∘ u, ψ ∘ v) ∈ (standard p S π m rp rx x y).gamma s e 2

def Sharp (p : Panel G) (S : Finset (Place ℚ)) (π : I.Blocks)
    (m : Dock U P X) (gp : Gambit P.F (D × ι)) (gx : Gambit X.F (D × ι))
    (active : ℕ → Prop) (y z : ℕ) (r : Arc.Crossing P.F X.F (J) S) : Prop :=
  ∀ x K, Arc.Star active x K → ∀ u v, (u,v) ∈ r x K →
    ∀ H, Trial p.P H → ∀ a b,
      LinkedTests p S π m gp.r gx.r x y
        (Arc.test S gp.t x z K H a b u)
        (Arc.test S gx.t x z K H a b v)

theorem LinkedTests.zero_iff
    {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
    {m : Dock U P X} {rp : Roll P.F (D × ι)} {rx : Roll X.F (D × ι)}
    {x y : ℕ} {s : Set (HD I G)} {d : HD I G}
    {u : J → P.co s d 1} {v : J → X.co s d 1}
    (h : LinkedTests p S π m rp rx x y u v) :
    u = 0 ↔ v = 0 := by
  obtain ⟨-, _, _, -, -, f, φ, ψ, -, -, hu⟩ := h
  simpa [funext_iff] using f hu

theorem Transparent.mh {J₁ J' : Type} [Fintype J₁]
    {s : Set (HD I G)} {d e : HD I G} {i j : ℤ}
    {φ : P.co s d i ≃ₗ[E.R] P.co s e j}
    (h : Transparent φ) (M : Matrix J' J₁ (P.F.Op P.F s 0))
    (u : J₁ → P.co s d i) :
    φ ∘ Fabric.Op.mh M i (add_zero d).le u =
      Fabric.Op.mh M j (add_zero e).le (φ ∘ u) := by
  funext k
  simp only [Function.comp_apply, Fabric.Op.mh_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

open Fabric.Op in
/-- To do tests in restricted coefficients, it suffices
to show transversality against the catalyst graph. -/
theorem LinkedTests.reflect
    {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
    {m : Dock U P X} {rp : Roll P.F (D × ι)} {rx : Roll X.F (D × ι)}
    {x y : ℕ} {s : Set (HD I G)} {d : HD I G}
    {u : J → P.co s d 1} {v : J → X.co s d 1}
    (h : LinkedTests p S π m rp rx x y u v)
    [Fintype D] {J₁ J₂ : Type} [Fintype J₂]
    (M : Matrix J₁ (J) (P.F.Op P.F s 0))
    (N : Matrix (J) J₂ (X.F.Op X.F s 0))
    (trans : x ≠ y → ∀ T e, Fanout p x y T s → Angle p x y 1 T e →
      ∀ a b, (a, mh N 2 (add_zero e).le b) ∈ (standard p S π m rp rx x y).gamma s e 2 →
        mh M 2 (add_zero e).le a = 0 → b = 0)
    {z} (hz : mh N 1 (add_zero d).le z = v) :
    mh M 1 (add_zero d).le u = 0 ↔ z = 0 := by
  subst v
  constructor
  · rintro hu
    obtain ⟨ne,T,e,f,ang,-,φ,ψ,hφ,hψ,g⟩ := h
    rw [hψ.mh] at g
    have w := trans ne T e f ang _ _ g (by rw [← hφ.mh, hu]; ext; simp)
    simpa [funext_iff] using w
  · rintro rfl
    rw [h.zero_iff.mpr (map_zero _), map_zero]

class BeaconSharpAPI (G : Type) [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G] : Prop where
  sharpTicket {I : Batch} {E : Point} {U P X : Hull E I G} {D ι : Type}
      [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
      {S : Finset (Place ℚ)} {p : Panel G} {π : I.Blocks}
      {m : Dock U P X} {gp : Gambit P.F (D × ι)} {gx : Gambit X.F (D × ι)}
      {w : Wind ι} {wt : Wind Unit}
      {active : ℕ → Prop} {y z : ℕ} :
    p.OK → Nation p m →
      gp.Right S P.spin w wt → gx.Right S X.spin w wt → Breeze S wt →
      Mast p S π m gp.r gx.r → Regen.Recoil p S π m gp gx →
      (∀ v, Place.infinite v ∈ S) → LongBlocks π →
      y ≠ z → ¬ active y → ¬ active z →
        ∃ r, Sharp p S π m gp gx active y z r ∧
          Arc.OpenPass S active (gp.v.right D) P.spin
            {ζ | OpenSurf S active X.spin ζ} (OpenEdge S (gx.v.right D) X.spin) r

theorem BeaconSharpAPI.beaconOpenAPI {G : Type} [Group G] [TopologicalSpace G]
    [GalCompact G] [Stabilizers G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [HasContact G] [BeaconSharpAPI G] :
    BeaconOpenAPI G := by
  constructor
  intro I E U P X D ι _ _ _ _ S p π m gp gx w wt active y z
    ok nat rp rx breeze mast recoil broad long yz ny nz
  obtain ⟨r, sharp, pass⟩ := sharpTicket ok nat rp rx breeze mast recoil broad long yz ny nz
  exact ⟨r, fun x K star u v h H ht a b _ _ =>
    (sharp x K star u v h H ht a b).zero_iff, pass⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
