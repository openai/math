module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Keen
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Reading signatures of probe lights

Abstracts just the lens Paints property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open _root_.CategoryTheory Limits Filter DG LatticeModifications Emission Signal Probe

set_option backward.isDefEq.lazyProjDelta false

variable {H K : Heart}

def castMint (F : AF H.C K.C) (m : Mint K) : Mint H where
  metal := m.metal
  lift := F.seq m.lift

theorem castMint_good {F : AF H.C K.C} (h : F.Scales 1)
    {m : Mint K} (hm : m.Good 1) :
    (castMint F m).Good 1 :=
  ⟨hm.metal,h.exact.seq hm.exact,hm.pos,
   fun X => (hm.mass _).trans (congrArg (1 * ·) (h.len_eq X))⟩

theorem mint_faithful {m : Mint K} (hm : m.Good 1) :
    m.up.Faithful := by
  have k : m.lift.Faithful := by
    rw [hm.exact.faithful_iff]
    intro X h
    have hx : IsZero (m.lift X).val := (IsZero.iff_id_eq_zero _).mpr h
    have q := hm.mass X
    rw [m.metal.price.mass_of_isZero hx, one_mul] at q
    exact len_faithful K.C X q.symm
  exact ⟨fun e => k e⟩


variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    (L : Lab ι) (s : Lab.Stencil σ ι)
    {C : DGCat.{0}} [Stable C] (p : (ι → ℂ) → Price C.triCat)
    {G : Graph} (x : G.Rep C.Obj)

/-- Everywhere-live-high film realized at unit-scale coefficient mints. -/
structure Sheen (H : Heart) (X : Roll G (Line ℚ d) H.C) (r : ℝ) : Prop where
  live (i) : ∀ᶠ t in probeHigh d, X.live i t
  beam {m : Mint H} (hm : m.Good 1) : ProbeBeam L s (X.post m.up) p x r

namespace Sheen
variable {L s p x} {X : Roll G (Line ℚ d) H.C} {r : ℝ}
    (h : Sheen L s p x H X r)
include h

theorem post {F : AF H.C K.C} (hf : F.Scales 1) :
    Sheen L s p x K (X.post (view F)) r :=
  ⟨h.live,fun hm => h.beam (castMint_good hf hm)⟩

theorem trim (P : G.Obj → Line ℚ d → Prop) (hp : ∀ i, ∀ᶠ t in probeHigh d, P i t) :
    Sheen L s p x H (X.trim P) r :=
  ⟨fun i => (h.live i).and (hp i),fun hm =>
    (h.beam hm).restrict ((X.matchTrim P).post _)⟩

theorem natural [MintLaw] : X.Natural := by
  have := mint_faithful H.master.toGood
  obtain ⟨_,_,⟨f⟩⟩ := h.beam H.master.toGood
  intro i j
  exact Roll.Natural.of_map f.isNatural

end Sheen


omit [Fintype σ] in
theorem mint_positive {X : Roll G (Line ℚ d) H.C}
    (high : ∀ i, ∀ᶠ t in probeHigh d, X.live i t) (m : Mint H) :
    (m.metal.portrait d).Positive (X.post m.up) :=
  ⟨high, fun {i t} _ => (m.lift (X.obj i t)).property⟩

variable {L s p x} [PrismLaw] [MintLaw]

/-- Realize a natural augmented roll in its own master mint. -/
theorem realize {a b : G.Obj} {r : ℝ} {Z : Roll (Plus a b) (Line ℚ d) H.C}
    (h : Sheen L s p x H (Z.pre (core a b)) r) (n : Z.Natural) :
    ∃ (j : Light C H.mint.metal d)
      (z : (Plus a b).Rep (H.mint.metal.probe d).Obj),
    Light.Shines j L s p r ∧
    (H.mint.metal.portrait d).Draws (Z.post H.mint.up) z ∧
    Nonempty (z.pre (core a b) ≅ x.post j.h) := by
  obtain ⟨j,s,⟨w⟩⟩ := h.beam H.master.toGood
  have c := PrismLaw.clean d H.master.metal
  obtain ⟨z,⟨f⟩⟩ := c.draws (R := Z.post H.mint.up)
    (mint_positive (X := Z) h.live H.mint) (Roll.Natural.map n _)
    (fun i => ⟨_,⟨⟨(w.vertex i).iso,(w.vertex i).naturality⟩⟩⟩)
  exact ⟨j,z,s,⟨f⟩,c.unique (mint_positive h.live _) ⟨f.pre _⟩ ⟨w⟩⟩

variable {G' : Graph} {S : Signal G G'}
    {X : Roll G (Line ℚ d) H.C} {Y : Roll G' (Line ℚ d) K.C} {r : ℝ}
    {E : AF H.C K.C} {a b : G.Obj}

omit [PrismLaw] [MintLaw] in
/-- One augmented roll for two readings. -/
theorem both [GenerationAPI] (src : Sheen L s p x H X r) (ny : Y.Natural)
    (ly : ∀ i, ∀ᶠ t in probeHigh d, Y.live i t) (hs : S.Full)
    (hE : E.Scales 1) (y : S.Yoke (X.post (view E)) Y)
    (e e' : G'.edge (S.v a) (S.v b)) (P : AF.Pairs E E)
    (h : ∀ t u v w z, P.rel (Keen.blade y e t u v w z) (Keen.blade y e' t u v w z)) :
    ∃ (I : Heart) (Z : Roll (Plus a b) (Line ℚ d) I.C),
      Sheen L s p x I (Z.pre (core a b)) r ∧ Z.Natural ∧
      ∀ g, g = e ∨ g = e' → ∃ F : AF I.C K.C,
        F.Scales 1 ∧ Nonempty ((S.plus a b g).Yoke (Z.post (view F)) Y) := by
  obtain ⟨F⟩ := P.factor
  let I : Heart := { C := F.A }
  obtain ⟨f,⟨l⟩,hR⟩ := Keen.joined y P F e e' h
  refine ⟨I,Keen.keen (Y := Y) (S := S) F.base a b f,?_,?_,?_⟩
  · exact (src.post (K := I) (F.scales hE)).trim _ (fun i => ly (S.v i))
  · have : (view F.left).Faithful := ⟨fun h => F.scalesL.faithful_one h⟩
    intro i j
    exact Roll.Natural.of_map (l.isNatural hs.plus ny (fun _ _ k => k.2))
  · rintro g (rfl|rfl)
    · exact ⟨F.left,F.scalesL,⟨l⟩⟩
    · exact ⟨F.right,F.scalesR,hR⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
