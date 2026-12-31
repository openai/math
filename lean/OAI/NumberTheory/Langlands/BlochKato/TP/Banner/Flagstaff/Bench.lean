module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Pennant
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Seal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Goalie.Stopper

/-!
# Concluding the bench result from vertical reading
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Aura Gait Horizontal

variable {R : Rates K} {D : Cadre K} {dye : D.Pigment} {S : Finset (Place ℚ)}
  {d : Type} [Fintype d] {χ : Chime K d} {f : Flag D S d} {B : Braid D dye}
  {W : D.Swivel dye} {Z : Zoom D.E} {I : Batch} {ℓ : LieQuotient K}
  {song : Song B χ R} {z : ℕ} {hz : D.b z = 1}
  (bat : Battery (W.aura Z) R ℓ S I)
  {g : (field bat.a.toStageLights song hz).Goalie bat.a.toShines bat.a.toAlloy I.alloySize S}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {rot : Rotor K p J}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma auraD : (W.aura Z).D = D := rfl

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma auraT : (W.aura Z).T = Z := rfl

private lemma thin {s : (W.aura Z).StageLights R} :
    (field s song hz).lamp.thin = B.sm 0 := rfl

private lemma read (v : Vertical f g)
    {x} (hx : x ≠ z ∧ D.b x = 1) {b : Bard K d J} (hb : b.Sound χ rot.U)
    (t : B.Slides Z I) (u) (hu : Carries bat g b t (x := x) u) :
    f.Read B bat b t x u := by
  intro k hk tf lift pages ht rep
  obtain ⟨h, n, le, hh, hn, vert⟩ := v hx k hk
  dsimp +instances only [Carries, auraD] at hu
  dsimp +instances only [Desk.bill, auraD] at le vert
  dsimp +instances only [Desk.peek, Desk.Mark, Desk.bill]
  refine (hu hh hn le).trans ?_
  unfold signal
  refine congrArg _ (funext fun j => ?_)
  exact vert _ (pitch hb j) tf lift t (pages j) ht (rep j)

lemma bench [PaletteAPI K] (docket : DocketAPI R)
    (arch : Place.infinite default ∈ S) (song : Song B χ R) (hz : D.b z = 1)
    (v : ∀ {W : D.Swivel dye} {Z : Zoom D.E} {I : Batch}
           {s : (W.aura Z).Shines R} {a : (W.aura Z).Alloy}
           (g : (field s.toStageLights song hz).Goalie s a I.alloySize S), Vertical f g) :
    f.Benched R B χ z := by
  intro W Z I ℓ bat p _ J _ _ rot sa half active width spare H _ y hy
  let r := field bat.a.toStageLights song hz
  obtain ⟨g⟩ := r.goalie bat.a.toShines bat.a.toAlloy I.alloySize S
  have wide : ∀ x ∈ active, r.active x :=
    fun x hx => ⟨fun e => spare ((show x = z from e) ▸ hx), width x hx⟩
  -- To limit defeq cost at the bench seam, specialize then explicitly
  -- normalize at the Cadre and scalar-window instances.
  have k := fun i => hoist bat g docket wide arch sa half (hy.sound i)
  have rd := fun i x hx => read bat (v g) (wide x hx) (hy.sound i)
  have cl := fun x hx => clear bat g g.strong arch hy (wide x hx)
  have mk := Flag.Bench.mk (f := f) (B := B) (bat := bat) (rot := rot) (A := active) (y := y)
  dsimp +instances only [auraD, auraT, Aura.Z, Lamp.Slides, Braid.Slides, r, thin] at mk k rd cl
  choose col line off car using k
  refine ⟨mk col line ?_ ?_ ?_⟩
  · exact fun i t _ hx => off i t _ hx
  · exact fun i t _ hx => rd i _ hx t _ (car i t _ hx)
  · intro _ x hx t zero
    exact cl _ hx t (fun i => car i (t i) _ hx) zero

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
