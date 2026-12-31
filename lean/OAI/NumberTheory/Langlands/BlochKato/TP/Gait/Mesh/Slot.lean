module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Stamps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI

/-!
# Through the meshes

Compare the chamber test at lattice tuples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open scoped Echo.High

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {m : ℕ} [NeZero m]

local notation "R" => rim B.bass T

variable {J : Type} [Fintype J] (s : Signal K) (r : Echo.Radar K J)

local notation "c" => Echo.Radar.comb r s.p s.e
local notation "σ" => Echo.Radar.sample r s.p s.e
local notation "q" => Echo.factor s.p

structure Roomy : Prop where
  left : s.a ≤ s.v
  right : s.b ≤ s.v
  global' : s.g ≤ s.v
  far : s.w ≤ s.v

variable {s r}

omit [Fintype J] in
lemma toothing (g : Ground B T m) (pay : Roomy s) (i j : J)
    {b z f l} (h : Tab B T m (d := s.b) b f) (k : Tab B T m (d := s.v) z l) :
    (R).Tooth s m c σ i j b z ↔
    ∀ᶠ ω in T.env, Echo.Hit r D (.pair m) s.x s.y s.p s.e s.v i j (f ω) (l ω) := by
  rw [Rim.Tooth, and_iff_right k.lattice]
  have e t := (k.sub ((h.rise g.toSlides pay.right).int (σ i j t))).lands g
    (s := s) (Reads ((c).F t)) (fun _ _ h => ⟨h.left,h.right⟩)
  simp_rw [e, ← eventually_all]
  exact eventually_congr (k.mem.mono fun _ l => ⟨fun h => ⟨l,h⟩, Echo.Hit.tooth⟩)

variable (B T m s r) in
def Latch (i : J) (a : (R).wire s.a) (b : J → (R).wire s.b) (ε : (R).wire s.v)
    (z : J → (R).wire s.v) (u : (R).wire s.g) (w : (R).wire s.w) : Prop :=
  (∀ j, (R).Tooth s m c σ i j (b j) (z j)) ∧
  (R).Lands s m s.e.Grip
    (q • (R).rise s.a s.v a - (∑ j, z j) - (R).rise s.g s.v u - (R).rise s.w s.v w - ε)

lemma latching (g : Ground B T m) (pay : Roomy s) (i : J)
    {a u w ε f u' w' ε'} {z : J → (R).wire s.v} {b : J → (R).wire s.b}
    {z' b' : J → T.Ω → D.M (.pair m)}
    (ha : Tab B T m a f) (hb : ∀ j, Tab B T m (b j) (b' j))
    (he : Tab B T m ε ε')
    (hz : ∀ j, Tab B T m (z j) (z' j)) (hu : Tab B T m u u') (hw : Tab B T m w w') :
    Latch B T m s r i a b ε z u w ↔
    ∀ᶠ ω in T.env, Echo.Ping r D (.pair m) s.x s.y s.p s.e s.g s.w s.v i
      (f ω) (fun j => b' j ω) (ε' ω) (fun j => z' j ω) (u' ω) (w' ω) := by
  have h := ((ha.rise g.toSlides pay.left).nat q).sub (Tab.sum .univ hz)
  have d := ((h.sub (hu.rise g.toSlides pay.global')).sub (hw.rise g.toSlides pay.far)).sub he
  rw [Latch,d.lands g s.e.Grip (fun _ _ h => ⟨h.left,h.right⟩)]
  simp_rw [toothing g pay i _ (hb _) (hz _)]
  rw [← eventually_all, ← eventually_and]
  exact eventually_congr ((hu.mem.and hw.mem).mono fun _ k =>
    ⟨fun h => ⟨h.1,k.1,k.2,h.2⟩,fun h => ⟨h.hits,h.seam⟩⟩)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
