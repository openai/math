module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Slot
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Pocket
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.BlipOps

/-!
# Change of fasteners

Intrinsic lattice test equivalent to Blip congruences on residues.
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

variable {s r}

lemma fastening (g : Ground B T m) (pay : Roomy s) (i : J)
    {a ε} {b : J → (R).wire s.b}
    {a' ε'} {b' : J → T.Ω → D.M (.pair m)}
    (ha : Tab B T m a a') (hb : ∀ j, Tab B T m (b j) (b' j)) (he : Tab B T m ε ε') :
    (R).Fastens s m q c σ i a b ε ↔
    ∀ᶠ ω in T.env, Echo.Blip r D (.pair m) s.x s.y s.p s.e s.g s.w s.v i
      (a' ω) (fun j => b' j ω) (ε' ω) := by
  constructor
  · rintro ⟨z,hz,_,⟨u,rfl⟩,_,⟨w,rfl⟩,h⟩
    have hz' (j) : ∃ f, Tab B T m (z j) f := by
      obtain ⟨v,e⟩ := (hz j).1
      rw [← e]
      exact ⟨_,tab B T m v⟩
    choose f tf using hz'
    exact ((latching g pay i ha hb he tf (tab B T m u) (tab B T m w)).mp ⟨hz,h⟩).mono
      fun _ k => ⟨_,_,_,k⟩
  · intro h
    let X := (D.M (.pair m)).carrier
    let S := {p : (X × (J → X) × X) × ((J → X) × X × X) |
      Echo.Ping r D (.pair m) s.x s.y s.p s.e s.g s.w s.v i
        p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2}
    have stab : D.E.Stable S := fun t p h => Echo.Ping.act h t
    have hp := ha.pocket.pair ((Pocket.pi fun j => (hb j).pocket).pair he.pocket)
    obtain ⟨f,k,p⟩ := hp.solve S stab (h.mono (by
      rintro ω ⟨z,u,w,h⟩
      exact ⟨(z,u,w),h⟩))
    change ∀ᶠ ω in T.env, Echo.Ping _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f ω).1
      (f ω).2.1 (f ω).2.2 at p
    obtain ⟨u,U⟩ := k.snd.fst.tab B (p.mono fun _ h => h.whole)
    obtain ⟨w,W⟩ := k.snd.snd.tab B (p.mono fun _ h => h.far)
    choose z Z using fun j => (k.fst.get j).tab B (p.mono fun _ h => (h.hits j).section_)
    have b := (latching g pay i ha hb he Z U W).mpr p
    exact ⟨z,b.1,u,U.lattice,w,W.lattice,b.2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
