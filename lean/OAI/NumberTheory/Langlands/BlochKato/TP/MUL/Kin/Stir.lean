module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin

/-!
Descent of batch Stirs via patches.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

variable {f : I.Mix} {D : Set (HD I K)} {p : F.Spin}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma Floatpost.laid (a : Floatpost I K) (f : I.Mix) : Laid f a.pole :=
  (a.buoy.draw_pole.laid f).mpr (.of_forall fun n i j _ => by rw [a.flat n i j])

lemma Patch.mixed (P : Patch F D) (h : Spread f D) : Spread f P.L := by
  intro d hd
  rcases P.pool hd with k|⟨i,a,rfl⟩
  · exact h d k
  · exact (a.laid f).mark i

lemma Patch.buoys (P : Patch F D) (x y : ℕ) (f : I.Mix) :
    Spread f ({mark x (P.buoy x).pole, mark y (P.buoy y).pole} : Set (HD I K)) :=
  .insert (((P.s x).laid f).mark _) (.singleton (((P.s y).laid f).mark _))

end

theorem Hall.stir (H : Hall F) (bare : Bare (hRoad I K) D) {r} {u : F.Op F D r}
    (h : ∀ᶠ P in patches F D, (u.restrict P.down).Stirs p p f) : u.Stirs p p f := by
  apply Op.Stirs.of_spread
  intro sp d e k hd he x
  apply H.faithful bare
  apply (eventually_patches.mp h).mono
  intro c hm
  obtain ⟨m, t⟩ := hm.exists
  let P : Patch F D := ⟨c,m⟩
  have shift (z) : ((u.restrict P.down).map k).f ((F.res c.inc d).f z) =
      (F.res c.inc e).f ((u.map k).f z) := by
    rw [← Covers.map_res, ← Covers.map_res]
    exact u.restrict_map_apply ..
  rw [← p.act_res _ (P.mixed sp) he, ← shift, ← shift, ← p.act_res _ (P.mixed sp) hd]
  exact t k hd he _

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
