module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Profiles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Sound shapes

A regular shape whose levels are compact and calibrated.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {E : Point} [Module E.R R]

namespace Shape

structure Sound (X : Shape B S) (E : Point) [Module E.R R] : Prop extends X.Regular where
  compact (I : Band) (p : U) (t : S) : E.Compact (X.level I p t : Set R)
  calibrated {I : Band} (hi : I.Pos) (p : U) (t : S) (n : ℕ) (hn : 0 < n) :
    E.size (X.level (I.stretch n hn) (n • p) (n • t)) = E.size (X.level I p t)

namespace Sound

variable {X : Shape B S} (h : X.Sound E)

include h

theorem calibrated_layer : h.layer.Calibrated E := by
  intro I hi d n hn
  change E.size (X.level _ _ (-(n • d.2))) = _
  rw [← smul_neg]
  exact h.calibrated hi d.1 (-d.2) n hn

variable [B.FiniteLength E]
variable {I : Band}

theorem tidy (hi : I.Pos) (p : U) (t : S) : E.Tidy (X.level I p t) :=
  ⟨B.stone E, h.compact .., ne_top_of_le_ne_top (B.wire_finite E hi p)
    (E.h_mono (h.le_wire ..) le_rfl)⟩

theorem measured_layer : h.layer.Measured E :=
  ⟨B.stone E, fun _ _ => h.compact .., fun hi _ => (h.tidy hi ..).finite⟩

variable [B.toSpectrum.Resonates E]

theorem compact_family (I : Band) (C : ℝ → U) (v : ℝ → S) :
    E.Compact (X.family I C v : Set R) := by
  change E.Compact {x | x ∈ X.family I C v}
  simp only [X.mem_family, Set.ofPred_and, Spectrum.mem_part, Set.ofPred_forall]
  have k := B.stone E
  refine k.inter (k.equalizer k (B.equiv_slice E _) (.id E R)) ?_
  refine k.iInter fun J => k.iInter fun _ => k.iInter fun p => k.iInter fun t =>
    k.iInter fun _ => k.iInter fun _ => ?_
  exact k.preimage k (B.equiv_slice E J) (h.compact J p t)

theorem tidy_family (hi : I.Pos) {C : ℝ → U} (hc : I.Lip C) (v : ℝ → S) :
    E.Tidy (X.family I C v) := by
  obtain ⟨p,hp⟩ := hc.exists_bound
  refine ⟨B.stone E, h.compact_family .., ne_top_of_le_ne_top (h.tidy hi p 0).finite ?_⟩
  exact E.h_mono (h.family_le_level hp (fun _ _ => posPart_nonneg _)) le_rfl

theorem tidy_strip (hi : I.Pos) (a b : U) (s t : S) :
    E.Tidy (X.strip I a b s t) :=
  h.tidy_family hi (I.lip_affine a b) _

theorem tidy_cone (hi : I.Pos) (a : U) (s : S) :
    E.Tidy (X.cone I a s) :=
  h.tidy_family hi (I.lip_smul a) _

end Sound
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
