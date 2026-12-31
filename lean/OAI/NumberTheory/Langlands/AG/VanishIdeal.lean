module

public import OAI.NumberTheory.Langlands.AG.GD.Trim
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.QC.Image

/-! # Image ideals with reduced supports -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

lemma QIdeal.bot_vanishing {I : QIdeal X} (h : Reduced X) (v : ∀ p, p ∈ I.vanishing) :
    I = ⊥ := by
  apply bot_unique
  intro A x a ha
  change a = 0
  apply FLocal.ring_eq
  refine ((mem_red _).mp (h x)).mono ?_
  rintro _ φ ⟨B,hB,y,_,ψ,e⟩
  have r : I.val y ≤ nilradical B := by
    rw [PrimeSpectrum.nilradical_eq_iInf]
    exact le_iInf fun p => v (point y p)
  have z : I.val y = ⊥ := bot_unique (fun _ hb =>
    (mem_nilradical.mp (r hb)).eq_zero)
  have t := I.mem_map φ ha
  rw [← e,I.naturality,z,Ideal.map_bot] at t
  exact t.trans (φ.hom.map_zero.symm)

lemma GD.keeps_image {M : EQC G} (f : M ⟶ EQC.unit G) :
    G.KeepsIdeal (QC.imageIdeal f.hom) := by
  apply GD.keepsIdeal_of_le
  rintro A a _ ⟨v,rfl⟩
  obtain ⟨w,rfl⟩ := (M.act_bij (a := a) ⟨rfl,rfl⟩).surjective v
  exact ⟨w,(f.app_act (a := a) ⟨rfl,rfl⟩ _).symm⟩

end OAI.NumberTheory.Langlands.AG
