module

public import OAI.NumberTheory.BSD.Central.Point.RegularOps
public import OAI.NumberTheory.BSD.C03.SyncTensor
public import OAI.NumberTheory.BSD.Central.Point.Tensor

/-!
# Tensoring arrows specializing at a point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point
open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] (P : A.Point)

instance : P.chart.F.Monoidal := P.monoidal

private theorem tensIso_eq_change (B D : A.Bundle) :
    P.tensIso B D = (P.chart.link (B ⊗ᵦ D)).change
      ((P.chart.link B).tens (P.chart.link D)) := by
  change P.tensIso B D = (P.link _).iso.symm.trans ((P.link B).tens (P.link D)).iso
  rw [← P.tensIso_link]
  ext; simp

instance : P.chart.TGood where
  cyl B D U := by
    have h := P.map_spec_cyl B D U
    rw [tensIso_eq_change] at h
    exact h

theorem syncTensIso (B D : A.Bundle) :
    P.chart.Sync (B ⊗ᵦ D) (B ⊗ᵦ D) (P.chart.link (B ⊗ᵦ D))
      ((P.chart.link B).tens (P.chart.link D)) (B ⊗ᵦ D).fiber.id
      (P.tensIso B D).hom := by
  rw [tensIso_eq_change]
  exact P.chart.sync_change ..

variable {P} {B D E K : A.Bundle}
  {f : B.fiber ⟶ₒ D.fiber} {f' : P.obj B ⟶ₒ P.obj D}
  {g : E.fiber ⟶ₒ K.fiber} {g' : P.obj E ⟶ₒ P.obj K}
  {e : B.fiber ≅ₒ D.fiber} {i : E.fiber ≅ₒ K.fiber}

theorem Sync.tens (hf : P.Sync B D f f') (hg : P.Sync E K g g') :
    P.Sync (B ⊗ᵦ E) (D ⊗ᵦ K) (f ⊗ₕ g) (P.tensHom f' g') :=
  ((SyncChart.Sync.tens hf hg).of_src (P.syncTensIso B E)).of_tgt (P.syncTensIso D K).symm_id

theorem Regular.tens (hf : P.Regular B D f) (hg : P.Regular E K g) :
    P.Regular (B ⊗ᵦ E) (D ⊗ᵦ K) (f ⊗ₕ g) :=
  ⟨_, hf.sync.tens hg.sync⟩

theorem Regular.rhom_tens (hf : P.Regular B D f) (hg : P.Regular E K g) :
    P.rhom (B ⊗ᵦ E) (D ⊗ᵦ K) (f ⊗ₕ g) =
      P.tensHom (P.rhom B D f) (P.rhom E K g) :=
  (hf.sync.tens hg.sync).rhom_eq

theorem Bireg.tens (he : P.Bireg B D e) (hi : P.Bireg E K i) :
    P.Bireg (B ⊗ᵦ E) (D ⊗ᵦ K) (e.tens i) :=
  ⟨P.tensIsoMap he.redIso hi.redIso, he.sync.tens hi.sync⟩

theorem Bireg.redIso_tens (he : P.Bireg B D e) (hi : P.Bireg E K i) :
    (he.tens hi).redIso = P.tensIsoMap he.redIso hi.redIso :=
  (he.tens hi).redIso_unique (he.sync.tens hi.sync)

end OAI.NumberTheory.BSD.AC.Point
