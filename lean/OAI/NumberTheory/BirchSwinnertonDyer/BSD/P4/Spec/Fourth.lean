module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Charts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.Moorings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.IV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Rose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Vault
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height

/-!
# Foundation of Ports theorem
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports

open _root_.CategoryTheory CategoryTheory Common BSDSpec.Abelian in
private lemma valid_iff (Y) :
    pantry.valid Y ↔ ∃ (A : Points ℚ) (n : ℕ) (E : Extension A (Fin n)), A.IsAV ∧ E.G = Y := by
  constructor
  · intro h
    let G := Supply.Back h
    obtain ⟨T,A,i,p,t,e⟩ := GS.IsSplitSemiAV.exists_split_extension (G := G)
    obtain ⟨n,⟨l⟩⟩ := t.split
    have d : GS.SmoothExact (l.inv ≫ i) p :=
      e.of_iso l (.refl _) (.refl _) (by simp) (by simp)
    exact ⟨_,n,{
      G := G.spec
      model := ⟨(Points.modelEquiv _).symm G.model⟩
      i := (Points.homEquiv _ _).symm (l.inv ≫ i)
      p := (Points.homEquiv _ _).symm p
      injective := d.injective
      exact := d.exact
      surjective := fun _ x => d.fpqc.fpqcEpi x
    },A.spec_isAV,rfl⟩
  · rintro ⟨A,n,E,ha,rfl⟩
    have : E.group.IsSplitSemiAV := (Extension.exact_group ha.av E).smooth.isSplitSemiAV
    exact pantry_valid E.group

public theorem foundation (B : Basin) {A} (h : Hosts B A) :
    Foundation (machine B) (archive B) A pantry (AnchorImpl.moorings B) compass
      (WaterProof.currents B.toContext) (offsets B) where
  valid := valid_iff
  rose := rose B
  certified := certified B A h
  analytic := P3.AnalyticResult.academy B.toContext.R.q.up
  links := WaterProof.links B.toContext
  volumes := Treasury.volumes B
  fourth := paperIV B
  charts := WaterProof.charted B.toContext

public theorem applies_fourth : Applies AtFourth := by
  intro B A h
  exact ⟨_,_,_,_,_,foundation B h⟩

public theorem Applies.event {w : BSDSpec.Ports.Word} (h : Applies w) : BSDSpec.Ports.Event w :=
  ⟨h.existence, Skylark.applies_arise h⟩

public theorem fourth : Fourth :=
  applies_fourth.event

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
