module

public import OAI.NumberTheory.Langlands.ModuleSlide
import OAI.NumberTheory.Langlands.SerreFractions
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Descent for additive functors along right fractions

Small additive categories, not necessarily abelian.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
variable {C D E : Ac.{0}} {i : AF C D}

public structure Hatch (i : AF C D) : Prop extends i.Rafter where
  cancel {x y} {f g : Mor x y} : i.map f = i.map g →
    ∃ (z : C) (s : Mor z x), (i.map s).IsIso ∧ s ≫ₐ f = s ≫ₐ g

namespace Hatch

@[instance_reducible] private def d (i : AF C D) : Serre.Data C where
  Hom x y := Mor (i x) (i y)
  seq := Mor.seq
  map := i.map
  map_seq := i.map_seq
  map_add := i.map_add
  id_seq f := by rw [map_aid,Mor.aid_seq]
  seq_id f := by rw [map_aid,Mor.seq_aid]
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add

@[instance_reducible] private def incl (i : AF C D) : AF (d i).cat D where
  obj := i.obj
  map f := f
  map_aid := i.map_aid
  map_seq _ _ := rfl
  map_add _ _ := rfl


public lemma desc (h : i.Hatch) {F : AF C E}
    (g : ∀ ⦃x y⦄ (f : Mor x y), (i.map f).IsIso → (F.map f).IsIso) :
    ∃ G : AF D E, Nonempty (AI (i.seq G) F) := by
  have e : (incl i).IsEquiv := ⟨fun _ _ f => ⟨f,rfl⟩, fun _ _ _ _ l => l, h.ess⟩
  let W {x y} (f : Mor x y) := (i.map f).IsIso
  have r : (d i).RightFrac W := by
    refine ⟨?_, h.span, h.cancel⟩
    rintro x y f ⟨k,a,b⟩
    exact ⟨k,a.trans (i.map_aid _).symm,b.trans (i.map_aid _).symm⟩
  have w : F.Inverts W := fun _ _ f => g f
  let G := r.desc F w
  let a : AI ((d i).F.seq G) F :=
    ⟨fun _ => .refl _, fun f =>
      (Mor.seq_aid _).trans ((r.desc_map F w f).trans (Mor.aid_seq _).symm)⟩
  exact ⟨e.equiv.inverse.seq G, ⟨((e.equiv.unit.symm.pre (d i).F).post G).trans a⟩⟩

end Hatch
end OAI.NumberTheory.Langlands.AF
