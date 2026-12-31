module

public import OAI.NumberTheory.Langlands.BiAF
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Serre.Data.RightFrac.FractionsBi
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Functors out of a localization up to equivalence

Wrap the Serre descent API when the localizing functor is
identity-on-objects only up to equivalence.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {A B C D E : Ac.{0}}

structure RF (q : AF A C) : Prop where
  ess : q.EssSurj
  roof {X Y} (f : Mor (q X) (q Y)) :
    ∃ Z, ∃ (s : Mor Z X) (g : Mor Z Y),
      (q.map s).IsIso ∧ q.map s ≫ₐ f = q.map g
  cancel {X Y} {f g : Mor X Y} :
    q.map f = q.map g → ∃ Z, ∃ s : Mor Z X, (q.map s).IsIso ∧ s ≫ₐ f = s ≫ₐ g

def RF.Accepts (q : AF A C) (F : AF A E) : Prop :=
  ∀ ⦃X Y⦄ ⦃f : Mor X Y⦄, (q.map f).IsIso → (F.map f).IsIso

end OAI.NumberTheory.Langlands.AF
end

public section

namespace OAI.NumberTheory.Langlands.AF.RF

open scoped Ac

variable {A B C D E : Ac.{0}} (q : AF A C)

@[instance_reducible] private def mid : Serre.Data A where
  Hom X Y := Mor (q X) (q Y)
  seq f g := f ≫ₐ g
  map := q.map
  map_seq := q.map_seq
  map_add := q.map_add
  id_seq f := by simp
  seq_id f := by simp
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add

@[instance_reducible] private def j : AF (mid q).cat C where
  obj X := q X
  map f := f
  map_seq _ _ := rfl
  map_add _ _ := rfl
  map_aid X := q.map_aid X

variable {q} {r : AF B D}

private lemma eqv (h : q.RF) : (j q).IsEquiv :=
  ⟨fun _ _ f => ⟨f,rfl⟩, fun _ _ _ _ e => e, h.ess⟩

private lemma frac (h : q.RF) :
    (mid q).RightFrac (fun s => (q.map s).IsIso) where
  inverts := by
    intro X Y s hs
    obtain ⟨f,u,v⟩ := hs
    refine ⟨f,?_,?_⟩
    · exact u.trans (q.map_aid X).symm
    · exact v.trans (q.map_aid Y).symm
  roof {X Y} f := h.roof (X:=X) (Y:=Y) f
  cancel := fun e => h.cancel e

private lemma natural_id {X Y : E} {f g : Mor X Y} (h : f = g) :
    f ≫ₐ aid Y = aid X ≫ₐ g := by simp [h]

theorem desc (h : q.RF) {F : AF A E} (w : Accepts q F) :
    ∃ G : AF C E, Nonempty (AI (q.seq G) F) := by
  let f := (frac h).desc F w
  let d : AI ((mid q).F.seq f) F := {
    app X := .refl (F X)
    natural g := natural_id ((frac h).desc_map F w g)
  }
  let e := (eqv h).equiv
  exact ⟨e.inverse.seq f, ⟨(((e.unit.pre (mid q).F).post f).symm.trans d)⟩⟩

theorem desc₂ (h : q.RF) (k : r.RF) {F : BiAF A B E}
    (l : ∀ X, Accepts r (F.left X)) (m : ∀ Y, Accepts q (F.right Y)) :
    ∃ G : BiAF C D E, Nonempty (BiAI (G.pre q r) F) := by
  let f := (frac h).descBi (frac k) F l m
  let d : BiAI (f.pre (mid q).F (mid r).F) F := {
    app X Y := .refl (F X Y)
    natural a b := natural_id ((frac h).descBi_map (frac k) F l m a b)
  }
  let e := (eqv h).equiv
  let e' := (eqv k).equiv
  exact ⟨f.pre e.inverse e'.inverse,
    ⟨(f.preAI (e.unit.pre (mid q).F) (e'.unit.pre (mid r).F)).symm.trans d⟩⟩

end OAI.NumberTheory.Langlands.AF.RF
