module
public import OAI.NumberTheory.BSD.C06.LexCut.RCut
public import OAI.NumberTheory.BSD.C06.LexCut.Closure
public import OAI.NumberTheory.BSD.C06.Lex.Sec
public import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-!
# Cut detection on cogenerators

* `LexMod.Cut.le_of_cogen`, `eq_of_cogen`;
* `Short.of_cogen`;
* `BLex.Rational.of_cogen`;
* cut formulas on VB biproducts.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {C : Stage} {A : AC}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {I : Type*} {B : I → S.Obj}

namespace LexMod

variable {F G H : LexMod S C}

namespace Cut

variable (X : F.Cut)

theorem mem_prodObj (U V : S.Obj) (x : F.on (U.vb.prod V.vb)) :
    x ∈ X.on (U.vb.prod V.vb) ↔
      F.map (.ofVB _) U (VB.fst ..) x ∈ X.obj U ∧
      F.map (.ofVB _) V (VB.snd ..) x ∈ X.obj V := by
  refine ⟨fun hx => ⟨X.map_mem _ _ _ hx, X.map_mem _ _ _ hx⟩, fun hx => ?_⟩
  rw [← F.prodObj_expand U V x]
  exact Obj.Cut.add_mem _ (X.map_mem _ _ _ hx.1) (X.map_mem _ _ _ hx.2)

theorem prodObjIso_cut (U V : S.Obj) :
    (F.prodObjIso U V).cut (X.on _) = (X.obj U).prod (X.obj V) := by
  refine Obj.Cut.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (F.prodObjIso U V).surjective y
  rw [Obj.Iso.apply_mem_cut, Obj.Cut.mem_prod]
  exact X.mem_prodObj U V x

theorem prodIso_cut (U V : VB S.X) :
    (F.prodIso U V).cut (X.on _) = (X.on U).prod (X.on V) :=
  X.prodObjIso_cut _ _

section

variable (U : ι → S.Obj)
local notation "D" => (fun i => LexChart.Obj.vb (U i))
local notation "P" => (LexChart.Obj.ofVB (S := S) (VB.pi D))

theorem mem_piObj (x : F.on (VB.pi D)) :
    x ∈ X.obj P ↔ ∀ i, F.map P (U i) (VB.proj D i) x ∈ X.obj (U i) := by
  refine ⟨fun hx i => X.map_mem _ _ _ hx, fun hx => ?_⟩
  rw [← F.piObj_expand U x]
  exact (X.obj P).sg.sum_mem fun i _ => X.map_mem _ _ _ (hx i)

theorem piObjIso_cut :
    (F.piObjIso U).cut (X.on _) = Obj.Cut.pi (fun i => X.obj (U i)) := by
  refine Obj.Cut.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (F.piObjIso U).surjective y
  rw [Obj.Iso.apply_mem_cut, Obj.Cut.mem_pi]
  exact X.mem_piObj U x

theorem piObj_eq_iInf [C.Full] :
    X.obj P = ⨅ i, (F.map P (U i) (VB.proj D i)).comap (X.obj (U i)) :=
  le_antisymm (le_iInf fun _ => X.le_comap _ _ _)
    (fun {x} hx => (X.mem_piObj U x).mpr fun i =>
      iInf_le (fun i => (F.map P (U i) (VB.proj D i)).comap (X.obj (U i))) i hx)

end

theorem piIso_cut (U : ι → VB S.X) :
    (F.piIso U).cut (X.on _) = Obj.Cut.pi (fun i => X.on (U i)) :=
  X.piObjIso_cut (fun i => .ofVB (U i))

/-- Membership detected on a cogenerating family. -/
theorem mem_of_cogen (hb : Cogen B) (V : S.Obj) {x : F.obj V}
    (h : ∀ i (f : V.vb ⟶ᵥ (B i).vb), F.map V (B i) f x ∈ X.obj (B i)) :
    x ∈ X.obj V := by
  obtain ⟨i, n, f, hf⟩ := hb V.vb
  let U (_ : Fin n) := B i
  rw [← X.comap_inj V (.ofVB _) hf]
  apply (X.mem_piObj U (F.map V (.ofVB _) f x)).mpr
  intro j
  rw [← map_comp_apply]
  exact h i _

variable {X Y : F.Cut}

theorem le_of_cogen (hb : Cogen B) (h : ∀ i, X.obj (B i) ≤ Y.obj (B i)) :
    X ≤ Y :=
  fun V _ hx => Y.mem_of_cogen hb V fun i _ => h i (X.map_mem _ _ _ hx)

theorem eq_of_cogen (hb : Cogen B) (h : ∀ i, X.obj (B i) = Y.obj (B i)) :
    X = Y :=
  le_antisymm (le_of_cogen hb (fun i => (h i).le)) (le_of_cogen hb (fun i => (h i).ge))

end Cut

namespace Hom

/-- Pointwise left exactness on cogenerators suffices for everywhere. -/
theorem lExact_of_cogen (hb : Cogen B) {p : F.Hom G} {q : G.Hom H}
    (h : ∀ i, (p.app (B i)).LExact (q.app (B i))) :
    ∀ V, (p.app V).LExact (q.app V) := by
  have hp : ∀ V, Function.Injective (p.app V) :=
    ker_eq_bot.mp (Cut.eq_of_cogen hb fun i => Obj.Hom.ker_eq_bot.mpr (h i).1)
  have he : p.range hp = q.ker := Cut.eq_of_cogen hb fun i => (h i).2
  exact fun V => ⟨hp V, congrArg (fun (X : G.Cut) => X.obj V) he⟩

private theorem surj_pi_obj (U : ι → S.Obj) (q : G.Hom H)
    (h : ∀ i, Function.Surjective (q.app (U i))) :
    Function.Surjective (q.app (.ofVB (VB.pi fun i => (U i).vb))) := by
  intro x
  apply Obj.Hom.mem_range.mp
  rw [← H.piObj_expand U x]
  apply Obj.Cut.sg _ |>.sum_mem
  intro i _
  apply q.le_comap_range
  exact Obj.Hom.mem_range.mpr (h i _)

end Hom

theorem Short.of_cogen (hb : Cogen B) {p : F.Hom G} {q : G.Hom H}
    (h : ∀ i, (p.app (B i)).Short (q.app (B i))) :
    Short p q := by
  refine ⟨Hom.lExact_of_cogen hb (fun i => (h i).lexact), fun U => ?_⟩
  obtain ⟨i, n, f, hf⟩ := hb U.vb
  obtain ⟨W, g, s⟩ := hf.coker
  refine ⟨.ofVB _, .ofVB W, f, g, s, fun {_} _ => ?_⟩
  apply Obj.Hom.mem_range.mpr
  exact Hom.surj_pi_obj (fun _ : Fin n => B i) q (fun _ => (h i).surjective) _

end LexMod

namespace BLex

variable {F : BLex S A}

private theorem good_sInf (D : A.Bundle) (s : Set D.Cut)
    (hs : s.Finite) (h : ∀ X ∈ s, D.Good X) : D.Good (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert X s _ _ ih =>
    rw [sInf_insert]
    exact (h X (Set.mem_insert ..)).inf (ih fun Y hy => h Y (Set.mem_insert_of_mem _ hy))

private theorem good_iInf (D : A.Bundle) {J : Type} [Finite J] (X : J → D.Cut)
    (h : ∀ i, D.Good (X i)) : D.Good (⨅ i, X i) :=
  good_sInf D _ (Set.finite_range X) (by rintro _ ⟨i,rfl⟩; exact h i)

theorem Rational.of_cogen {X : F.gen.Cut} (hb : LexMod.Cogen B)
    (h : ∀ i, (F.obj (B i)).Good (X.obj (B i))) : F.Rational X := by
  intro V
  obtain ⟨i, n, f, hf⟩ := hb V.vb
  rw [← X.comap_inj V (.ofVB _) hf]
  apply AC.Bundle.Good.comap _ (F.map V (.ofVB _) f)
  rw [X.piObj_eq_iInf (fun _ : Fin n => B i)]
  exact good_iInf _ _ fun _ => (h i).comap (F.map _ _ _)

theorem RCut.le_of_cogen {X Y : F.RCut} (hb : LexMod.Cogen B)
    (h : ∀ i, X.obj (B i) ≤ Y.obj (B i)) : X ≤ Y :=
  LexMod.Cut.le_of_cogen hb h

theorem RCut.eq_of_cogen {X Y : F.RCut} (hb : LexMod.Cogen B)
    (h : ∀ i, X.obj (B i) = Y.obj (B i)) : X = Y :=
  RCut.toCut_injective (LexMod.Cut.eq_of_cogen hb h)

end BLex
end OAI.NumberTheory.BSD
