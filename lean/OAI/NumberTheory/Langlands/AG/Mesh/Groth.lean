module

public import OAI.NumberTheory.Langlands.AG.Mesh.Weight
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# G-theory of diagrams
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Mesh

variable {k : Type} [CommRing k] {X : Mesh k}
variable (ok : MD X → Prop)

/-- Isomorphism-closed, contains zero. -/
structure Replete : Prop where
  vanish : ∀ {M : MD X}, M.Vanish → ok M
  bij : ∀ {M N : MD X} {f : M ⟶ N}, MD.Bij f → (ok M ↔ ok N)

lemma Wide.replete {ok : MD X → Prop} (w : Wide ok) : Replete ok :=
  ⟨fun h => w.vanish h, fun h => w.bij h⟩

namespace Groth

private abbrev free := Subtype ok →₀ ℚ

private def gen {M} (h : ok M) : free ok := Finsupp.single ⟨M,h⟩ 1

private inductive Rel : free ok → Prop
  | van {M} (m : ok M) (v : M.Vanish) : Rel (gen ok m)
  | eq {M N} (m : ok M) (n : ok N) {f : M ⟶ N} (b : MD.Bij f) :
    Rel (gen ok m - gen ok n)
  | ses {M N O} (m : ok M) (n : ok N) (o : ok O) (h : MD.SES M N O) :
    Rel (gen ok n - (gen ok m + gen ok o))

private def rels : Submodule ℚ (free ok) := Submodule.span ℚ {x | Rel ok x}

end Groth

open Groth

/-- Rational Grothendieck group. -/
def Groth := free ok ⧸ rels ok

namespace Groth

@[no_expose] instance : AddCommGroup (Groth ok) := by unfold Groth; infer_instance
@[no_expose] instance : Module ℚ (Groth ok) := Submodule.Quotient.module _

private def mkQ : free ok →ₗ[ℚ] Groth ok := (rels ok).mkQ

open Classical in
def cl (M : MD X) : Groth ok := if h : ok M then mkQ ok (gen ok h) else 0

variable {ok} {M N O : MD X}

private lemma mkQ_eq {v : free ok} (h : Rel ok v) : mkQ ok v = 0 :=
  (Submodule.Quotient.mk_eq_zero (rels ok)).mpr (Submodule.subset_span h)

lemma ses (m : ok M) (n : ok N) (o : ok O) (h : MD.SES M N O) :
    cl ok N = cl ok M + cl ok O := by
  have := mkQ_eq (.ses m n o h)
  simpa [sub_eq_zero, cl, m, n, o] using this

lemma eq {f : M ⟶ N} (m : ok M) (n : ok N) (b : MD.Bij f) :
    cl ok M = cl ok N := by
  have := mkQ_eq (.eq m n b)
  simpa [sub_eq_zero, cl, m, n] using this

lemma vanish (v : M.Vanish) : cl ok M = 0 := by
  unfold cl
  split
  · exact mkQ_eq (.van _ v)
  · rfl

lemma additive (r : Replete ok) : MD.Additive ok (cl ok) where
  vanish := vanish
  ses := ses
  eq m b := eq m ((r.bij b).mp m) b

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def lift {f : MD X → V} (h : MD.Additive ok f) : Groth ok →ₗ[ℚ] V :=
  (rels ok).liftQ (Finsupp.linearCombination ℚ (fun a => f a.1)) <| by
    refine Submodule.span_le.mpr ?_
    intro v hv
    change Rel _ _ at hv
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases hv with
    | van m v => simpa [gen] using h.vanish v
    | eq m n b => simpa [gen,sub_eq_zero] using h.eq m b
    | ses m n o s => simpa [gen,sub_eq_zero] using h.ses m n o s

lemma lift_cl {f : MD X → V} (h : MD.Additive ok f) (m : ok M) :
    lift h (cl ok M) = f M := by
  rw [cl,dite_eq_left m]
  change Finsupp.linearCombination ℚ (fun a => f a.1) (gen ok m) = _
  simp [gen]

@[elab_as_elim]
lemma induction {motive : Groth ok → Prop} (x : Groth ok)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (q : ℚ) a, motive a → motive (q • a))
    (cl : ∀ N, ok N → motive (cl ok N)) : motive x := by
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective (rels ok) x
  change motive (mkQ ok v)
  induction v using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single a r =>
    have : Finsupp.single a r = r • gen ok a.2 := by simp [gen]
    rw [this, map_smul]
    exact smul _ _ (by simpa [Groth.cl,a.2] using cl a.1 a.2)

lemma ext {a b : Groth ok →ₗ[ℚ] V} (h : ∀ M, ok M → a (cl ok M) = b (cl ok M)) : a = b := by
  apply LinearMap.ext
  intro x
  induction x using induction with
  | cl => apply h; assumption
  | _ => simp [*]

variable {ok' : MD X → Prop}

def incl (r : Replete ok) (h : ok ≤ ok') : Groth ok →ₗ[ℚ] Groth ok' :=
  lift (f := cl ok') {
    vanish := vanish
    ses m n o := ses (h _ m) (h _ n) (h _ o)
    eq m b := eq (h _ m) (h _ ((r.bij b).mp m)) b
  }

lemma incl_cl (r : Replete ok) (h : ok ≤ ok') (m : ok M) :
    incl r h (cl ok M) = cl ok' M := lift_cl _ m

/-- Euler class of a complex diagram with good homology. -/
@[expose] def euler (ok : MD X → Prop) : CD X → Groth ok :=
  CD.euler (cl ok)

lemma additive_euler (w : Wide ok) :
    CD.Additive ok (euler ok) :=
  CD.additive_euler w (additive w.replete)

lemma euler_single (w : Replete ok) (m : ok M) :
    euler ok (M.single 0) = cl ok M :=
  CD.euler_single (additive w) m

end Groth
end Mesh
end OAI.NumberTheory.Langlands.AG
