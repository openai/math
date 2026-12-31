module

public import OAI.NumberTheory.Langlands.AG.GBasic
public import OAI.NumberTheory.Langlands.AG.QC.CohomologyDefs
public import OAI.NumberTheory.Langlands.AG.AltSum
public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.AG.FTSep

/-!
# Proper pushforward on G

Interface `GPushAPI` for general fields, for schemes separated of finite type.
Also includes a generation principle by high twists for the quasi-projective
case. Frobenius compatibility is a separate API in positive characteristic.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space Filter

/-- Proper pushforward on G with supports. -/
def G.push {k : Type} [CommRing k] {X Y : Space k} (f : X ⟶ Y)
    (s : Set X.Pt) (t : Set Y.Pt) : G s →ₗ[ℚ] G t :=
  K0.lift _ fun M => altSum (fun i => G.cl t ((QC.rpush f i).obj M))

variable (k : Type) [Field k]

/-- Proper pushforward laws for G. -/
class GPushAPI : Prop where
  rpush {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
      {s : Set X.Pt} {t : Set Y.Pt} {M : QC X}
      (hm : M.CohOn s) (hf : Proper f) (h : Set.MapsTo (ptMap f) s t) (i : ℕ) :
    ((QC.rpush f i).obj M).CohOn t
  push_cl {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
      {s : Set X.Pt} {t : Set Y.Pt} {M : QC X}
      (hf : Proper f) (h : Set.MapsTo (ptMap f) s t) (hm : M.CohOn s) :
    G.push f s t (G.cl s M) = altSum (fun i => G.cl t ((QC.rpush f i).obj M))
  push_affine {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
      {s : Set X.Pt} {t : Set Y.Pt} {M : QC X}
      (hf : Proper f) (ha : Affine f) (h : Set.MapsTo (ptMap f) s t) (hm : M.CohOn s) :
    G.push f s t (G.cl s M) = G.cl t ((QC.push f).obj M)
  push_id {X : Space k} [FTSep X] {s t : Set X.Pt} (h : s ⊆ t) :
    G.push (𝟙 X) s t = G.incl s t
  push_comp {X Y Z : Space k} [FTSep X] [FTSep Y] [FTSep Z]
      {f : X ⟶ Y} {g : Y ⟶ Z} {s : Set X.Pt} {t : Set Y.Pt} {u : Set Z.Pt}
      (hf : Proper f) (hg : Proper g)
      (hs : Set.MapsTo (ptMap f) s t) (ht : Set.MapsTo (ptMap g) t u) (x : G s) :
    G.push (f ≫ g) s u x = G.push g t u (G.push f s t x)
  incl_push {X Y : Space k} [FTSep X] [FTSep Y]
      {f : X ⟶ Y} {s : Set X.Pt} {t t' : Set Y.Pt} (hf : Proper f)
      (h : Set.MapsTo (ptMap f) s t) (ht : t ⊆ t') (x : G s) :
    G.incl t t' (G.push f s t x) = G.push f s t' x
  pull_push {P X T Y : Space k} [FTSep P] [FTSep X] [FTSep T] [FTSep Y]
      {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
      {s : Set X.Pt} {t : Set Y.Pt} {v : Set P.Pt} {u : Set T.Pt}
      (sq : IsPullback a b f g) (hf : Proper f) (hg : Flat g)
      (hs : Set.MapsTo (ptMap f) s t) (ht : ptMap g ⁻¹' t ⊆ u)
      (ha : ptMap a ⁻¹' s ⊆ v) (hb : Set.MapsTo (ptMap b) v u) (x : G s) :
    G.pull g u t (G.push f s t x) = G.push b v u (G.pull a v s x)
  closed_devissage {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
      {s : Set X.Pt} {t : Set Y.Pt}
      (hf : ClosedImm f) (h : ptMap f '' s = t) :
    Function.Bijective (G.push f s t)
  induction_high {X : Space k} [FTSep X] {s : Set X.Pt} {L : QC.Line X}
      (hL : Ample L) {motive : G s → Prop} (x : G s)
      (zero : motive 0)
      (add : ∀ a b, motive a → motive b → motive (a + b))
      (smul : ∀ (q : ℚ) a, motive a → motive (q • a))
      (high : ∀ (M : QC X), M.CohOn s →
        ∀ᶠ n : ℤ in atTop, motive (G.cl s (M.twist L n))) :
    motive x

attribute [elab_as_elim] GPushAPI.induction_high

variable {k} [GPushAPI k]

alias QC.CohOn.rpush := GPushAPI.rpush

variable {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
variable {s s' : Set X.Pt} {t : Set Y.Pt} {M : QC X}

lemma QC.CohOn.push (hm : M.CohOn s) (hf : Proper f) (h : Set.MapsTo (ptMap f) s t) :
    ((QC.push f).obj M).CohOn t :=
  hm.rpush hf h 0

namespace G

export GPushAPI (push_cl push_affine push_id push_comp incl_push pull_push
  closed_devissage induction_high)

lemma push_acyclic (hf : Proper f) (h : Set.MapsTo (ptMap f) s t)
    (hm : M.CohOn s) (ha : M.AcyclicOver f) :
    push f s t (cl s M) = cl t ((QC.push f).obj M) := by
  rw [push_cl hf h hm]
  exact altSum_single (fun i => K0.cl_of_isZero _ (ha i))

lemma push_incl (hf : Proper f) (h : Set.MapsTo (ptMap f) s' t)
    (hs : s ⊆ s') (x : G s) :
    push f s' t (incl s s' x) = push f s t x := by
  induction x using K0.induction with
  | cl M hm =>
    rw [incl_cl hs hm, push_cl hf h (hm.mono hs), push_cl hf (h.mono_left hs) hm]
  | _ => simp only [map_zero, map_add, map_smul, *]

lemma high_ext {L : QC.Line X} (hL : Ample L)
    {V : Type*} [AddCommGroup V] [Module ℚ V] {a b : G s →ₗ[ℚ] V}
    (h : ∀ (M : QC X), M.CohOn s →
      ∀ᶠ n : ℤ in atTop, a (cl s (M.twist L n)) = b (cl s (M.twist L n))) :
    a = b := by
  apply LinearMap.ext
  intro x
  induction x using induction_high hL with
  | high => exact h _ ‹_›
  | _ => simp only [map_zero, map_add, map_smul, *]

end G
end OAI.NumberTheory.Langlands.AG
