module

public import OAI.NumberTheory.Langlands.AG.GBasic
public import OAI.NumberTheory.Langlands.AG.K0.API
public import OAI.NumberTheory.Langlands.AG.FTSep
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-!
# Basic properties of G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k]

/-- First interface: the Serre property and flat pullback.
Here on separated finite type schemes. -/
class GBasic : Prop where
  serre {X : Space k} [FTSep X] (s : Set X.Pt) : K0.Serre (QC.CohOn s)
  zero {X : Space k} [FTSep X] {M : QC X} : M.CohOn ∅ → IsZero M
  pull_cl {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y} {s : Set X.Pt} {t : Set Y.Pt}
      {N : QC Y} (hf : Flat f) (h : ptMap f ⁻¹' t ⊆ s) (hn : N.CohOn t) :
    G.pull f s t (G.cl t N) = G.cl s ((QC.pull f).obj N)

variable {k} [GBasic k]
variable {X Y Z : Space k} [FTSep X] [FTSep Y] [FTSep Z]

namespace G

export GBasic (serre pull_cl)

lemma sq (s : Set X.Pt) : K0.SQ (QC.CohOn s) := (serre s).toSQ

lemma cl_iso (s : Set X.Pt) {M N : QC X} (e : M ≅ N) :
    G.cl s M = G.cl s N :=
  (sq s).cl_iso e

lemma rel {s : Set X.Pt} {M N P : QC X} {a : M ⟶ N} {b : N ⟶ P}
    (hs : SEPair a b) (hn : N.CohOn s) :
    G.cl s N = G.cl s M + G.cl s P :=
  (sq s).rel hs hn

lemma empty (x : G (∅ : Set X.Pt)) : x = 0 := by
  induction x using K0.induction with
  | cl M hm => exact K0.cl_of_isZero _ (GBasic.zero hm)
  | zero => rfl
  | add _ _ ha hb => rw [ha, hb, add_zero]
  | smul _ _ ha => rw [ha, smul_zero]

variable {f : X ⟶ Y} {s s' : Set X.Pt} {t t' : Set Y.Pt}

omit [FTSep X] [GBasic k] in
lemma pull_id {s t : Set X.Pt} (h : t ⊆ s) :
    pull (𝟙 X) s t = incl t s := by
  apply K0.ext
  intro M hm
  rw [incl_cl h hm]
  change K0.lift _ (K0.cl _) _ = _
  exact K0.lift_cl ((K0.isAdditive_cl _).mono (fun _ h' => h'.mono h)) hm

lemma pull_comp {g : Y ⟶ Z} {u : Set Z.Pt} (hf : Flat f) (hg : Flat g)
    (h : Flat (f ≫ g)) (hs : ptMap f ⁻¹' t ⊆ s) (ht : ptMap g ⁻¹' u ⊆ t)
    (x : G u) :
    pull (f ≫ g) s u x = pull f s t (pull g t u x) := by
  induction x using K0.induction with
  | cl M hm =>
    have hu : ptMap (f ≫ g) ⁻¹' u ⊆ s := by
      intro x hx
      rw [Set.mem_preimage, ptMap_comp] at hx
      exact hs (ht hx)
    rw [pull_cl h hu hm, pull_cl hg ht hm, pull_cl hf hs (hm.pull g ht)]
    rfl
  | _ => simp only [map_zero, map_add, map_smul, *]

lemma pull_incl (hf : Flat f)
    (h : ptMap f ⁻¹' t' ⊆ s) (ht : t ⊆ t') (x : G t) :
    pull f s t' (incl t t' x) = pull f s t x := by
  induction x using K0.induction with
  | cl M hm =>
    rw [incl_cl ht hm, pull_cl hf h (hm.mono ht),
      pull_cl hf ((Set.preimage_mono ht).trans h) hm]
  | _ => simp only [map_zero, map_add, map_smul, *]

lemma incl_pull (hf : Flat f)
    (h : ptMap f ⁻¹' t ⊆ s) (hs : s ⊆ s') (x : G t) :
    incl s s' (pull f s t x) = pull f s' t x := by
  induction x using K0.induction with
  | cl M hm =>
    rw [pull_cl hf h hm, incl_cl hs (hm.pull f h), pull_cl hf (h.trans hs) hm]
  | _ => simp only [map_zero, map_add, map_smul, *]

end G
end OAI.NumberTheory.Langlands.AG
