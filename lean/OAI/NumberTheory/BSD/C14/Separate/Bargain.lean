module

public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Fee control in the separating cut construction

An upper cost-density bound for dual cuts, preserved by arbitrary joins:
imposing this cut in addition to any others increases fee by at most
the bound times the length increase. We will use that pulling back
any dual HN level through an integral map gives such a cut.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC}

def Bargain (B : A.Bundle) (t : ℝ) (U : B.DCut) : Prop :=
  ∀ X, B.Good X →
    B.Good (X ⊓ ofDual U) ∧
    B.price X - t * len X ≤ B.price (X ⊓ ofDual U) - t * len (X ⊓ ofDual U)

namespace Bargain
variable {B : A.Bundle} {t u : ℝ} {U V : B.DCut}

lemma mono (h : Bargain B t U) (le : t ≤ u) : Bargain B u U := by
  intro X hx
  obtain ⟨h₁,h₂⟩ := h X hx
  refine ⟨h₁, ?_⟩
  linarith only [h₂, mul_nonneg (sub_nonneg.mpr le)
    (sub_nonneg.mpr (len_mono (inf_le_left (a := X) (b := ofDual U))))]

lemma bot : Bargain B t ⊥ := by
  intro X hx
  rw [ofDual_bot, inf_top_eq]
  exact ⟨hx,le_rfl⟩

lemma sup (h : Bargain B t U) (k : Bargain B t V) : Bargain B t (U ⊔ V) := by
  intro X hx
  obtain ⟨hg,h'⟩ := h X hx
  obtain ⟨hg',k'⟩ := k _ hg
  rw [ofDual_sup, ← inf_assoc]
  exact ⟨hg', h'.trans k'⟩

open Filter in
lemma iSup {ι : Type*} {f : ι → B.DCut} (h : ∀ i, Bargain B t (f i)) :
    Bargain B t (⨆ i, f i) := by
  intro X hx
  have l : Tendsto (fun s : Finset ι => ofDual (s.sup f)) atTop (nhds (ofDual (⨆ i, f i))) :=
    tendsto_finset_sup f
  have conv := (tendsto_const_nhds (x := X)).inf_nhds l
  rw [le_sub_iff_add_le]
  apply B.closed_D.limit conv (tendsto_const_nhds.add (tendsto_const_nhds.mul conv.len))
  refine .of_forall fun s => ?_
  have hs : Bargain B t (s.sup f) :=
    Finset.sup_induction bot (fun _ a _ b => sup a b) (fun i _ => h i)
  obtain ⟨g,j⟩ := hs X hx
  exact ⟨g, le_sub_iff_add_le.mp j⟩

lemma fee (h : Bargain B t U) : B.DGood U ∧ B.fee U ≤ t * len U := by
  obtain ⟨g,j⟩ := h ⊤ B.good_top
  rw [top_inf_eq] at g j
  rw [B.price_top, Obj.len_top] at j
  refine ⟨g, ?_⟩
  rw [AC.Bundle.fee, DCut.len_def]
  linarith only [j]

lemma dmap_strict {D : A.Bundle} (f : B ⟶ᵦ D) (t : ℝ) :
    Bargain B t (f.fiber.dmap (toDual (D.strict t))) := by
  intro X hx
  have he : B.generic (B.sat X ⊓ f.obj.comap (D.objStrict t)) =
      X ⊓ ofDual (f.fiber.dmap (toDual (D.strict t))) := by
    rw [B.generic_inf, hx.generic_sat, f.generic_comap, D.generic_objStrict]; rfl
  rw [← he, B.len_generic]
  refine ⟨B.good_generic _, le_trans ?_ (sub_le_sub (B.dlen_le_price _) le_rfl)⟩
  rw [← B.len_sat hx]
  change A.dlen (B.sat X) - _ ≤ _
  apply le_of_add_le_add_right (a := D.call t)
  exact le_trans (by rw [← B.score_uncross D f.obj (B.sat X) (D.objStrict t) t,
      (D.objOpt_strict t).eq])
    (add_le_add le_rfl (D.dlen_le_call _ t))

lemma dmap_strict_integral {D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
    (h : B.Integral D f) (t : ℝ) :
    Bargain B t (f.dmap (toDual (D.strict t))) :=
  dmap_strict h.lift t

lemma fee_le (h : Bargain B 3 U) : B.DGood U ∧ B.fee U ≤ 3 * B.rank := by
  refine ⟨h.fee.1, h.fee.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [AC.Bundle.rank, ← DCut.len_top]
  exact len_mono le_top

end Bargain
end OAI.NumberTheory.BSD.C14.Separate
