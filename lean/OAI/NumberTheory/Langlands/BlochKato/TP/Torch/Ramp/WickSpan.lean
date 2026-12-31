module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Branch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Centers
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Carve

/-!
# Spanning batch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

/-- Fee profile per unit thin width that absorbs interpolation at the centers. -/
def fee (N : ℕ) (t : Pin) := t + sky (2*N+4)

theorem fee_nn {N : ℕ} {t} (ht : Toll N t) : 0 ≤ fee N t :=
  add_nonneg ht.nonneg fun v => mul_nonneg (by positivity) (H_nonneg v)

namespace Plank

variable {N : ℕ} {d t : Pin} (P : Plank a) (B : Kiln a L)
variable {S : Finset (Fin N)} (i : Fin N) (hi : i ∉ S)
variable (ht : Toll N t) (hd : P.η • fee N t ≤ d)
include hi ht hd

private theorem span_lit (F : GField) {x y : ℝ}
    (le : x + #S * y ≤ 1) :
    deck B.u F (B.p - d) a ≤
      B.lit F (P.branch (root i)) x ⊔ (⨅ j : S, B.lit F (P.branch (root j.val)) y) := by
  unfold Kiln.lit
  have nn : 0 ≤ d := le_trans (fun v => mul_nonneg P.thin.le (fee_nn ht v)) hd
  rcases le_total x 0 with hx|hx
  · rw [branch_low _ (root_ne _) hx]
    exact le_sup_of_le_left (deck_mono (sub_le_self _ nn))
  rcases le_total y 0 with hy|hy
  · refine le_sup_of_le_right (le_iInf fun _ => ?_)
    rw [branch_low _ (root_ne _) hy]
    exact deck_mono (sub_le_self _ nn)
  let ys := S.toList.map root
  have fits : x * P.η + ys.length * (y * P.η) ≤ P.η := by
    simpa [ys,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right le P.thin.le
  have int : P.Intent F (root i) (x*P.η) ys (y*P.η) :=
    ⟨root_mem ..,fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact root_mem ..,
      mul_nonneg hx P.thin.le,mul_nonneg hy P.thin.le,fits⟩
  have ne : root i ∉ ys := by simp [ys,root_inj.eq_iff,hi]
  refine (split B.hu int ne (sub_le_self _ nn) fits (fun v => ?_)).trans ?_
  · refine ⟨_,_,mul_nonneg (Nat.cast_nonneg _) (H_nonneg _), ht.nonneg v,root_abv ..,?_,?_⟩
    · intro _ h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact ht.pays ..
    · have c : P.η * (t v + (2*N+4)*Pin.H v) ≤ d v := hd v
      change B.p v - d v + _ + _ ≤ _
      linarith only [c]
  · refine sup_le_sup ?_ (le_iInf fun j => ?_)
    · rw [lit_branch _ (root_ne _)]
      exact inf_le_inf le_rfl le_leaf
    · rw [lit_branch _ (root_ne _)]
      refine inf_le_inf le_rfl (iInf₂_le_of_le (root j.val) ?_ le_leaf)
      exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr j.property,rfl⟩

theorem span_tag [Finite μ] [SceneAPI] {r : ℝ} (le : r + #S * r ≤ 1) :
    tag B.c d ≤
      B.cut (P.branch (root i)) r ⊔ S.inf (fun j => B.cut (P.branch (root j)) r) := by
  obtain rfl|hne := S.eq_empty_or_nonempty
  · simp
  have hc : (0:ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  let ds := grove (⟨_,hne.choose_spec⟩ : S) (fun j => P.branch (root j.val))
  have eq : B.cut (Dial.scale (#S) ds) (#S * r) =
      S.inf (fun j => B.cut (P.branch (root j)) r) := by
    unfold ds Kiln.cut
    rw [Cartridge.eval,Score.ge_scale _ hc,mul_div_cancel_left₀ _ hc.ne',ge_grove]
    exact eq_of_forall_le_iff fun _ => by rw [le_iInf_iff,Finset.le_inf_iff,Subtype.forall]
  rw [← eq,B.tag_eq]
  have nn : 0 ≤ d := le_trans (fun v => mul_nonneg P.thin.le (fee_nn ht v)) hd
  refine B.triangle (Eventually.of_forall fun F x y h => ?_)
  unfold ds Kiln.lit
  rw [B.lit_label F nn,Dial.lit_scale hc,lit_grove]
  exact span_lit P B i hi ht hd F (by rw [mul_div_cancel₀ _ hc.ne']; exact h.le.trans le)

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
