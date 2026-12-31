module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Wedge
public import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Column detection tensored
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open CategoryTheory.Langlands

open scoped Ac
open bipro
variable {C : Ac} [Abel C] {X Y Z : C} {I : Type} [Finite I] {f : I → Mor X Y}

variable {A : Sb X} {B : Sb Y}

lemma Detects.map (h : Detects f A B) {D : Ac} [Abel D] {F : AF C D} (hf : F.LeftExact) :
    Detects (fun i => F.map (f i)) (F.sub A) (F.sub B) := by
  rw [detects_iff, ← F.biproIso_lift, Mor.seq_pull, rep,
    ← F.sub_prodPi (fun _ : I => B), (F.biproIso _).hom_monic.pull_push, ← hf.sub_pull]
  exact F.sub_mono (detects_iff.mp h)

omit [Finite I] in
lemma Detects.pull (h : Detects f A B) {X' Y' : C} {g : I → Mor X' Y'}
    (a : Mor X' X) (b : Mor Y' Y) (hc : ∀ i, a ≫ₐ f i = g i ≫ₐ b) :
    Detects g (a.pull A) (b.pull B) := by
  intro x hx
  apply h
  intro i
  rw [← Mor.seq_apply, hc, Mor.seq_apply]
  exact hx i

omit [Finite I] in
lemma Detects.inf (h : Detects f A B) {A' B'} (h' : Detects f A' B') :
    Detects f (A ⊓ A') (B ⊓ B') :=
  fun x hx => ⟨h x (fun i => (hx i).1), h' x (fun i => (hx i).2)⟩

variable [Tensor C] [TensorExact C]

lemma Detects.boxPlus_l (h : Detects f A B) (U : Sb Z) :
    Detects (fun i => Z ◁ₐ f i) (U.boxPlus A) (U.boxPlus B) := by
  rw [U.boxPlus_eq_pull, U.boxPlus_eq_pull]
  apply (h.map (tLeft_exact U.quot).leftExact).pull
  intro i
  exact (wr_seq_wl ..).trans (wl_seq_wr ..).symm

lemma boxPlus_pull (U : Sb X) (V : Sb Z) :
    U.boxPlus V = (X ◁ₐ V.proj).pull ((tRight V.quot).sub U) := by
  rw [U.boxPlus_eq_ker, ← wl_seq_wr, Mor.ker_seq,
    (tRight_rightExact V.quot).sub_eq_ker_proj U]
  rfl

lemma Detects.boxPlus_r (h : Detects f A B) (U : Sb Z) :
    Detects (fun i => f i ▷ₐ Z) (A.boxPlus U) (B.boxPlus U) := by
  rw [boxPlus_pull, boxPlus_pull]
  apply (h.map (tRight_exact U.quot).leftExact).pull
  intro i
  exact (wl_seq_wr ..).trans (wr_seq_wl ..).symm

lemma Detects.tensor_l (h : Detects f A B) (h0 : Detects f ⊥ ⊥) (U : Sb Z) :
    Detects (fun i => Z ◁ₐ f i) (U.tensor A) (U.tensor B) := by
  rw [Sb.tensor_eq_inf, Sb.tensor_eq_inf]
  apply Detects.inf _ (h.map (tLeft_exact Z).leftExact)
  simpa [Sb.boxPlus] using! h0.boxPlus_l U

lemma Detects.tensor_r (h : Detects f A B) (h0 : Detects f ⊥ ⊥) (U : Sb Z) :
    Detects (fun i => f i ▷ₐ Z) (A.tensor U) (B.tensor U) := by
  rw [Sb.tensor_eq_inf, Sb.tensor_eq_inf]
  apply Detects.inf (h.map (tRight_exact Z).leftExact)
  simpa [Sb.boxPlus] using! h0.boxPlus_r U

lemma sends_tensor {X' Y' : C} {U : Sb X'} {V : Sb Y'}
    {f : Mor X Y} {g : Mor X' Y'} (hf : f.Sends A B) (hg : g.Sends U V) :
    (f ⊗ₐ g).Sends (A.tensor U) (B.tensor V) := by
  change A.tensor U ≤ (f ⊗ₐ g).pull (B.tensor V)
  rw [← Mor.push_le_iff, Sb.push_tensor]
  exact Sb.tensor_mono (Mor.push_le_iff.mpr hf) (Mor.push_le_iff.mpr hg)

lemma sends_boxPlus {X' Y' : C} {U : Sb X'} {V : Sb Y'}
    {f : Mor X Y} {g : Mor X' Y'} (hf : f.Sends A B) (hg : g.Sends U V) :
    (f ⊗ₐ g).Sends (A.boxPlus U) (B.boxPlus V) := by
  simp only [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor]
  exact sends_sup (sends_tensor hf (fun _ _ => trivial)) (sends_tensor (fun _ _ => trivial) hg)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
