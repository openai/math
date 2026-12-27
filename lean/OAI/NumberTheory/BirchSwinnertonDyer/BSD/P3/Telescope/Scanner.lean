module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Row
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Real

namespace BSD.P3.Telescope

open Stars

variable {ι G : Type}
variable {b : Base ι G} {P : Aster ι G → Prop}
variable {c d : ℝ}

open Preadditive

variable [Group G]
variable {C : Type*} [Category* C] [Preadditive C] {X : Subtype P ⥤ C}

variable {m : Meter C} [m.Lawful] {bw : ι → ℝ} {p : ℕ} {I : Type}

namespace Scanner

variable (h : Estimates m X bw p)
variable {D : ℕ → ℝ} (hd : ∀ j, 0 ≤ D j)
variable {tag : Prop} {t : ℕ → Thread P}
variable {v : ∀ j, Reading X (t j)} {Z : C} {f : flat Z ⟶ (fun j => (v j).obj)}
variable (ht : ∀ j, (t j).Measured c (D j)) (hf : f ∈ fabric m D tag v Z)

include h hd ht hf

lemma direct {q : I → ℕ} (A : I → Subtype P)
    (hA : ∀ i, Aster.Ctrl c (D (q i)) (A i).val)
    (e : ∀ i, (t (q i)).Sends (A i).val) (g : ∀ i, ∃ k, (t (q i)).piece k ≤ A i) :
    m.Permit D q tag (S := Z) (fun i => f (q i) ≫ (v (q i)).proj (A i) (e i)) := by
  choose k hk using g
  have hu := h.restrict (fun i => hd _) (fun i => ((ht _).piece (k i)).ctrl (hd _))
    hA (fun i => homOfLE (hk i))
  erw [fabric,mem_swatch] at hf
  exact ((hf.pull (fun i => ⟨q i,k i⟩)).post hu).congr fun i => by rw [Category.assoc,Reading.π_map]

open Scan

lemma via (hx : Subdivision X) (hc : 0 ≤ c) (q : I → ℕ) (s : ∀ i, Scan b P c (D (q i)))
    (hs : ∀ i, 4 * (s i).δ < exp (-D (q i)))
    (e : ∀ i, (t (q i)).Sends (s i).A.val)
    (g : ∀ i (B : Aster ι G), Trim (s i).A.val B →
      ShortWind (exp (-D (q i))) (B.wind (s i).i) →
      ∃ k, ((t (q i)).piece k).val ≤ B) :
    m.Permit D q tag (S := Z) (fun i => f (q i) ≫ (v (q i)).proj _ (e i)) := by
  let J i := Fin (s i).length
  obtain ⟨w,gw,r⟩ := reconstruct h.toStill hx (fun i => hd (q i)) s
  have he (i : I) n : (t (q i)).Sends ((s i).step n).val :=
    (e i).trans (leOfHom ((s i).M n))
  have ht' (j) : (t j).Measured (c+1) (D j) := (ht j).mono (by linarith) (by linarith)
  have hw := (direct h hd ht' hf (q := q ∘ Sigma.fst) (fun a : Sigma J => (s a.1).step a.2)
    (fun a => (s a.1).ctrl (hd _) _ _) (fun a => he a.1 a.2)
    (fun a => g a.1 _ ((s a.1).trim _ _) ((s a.1).short_of (hs _) _))).post
      (gw.pull (fun a : Sigma J => (a.1,a.2)))
  refine (Meter.Permit.sum (fun i (n : J i) =>
    (f (q i) ≫ (v (q i)).proj _ (he i n)) ≫ w (i,n)) hw
      (moderate hc (fun i => hd _) s)).congr fun i => ?_
  conv_rhs => rw [← Category.comp_id (_ ≫ _), ← r i, comp_sum]
  exact Finset.sum_congr rfl fun n _ => by simp only [Category.assoc, Reading.proj_map_assoc]

end Scanner

lemma Estimates.guided (h : Estimates m X bw p) (hp : Habitat b P) (hx : Subdivision X)
    {D : ℕ → ℝ} (hd : ∀ j, 0 ≤ D j) :
    Guided m D X c := by
  intro t u tag tag' v r l mt ht hu g Z f hf
  erw [fabric,mem_swatch]
  let I := Σ j, Fin ((u j).len+1)
  let A (i : I) := (u i.1).piece i.2
  have e (i : I) : (t i.1).Sends (A i).val := Thread.le_piece (l _) _
  suffices H : m.Permit D Sigma.fst tag (S := Z)
      (fun i : I => f i.1 ≫ (v i.1).proj _ (e i)) from
    (H.mono mt).congr fun i => by erw [Pi.comp_apply,Category.assoc, Reading.res_π]
  let p (i : I) := ∃ k, (t i.1).piece k ≤ A i
  apply Meter.Permit.cases p
  · exact Scanner.direct h hd ht hf (q := fun i : Subtype p => i.val.1) (fun i => A i)
      (fun i => ((hu _).piece _).ctrl (hd _)) (fun i => e i) (fun i => i.property)
  let J := {i // ¬ p i}
  choose k leaf wk using (fun i : J =>
    ((g i.val.1).trigger (exp_pos _) i.val.2).resolve_left i.property)
  have hi := le_max_left c 7
  have hc := le_max_right c 7
  refine Scanner.via h hd (fun _ => (ht _).mono hi (by gcongr)) hf hx (by linarith)
    (fun i : J => i.val.1)
    (fun i => ⟨hp,A i,k i,leaf i,(((hu _).piece _).ctrl (hd _)).mono hi (by gcongr),_,le_rfl⟩)
    ?_ (fun i => e i) wk
  intro i
  dsimp only
  have := mul_lt_mul_of_pos_right (show 4 < exp (max c 7) by linarith [add_one_le_exp (max c 7)])
    (exp_pos (-(D i.val.1 + max c 7)))
  rwa [← exp_add, show max c 7 + -(D i.val.1 + max c 7) = -D i.val.1 by ring] at this

open SharedCat
variable [LinearOrder ι] [FDel C] [HasFastSums C] {ℓ : ℝ}
variable {X : Subtype (b.Short ℓ) ⥤ C}

attribute [local instance] HasFastSums.hasFiniteBiproducts

public theorem Estimates.route (h : Estimates m X bw p) (pos : 0 < ℓ)
    (hx : Fast12 X ℓ bw) :
    Route m X ℓ bw p where
  guided hd _ _ := h.guided (Stage.short b pos).domain.habitat hx.abs12.toSubdivision hd
  rows hd _ _ _ card := Estimates.rows hd (card.symm ▸ h)

public theorem Estimates.trims [HasFastSplitting C]
    (h : Estimates m X bw p) (hs : Nonempty (Summation m))
    (hℓ : 0 < ℓ) (hb : ∀ i ∈ b.axes, 0 < bw i) (hX : Fast12 X ℓ bw)
    (J : Finset ι) (hJ : (J : Set ι) ⊆ b.axes)
    (r k : ℤ) (hk : p + 1 < k - r) (hsize : k - r + 2 + p ≤ J.card) :
    Trims X bw J r (r + p + 1) k :=
  Solving.trims hs.some hℓ hb hX (h.route hℓ hX) J hJ r k hk hsize

end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
