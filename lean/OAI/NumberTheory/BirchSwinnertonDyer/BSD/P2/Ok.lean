module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sampling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter
open scoped Topology

namespace BSD.P2

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [MonoidalCategory C] {V : C}

namespace Sample

/-- The relative error. -/
@[expose] def err (s : Sample V) (A B T : Subobject V) : ℝ :=
  rk (s.obstruction A B T) / len s.D

lemma err_nonneg (s : Sample V) (A B T) : 0 ≤ s.err A B T :=
  div_nonneg (rk_nonneg _) s.pos.le

variable [TensorExact C]

lemma err_eq (s : Sample V) (A B T) :
    s.err A B T =
      dirDist ((A.tensor B).push s.mu) (Subobject.tensor ⊤ T) / len s.D := by
  rw [err, obstruction, ← Category.assoc, rk_comp_eq_dirDist, Subobject.image_comp,
    Subobject.kernel_whiskerLeft,
    show kernelSubobject (cokernel.π T.arrow) = T from T.kernel_proj]
  rfl

end Sample

namespace Sampling
variable {p : Sampling V} {A A' B B' T T' : Subobject V}

lemma ok_iff : p.Ok A B T ↔ Tendsto (fun s => s.err A B T) p.filter (𝓝 0) := Iff.rfl

lemma Ok.of_le {g : Sample V → ℝ} (hg : Tendsto g p.filter (𝓝 0))
    (h : ∀ s, s.err A B T ≤ g s) : p.Ok A B T :=
  squeeze_zero (fun s => s.err_nonneg ..) h hg

variable [TensorExact C]

lemma Ok.mono (h : p.Ok A B T) (ha : A' ≤ A) (hb : B' ≤ B) (ht : T ≤ T') :
    p.Ok A' B' T' := by
  apply Ok.of_le (ok_iff.mp h)
  intro s
  rw [Sample.err_eq, Sample.err_eq]
  exact div_le_div_of_nonneg_right (dirDist_mono
    (Subobject.push_mono _ (Subobject.tensor_mono ha hb))
    (Subobject.tensor_mono le_rfl ht)) s.pos.le

lemma Ok.top : p.Ok A B ⊤ := by
  rw [ok_iff]; simp [Sample.err_eq]

lemma Ok.bot_left : p.Ok ⊥ B T := by
  rw [ok_iff]; simp [Sample.err_eq]

lemma Ok.bot_right : p.Ok A ⊥ T := by
  rw [ok_iff]; simp [Sample.err_eq]

lemma Ok.inf_target (h : p.Ok A B T) (h' : p.Ok A B T') : p.Ok A B (T ⊓ T') := by
  apply Ok.of_le (zero_add (0:ℝ) ▸ (ok_iff.mp h).add (ok_iff.mp h'))
  intro s
  rw [Sample.err_eq, Sample.err_eq, Sample.err_eq, Subobject.tensor_inf, ← add_div]
  apply div_le_div_of_nonneg_right _ s.pos.le
  rw [dirDist_inf]
  exact add_le_add le_rfl (dirDist_mono inf_le_left le_rfl)

lemma Ok.inf (h : p.Ok A B T) (h' : p.Ok A' B' T') : p.Ok (A ⊓ A') (B ⊓ B') (T ⊓ T') :=
  (h.mono inf_le_left inf_le_left le_rfl).inf_target (h'.mono inf_le_right inf_le_right le_rfl)

lemma Ok.sup_left (h : p.Ok A B T) (h' : p.Ok A' B T) : p.Ok (A ⊔ A') B T := by
  apply Ok.of_le (zero_add (0:ℝ) ▸ (ok_iff.mp h').add (ok_iff.mp h))
  intro s
  rw [Sample.err_eq, Sample.err_eq, Sample.err_eq, Subobject.sup_tensor, Subobject.push_sup, ← add_div]
  apply div_le_div_of_nonneg_right _ s.pos.le
  rw [dirDist_sup]
  exact add_le_add le_rfl (dirDist_mono le_rfl le_sup_left)

lemma Ok.sup_right (h : p.Ok A B T) (h' : p.Ok A B' T) : p.Ok A (B ⊔ B') T := by
  apply Ok.of_le (zero_add (0:ℝ) ▸ (ok_iff.mp h').add (ok_iff.mp h))
  intro s
  rw [Sample.err_eq, Sample.err_eq, Sample.err_eq, Subobject.tensor_sup, Subobject.push_sup, ← add_div]
  apply div_le_div_of_nonneg_right _ s.pos.le
  rw [dirDist_sup]
  exact add_le_add le_rfl (dirDist_mono le_rfl le_sup_left)

variable {ι : Type*} {s : Finset ι} {F : ι → Subobject V}

lemma Ok.finset_sup_left (h : ∀ i ∈ s, p.Ok (F i) B T) : p.Ok (s.sup F) B T :=
  Finset.sup_induction (p := (p.Ok · B T)) .bot_left (fun _ ha _ => ha.sup_left) h

lemma Ok.finset_sup_right (h : ∀ i ∈ s, p.Ok A (F i) T) : p.Ok A (s.sup F) T :=
  Finset.sup_induction (p := (p.Ok A · T)) .bot_right (fun _ ha _ => ha.sup_right) h

lemma Ok.finset_inf_target (h : ∀ i ∈ s, p.Ok A B (F i)) : p.Ok A B (s.inf F) :=
  Finset.inf_induction .top (fun _ ha _ => ha.inf_target) h

variable [Length.Multiplicative C]

lemma err_triangle (s : Sample V) (A B T T') :
    s.err A B T ≤ s.err A B T' + dirDist T' T := by
  have hz := s.pos
  have sz (Z : Subobject V) :
      size ((⊤ : Subobject s.D).tensor Z) = len s.D * size Z := by
    rw [← size_top, show size (⊤ : Subobject s.D) * size Z =
      len ((⊤ : Subobject s.D) : C) * len (Z : C) from rfl, ← len_tensor]
    exact (len_iso (asIso (Subobject.tensorπ ..))).symm
  rw [Sample.err_eq, Sample.err_eq]
  apply (div_le_div_of_nonneg_right
    (dirDist_triangle _ (Subobject.tensor ⊤ T') _) hz.le).trans
  rw [add_div]
  apply le_of_eq
  congr 1
  rw [dirDist, ← Subobject.tensor_inf, sz, sz, ← mul_sub,
    mul_div_cancel_left₀ _ hz.ne']
  rfl

lemma Ok.of_slack (h : ∀ ε > 0, ∃ T', dirDist T' T < ε ∧ p.Ok A B T') : p.Ok A B T := by
  rw [ok_iff, tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall (fun s => hb.trans_le (s.err_nonneg ..)), ?_⟩
  intro ε hε
  obtain ⟨T',hd,hg⟩ := h (ε/2) (half_pos hε)
  filter_upwards [(ok_iff.mp hg).eventually (gt_mem_nhds (half_pos hε))] with s hs
  exact (err_triangle s A B T T').trans_lt
    ((add_lt_add hs hd).trans_eq (add_halves _))

variable [Length.Complete C]

lemma Ok.iInf_target (h : ∀ i, p.Ok A B (F i)) : p.Ok A B (⨅ i, F i) := by
  apply Ok.of_slack
  intro ε hε
  obtain ⟨s,hs⟩ := ((tendsto_finset_inf F).eventually (Metric.ball_mem_nhds _ hε)).exists
  exact ⟨s.inf F, (dirDist_le_dist ..).trans_lt hs, .finset_inf_target fun _ _ => h _⟩

lemma Ok.iInf {A B T : ι → Subobject V} (h : ∀ i, p.Ok (A i) (B i) (T i)) :
    p.Ok (⨅ i, A i) (⨅ i, B i) (⨅ i, T i) :=
  .iInf_target fun i => (h i).mono (iInf_le _ _) (iInf_le _ _) le_rfl

end Sampling

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
