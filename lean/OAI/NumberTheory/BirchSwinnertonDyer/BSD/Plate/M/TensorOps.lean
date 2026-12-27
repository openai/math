module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.PB

/-!
# Tensor and weight operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

variable {X Y Z U V : Obj}

lemma scaleW_wr (f : M X Y) (Z) (r) :
    (f ▷ᵐ Z).scaleW r = f.scaleW r ▷ᵐ Z := by
  induction f using M.induction with
  | add _ _ h k => simp [h,k]
  | pure _ _ _ hf => simp [(hf.weight.wr Z).scaleW_eq, hf.weight.scaleW_eq]

lemma scaleW_wl (Z) (f : M X Y) (r) :
    (Z ◁ᵐ f).scaleW r = Z ◁ᵐ f.scaleW r := by
  induction f using M.induction with
  | add _ _ h k => simp [h,k]
  | pure _ _ _ hf => simp [(hf.weight.wl Z).scaleW_eq, hf.weight.scaleW_eq]

lemma wt_wr (f : M X Y) (Z) (b) : (f ▷ᵐ Z).wt b = f.wt b ▷ᵐ Z := scaleW_wr f Z _
lemma wt_wl (Z) (f : M X Y) (b) : (Z ◁ᵐ f).wt b = Z ◁ᵐ f.wt b := scaleW_wl Z f _

lemma δ_wr (f : M X Y) (Z) : (f ▷ᵐ Z).δ = f.δ ▷ᵐ Z := scaleW_wr f Z _
lemma δ_wl (Z) (f : M X Y) : (Z ◁ᵐ f).δ = Z ◁ᵐ f.δ := scaleW_wl Z f _

lemma δ_tensor (f : M X Y) (g : M U V) :
    (f ⊠ᵐ g).δ = f.δ ⊠ᵐ g + f ⊠ᵐ g.δ := by
  rw [tensor,δ_comp,δ_wr,δ_wl]; rfl

lemma Deg.wt_tensor {f : M X Y} {b} (hf : f.Wt b) (g : M U V) (j) :
    (f ⊠ᵐ g).wt j = f ⊠ᵐ g.wt (j-b) := by
  rw [M.tensor,(hf.wr U).wt_comp,wt_wl]; rfl

lemma Deg.wt_tensor' {g : M U V} {b} (hg : g.Wt b) (f : M X Y) (j) :
    (f ⊠ᵐ g).wt j = f.wt (j-b) ⊠ᵐ g := by
  rw [M.tensor,(hg.wl Y).wt_pre,wt_wr]; rfl

lemma Split.epi_wr {s : X ⟶ᵈ Y} (h : Split s) (Z) : (s.m ▷ᵐ Z).Epi :=
  (s.pure_m.wr Z).epi (fun _ a b _ hf =>
    Inside.model.epi_right h (p := (a,b)) hf.part_eq)

lemma Low.epi_wr {s : X ⟶ᵈ Y} {n} (h : Low s n) (Z) : (s.m ▷ᵐ Z).Epi :=
  h.split.epi_wr _

lemma IsIso.wr {f : M X Y} (hf : f.IsIso) (Z) : (f ▷ᵐ Z).IsIso :=
  ⟨f.inv ▷ᵐ Z, by rw [← comp_wr,hf.hom_inv,id_wr], by rw [← comp_wr,hf.inv_hom,id_wr]⟩

lemma IsIso.wl {f : M X Y} (hf : f.IsIso) (Z) : (Z ◁ᵐ f).IsIso :=
  ⟨Z ◁ᵐ f.inv, by rw [← wl_comp,hf.hom_inv,wl_id], by rw [← wl_comp,hf.inv_hom,wl_id]⟩

lemma IsIso.tensor {f : M X Y} {g : M U V} (hf : f.IsIso) (hg : g.IsIso) :
    (f ⊠ᵐ g).IsIso :=
  (hf.wr U).comp (hg.wl Y)

def wrA (Y) : M X X →ₐ[ℚ] M (X.tensor Y) (X.tensor Y) :=
  AlgHom.ofLinearMap (wrL Y) (id_wr ..) (fun _ _ => comp_wr ..)

def wlA (X : Obj) : M Y Y →ₐ[ℚ] M (X.tensor Y) (X.tensor Y) :=
  AlgHom.ofLinearMap (wlL X) (wl_id ..) (fun _ _ => wl_comp ..)

@[simp] lemma wrA_apply (Y) (f : M X X) : wrA Y f = f ▷ᵐ Y := rfl
@[simp] lemma wlA_apply (X) (g : M Y Y) : wlA X g = X ◁ᵐ g := rfl

lemma pow_wr (f : M X X) (Y) (n : ℕ) :
    (f ^ n) ▷ᵐ Y = (f ▷ᵐ Y) ^ n := map_pow (wrA Y) f n

lemma wl_pow (X) (g : M Y Y) (n : ℕ) :
    X ◁ᵐ (g ^ n) = (X ◁ᵐ g) ^ n := map_pow (wlA X) g n

variable {I : Type*} [Fintype I] {S : I → Obj}
  {p : ∀ i, M X (S i)} {q : ∀ i, M (S i) X}

lemma PB.wr (d : PB p q) (Z) :
    PB (fun i => p i ▷ᵐ Z) (fun i => q i ▷ᵐ Z) where
  diag i := by rw [← comp_wr,d.diag,id_wr]
  off _ _ h := by rw [← comp_wr,d.off h,zero_wr]
  total := by simp_rw [← comp_wr]; rw [← sum_wr,d.total,id_wr]

lemma PB.wl (d : PB p q) (Z) :
    PB (fun i => Z ◁ᵐ p i) (fun i => Z ◁ᵐ q i) where
  diag i := by rw [← wl_comp,d.diag,wl_id]
  off _ _ h := by rw [← wl_comp,d.off h,wl_zero]
  total := by simp_rw [← wl_comp]; rw [← wl_sum,d.total,wl_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
