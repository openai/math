module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Blocks

/-!
# Factoring the expansion through the Post match tensor
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

abbrev Hidden := c.Tokens × c.Jobs × c.Cargo × c.Aux
abbrev Input := c.Lbl × c.Pins × c.Mail

def value (i : c.Lbl) (x : c.Pins) : c.Hidden → ℤ :=
  fun (τ,J,M,w) =>
    iv (c.label τ J = i) * (iv (c.Audit τ J w.2.1) * c.blocks x τ J M w)

def target (x : c.Pins) : c.Hidden → c.Mail :=
  fun (τ,J,M,w) => c.mail (c.targets x.2) τ J M w

def entry : c.Input × c.Hidden → ℤ :=
  fun ((i,x,y),d) => iv (c.target x d = y) * c.value i x d

def cut (a : c.Input) : ℤ :=
  ∑ᶠ d, c.entry (a,d)

lemma cut_load (i x y) (h : c.cut (i,x,y) ≠ 0) : Post.load y = i.score := by
  obtain ⟨⟨τ,J,M,w⟩,hd⟩ := FS.exists_ne_of_sum_ne h
  obtain ⟨he,hv⟩ := mul_ne_zero_iff.mp hd
  obtain rfl := of_iv_ne he
  obtain rfl := of_iv_ne (mul_ne_zero_iff.mp hv).1
  rw [score_label]
  exact c.load_mail _ τ J M w

set_option synthInstance.maxSize 1024

lemma plug_cut (i x) :
    (∑ᶠ y, c.cut (i,x,y) * iv y.Matches) =
    ∑ᶠ d, c.value i x d * iv (Post.Matches (c.target x d)) := by
  simp only [cut, entry, FS.sum_mul]
  rw [FS.sum_comm]
  apply finsum_congr; intro d
  rw [finsum_eq_single _ (c.target x d)]
  · simp
  · intro y h
    simp [Ne.symm h]


theorem plug (i x) :
    c.leaf i x = ∑ᶠ y, c.cut (i,x,y) * iv y.Matches := by
  rw [plug_cut]
  by_cases hb : Function.Bijective (c.targets x.2)
  · obtain ⟨σ,hσ⟩ : ∃ σ : c.Perm, c.targets x.2 = σ := ⟨Equiv.ofBijective _ hb,rfl⟩
    rw [c.leaf_batch σ i x hσ, FS.sum_prod_type]
    unfold batch
    apply finsum_congr; intro τ
    conv_rhs => rw [FS.sum_prod_type]
    apply finsum_congr; intro J
    rw [term_blocks, FS.mul_sum]
    conv_rhs => rw [FS.sum_prod_type]
    apply finsum_congr; intro M
    simp only [target, value, hσ]
    rw [finsum_eq_single _ (c.standard σ τ J M)]
    · have ha : c.Audit τ J (c.standard σ τ J M).2.1 := c.audit_prediction σ τ J
      simp [c.match_standard, ha]
    · intro w hw
      by_contra hn
      obtain ⟨hv,hm⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨ha,hc⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2
      exact hw (c.aux_eq (of_iv_ne hm) (of_iv_ne ha) (c.blocks_used hc))
  · rw [c.leaf_zero i x hb]
    symm
    by_contra hn
    obtain ⟨⟨τ,J,M,w⟩,h⟩ := FS.exists_ne_of_sum_ne hn
    exact hb (c.match_bij (of_iv_ne (mul_ne_zero_iff.mp h).2))

end OAI.Geometry.Langlands.EF.Tile.Setup
