module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull

/-! Pencils on the positive definite domain. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {s t : Finset ℕ} {f : ℕ → ℕ} {b : HMat ℕ}

lemma boxDom_pdDom_subset (s t : Finset ℕ) :
    boxDom (pdDom s) (pdDom t) ⊆ pdDom (s ∪ t) := by
  rintro _ ⟨_, hu, _, hv, rfl⟩
  exact ((mem_pdDom.mp hu).add_union (mem_pdDom.mp hv)).mem

lemma hull_boxDom_pdDom (h : Disjoint s t) :
    hull (s ∪ t) (boxDom (pdDom s) (pdDom t)) = pdDom (s ∪ t) := by
  ext u
  constructor
  · rintro ⟨hw,b,hb,hle⟩
    exact (pd_domain _).upper (boxDom_pdDom_subset s t hb) hw hle
  · intro hu
    have hw := mem_pdDom.mp hu
    obtain ⟨q, hq, hle⟩ := hw.exists_rat_pos_lower
    rw [HMat.diagId_union h, smul_add] at hle
    exact ⟨hw.width, _, mem_boxDom ((HMat.PD.diagId s).rat_smul hq).mem
      ((HMat.PD.diagId t).rat_smul hq).mem, hle⟩

variable {T : Tower} {C : Sheet} [C.Linear KB] {F G : Pen T C}

lemma Ex.pd (h : F.Ex) (hl : F.Linear) (hs : F.supp = s)
    (hf : pdDom s ⊆ F.dom) : (F.over (pdDom s)).PD s := by
  subst s
  exact ⟨h.over hf (pd_domain _), hl.over hf, rfl, rfl⟩

namespace PD

lemma slice (h : F.PD (s ∪ t)) (d : Disjoint s t) (hb : b.PD t) : (F.slice s b).PD s := by
  have hs : s ⊆ F.supp := by rw [h.supp]; exact Finset.subset_union_left
  refine ⟨h.ex.slice hs b, h.linear.slice _ _, rfl, ?_⟩
  ext u
  rw [mem_slice, mem_pdDom, h.mem_iff]
  exact ⟨fun w => w.2.of_add_left w.1.on hb.on d, fun hu => ⟨hu.width, hu.add_union hb⟩⟩

lemma slice_right (h : F.PD (s ∪ t)) (d : Disjoint s t) (hb : b.PD s) : (F.slice t b).PD t := by
  rw [Finset.union_comm] at h
  exact h.slice d.symm hb

lemma prod_dom [C.Tensor] (h : F.PD s) (hg : G.PD t) (d : Disjoint s t) :
    (F.prod G).dom = pdDom (s ∪ t) := by
  rw [Pen.prod_dom, h.supp, hg.supp, h.dom, hg.dom, hull_boxDom_pdDom d]

lemma disjoint (h : F.PD s) (hg : G.PD t) (d : Disjoint s t) :
    Disjoint F.supp G.supp := by rwa [h.supp, hg.supp]

variable [T.BasicLaws]

lemma ren (h : F.PD t) (hf : ∀ i ∈ s, color (f i) = color i) (hb : Set.BijOn f s t) :
    (F.ren s f).PD s := by
  have hm : Set.MapsTo f s F.supp := by rw [h.supp]; exact hb.mapsTo
  refine ⟨h.ex.ren hf hm, h.linear.ren _ _, rfl, ?_⟩
  ext u
  rw [mem_ren_dom, mem_pdDom, h.mem_iff]
  exact ⟨fun w => w.2.of_ren_of_bijOn w.1 hb,
    fun hu => ⟨hu.width, hu.ren_of_bijOn hf hb⟩⟩

lemma of_eqOn (h : G.PD s) (he : F.EqOn G (pdDom s)) (hs : F.supp = s)
    (hd : F.dom = pdDom s) : F.PD s := by
  rw [← hd] at he
  have hd' : F.dom = G.dom := hd.trans h.dom.symm
  exact ⟨he.ex_congr h.ex (hs.trans h.supp.symm) hd', he.linear h.linear hd'.subset, hs, hd⟩

end PD
end OAI.NumberTheory.BSD.RADCOM.Pen
