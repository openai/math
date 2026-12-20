module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Illuminate
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Chain

/-! Compose chaining with Arch support. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Real Polar Coh Sheet

variable {W : Coh} [W.Zonal] {G : Type} [AddCommGroup G] {D d : ℕ} {σ : Type}

def price (J w t : ℝ) : ℝ := J*t*log (2*w/t)

/-- `Shines` blocks for a lens, at additive source price. -/
structure Lens.Panel (L : Lens W G d) (J w : ℝ) (Z : σ → Zone none)
    (c : σ → Chart G D) : Prop where
  reg : W.Register L.L
  blocks : ∃ (ι : Type) (_ : Fintype ι) (B : Blocks W Z L.L ι)
    (P : (Fin d → G) → ι → Prop),
    (∀ j g h, P g j → P h j → ∀ i,
      dist ((c (B.parent j)).val (g i)) ((c (B.parent j)).val (h i)) ≤ J / √w) ∧
    ∀ g (t : Fin d → ℝ), (∀ i, t i ∈ Set.Ioc 0 0.1) →
      Nonempty (Source L.L B.op (P g) (L.rect g t) (∑ i, price J w (t i)))

lemma Lens.Panel.illuminates [BackAPI] [Affordable.API] [Fintype G]
    {L : Lens W G d} {J w : ℝ} {Z : σ → Zone none} {p : Polar W G D σ}
    (h : L.Panel J w Z p.c) (hs : L.Stacks D w)
    (hp : p.P.For Z) (hJ : 1 ≤ J) (hw : 1 ≤ w) :
    L.Illuminates J w p where
  stacksGrid := hs
  envelop {q A b S x} hx := by
    obtain ⟨ι,_,B,P,hd,src⟩ := h.blocks
    choose y test cap mean dom using fun j => hx.dominate hJ hw (B.parent j) _ (hd j)
    obtain ⟨F,hF,hm,rule⟩ := hp.support B h.reg ⟨hx.reg,test⟩ cap mean
    refine ⟨F,hF,hm, ?_⟩
    intro a ha g hg t ht hsum s
    obtain ⟨k⟩ := src g t fun i =>
      ⟨ht i, (Finset.single_le_sum (fun j _ => (ht j).le) (Finset.mem_univ i)).trans
        (hsum.trans ha.2)⟩
    have hf := k.affordable.weaken
      (sum_loss (zero_le_one.trans hJ) (by exact_mod_cast hx.dpos) hw
        ⟨ha.1,ha.2.trans (by norm_num)⟩ t ht hsum)
    rw [← k.image]
    constructor
    · exact rule (hx.good g) hf k.typed (fun j =>
        (em (P g j)).imp (dom j g hg) (k.vanishes j)) s
    · intro hs low
      have h' := @Affordable.map W inferInstance inferInstance _ _ _ _ _ hf h.reg.bundle k.typed
      rw [Arr.map_full (W.Harr_on k.typed).src] at h'
      exact (@Affordable.mul W inferInstance inferInstance _ _ _ _ _ _
        (hp.affordable (hx.good g) s hs) h').weaken (by linarith)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
