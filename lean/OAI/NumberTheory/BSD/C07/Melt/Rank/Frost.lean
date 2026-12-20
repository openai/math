module

public import OAI.NumberTheory.BSD.Cat.IsoCut
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Cat.TensorRightComm
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Detector

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C : Stage} [C.Full]
variable {A X Y Z A' X' Z' : C.Obj}
variable {ι κ : Type*} [Fintype ι]

def frost (d : κ → ι → X ⟶ₒ Z) (p : ι → A ⟶ₒ X) : A.Cut :=
  ⨅ k, (row (d k) p).ker

def Frontier (d : κ → ι → X ⟶ₒ Z) (p : ι → A ⟶ₒ X) (U : A.Cut) (V : X.Cut) : Prop :=
  ∃ W, U ≤ frost d p ⊔ W ∧ ∀ i, (p i).map W ≤ V

def Glass (d : κ → ι → X ⟶ₒ Z) (p : ι → A ⟶ₒ X) (U : A.Cut) (V : X.Cut) : Prop :=
  ∃ q W, Ports p q ∧ U = frost d p ⊔ W ∧ (∀ i, (p i).map W ≤ V) ∧ ∀ i, (q i).map V ≤ W

variable {d : κ → ι → X ⟶ₒ Z} {p : ι → A ⟶ₒ X} {U : A.Cut} {V : X.Cut}
variable {d' : κ → ι → X' ⟶ₒ Z'} {p' : ι → A' ⟶ₒ X'} {U' : A'.Cut} {V' : X'.Cut}

lemma Glass.frontier (h : Glass d p U V) : Frontier d p U V :=
  let ⟨_, _, _, hu, hp, _⟩ := h
  ⟨_, hu.le, hp⟩

lemma frost_change (e : A' ≅ₒ A) (f : X' ≅ₒ X) (g : Z' ≅ₒ Z)
    (hp : ∀ i, f.hom ∘ₒ p' i = p i ∘ₒ e.hom)
    (hd : ∀ k i, g.hom ∘ₒ d' k i = d k i ∘ₒ f.hom) :
    e.hom.map (frost d' p') = frost d p := by
  refine (map_iInf e.cut _).trans (iInf_congr fun k => ?_)
  have hsq : Sq e.hom g.hom (row (d' k) p') (row (d k) p) := by
    constructor
    rw [post_row, pre_row]
    exact Finset.sum_congr rfl fun i _ => by beta_reduce; rw [hd, Hom.assoc, hp]
  exact hsq.w_ker

lemma Frontier.change (h : Frontier d p U V) (e : A' ≅ₒ A) (f : X' ≅ₒ X) (g : Z' ≅ₒ Z)
    (hU : e.hom.map U' ≤ U) (hV : V ≤ f.hom.map V')
    (hp : ∀ i, f.hom ∘ₒ p' i = p i ∘ₒ e.hom)
    (hd : ∀ k i, g.hom ∘ₒ d' k i = d k i ∘ₒ f.hom) :
    Frontier d' p' U' V' := by
  obtain ⟨W, hw, hwv⟩ := h
  refine ⟨e.symm.hom.map W, e.hom_map_le_map.mp ?_, fun i => f.hom_map_le_map.mp ?_⟩
  · rw [Hom.map_sup, frost_change e f g hp hd, Iso.hom_symm_map]
    exact hU.trans hw
  · rw [← Hom.comp_map, hp, Hom.comp_map, Iso.hom_symm_map]
    exact (hwv i).trans hV

lemma Glass.branch (h : Glass d p U V) (f : X' ≅ₒ X) (g : Z' ≅ₒ Z)
    (hV : f.hom.map V' = V)
    (hd : ∀ k i, g.hom ∘ₒ d' k i = d k i ∘ₒ f.hom) :
    Glass d' (fun i => f.symm.hom ∘ₒ p i) U V' := by
  obtain ⟨q, W, ports, hw, hwv, hvw⟩ := h
  refine ⟨_, W, ports.post f.symm, ?_, fun i => ?_, fun i => ?_⟩
  · have fro : frost d' (fun i => f.symm.hom ∘ₒ p i) = frost d p := by
      refine (Hom.id_map _).symm.trans (frost_change (.refl A) f g ?_ hd)
      intro i
      rw [← Hom.assoc]; simp
    rw [fro]
    exact hw
  · apply f.hom_map_le_map.mp
    rw [Hom.comp_map, Iso.hom_symm_map, hV]
    exact hwv i
  · rw [Hom.comp_map, Iso.symm_symm, hV]
    exact hvw i

lemma frost_tensor [C.Tensor] (g : A' ⟶ₒ X') :
    frost d p ⊗ₛ ⊤ ≤ frost (fun k i => d k i ⊗ₕ X'.id) (fun i => p i ⊗ₕ g) := by
  refine le_iInf fun k => ?_
  have bound : (row (d k) p).map (frost d p) ≤ ⊥ :=
    ((row (d k) p).gc _ _).mpr (iInf_le _ k)
  have eq : row (fun i => d k i ⊗ₕ X'.id) (fun i => p i ⊗ₕ g) = row (d k) p ⊗ₕ g := by
    rw [row, row, Hom.sum_tens]
    exact Finset.sum_congr rfl fun i _ => by rw [Hom.tens_comp_tens, Hom.id_comp]
  rw [eq]
  apply (((row (d k) p) ⊗ₕ g).gc _ ⊥).mp
  rw [Hom.map_tens, le_bot_iff.mp bound, Cut.bot_tens]

lemma Frontier.tensor [C.Tensor] (h : Frontier d p U V) (g : A' ⟶ₒ X') :
    Frontier (fun k i => d k i ⊗ₕ X'.id) (fun i => p i ⊗ₕ g) (U ⊗ₛ ⊤) (V ⊗ₛ ⊤) := by
  obtain ⟨W, hw, hwv⟩ := h
  refine ⟨W ⊗ₛ ⊤, (Cut.tens_mono hw le_rfl).trans ?_,
    fun i => Hom.map_tens_le_tens (hwv i) le_top⟩
  rw [Cut.sup_tens]
  exact sup_le_sup (frost_tensor g) le_rfl

/-! ## Steps and ranks -/

/-- Observable step: entries `d` factor through the step row `r`
with a detecting column `t`. -/
def Detects (d : κ → ι → X ⟶ₒ Z) (r : ι → X ⟶ₒ Y) : Prop :=
  ∃ t : κ → Y ⟶ₒ Z, JointMono t ∧ ∀ k i, t k ∘ₒ r i = d k i

omit [C.Full] in
lemma Detects.rows {r : ι → X ⟶ₒ Y} (h : Detects d r) (p : ι → A ⟶ₒ X) :
    ∃ t : κ → Y ⟶ₒ Z, JointMono t ∧ ∀ k, t k ∘ₒ row r p = row (d k) p := by
  obtain ⟨t,ht,hd⟩ := h
  refine ⟨t,ht,fun k => ?_⟩
  rw [post_row, funext (hd k)]

lemma Glass.rank (glass : Glass d p U V)
    {r : ι → X ⟶ₒ Y} (det : Detects d r) (epi : JointEpi r)
    {T : Y.Cut} (s : ι → V.sub ⟶ₒ T.sub) (hs : JointEpi s)
    (comm : ∀ i, r i ∘ₒ V.incl = T.incl ∘ₒ s i) :
    A.vol - len U = Y.vol - len T := by
  obtain ⟨_, _, ports, rfl, hp, hq⟩ := glass
  obtain ⟨_, col, test⟩ := det.rows p
  exact one ports epi hp hq s hs comm col _ test

lemma Frontier.carry_step (h : Frontier d p U V)
    {r : ι → X ⟶ₒ Y} (det : Detects d r)
    {T : Y.Cut} (hr : ∀ i, (r i).map V ≤ T) :
    (row r p).map U ≤ T := by
  obtain ⟨_, h, hp⟩ := h
  obtain ⟨_, col, test⟩ := det.rows p
  refine ((row r p).map_mono h).trans ?_
  rw [Hom.map_sup]
  refine sup_le (le_trans (b := ⊥) ?_ bot_le) (carry hp hr)
  apply ((row r p).gc _ _).mpr
  refine kill_test col fun k => ?_
  rw [test]
  exact iInf_le _ k

section Pair

variable {Y₁ Y₂ Z₁ Z₂ : C.Obj}

private lemma frontier2
    {p : ι × ι → A ⟶ₒ X}
    (h : ∀ j, Frontier d (fun i => p (i,j)) U V)
    {r : ι → X ⟶ₒ Y₁} (det : Detects d r) {s : ι → Y₁ ⟶ₒ Y}
    {T : Y₁.Cut} {W : Y.Cut}
    (hr : ∀ i, (r i).map V ≤ T) (hs : ∀ j, (s j).map T ≤ W) :
    (row (fun ij => s ij.2 ∘ₒ r ij.1) p).map U ≤ W := by
  have eq : row (fun ij => s ij.2 ∘ₒ r ij.1) p =
      row s (fun j => row r (fun i => p (i,j))) := by
    unfold row
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      (Hom.comp_sum (s j) (fun i => r i ∘ₒ p (i,j)) _).symm
  rw [eq]
  exact carry (fun j => (h j).carry_step det hr) hs

/-- Two-trial criterion for the rank lower bound. -/
def Duo (d₁ : κ → ι → X ⟶ₒ Z₁) (d₂ : κ → ι → X ⟶ₒ Z₂) (U : A.Cut) (V : X.Cut) : Prop :=
  ∃ (p : ι × ι → A ⟶ₒ X), ∃ q U₁ U₂, Ports p q ∧ U ≤ U₁ ⊔ U₂ ∧
    (∀ j, Frontier d₁ (fun i => p (i,j)) U₁ V) ∧
    (∀ i, Frontier d₂ (fun j => p (i,j)) U₂ V)

variable {d₁ : κ → ι → X ⟶ₒ Z₁} {d₂ : κ → ι → X ⟶ₒ Z₂}

lemma Duo.rank (duo : Duo d₁ d₂ U V)
    {r₁ : ι → X ⟶ₒ Y₁} {r₂ : ι → X ⟶ₒ Y₂}
    {s₂ : ι → Y₁ ⟶ₒ Y} {s₁ : ι → Y₂ ⟶ₒ Y}
    {T₁ : Y₁.Cut} {T₂ : Y₂.Cut} {W : Y.Cut}
    (det₁ : Detects d₁ r₁) (det₂ : Detects d₂ r₂)
    (epi₁ : JointEpi r₁) (epi₂ : JointEpi s₂)
    (hr₁ : ∀ i, (r₁ i).map V ≤ T₁) (hs₂ : ∀ j, (s₂ j).map T₁ ≤ W)
    (hr₂ : ∀ j, (r₂ j).map V ≤ T₂) (hs₁ : ∀ i, (s₁ i).map T₂ ≤ W)
    (comm : ∀ i j, s₂ j ∘ₒ r₁ i = s₁ i ∘ₒ r₂ j) :
    Y.vol - len W ≤ A.vol - len U := by
  obtain ⟨p,_,_,_,ports,h,h₁,h₂⟩ := duo
  have eq : row (fun ij => s₂ ij.2 ∘ₒ r₁ ij.1) p =
      row (fun ji : ι × ι => s₁ ji.2 ∘ₒ r₂ ji.1) (fun ji => p (ji.2,ji.1)) := by
    unfold row
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [comm]
  apply lower ports (epi₂.comp epi₁)
  refine (Hom.map_mono _ h).trans ?_
  rw [Hom.map_sup]
  refine sup_le (frontier2 (p := p) h₁ det₁ hr₁ hs₂) ?_
  rw [eq]
  exact frontier2 (p := fun ji => p (ji.2,ji.1)) h₂ det₂ hr₂ hs₁

variable [C.Tensor]

omit [C.Full] [Fintype ι] in
lemma Ports.tensor {q : ι → X ⟶ₒ A} {q' : ι → X' ⟶ₒ A'}
    (hp : Ports p q) (hp' : Ports p' q') :
    Ports (fun ij : ι × ι => p ij.1 ⊗ₕ p' ij.2) (fun ij => q ij.1 ⊗ₕ q' ij.2) where
  diag ij := by rw [Hom.tens_comp_tens, hp.diag, hp'.diag, id_tens_id]
  off := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    rw [Hom.tens_comp_tens]
    change (p i ∘ₒ q k) ⊗ₕ (p' j ∘ₒ q' l) = _
    by_cases e : i = k
    · subst k
      rw [hp'.off, Hom.tens_zero]
      rintro rfl; exact h rfl
    rw [hp.off e, Hom.zero_tens]

variable {F₁ F₂ L₁ L₂ B₁ B₂ : C.Obj}

def joint (U₁ : (Y ⊗ₒ F₁).Cut) (U₂ : (Y ⊗ₒ F₂).Cut) : ((Y ⊗ₒ F₁) ⊗ₒ F₂).Cut :=
  U₁ ⊗ₛ ⊤ ⊔ (rightComm Y F₂ F₁).hom.map (U₂ ⊗ₛ ⊤)

/-- From frontiers on trial branches to the joint criterion, given
split isomorphisms on each side. -/
lemma duo_pair
    {f₁ : κ → ι → Y ⊗ₒ L₁ ⟶ₒ B₁} {f₂ : κ → ι → Y ⊗ₒ L₂ ⟶ₒ B₂}
    {p₁ : ι → F₁ ⟶ₒ L₁} {p₂ : ι → F₂ ⟶ₒ L₂}
    {q₁ : ι → L₁ ⟶ₒ F₁} {q₂ : ι → L₂ ⟶ₒ F₂}
    (hp₁ : Ports p₁ q₁) (hp₂ : Ports p₂ q₂)
    {U₁ : (Y ⊗ₒ F₁).Cut} {U₂ : (Y ⊗ₒ F₂).Cut}
    {V₁ : (Y ⊗ₒ L₁).Cut} {V₂ : (Y ⊗ₒ L₂).Cut}
    (h₁ : Frontier f₁ (fun i => Y.id ⊗ₕ p₁ i) U₁ V₁)
    (h₂ : Frontier f₂ (fun j => Y.id ⊗ₕ p₂ j) U₂ V₂)
    (e₁ : X ≅ₒ (Y ⊗ₒ L₁) ⊗ₒ L₂) (e₂ : X ≅ₒ (Y ⊗ₒ L₂) ⊗ₒ L₁)
    (e : e₁.trans (rightComm Y L₁ L₂) = e₂)
    (g₁ : Z₁ ≅ₒ B₁ ⊗ₒ L₂) (g₂ : Z₂ ≅ₒ B₂ ⊗ₒ L₁)
    (hv₁ : V₁ ⊗ₛ ⊤ ≤ e₁.hom.map V)
    (hv₂ : V₂ ⊗ₛ ⊤ ≤ e₂.hom.map V)
    (hd₁ : ∀ k i, g₁.hom ∘ₒ d₁ k i = f₁ k i ⊗ₕ L₂.id ∘ₒ e₁.hom)
    (hd₂ : ∀ k j, g₂.hom ∘ₒ d₂ k j = f₂ k j ⊗ₕ L₁.id ∘ₒ e₂.hom) :
    Duo d₁ d₂ (joint U₁ U₂) V := by
  have left : Ports (fun i => Y.id ⊗ₕ p₁ i) (fun i => Y.id ⊗ₕ q₁ i) := hp₁.map Y.tensLeft
  unfold joint
  refine ⟨_,_,_,_, (left.tensor hp₂).post e₁.symm, le_rfl, fun j => ?_, fun i => ?_⟩
  · refine (h₁.tensor (p₂ j)).change (.refl _) e₁ g₁ (Hom.id_map _).le hv₁ ?_ hd₁
    intro i
    rw [← Hom.assoc]; simp
  · refine (h₂.tensor (p₁ i)).change (rightComm ..) e₂ g₂ ?_ hv₂ ?_ hd₂
    · rw [← Hom.comp_map, rightComm_rightComm, Hom.id_map]
    · intro j
      rw [← e]
      change ((rightComm ..).hom ∘ₒ e₁.hom) ∘ₒ e₁.symm.hom ∘ₒ
        (Y.id ⊗ₕ p₁ i) ⊗ₕ p₂ j = _
      rw [Hom.assoc, ← Hom.assoc e₁.hom]
      simpa using rightComm_nat Y.id (p₁ i) (p₂ j)

end Pair

end OAI.NumberTheory.BSD.C07.Rank
