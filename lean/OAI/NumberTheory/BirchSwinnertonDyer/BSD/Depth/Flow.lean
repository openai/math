module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Uniform mixed estimates with polynomial labels

Useful when defining the extension of the corrected residue map:
only need qualitative budgets; strictness follows at the end by
looking at output depth 0.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

variable {I J : Type} {u v : I → ℝ} {l : I → Label}


lemma RRegular.upper {e : I → J} {u : J → ℝ}
    (h : RRegular (fun i => u (e i)) l) :
    ∃ m, RRegular u m ∧ ∀ i, l i ≤ m (e i) := by
  obtain ⟨p,hp⟩ := (h.exp_neg_a.max h.exp_b).max h.poly_K
  let g := fun j => 1 + p |u j|
  have hg : Poly u g := Poly.add (.const ..) ((Poly.refl _).abs.growth p)
  have hg1 (j) : 1 ≤ g j := le_add_of_nonneg_right (p.nonneg _)
  have hg0 (j) := zero_lt_one.trans_le (hg1 j)
  have log : Poly u (fun j => Real.log (g j)) := hg.of_le' fun j => by
    rw [abs_of_nonneg (Real.log_nonneg (hg1 j))]
    exact Real.log_le_self (hg0 j).le
  refine ⟨fun j => ⟨-Real.log (g j),Real.log (g j),g j,
    neg_le_self (Real.log_nonneg (hg1 j)),hg0 j⟩, ?_, ?_⟩
  · exact ⟨⟨log.neg,log,log⟩,
      hg.congr fun j => by simp [Real.exp_log (hg0 j)],
      hg.congr fun j => by simp [Real.exp_log (hg0 j)],hg⟩
  intro i
  have hi := (le_abs_self _).trans ((hp i).trans
    (show _ ≤ g (e i) from le_add_of_nonneg_left zero_le_one))
  rw [max_le_iff, max_le_iff, ← Real.le_log_iff_exp_le (hg0 _),
      ← Real.le_log_iff_exp_le (hg0 _)] at hi
  exact ⟨neg_le.mp hi.1.1,hi.1.2,hi.2⟩

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℝ C] [CostLinear ℝ C]

lemma MixedWt.sum {X Y : I → DSeq C} {w : I → ℝ}
    (hX : Format u fun i => (X i).toShape) (hY : Format u fun i => (Y i).toShape)
    (hl : Regular u l)
    {A : I → Type} [∀ i, Fintype (A i)]
    {f : ∀ i, A i → Mat (X i) (Y i)} (hc : Moderate u fun i => Nat.card (A i))
    (h : MixedWt (fun p : Σ i, A i => u p.1) (fun p => l p.1) (fun p => w p.1)
      (fun p => f p.1 p.2)) :
    MixedWt u l w (fun i => ∑ j, f i j) := by
  apply iff.mpr
  intro P
  obtain ⟨Q,hQ⟩ := iff.mp h P
  refine ⟨Q,?_⟩
  simp only [change,Mat.rescale_sum]
  exact DWt.sum hX hY hl hc hQ

def Flow (X Y : I → MixedCat C) (u : I → ℝ)
    (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ l, RRegular u l ∧ MixedWt u l 0 (fun i => (f i).mat)

namespace Flow

variable {X Y Z : I → MixedCat C} {f g : ∀ i, X i ⟶ Y i}

section
omit [Linear ℝ C] [CostLinear ℝ C]

lemma congr (h : Flow X Y u f) (e : ∀ i, f i = g i) : Flow X Y u g :=
  funext e ▸ h

lemma source (h : Flow X Y u f) : Format u (fun i => (X i).seq.toShape) :=
  let ⟨_,_,h⟩ := h; h.source

lemma target (h : Flow X Y u f) : Format u (fun i => (Y i).seq.toShape) :=
  let ⟨_,_,h⟩ := h; h.target

end

lemma mono (h : Flow X Y u f) (hv : Poly v u) : Flow X Y v f :=
  let ⟨_,hl,h⟩ := h; ⟨_,hl.mono hv,h.mono hv⟩

lemma reindex (h : Flow X Y u f) (e : J → I) :
    Flow (fun j => X (e j)) (fun j => Y (e j)) (fun j => u (e j))
      (fun j => f (e j)) :=
  let ⟨_,hl,h⟩ := h; ⟨_,hl.reindex e,h.reindex e⟩

lemma id (hX : Format u fun i => (X i).seq.toShape) :
    Flow X X u (fun _ => 𝟙 _) :=
  ⟨_,.const ..,MixedWt.id hX⟩

lemma zero (hX : Format u fun i => (X i).seq.toShape)
    (hY : Format u fun i => (Y i).seq.toShape) :
    Flow X Y u (fun _ => 0) :=
  ⟨_,.const _ Label.basic,MixedWt.zero hX hY (.const ..)⟩

lemma add (h : Flow X Y u f) (k : Flow X Y u g) :
    Flow X Y u (fun i => f i + g i) :=
  let ⟨_,hl,h⟩ := h; let ⟨_,hm,k⟩ := k
  let q := hl.sup hm
  ⟨_,q,(h.weaken q.toRegular (fun _ => le_sup_left)).add
    (k.weaken q.toRegular (fun _ => le_sup_right))⟩

lemma neg (h : Flow X Y u f) : Flow X Y u (fun i => -f i) :=
  let ⟨_,hl,h⟩ := h; ⟨_,hl,h.neg⟩

lemma sub (h : Flow X Y u f) (k : Flow X Y u g) :
    Flow X Y u (fun i => f i - g i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp {g : ∀ i, Y i ⟶ Z i}
    (h : Flow X Y u f) (k : Flow Y Z u g) :
    Flow X Z u (fun i => f i ≫ g i) :=
  let ⟨_,hl,h⟩ := h; let ⟨_,hm,k⟩ := k
  ⟨_,hl.mul hm,by simpa using! h.comp k⟩

lemma sum (hX : Format u fun i => (X i).seq.toShape)
    (hY : Format u fun i => (Y i).seq.toShape)
    {A : I → Type} [∀ i, Fintype (A i)]
    {f : ∀ i, A i → (X i ⟶ Y i)} (hc : Moderate u fun i => Nat.card (A i))
    (h : Flow (fun p : Σ i, A i => X p.1) (fun p => Y p.1)
      (fun p => u p.1) (fun p => f p.1 p.2)) :
    Flow X Y u (fun i => ∑ j, f i j) := by
  obtain ⟨l,hl,h⟩ := h
  obtain ⟨m,hm,hle⟩ := hl.upper (e := Sigma.fst) (u := u)
  refine ⟨_,hm,?_⟩
  simp
  exact MixedWt.sum hX hY hm.toRegular hc (h.weaken (hm.reindex _).toRegular hle)

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma strict (h : Flow X Y u f) (a : ℝ)
    (hx : ∀ i, (X i).seq.toShape.Nonneg) (hy : ∀ i y, (Y i).seq.d y = 0) :
    ∃ l, (∀ i, (l i).a = a) ∧ (∀ i, (l i).b = a) ∧
      Poly u (fun i => (l i).K) ∧ PWt u l 0 (fun i => (f i).mat) := by
  obtain ⟨l,hl,h⟩ := h
  refine ⟨fun i => ⟨a,a,(l i).K,le_rfl,(l i).pos⟩,fun _ => rfl,fun _ => rfl,
    hl.poly_K,h.source,h.target,⟨.const ..,.const ..,hl.logK⟩,?_⟩
  simpa [Label.phi,Label.s,Entry.dy,hy] using (h.toPWt hx).entries

end Flow
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
