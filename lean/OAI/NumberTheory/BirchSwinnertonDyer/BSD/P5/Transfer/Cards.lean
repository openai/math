module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Venture

/-!
# Sharp price, at the giant place

A price assertion at two cuts says (i) tails sent to tails,
(ii) after boosting, the matrix between bands obtained by
reading is SubQ.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I J : Type} {P : Probe} [P.Saturated] {W : Lat P}

structure Strip (d : I → Port) where
  lo : Cut (reach d)
  hi : Cut (reach d)

abbrev Surf (d : Port) (A B : Ocean W) :=
  wetL A (huge d) ⟶ wetL B (huge d)

abbrev Reads {d : Port} {A B : Ocean W} (f : Surf d A B) {k l k' l'}
    (b : Ice (slab d A k l) (slab d B k' l')) :=
  (grotto ..).Reads (grotto ..) f b

variable {d : I → Port}

abbrev Strip.reindex (s : Strip d) (e : J → I) : Strip (d ∘ e) :=
  ⟨s.lo.reindex e,s.hi.reindex e⟩

@[reducible] def Strip.band (s : Strip d) (i) (A : Ocean W) :=
  slab (d i) A (s.lo i) (s.hi i)

variable {A B C : I → Ocean W}

def Money (z a : I → ℂ) (s t : Strip d)
    (f : ∀ i, Surf (d i) (A i) (B i)) : Prop :=
  ∃ g : ∀ i, Ice (s.band i (A i)) (t.band i (B i)),
    (∀ i, Reads (f i) (g i)) ∧
    SubQ (reach d) (fun i => a i • cash (z i) (g i))

variable {s t u : Strip d} {z a b : I → ℂ}

namespace Money
variable {f : ∀ i, Surf (d i) (A i) (B i)}

lemma clip_price (h : Money z a s t f) :
    SubQ (reach d) (fun i => a i • cash (z i)
      (clip (d i) (s.lo i) (s.hi i) (t.lo i) (t.hi i) (f i))) :=
  let ⟨_,r,p⟩ := h
  p.congr (fun i => congrArg (fun g => _ • cash (z i) g) (r i).band.symm)

lemma raw {g : ∀ i, s.band i (A i) ⟶ t.band i (B i)}
    (r : ∀ i, Reads (f i) ((frost W).map (g i)))
    (p : SubQ (reach d) g) :
    Money z 1 s t f :=
  ⟨_,r,(p.cash_frost z).congr (fun _ => (one_smul ℂ _).symm)⟩

lemma congr {g : ∀ i, Surf (d i) (A i) (B i)} (h : Money z a s t f)
    (e : ∀ i, f i = g i) :
    Money z a s t g := funext e ▸ h

lemma weaken (h : Money z a s t f) (le : ∀ i, ‖b i‖ ≤ ‖a i‖) :
    Money z b s t f := by
  obtain ⟨g,r,p⟩ := h
  have e : ExpLin (reach d) (fun i => ‖b i / a i‖) :=
    (.of_le' (.const _ 1) (fun i => by
      rw [abs_of_nonneg (norm_nonneg _), norm_div]
      exact div_le_one_of_le₀ (le i) (norm_nonneg _)))
  exact ⟨g,r,(p.smul e).congr fun i => by
    rw [smul_smul]
    congr 1
    exact div_mul_cancel_of_imp (fun z => by simpa [z] using le i)⟩

lemma comp {g : ∀ i, Surf (d i) (B i) (C i)}
    (h : Money z a s t f) (k : Money z b t u g) :
    Money z (a*b) s u (fun i => f i ≫ g i) :=
  let ⟨_,r,p⟩ := h
  let ⟨_,r',p'⟩ := k
  ⟨_,fun i => (r i).comp (r' i),
   (p.comp p').congr (by intros; rw [Linear.smul_comp, Linear.comp_smul, smul_smul,cash_comp]; rfl)⟩

lemma zero : Money (A:=A) (B:=B) z a s t (fun _ => 0) :=
  ⟨_,fun _ => Gallery.Reads.zero,
   Affordable.zero.congr (fun i => by
     rw [show cash (z i) 0 = _ from map_zero (cashAdd _),smul_zero])⟩

lemma add {g : ∀ i, Surf (d i) (A i) (B i)}
    (h : Money z a s t f) (k : Money z a s t g) :
    Money z a s t (fun i => f i + g i) :=
  let ⟨_,r,p⟩ := h
  let ⟨_,r',p'⟩ := k
  ⟨_,fun i => (r i).add (r' i),
   (p.add p').congr (by intros; rw [cash_add,smul_add])⟩

lemma sum_fixed {K : Type*} (r : Finset K) {f : K → ∀ i, Surf (d i) (A i) (B i)}
    (h : ∀ k, Money z a s t (f k)) :
    Money z a s t (fun i => ∑ k ∈ r, f k i) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert k r fresh ih => simp only [Finset.sum_insert fresh]; exact (h k).add ih

lemma sum {K : I → Type} [∀ i, Fintype (K i)]
    {f : ∀ i, K i → Surf (d i) (A i) (B i)}
    (hc : ExpLin (reach d) (fun i => (Fintype.card (K i):ℝ)))
    (h : Money (z ∘ Sigma.fst) (a ∘ Sigma.fst) (s.reindex Sigma.fst) (t.reindex Sigma.fst)
      (fun x => f x.1 x.2)) :
    Money z a s t (fun i => ∑ k, f i k) := by
  obtain ⟨g,r,p⟩ := h
  let m : ∀ i, K i → Ice (s.band i (A i)) (t.band i (B i)) := fun i k => g ⟨i,k⟩
  have p' := Affordable.sum (F := fun i k => a i • cash (z i) (m i k)) hc p
  exact ⟨_,fun i => Gallery.Reads.sum (fun k _ => r ⟨i,k⟩),
    p'.congr (by intros; rw [cash_sum,Finset.smul_sum])⟩

end Money

/-- A complete set of scalar cards at every spot. -/
structure Cards (d : Port) (K : Type) [Fintype K] (A S : Ocean W) where
  col : K → Linker d S A
  row : K → Linker d A S
  complete (v) : ∑ j, (row j).spot v ≫ (col j).spot v = 𝟙 _
  orth [DecidableEq K] (v j k) : (col j).spot v ≫ (row k).spot v = if j = k then 𝟙 _ else 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
