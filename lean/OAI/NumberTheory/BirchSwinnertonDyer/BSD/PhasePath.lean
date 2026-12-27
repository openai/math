module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Cove.Control.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortSail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Word
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Depth

open P4 _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {I : Type} {u v g : I → ℝ}

lemma CruiseG.chain {n : I → ℕ} {a b : ∀ i, Fin (n i) → ℝ} {l : ∀ i, Fin (n i) → Label}
    (hg : ∀ i, 1 ≤ g i)
    (h : CruiseG (fun p : Σ i, Fin (n i) => v p.1) (fun p => a p.1 p.2)
      (fun p => b p.1 p.2) (fun p => g p.1) (fun p => l p.1 p.2))
    (hpref : ExpLin (fun p : Σ i, Fin (n i) => v p.1)
      (fun p => Real.exp (-(∑ j ∈ Finset.univ.filter (· < p.2), a p.1 j)))) :
    CruiseG v (fun i => ∑ j, a i j) (fun i => ∑ j, b i j) g
      (fun i => Label.chain (l i)) := by
  constructor
  · intro i
    rw [Label.chain_a]
    exact Finset.sum_congr rfl fun j _ => h.a ⟨i,j⟩
  · intro i
    rw [Label.chain_b]
    exact Finset.sum_congr rfl fun j _ => h.b ⟨i,j⟩
  · exact hg
  obtain ⟨c,hc,hK⟩ := (hpref.mul h.budget).bound
  refine ((((Lin.const _ 1).add (Lin.refl v).abs).const_mul c).exp).of_le' fun i => ?_
  have hp := zero_lt_one.trans_le (hg i)
  rw [abs_of_pos (div_pos (Label.pos _) hp), div_le_iff₀ hp]
  simp only [Label.chain]
  split
  · refine Finset.sup'_le _ _ fun k _ => ?_
    simp only [show ∀ j, (l i j).a = a i j from fun j => h.a ⟨i,j⟩]
    rw [← div_le_iff₀ hp, mul_div_assoc]
    exact (le_abs_self _).trans (hK ⟨i,k⟩)
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (hg i)

lemma CruiseG.release {a b r : I → ℝ} {l}
    (hr : ExpLin v r) (hr' : ∀ i, 1 ≤ r i) (hg : ∀ i, 1 ≤ g i)
    (h : CruiseG v a b (fun i => g i * r i) l) : CruiseG v a b g l :=
  ⟨h.a, h.b, hg, (h.budget.mul hr).congr fun i =>
    by rw [← div_div, div_mul_cancel₀ _ (zero_lt_one.trans_le (hr' i)).ne']⟩

lemma sum_wavePrice {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ k, a k ≤ b k)
    {η g : ℝ} (he : 0 ≤ η) (hg : 1 ≤ g) (z : ℂ) :
    ∑ k, wavePrice (a k) (b k) η (g * (n+1)) z ≤
      wavePrice (∑ k, a k) (∑ k, b k) η g z := by
  let c := η / (n+1)
  have eq (s : Finset (Fin n)) :
      ∑ k ∈ s, wavePrice (a k) (b k) η (g * (n+1)) z =
      wavePrice (∑ k ∈ s, a k) (∑ k ∈ s, b k) (∑ _k ∈ s, c) g z := by
    induction s using Finset.induction_on with
    | empty => simp [wavePrice, typeShift]
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk, ih]
      rw [wavePrice_add (hab k) (Finset.sum_le_sum fun k _ => hab k)]
      unfold wavePrice c; rw [← div_div]; ring
  rw [eq]
  refine wavePrice_mono (Finset.sum_le_sum fun k _ => hab k) le_rfl le_rfl ?_ (by linarith) _
  simp [c]; field_simp; linarith

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [Linear ℂ C] [CostLinear ℝ C] [CostLinear ℂ C]
  {η : ℝ}

lemma Wavelet.chain {n : I → ℕ} {X : ∀ i, Fin (n i+1) → EntCat C}
    (F : ∀ i k, X i (src k) ⟶ X i (tgt k))
    (a b : ∀ i, Fin (n i) → ℝ)
    (hη : 0 ≤ η) (he : ExpLin v u)
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).seq.toShape))
    (hpref : ExpLin (fun p : Σ i, Fin (n i) => v p.1)
      (fun p => Real.exp (-(∑ j ∈ Finset.univ.filter (· < p.2), a p.1 j))))
    (h : Wavelet (fun p : Σ i, Fin (n i) => u p.1) (fun p => v p.1)
      (fun p => a p.1 p.2) (fun p => b p.1 p.2) η (fun p => (F p.1 p.2).mat)) :
    Wavelet u v (fun i => ∑ k, a i k) (fun i => ∑ k, b i k)
      η (fun i => (BSD.chain (F i)).mat) := by
  constructor
  · simp only [MatSystem.mat_chain]
    exact DRuns.chain (X := fun i k => (X i k).seq) (F := fun i k => (F i k).mat)
      (a := a) (b := b) hn hX hpref h.ticks
  intro J t w g z s
  let r (j : J) : ℝ := n (t j) + 1
  have hr : Poly (u ∘ t) r := (hn.comp t).add (.const _ 1)
  have hr' (j) : 1 ≤ r j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have s' : WaveView (u ∘ t) (v ∘ t) w (fun j => g j * r j) z :=
    { s with
      gain := s.gain.mul (hr.moderate.mono s.size)
      one := fun j => one_le_mul_of_one_le_of_one_le (s.one j) (hr' j) }
  let π (p : Σ j, Fin (n (t j))) : Σ i, Fin (n i) := ⟨t p.1, p.2⟩
  obtain ⟨l, hl, hf⟩ := h.view π (s'.reindex Sigma.fst)
  refine ⟨_, (hl.chain (a := fun j => a (t j)) (b := fun j => b (t j))
    (l := fun j k => l ⟨j,k⟩) s'.one (hpref.comp π)).release
    (hr.expLin_ell.mono (he.ell.comp t)) hr' s.one, ?_⟩
  have H := hf.chain (X := fun j k => (X (t j) k).seq)
    (F := fun j k => (F (t j) k).mat.center (z j) 1)
    (l := fun j k => l ⟨j,k⟩)
    (r := fun j k => RunTag.amt (a (t j) k) (b (t j) k))
    (w := fun j k => wavePrice (a (t j) k) (b (t j) k) η (g j * r j) (z j))
    ((hn.comp t).mono s.size) ((hX.comp t).mono s.size)
  simp only [← RunTag.sum] at H
  refine (H.of_le fun j => sum_wavePrice (fun k => h.ticks.ab ⟨t j,k⟩) hη (s.one j) (z j)).congr fun j => ?_
  rw [← EntCat.center_map_mat, map_chain,MatSystem.mat_chain]
  rfl

variable {α : I → Type*} {E : ∀ i, α i → α i → Type*}
    {x y : ∀ i, α i}

lemma Wavelet.word
    (hη : 0 ≤ η) (he : ExpLin v u)
    (F : ∀ i, Word.Val (E i) (EntCat C))
    (low high : ∀ i {a b}, E i a b → ℝ)
    (p : ∀ i, Word (E i) (x i) (y i))
    (hl : Poly u fun i => (p i).length)
    {cost : I → ℝ} (hc : Lin v cost)
    (hneg : ∀ i, (p i).weight (fun e => max (-low i e) 0) ≤ cost i)
    (hunit : Ticks u v (fun _ => 0) (fun _ => 0)
      (fun i => ((F i).unit (x i)).mat))
    (hs : ∀ {J : Type} (t : J → I) {a b : ∀ j, α (t j)}
      (e : ∀ j, E (t j) (a j) (b j)), (∀ j, (p (t j)).Uses (e j)) →
      Wavelet (fun j => u (t j)) (fun j => v (t j))
        (fun j => low _ (e j)) (fun j => high _ (e j)) η
        (fun j => ((F _).step (e j)).mat)) :
    Wavelet u v (fun i => (p i).weight (low i)) (fun i => (p i).weight (high i)) η
      (fun i => ((p i).eval (F i)).mat) := by
  induction x,y,p using Word.family_chain with
  | chains n x f =>
    simp only [Word.length_ofChain,Word.weight_ofChain] at hl hneg
    simp only [Word.weight_ofChain, Word.eval_ofChain, MatSystem.mat_comp]
    apply Wavelet.pre hunit
    refine Wavelet.chain (X := fun i j => (F i).X (x i j)) (fun i k => (F i).step (f i k))
      (fun i k => low i (f i k)) (fun i k => high i (f i k))
      hη he hl hunit.source ?_
      (hs Sigma.fst (fun p : Σ i, Fin (n i) => f p.1 p.2) fun p => Word.ofChain_uses _ _)
    refine (hc.exp.comp Sigma.fst).of_le' fun p => ?_
    rw [Real.abs_exp, Real.exp_le_exp, ← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum (fun _ _ => le_max_left _ (0:ℝ))).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => le_max_right ..)).trans (hneg p.1))

variable {d D : I → ℝ}

lemma Wavelet.sign {X Y : I → (EntCat C)} {F : ∀ i, X i ⟶ Y i}
    (h : Wavelet u v d D η (fun i => (F i).mat)) (s : I → Bool) :
    Wavelet u v d D η (fun i => (Expr.sign (s i) (F i)).mat) := by
  apply Wavelet.glue (fun i => s i)
  · exact (h.reindex Subtype.val).congr fun i => by rw [i.property]; rfl
  · exact (h.neg.reindex Subtype.val).congr fun i => by
      rw [Bool.eq_false_iff.mpr i.property]; rfl

lemma Wavelet.multiset_sum
    {A : I → Type*} (p : ∀ i, Multiset (A i)) {X Y : I → (EntCat C)}
    (F : ∀ i, A i → (X i ⟶ Y i))
    (hX : Format u (fun i => (X i).seq.toShape))
    (hY : Format u (fun i => (Y i).seq.toShape))
    (hd : Poly u d) (hD : Poly u D) (hdD : ∀ i, d i ≤ D i)
    (hc : Moderate u fun i => (p i).card)
    (h : ∀ {J : Type} (t : J → I) (s : ∀ j, A (t j)),
      (∀ j, s j ∈ p (t j)) →
      Wavelet (fun j => u (t j)) (fun j => v (t j)) (fun j => d (t j)) (fun j => D (t j)) η
        (fun j => (F (t j) (s j)).mat)) :
    Wavelet u v d D η (fun i => ((p i).map (F i)).sum.mat) := by
  simp only [msum_fin, MatSystem.mat_sum]
  refine Wavelet.sum hX hY hd hD hdD ?_ ?_
  · simpa only [Nat.card_fin, Multiset.length_toList]
  · exact h Sigma.fst
      (fun j : Σ i, Fin (p i).toList.length => (p j.1).toList.get j.2)
      (fun _ => Multiset.mem_toList.mp (List.get_mem ..))

lemma Wavelet.expr
    (hη : 0 ≤ η) (he : ExpLin v u)
    (F : ∀ i, Word.Val (E i) (EntCat C))
    (low high : ∀ i {a b}, E i a b → ℝ)
    (p : ∀ i, Expr (E i) (x i) (y i))
    {l : I → ℕ} (hl : Poly u fun i => l i)
    {cost : I → ℝ} (hc : Lin v cost)
    (hd : Poly u d) (hD : Poly u D) (hdD : ∀ i, d i ≤ D i)
    (hp : ∀ i, (p i).Bounds (low i) (high i) (l i) (cost i) (d i) (D i))
    (hunit : Ticks u v (fun _ => 0) (fun _ => 0)
      (fun i => ((F i).unit (x i)).mat))
    (hy : Format u (fun i => ((F i).X (y i)).seq.toShape))
    (hs : ∀ {J : Type} (t : J → I) {a b : ∀ j, α (t j)}
      (e : ∀ j, E (t j) (a j) (b j)), (∀ j, (p (t j)).Uses (e j)) →
      Wavelet (fun j => u (t j)) (fun j => v (t j))
        (fun j => low _ (e j)) (fun j => high _ (e j)) η
        (fun j => ((F _).step (e j)).mat)) :
    Wavelet u v d D η (fun i => ((p i).eval (F i)).mat) := by
  refine Wavelet.multiset_sum p (fun i z => Expr.sign z.1 (z.2.eval (F i)))
    hunit.source hy hd hD hdD (count_moderate hl fun i => (hp i).card) ?_
  intro J t z hz
  have hw (j) := (hp (t j)).all _ (hz j)
  apply Wavelet.sign
  refine (Wavelet.word hη (he.comp t) (fun j => F (t j)) (fun j => low (t j)) (fun j => high (t j))
    (fun j => (z j).2) ?_ (hc.comp t) (fun j => (hw j).neg)
    (hunit.reindex t) ?_).widen (hd.comp t) (hD.comp t) (fun j => (hw j).lo) (fun j => (hw j).hi)
  · exact (hl.comp t).of_le' fun j => by rw [Nat.abs_cast]; exact_mod_cast (hw j).length
  · exact fun s _ _ e he => hs (fun k => t (s k)) e fun k => ⟨_, hz _, he k⟩

end BSD.Depth

namespace BSD.P4.Pond

open Slice P3.Stars OpenPort
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {P : Probe} [P.Saturated] {I ι : Type} [DecidableEq ι]
    {p : I → Aster ι Unit → Prop} {N : I → Type}
    {W : ∀ i, N i → Window}
    {u v : I → ℝ} {a b : ∀ i, Test (p i)}

lemma Route.wavelet
    {d D : I → ℝ} {g : ∀ i, Expr (Step (p i) (W i)) (a i) (b i)}
    (r : Route u v d D g)
    (X : ∀ i, Pond (p i) (W i) (PMCat (Ban ℝ P)))
    {η : ℝ} (hη : 0 ≤ η) (he : ExpLin v u)
    (h : ∀ {J : Type} (t : J → I) {a b : ∀ j, Test (p (t j))}
      (e : ∀ j, Step (p (t j)) (W (t j)) (a j) (b j)),
      Test.Control (u ∘ t) (v ∘ t) a → Test.Control (u ∘ t) (v ∘ t) b →
      (∀ j, (e j).Simple) →
      Wavelet (u ∘ t) (v ∘ t) (fun j => (e j).lo) (fun j => (e j).upper)
        η (fun j => ((beam P).map ((X (t j)).step (e j))).mat)) :
    Wavelet u v d D η (fun i => ((beam P).map ((g i).eval (X i).val)).mat) := by
  have fmt {a} (ha : Test.Control u v a) :
      Format u (fun i => ((beam P).obj ((X i).obj (a i))).seq.toShape) :=
    (h id (fun _ => .arr le_rfl) ha ha (fun _ => Step.simple_arr _)).ticks.source
  obtain ⟨_,_,hl,hc,hg⟩ := r.bounds
  simp only [Expr.map_eval]
  refine Wavelet.expr hη he (fun i => (X i).val.map (beam P)) (fun _ => Step.lo) (fun _ => Step.upper)
    g hl hc r.low r.high r.le hg ?_ (fmt r.target) ?_
  · refine (DRuns.id (fmt r.source)).congr fun i => ?_
    exact congrArg MatSystem.Hom.mat ((beam P).map_id _).symm
  · intro J t x y e hx
    obtain ⟨hx,hy,hs⟩ := r.edge _ t e hx
    exact h t e hx hy hs

end BSD.P4.Pond

end OAI.NumberTheory.BirchSwinnertonDyer
