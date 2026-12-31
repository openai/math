module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignQuant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignProxy

/-!
# Raw-symbol quantization calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.QuantCalc

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open scoped RealArith

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b : Budget} {m l g : ℝ} {full : Bool}

/-! ## Elementary rules -/

section

variable {a d : Hy (MSym n I J)} {A D : Hy (FOp n I J)}

private lemma raw (ha : Quant b m g a A full) (h : HighBd b (m-g) (a-d)) :
    Quant b m g d A full :=
  ⟨ha.nonneg, fun e he =>
    let ⟨_, hc, hi, ho⟩ := ha.approx e he
    ⟨_, hc, hi.diff_trans h, ho⟩⟩

private lemma pert (ha : Quant b m g a A full)
    (h : ∀ e, (full = true ∨ m - g ≤ e) → OrdOp b e (D-A)) :
    Quant b m g a D full :=
  ⟨ha.nonneg, fun e he =>
    let ⟨_, hc, hi, ho⟩ := ha.approx e he
    ⟨_, hc, hi, (h e he).sub_trans ho⟩⟩

private lemma high (ha : Quant b m g a A full) : HighBd b m a := by
  obtain ⟨_, hc, hi, _⟩ := ha.approx _ (.inr le_rfl)
  simpa only [sub_sub_cancel] using hc.high.sub (hi.mono_order (sub_le_self _ ha.nonneg))

variable [QTAPI]

private lemma ord (ha : Quant b m g a A full) : OrdOp b m A := by
  obtain ⟨_, hc, _, ho⟩ := ha.approx m (.inr (sub_le_self _ ha.nonneg))
  simpa only [sub_add_cancel] using ho.add hc.order

private lemma improve (ha : Quant b m g a A full) {m' g' : ℝ}
    (hm : HighBd b m' a) (hle : m-g ≤ m'-g') (hg : 0 ≤ g') :
    Quant b m' g' a A full := by
  refine ⟨hg, fun e he => ?_⟩
  obtain ⟨c, hc, hi, ho⟩ := ha.approx e (he.imp_right hle.trans)
  refine ⟨c, hc.improve ?_, hi.mono_order hle, ho⟩
  simpa only [sub_add_cancel] using (hi.mono_order (by rarith [hle, hg])).add hm

private lemma ps (ha : Quant b m g a A true) {m' : ℝ} (hm : HighBd b m' a) (hle : m-g ≤ m') :
    Ps b m' A :=
  raw (improve ha hm (by simpa using hle) le_rfl) (by simpa using hm)

end

variable [QTAPI]

theorem base : QuantBaseAPI where
  ord := ord
  high := high
  improve := improve
  psOfHigh := ps
  psZero ha := ps ha .zero le_rfl
  weaken ha _ _ hm := improve ha ((high ha).mono_order hm)
  mono ha _ h := ⟨ha.nonneg, fun e he =>
    let ⟨_, hc, hi, ho⟩ := ha.approx e he
    ⟨_, hc.mono h, hi.mono_budget h, ho.mono_budget h⟩⟩
  congrRaw ha _ := raw ha
  congrHigh ha _ h := raw ha (HighBd.zero.congr_high fun z hz =>
    (h z hz).mono fun h' => (sub_eq_zero.mpr h').symm)
  perturbAll ha _ h := pert ha (fun e _ => h e)
  perturb ha _ _ h hl := pert ha.lite fun _ he =>
    h.mono_order (hl.trans (he.resolve_left (by decide)))
  congrOp ha _ h := pert ha fun _ _ =>
    OrdOp.zero.congr (h.mono fun h' => (sub_eq_zero.mpr h'.symm).symm)
  congrMat ha _ _ h ho := pert ha fun _ _ =>
    (OrdOp.diff_fits ((ord ha).eq_of_mat ho.byRows h)).sub_symm
  ofWeyl ha hg := ⟨hg, fun _ _ =>
    ⟨_, ha, by simp only [sub_self]; exact .zero,
      by simp only [sub_self]; exact .zero⟩⟩
  zero hg := ⟨hg, fun _ _ =>
    ⟨0, .zero, by simp only [sub_self]; exact .zero,
      by simp only [map_zero, sub_self]; exact .zero⟩⟩
  smul ha _ hz := ⟨ha.nonneg, fun e he =>
    let ⟨_, hc, hi, ho⟩ := ha.approx e he
    ⟨_, hc.smul hz,
      by simpa only [smul_sub] using hi.const_smul_of_bound hz,
      by simpa only [map_smul, smul_sub] using ho.smul hz⟩⟩
  add ha hd := ⟨ha.nonneg, fun e he =>
    let ⟨_, hc, hi, ho⟩ := ha.approx e he
    let ⟨_, hc', hi', ho'⟩ := hd.approx e he
    ⟨_, hc.add hc',
      (hi.add hi').congr (.of_forall (sub_add_sub_comm ..)),
      by simpa only [map_add, sub_add_sub_comm] using ho.add ho'⟩⟩

attribute [local instance] base

/-! ## Composition -/

section

variable {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
variable {A : Hy (FOp n J K)} {C : Hy (FOp n I J)}

private lemma comp (ha : Quant b m g a A full) (hc : Quant b l g c C full)
    (hg : g ≤ 198/100)
    {d : Hy (MSym n I K)}
    (hd : ∀ ⦃x : Hy (MSym n J K)⦄ ⦃y : Hy (MSym n I J)⦄, ProxySym b m x → ProxySym b l y →
      HighBd b (m-g) (x-a) → HighBd b (l-g) (y-c) →
      HighBd b (m+l-g) (weylProd x y - d)) :
    Quant b (m+l) g d (A ∘ₗ C) full := by
  refine ⟨ha.nonneg, fun e he => ?_⟩
  obtain ⟨x, hx, ix, ox⟩ := ha.approx (e-l) (he.imp_right fun h => by rarith [h])
  obtain ⟨y, hy, iy, oy⟩ := hc.approx (e-m) (he.imp_right fun h => by rarith [h])
  have i := hd hx hy ix iy
  have o := ha.ord.comp_sub_comp hy.order ox oy (e := e) (by rarith) (by rarith)
  obtain ⟨_, hd, hs, hx, hy⟩ := hx.pair hy
  obtain ⟨z, hz, oz⟩ := hx.weyl_asymp2 hy (.proxy hd hs) e
  refine ⟨weylProd x y + z, ⟨_, hd, hs, SymOn.add ?_ (hz.mono_order (by rarith [hs]))⟩,
    ?_, o.sub_trans oz⟩
  · exact (hx.mat_mul hy).add (((hx.pbracket hy).mono_order (by rarith [hs])).const_smul
      (2 * Complex.I)⁻¹)
  · exact (i.add (hz.high.highBd.mono_order (by rarith [hs, hg]))).congr
      (.of_forall (sub_add_eq_add_sub ..))

private lemma comp₂ (ha : Quant b m g a A full) (hc : Quant b l g c C full)
    (ja : HighJet b (199/200) (1/200) m 2 a)
    (jc : HighJet b (199/200) (1/200) l 2 c)
    (hg : g ≤ 198/100) :
    Quant b (m+l) g (weylProd a c) (A ∘ₗ C) full :=
  comp ha hc hg fun _ _ hx hy ix iy =>
    HighBd.weylProd_diff (hx.highJet _) ja (hy.highJet _) jc ix iy hg

end

theorem composition : QuantCompAPI where
  comp₂ := comp₂
  comp ha hc hg := comp ha hc (by rarith [hg]) fun _ _ hx hy ix iy =>
    .diff_trans ((HighBd.weylProd_low (hx.highJet _) (hy.highJet _)).mono_order (by rarith [hg]))
      (.prod_diff hy.high ha.high ix iy)
  comp₁ ha hc ja jc hg :=
    (comp₂ ha hc (ja.weaken (by rarith) (by rarith)) (jc.weaken (by rarith) (by rarith))
      (by rarith [hg])).congrRaw ((HighBd.weylProd_low ja jc).mono_order (by rarith [hg]))
  adj ha := ⟨ha.nonneg, fun e he =>
    let ⟨_, hc, hi, ho⟩ := ha.approx e he
    ⟨_, hc.star,
      hi.conjTranspose.congr (.of_forall (funext fun _ => Matrix.conjTranspose_sub ..)),
      by simpa only [show (1:ℝ)-1/2 = 1/2 by rarith] using ho.adj_sub_qt hc.order⟩⟩

/-! ## Inputs -/

private lemma weight [DecidableEq I] (m : ℝ) (hg : 0 ≤ g) :
    Quant b m g (fun z => (brk z.2 ^ m) • 1) (weightOp (vsob (n := n) (I := I) m)) true :=
  (Quant.ofWeyl (proxySym_classic
    (((SymOn.brk_power le_rfl m).smul (SymOn.const 1)).cong_order (add_zero _))) hg).congrOp
    (.of_forall (qt_weight ..))

private lemma ofQt {δ : ℝ} {a : Hy (MSym n I J)} (ha : Symb b (1-δ) δ m a)
    (hd : 0 ≤ δ) (hs : δ < 1/200) (t : ℝ) :
    Quant b m (1-2*δ) a (qt t a) true := by
  refine ⟨by rarith [hs], fun e _ => ?_⟩
  obtain ⟨_, h, ho⟩ := ha.qt_change_asymp (.proxy hd hs) t (1/2) e
  refine ⟨_, ⟨_, hd, hs, ha.add (h.mono_order (by rarith [hs]))⟩, ?_, ho⟩
  simp only [add_sub_cancel_left]
  exact h.high.highBd.cong_order (by rarith)

theorem input : QuantInputAPI where
  ofQt := ofQt
  freqMul hf hg := (Quant.ofWeyl hf hg).congrOp (.of_forall (qt_freq ..))
  spaceMul hf hg := (Quant.ofWeyl hf hg).congrOp (.of_forall (qt_position ..))
  id hg := (Quant.ofWeyl (proxySym_classic (.const 1)) hg).congrOp (.of_forall (qt_one _))
  vdiff i hg := by
    refine (Quant.ofWeyl (proxySym_classic ?_) hg).congrOp (.of_forall (qt_diff ..))
    exact (((((SymOn.frequency le_rfl).apply i).map Complex.ofRealCLM).const_smul Complex.I
      |>.smul (.const 1)).cong_order (add_zero _))
  weight := weight
  weightRad m := by
    refine (weight m (by rarith)).congrRaw ?_
    exact (((highBd_brk_sub_freqRad m).smul (.const_bound (w := 1) (.const _)))
      |>.cong_order (add_zero _)).congr
      (.of_forall (funext fun _ => sub_smul ..))

/-! ## Blocks -/

section

variable {P Q : Type} [Fintype P] [Fintype Q]
variable {a : Hy (MSym n (P × I) (Q × J))} {A : Hy (FOp n (P × I) (Q × J))}

omit [QTAPI]

private lemma entry (ha : Quant b m g a A full) (q : Q) (p : P) :
    Quant b m g (sentry a q p) (bentry A q p) full := by
  refine ⟨ha.nonneg, fun e he => ?_⟩
  obtain ⟨c, ⟨_, hd, hs, hc⟩, hi, ho⟩ := ha.approx e he
  refine ⟨sentry c q p,
    ⟨_, hd, hs, .matrix fun j i => hc.entry (q,j) (p,i)⟩,
    .matrix fun j i => hi.entry (q,j) (p,i),
    ?_⟩
  simpa only [bentry_sub, weyl, bentry_qt] using! ho.bentry q p

private lemma proxyBlocks (ha : ∀ q p, ProxySym b m (sentry a q p)) :
    ProxySym b m a := by
  have h : ∀ᶠ δ : ℝ in 𝓝 (1/200), ∀ q p, Symb b (1-δ) δ m (sentry a q p) := by
    refine eventually_all.mpr fun q => eventually_all.mpr fun p => ?_
    obtain ⟨_, _, hs, ha⟩ := ha q p
    exact (le_mem_nhds hs).mono fun _ h => ha.weaken (sub_le_sub_left h _) h
  have ht : ∀ᶠ δ : ℝ in 𝓝[<] (1/200), δ < 1/200 := self_mem_nhdsWithin
  obtain ⟨_, hs, hd, ha⟩ := (ht.and
    (((le_mem_nhds (show (0:ℝ)<1/200 by rarith)).and h).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, hd, hs, .matrix fun ⟨q,j⟩ ⟨p,i⟩ => (ha q p).entry j i⟩

private lemma blocks (h : ∀ q p, Quant b m g (sentry a q p) (bentry A q p) full)
    (hg : 0 ≤ g) : Quant b m g a A full := by
  refine ⟨hg, fun e he => ?_⟩
  choose c hc hi ho using fun q p => (h q p).approx e he
  refine ⟨sblock fun q p => c q p,
    proxyBlocks hc, .matrix (fun ⟨q,j⟩ ⟨p,i⟩ => (hi q p).entry j i),
    .of_bentry fun q p => ?_⟩
  simpa only [bentry_sub, weyl, bentry_qt] using! ho q p

end

/-! ## Commutator -/

attribute [local instance] composition

private lemma comm [DecidableEq I] [DecidableEq J]
    {B : Hy (FOp n I J)} {A : Hy (FOp n J J)} {A' : Hy (FOp n I I)}
    {a : Hy (PS n → ℂ)}
    (hb : Ps b l B)
    (ha : Quant b m g (fun z => a z • 1) A true)
    (ha' : Quant b m g (fun z => a z • 1) A' true)
    (hg : g ≤ 99/100) :
    Ps b (m+l-g) (A ∘ₗ B - B ∘ₗ A') := by
  refine ⟨le_rfl, fun e _ => ?_⟩
  obtain ⟨c, hc, _, ho⟩ := hb.q.approx (e-m) (.inl rfl)
  have h := Quant.ofWeyl hc ha.nonneg
  have diff : Ps b (m+l-g) (A ∘ₗ weyl c - weyl c ∘ₗ A') :=
    ((ha.comp h hg).sub ((h.comp ha' hg).order)).congrHigh
      (a' := 0) (fun _ _ => .of_forall (by
        intro
        simp only [Pi.sub_apply, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.one_mul, sub_self, Pi.zero_apply]))
      |>.psZero
  obtain ⟨_, hd, hi, hd'⟩ := diff.q.approx e (.inl rfl)
  refine ⟨_, hd, hi, OrdOp.sub_trans ?_ hd'⟩
  exact (((ha.ord.comp ho).cong_order (by rarith)).sub
    ((ho.comp ha'.ord).cong_order (by rarith))).congr (.of_forall (by
      intro
      rw [LinearMap.comp_sub, LinearMap.sub_comp, sub_sub_sub_comm]))

theorem more : QuantMoreAPI where
  bentry := entry
  ofBlocks := blocks
  comm := comm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.QuantCalc
