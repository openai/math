module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LossSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Credible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Slot separation

Zero aperture for disjoint sub-bands gives separation through products.
Also a superadditivity criterion for credits.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} [R.Coherent] {v : R.Place}
    {s : Specialization v} {len : R.C → ℝ} {X Y : R.Bundle}
    {x y : X.Cut}

omit [R.Coherent] in
lemma noOverlap_of_eval (hl : v.Focus len)
    (h : ∀ e : v.Eval, s.NoOverlap e.len X x y) : s.NoOverlap len X x y := by
  cases hl with
  | eval e => exact h e
  | total =>
    intro d
    have h' e := h e d
    rw [← v.integral_len, MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h')]
    · simp
    · exact (v.isLocal_reduce ..).of_monic (Sb.incl_monic _)

lemma NoOverlap.left (h : s.NoOverlap len X x y)
    (hp : s.Prismatic len) (hr : s.ReadPair len X Y) :
    s.NoOverlap len (X.tensor Y) ((Sb.pair _ _).left x) ((Sb.pair _ _).left y) := by
  obtain ⟨G,hG⟩ := hr.neutral.exists_clearGrid
  exact (hr.read hG).noOverlap hp ((X.reader Y G).reads_left x) ((X.reader Y G).reads_left y)
    (Filter.Eventually.of_forall fun _ => h)

lemma Separate.left (h : s.Separate len X x y)
    (hp : s.Prismatic len) (hr : s.ReadPair len X Y) :
    s.Separate len (X.tensor Y) ((Sb.pair _ _).left x) ((Sb.pair _ _).left y) :=
  ⟨by rw [← map_inf,h.inf_bot,map_bot], h.no_overlap.left hp hr⟩

lemma ProperLoss.left {ι : Type} [Fintype ι] {z : ι → X.Cut}
    (h : s.ProperLoss len X z) (hr : s.ReadPair len X Y) :
    s.ProperLoss len (X.tensor Y) (fun i => (Sb.pair _ _).left (z i)) where
  indep := by
    let f := (Sb.pair X.gen Y.gen).leftHom
    intro i
    have he := congrArg f (h.indep i).eq_bot
    rw [disjoint_iff]
    rw [map_inf f.toBoundedLatticeHom,map_bot f.toBoundedLatticeHom] at he
    simp only [RankHom.map_iSup] at he
    exact he
  finite := by
    refine ⟨Y.rank * s.lossAt len X z, Set.forall_mem_range.mpr fun d => ?_⟩
    rw [hr.deficit_left]
    exact mul_le_mul_of_nonneg_left (h.finite.deficit_le d) hr.pos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LossSlots

variable {R : Arith} [R.Coherent] {u : R.Place} {K : GField}
    {s : Arith.Specialization u} {len : R.C → ℝ} {X Y : R.Bundle}
    {r w : ℝ} {P : Profile K.G → X.Cut} {σ : u.Eval → FinPlace K}
    (h : LossSlots s X r w P σ) (hl : u.Focus len)
include h hl

lemma separate {a b : Profile K.G}
    (dis : (a ⊓ b).mass = 0) (hw : (a + b).mass ≤ w)
    (hz : ∀ e, overlap (σ e) a b = 0) :
    s.Separate len X (P a) (P b) where
  inf_bot := (h.toIsSlots.slot_disjoint dis hw).eq_bot
  no_overlap := by
    refine Arith.Specialization.noOverlap_of_eval hl fun e => ?_
    obtain ⟨_,_,_,_,_,_,p,m⟩ := h.prism (.eval e) X
    have hs := (h.eval e).slotPrism h.toIsSlots m
    rw [m.noOverlap]
    intro d
    apply le_antisymm _ (p.overlap_nonneg ..)
    apply ((hs.acute dis hw).overlap_le d).trans
    rw [hs.excess (h.rules e) dis hw, hz, mul_zero]

variable {ι : Type} [Fintype ι]

lemma proper_tensor (hr : s.ReadPair len X Y)
    {a : ι → Profile K.G} (ha : FitsTuple w a)
    {x : ι → (X.tensor Y).Cut} (hx : ∀ i, x i ≤ (Sb.pair _ _).left (P (a i))) :
    s.ProperLoss len (X.tensor Y) x :=
  (h.prism hl).proper_mono ((h.proper ha hl).left hr) hx

lemma credit_sup (hr : s.ReadPair len X Y)
    {j} (hj : s.Credible len (X.tensor Y) j)
    {a b : ι → Profile K.G}
    (hf : FitsTuple w (a + b))
    (dis : ∀ i, (a i ⊓ b i).mass = 0)
    (hz : ∀ i e, overlap (σ e) (a i) (b i) = 0)
    {x y : ι → (X.tensor Y).Cut}
    (hx : ∀ i, x i ≤ (Sb.pair _ _).left (P (a i)))
    (hy : ∀ i, y i ≤ (Sb.pair _ _).left (P (b i))) :
    s.credit len (X.tensor Y) j x + s.credit len (X.tensor Y) j y ≤
      s.credit len (X.tensor Y) j (x ⊔ y) := by
  refine hj.sup (h.proper_tensor hl hr hf ?_) fun i => ?_
  · intro i
    rw [Pi.add_apply, h.toIsSlots.slot_add (dis i), map_sup]
    exact sup_le_sup (hx i) (hy i)
  · have hs := h.separate hl (dis i) (hf.single_mass i) (hz i)
    exact (hs.left (h.prism hl) hr).mono (h.prism hl) (hx i) (hy i)

lemma credit_iSup {κ : Type*} [Fintype κ] (hr : s.ReadPair len X Y)
    {j} (hj : s.Credible len (X.tensor Y) j)
    {a : κ → ι → Profile K.G}
    (hf : FitsTuple w (∑ k, a k))
    (dis : ∀ i, Pairwise fun k l => (a k i ⊓ a l i).mass = 0)
    (hz : ∀ i e, Pairwise fun k l => overlap (σ e) (a k i) (a l i) = 0)
    {x : κ → ι → (X.tensor Y).Cut}
    (hx : ∀ k i, x k i ≤ (Sb.pair _ _).left (P (a k i))) :
    ∑ k, s.credit len (X.tensor Y) j (x k) ≤ s.credit len (X.tensor Y) j (⨆ k, x k) := by
  classical
  let φ := s.credit len (X.tensor Y) j (ι := ι)
  suffices ∀ t : Finset κ, ∑ k ∈ t, φ (x k) ≤ φ (t.sup x) by
    simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty, show φ ⊥ = 0 from hj.credit_bot]
  | insert k t hkt ih =>
    rw [Finset.sum_insert hkt, Finset.sup_insert]
    refine (add_le_add le_rfl ih).trans (h.credit_sup hl hr hj (a := a k)
      (b := ∑ l ∈ t, a l) ?_ ?_ ?_ (hx k) ?_)
    · rw [← Finset.sum_insert hkt]
      exact hf.mono (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => bot_le))
    · intro i
      rw [Finset.sum_apply, inf_comm]
      exact FitsTuple.null_sum _ _ _ fun _ hl => dis i (ne_of_mem_of_not_mem hl hkt)
    · intro i e
      rw [Finset.sum_apply, (h.rules e).comm, (h.rules e).sum]
      exact Finset.sum_eq_zero fun _ hl => hz i e (ne_of_mem_of_not_mem hl hkt)
    · intro i
      rw [Finset.sup_eq_iSup, iSup_apply]
      refine iSup_le fun l => ?_
      rw [iSup_apply]
      refine iSup_le fun hl => (hx l i).trans ?_
      apply OrderHomClass.monotone
      apply h.toIsSlots.mono
      exact Finset.single_le_sum (f := a) (fun _ _ => bot_le) hl i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LossSlots

