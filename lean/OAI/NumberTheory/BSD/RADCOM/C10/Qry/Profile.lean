module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Trial
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Pressure bounds in terms of profiles

Two of the raw pressure rules.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

section
variable {W : Coh}

lemma tendsto_deg_zero {ι : Type*} {l : Filter ι} {D : ι → Deg W.G.Cut ℝ}
    {a : ι → W.G.Cut} (hf : ∀ i, (D i).FullOn (a i))
    (h : Tendsto (fun i => (D i).slope.dev 0) l (𝓝 0)) :
    Tendsto (fun i => (D i).deg (a i)) l (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) h
  rw [Real.norm_eq_abs, ← (hf i).moment]
  simpa using (D i).slope.le_dev 0

lemma deg_le_dev {D : Deg W.G.Cut ℝ} {a x} (hf : D.FullOn a) (h : D.Reg x) :
    D.deg x ≤ D.slope.dev 0 := by
  refine le_trans ?_ (D.slope.call_le_dev 0)
  rw [hf.call]
  simpa [Deg.score] using hf.feasible.score_le_H 0 h

variable [W.Core]
private lemma profile_abstract {B L : Type*} [SemilatticeSup L] [OrderTop L] [OrderBot L]
    (l : Ultrafilter B)
    {m : ℝ} (hm : 0 < m) (rk : L → ℝ) {n} (rtop : rk ⊤ = n) (rbot : rk ⊥ = 0)
    {D : B → Deg W.G.Cut ℝ} {a b : B → W.G.Cut}
    (hf : ∀ i, (D i).FullOn (a i))
    (dev : Tendsto (fun i => (D i).slope.dev 0) l (𝓝 0))
    (le : ∀ i, a i ≤ b i)
    (la : Tendsto (fun i => len (a i)) l (𝓝 (m*n)))
    (lb : Tendsto (fun i => len (b i)) l (𝓝 (m*n)))
    (tgt : B → L → W.G.Cut)
    (ht : ∀ i U, tgt i U ≤ b i)
    (ltg : ∀ U, Tendsto (fun i => len (tgt i U)) l (𝓝 (m * rk U)))
    (gg : ∀ U V, Tendsto (fun i => gap (tgt i V) (tgt i U)) l
      (𝓝 (m * (rk (U ⊔ V) - rk U))))
    (R : ∀ {κ : Type} [Fintype κ], Pens κ L → ℝ → ℝ)
    (pt : ∀ {κ : Type} [Fintype κ] {p : Pens κ L}, p.Nonneg → ∀ t,
      Tendsto (fun i => (D i).P (p.map (tgt i)) t) l (𝓝 (m * R p t)))
    {ι : Type} [Fintype ι] {p : Pens ι L} (hp : p.Nonneg) (t : ℝ) :
    (∃ (g : GapProfile rk) (d : ℝ), d ≤ 0 ∧
      R p t = d + g.payoff p t ∧
      ∀ {κ : Type} [Fintype κ] {p' : Pens κ L}, p'.Nonneg →
        ∀ s, d + g.payoff p' s ≤ R p' s) ∧
    t * n - ∑ i, p.w i * (n - rk (p.tgt i)) ≤ R p t := by
  have gb U : Tendsto (fun i => gap (b i) (tgt i U)) l (𝓝 (m * (n-rk U))) := by
    simp only [gap_of_ge (ht _ U), mul_sub]
    exact lb.sub (ltg U)
  refine ⟨?_, ?_⟩
  swap
  · apply le_of_mul_le_mul_left _ hm
    rw [mul_sub, mul_left_comm m t, ← zero_add (t * _), Finset.mul_sum]
    simp_rw [mul_left_comm m (p.w _)]
    refine le_of_tendsto_of_tendsto' (((tendsto_deg_zero hf dev).add
      (la.const_mul t)).sub (tendsto_finsetSum _ fun j _ => (gb (p.tgt j)).const_mul _))
      (pt hp t) fun i => ?_
    refine le_trans ?_ ((hf i).pObj_le_P _ _ (hf i).top)
    rw [Deg.pObj, Pens.loss_eq]
    refine sub_le_sub_left (Finset.sum_le_sum fun j _ => ?_) _
    exact mul_le_mul_of_nonneg_left (gap_mono (le i) le_rfl) (hp j)

  let u i := (D i).PHi (p.map (tgt i)) t
  have opt (i) : (D i).POpt (p.map (tgt i)) t (u i) :=
    (hf i).closedLaw.PHi_opt hp t
  have hu i := ((hf i).le (opt i).reg).trans (le i)
  have hex (U) : ∃ c, Tendsto (fun i => gap (u i) (tgt i U)) l (𝓝 (m * c)) := by
    let f i := gap (u i) (tgt i U)
    obtain ⟨d, h⟩ := (gb U).isBoundedUnder_le
    have hi : ((l.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 d) :=
      le_principal_iff.mpr (show ∀ᶠ i in (l : Filter B), f i ∈ Set.Icc 0 d from
        (eventually_map.mp h).mono fun i hi => ⟨gap_nonneg .., (gap_mono (hu i) le_rfl).trans hi⟩)
    obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hi
    exact ⟨c/m, by rw [mul_div_cancel₀ _ hm.ne']; exact hc⟩
  choose q hq using hex
  let g : GapProfile rk := {
    g := q
    top := by
      apply mul_left_cancel₀ hm.ne'
      rw [mul_zero]
      refine tendsto_nhds_unique (hq ⊤) ?_
      have h := gb ⊤
      rw [rtop, sub_self, mul_zero] at h
      exact squeeze_zero (fun _ => gap_nonneg ..) (fun i => gap_mono (hu i) le_rfl) h
    sub_le U V := by
      apply le_of_mul_le_mul_left _ hm
      rw [mul_sub]
      exact le_of_tendsto_of_tendsto' ((hq U).sub (hq V)) (gg U V)
        (fun i => sub_le_iff_le_add'.mpr (gap_triangle ..))
  }
  have lt : Tendsto (fun i => len (u i)) l (𝓝 (m * g.g ⊥)) := by
    have h := ltg ⊥
    rw [rbot, mul_zero] at h
    rw [← add_zero (m * g.g ⊥)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by rw [add_zero]; exact hq ⊥) ((hq ⊥).add h)
      (fun i => sub_le_self _ (Cut.len_nonneg _))
      (fun i => sub_le_iff_le_add.mp (sub_le_gap ..))
  have obj {κ : Type} [Fintype κ] (v : Pens κ L) (s) :
      Tendsto (fun i => (D i).pObj (v.map (tgt i)) s (u i) - (D i).deg (u i))
        l (𝓝 (m * g.payoff v s)) := by
    rw [GapProfile.payoff, mul_sub, mul_left_comm m s, Finset.mul_sum]
    simp_rw [mul_left_comm m (v.w _)]
    simp only [Deg.pObj, sub_right_comm (_ + _), add_sub_cancel_left, Pens.loss_eq]
    exact (lt.const_mul s).sub (tendsto_finsetSum _ fun j _ => (hq (v.tgt j)).const_mul _)
  let d := R p t - g.payoff p t
  have td : Tendsto (fun i => (D i).deg (u i)) l (𝓝 (m * d)) := by
    rw [show m*d = _ from mul_sub m _ _]
    exact ((pt hp t).sub (obj p t)).congr fun i => by rw [(opt i).eq, sub_sub_cancel]
  refine ⟨g, d, ?_, (sub_add_cancel ..).symm, ?_⟩
  · apply le_of_mul_le_mul_left _ hm
    rw [mul_zero]
    exact le_of_tendsto_of_tendsto' td dev (fun i => deg_le_dev (hf i) (opt i).reg)
  intro κ _ p' hp' s
  apply le_of_mul_le_mul_left _ hm
  rw [mul_add]
  refine le_of_tendsto_of_tendsto' (td.add (obj p' s)) (pt hp' s) fun i => ?_
  rw [add_sub_cancel]
  exact (hf i).pObj_le_P _ _ (opt i).reg

end

lemma exists_ctx_signal (s : Kit) [s.PPRank] {I : Type} [Fintype I] {P : Pins I}
    {X} (hx : P.Legal X) (q : I → Signal) :
    ∃ c : Ctx P, c.Weighs X ∧ ∃ σ : c.I → Signal, (∀ j ∉ Set.range c.incl.anc, σ j = 0) ∧
      q = σ ∘ c.incl.anc := by
  obtain ⟨c,hc⟩ := hx.exists_ctx s
  exact ⟨c, hc, Function.extend c.incl.anc q 0,
    fun _ hj => Function.extend_apply' _ _ _ hj,
    funext fun i => (c.incl.anc.injective.extend_apply ..).symm⟩

variable {W : Coh} [UPTheory]

lemma tendsto_len_clear {x : NW → W.N.Cut} {X} (hx : UP.RepCut (U := NW.ul) x X)
    {y : NW → W.N.Ob} (h : ∀ᶠ i in (NW.ul : Filter NW), x i ≤ (y i).full) :
    Tendsto (fun i => len (W.νη.cut (x i))) NW.ul (𝓝 (len X)) :=
  hx.len.congr' (h.mono fun _ hi => (W.νη.len_cut (W.νη.dom_all _) hi).symm)

lemma tendsto_gap_clear {x z : NW → W.N.Cut} {X Z}
    (hx : UP.RepCut (U := NW.ul) x X) (hz : UP.RepCut (U := NW.ul) z Z)
    {y : NW → W.N.Ob} (h : ∀ᶠ i in (NW.ul : Filter NW), x i ≤ (y i).full)
    (j : ∀ᶠ i in (NW.ul : Filter NW), z i ≤ (y i).full) :
    Tendsto (fun i => gap (W.νη.cut (x i)) (W.νη.cut (z i))) NW.ul (𝓝 (gap X Z)) :=
  (hx.len.sub (hx.inf hz).len).congr' ((h.and j).mono fun _ hi =>
    (W.νη.gap_cut (W.νη.dom_all _) hi.1 hi.2).symm)

variable [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    [r.Good] [r.limit.PPRank] [r.limit.PPLaw] [r.Moments]

theorem profile_result {I ι : Type} [Fintype I] [Fintype ι] {P : Pins I} {Y : r.limit.N.Ob}
      {X} (hx : P.Legal X) (q) {p : Pens ι (Term r.limit P Y)} (hp : p.Nonneg) (t) :
    (∃ (g : GapProfile (fun U : Term r.limit P Y => U.rk X)) (d : ℝ), d ≤ 0 ∧
      r.limit.R X q p t = d + g.payoff p t ∧
      ∀ {κ : Type} [Fintype κ] {p' : Pens κ (Term r.limit P Y)}, p'.Nonneg →
        ∀ u : ℝ, d + g.payoff p' u ≤ r.limit.R X q p' u) ∧
    t * Y.rk - ∑ i, p.w i * (Y.rk - (p.tgt i).rk X) ≤ r.limit.R X q p t := by
  obtain ⟨c,hc,σ,hσ,rfl⟩ := exists_ctx_signal r.limit hx q
  obtain ⟨y,hy⟩ := UP.RepOb.exists_rep Y
  have ur := r.repTerm_rep c hy
  have hu U := (ur U).up hy.fits
  refine profile_abstract NW.ul (hc.pos_core r.limit) (Term.rk · X)
    (Term.rk_top hx) (Term.rk_bot hx)
    (fun i => r.testD_full c.toDesk i (ask σ i) (y i))
    (Moments.testD_dev c.toDesk hc.pos σ hy.fits)
    (fun i => r.domain_le ..) (r.tendsto_len_domain c.toDesk σ hy) ?_
    (fun i U => W.νη.cut (r.repTerm c y U i))
    (fun i U => W.νη.cut_mono (r.repTerm_le c hy U i)) ?_ ?_
    (r.limit.R X (σ ∘ c.incl.anc)) ?_ hp t
  · have h := (r.rep_core c.toDesk).mul hy.full
    rw [← Term.rk_top (s := r.limit) (Y := Y) hx, ← hc.len_eval hx, Term.eval_top]
    refine tendsto_len_clear h (y := fun i => c.board (r.kit i) * y i) (.of_forall fun i => ?_)
    rw [Ob.full_mul]
    exact mul_le_mul' (Desk.core_le ..) le_rfl
  · intro U
    rw [← hc.len_eval hx]
    exact tendsto_len_clear (hu U) (ur U).le
  · intro U V
    rw [mul_sub, ← hc.len_eval hx, ← hc.len_eval hx, Term.eval_sup, sup_comm, ← gap_eq_sup]
    exact tendsto_gap_clear (hu V) (hu U) (ur V).le (ur U).le
  · intro κ _ p' hp' t'
    exact r.testD_pressure hx hc σ hσ hy hp' t' (fun j => ur (p'.tgt j))

end OAI.NumberTheory.BSD.RADCOM.C10.Room
