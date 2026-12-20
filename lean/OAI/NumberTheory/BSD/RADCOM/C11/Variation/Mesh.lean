module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Problem
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Grid
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Closed

/-! Passage to mesh zero in the finite-knot estimate. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

universe w
variable {L : Type w} [RankLat L] {D : Type}


lemma grid {S : Set ℝ} (hs : S.Finite) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, g.lo < a ∧ b < g.hi ∧ 0 < g.n ∧ S ⊆ Set.range g ∧ g.mesh ≤ ε := by
  obtain ⟨l₀, hl⟩ := hs.bddBelow
  obtain ⟨r₀, hr⟩ := hs.bddAbove
  obtain ⟨l,hl'⟩ := exists_lt (min a l₀)
  obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hl'
  obtain ⟨r, hr'⟩ := exists_gt (max (max b l) r₀)
  obtain ⟨hr',hr₂⟩ := max_lt_iff.mp hr'
  obtain ⟨hr₁, lr⟩ := max_lt_iff.mp hr'
  obtain ⟨g, gl, gr, ge⟩ := Levels.exists_fine lr.le he
  obtain ⟨k, hk⟩ := Levels.exists_range ((Set.finite_range g).union hs)
    ((Set.range_nonempty _).inl)
  have sub : Set.range g ⊆ Set.range k := by rw [hk]; exact Set.subset_union_left
  have low (i) : g.lo ≤ k i := by
    rcases hk ▸ Set.mem_range_self (f := k.val) i with ⟨j,hj⟩|h
    · rw [← hj]; exact g.lo_le _
    · rw [gl]; exact hl₂.le.trans (hl h)
  have high (i) : k i ≤ g.hi := by
    rcases hk ▸ Set.mem_range_self (f := k.val) i with ⟨j,hj⟩|h
    · rw [← hj]; exact g.le_hi _
    · rw [gr]; exact (hr h).trans hr₂.le
  obtain ⟨i, hi⟩ := sub (show g.lo ∈ Set.range g from ⟨0, rfl⟩)
  obtain ⟨j, hj⟩ := sub (show g.hi ∈ Set.range g from ⟨Fin.last _, rfl⟩)
  rw [gl] at hi; rw [gr] at hj
  refine ⟨k, (k.lo_le _).trans_lt (hi.trans_lt hl₁),
    hr₁.trans_le (hj.symm.trans_le (k.le_hi _)),
    ?_, by rw [hk]; exact Set.subset_union_right, k.mesh_le he.le fun m => ?_⟩
  · have lt := k.strictMono.lt_iff_lt.mp (hi.trans_lt (lr.trans_eq hj.symm))
    omega
  · obtain ⟨n,h₁,h₂⟩ := g.exists_Ico (low m.castSucc) ((k.lt_succ m).trans_le (high _))
    refine le_trans ?_ ((g.jump_le n).trans ge)
    apply sub_le_sub _ h₁
    obtain ⟨p,hp⟩ := sub (Set.mem_range_self n.succ)
    rw [← hp] at h₂ ⊢
    exact k.strictMono.monotone (k.strictMono.lt_iff_lt.mp h₂)

lemma transfer {p q : FChain L} (hq : ∀ u, p.Edge u → q.Edge u)
    {V : Type*} [Zero V] (f : V → L → ℝ) (v : p.ι → V) :
    ∃ w : q.ι → V, (∀ i, w i ∈ insert 0 (Set.range v)) ∧
      ∑ i, (f (w i) (q.hi i) - f (w i) (q.lo i)) =
        ∑ j, (f (v j) (p.hi j) - f (v j) (p.lo j)) := by
  classical
  obtain ⟨r⟩ := FChain.refine_of_edges q.strict_strictify
    (fun u h => q.edge_strictify.mpr (hq u h))
  let w i := if h : q.lo i < q.hi i then v (r.parent ⟨i, h⟩) else 0
  refine ⟨w, fun i => ?_, ?_⟩
  · unfold w; split
    · exact Or.inr (Set.mem_range_self _)
    · exact Set.mem_insert _ _
  let g i := f (w i) (q.hi i) - f (w i) (q.lo i)
  change ∑ i, g i = _
  calc
    _ = ∑ i : q.strictify.ι, g i.1 := by
      refine Eq.trans (Finset.sum_filter_of_ne ?_).symm
        (Finset.sum_subtype {i | q.lo i < q.hi i} (by simp) g)
      exact fun i _ h => (q.le i).lt_of_ne (fun e => h (by unfold g; rw [e, sub_self]))
    _ = _ := by
      rw [← Finset.sum_fiberwise _ r.parent]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← r.telesc]
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold g w; rw [dite_eq_left i.2]
      rw [← (Finset.mem_filter.mp hi).2]; rfl

def bins (P : F L) (g : Levels) (hl : cut P g.lo = ⊤) (hr : cut P g.hi = ⊥) :
    FChain L where
  ι := (Fin g.n)ᵒᵈ
  lo i := cut P (g i.ofDual.succ)
  hi i := cut P (g i.ofDual.castSucc)
  le i := antitone_cut P (g.lt_succ _).le
  disjoint h := antitone_cut P (g.strictMono.monotone h)
  telesc f := by
    rw [← hl, ← hr]
    exact sum_down (fun i => f (cut P (g i)))

lemma bins_edge (P : F L) (g : Levels) (hl : cut P g.lo = ⊤) (hr : cut P g.hi = ⊥)
    {r} (h : r ∈ Set.range g) : (bins P g hl hr).Edge (cut P r) := by
  obtain ⟨i,rfl⟩ := h
  induction i using Fin.lastCases with
  | last => rw [Levels.val_last, hr]; exact FChain.edge_bot _
  | cast i => exact (bins P g hl hr).edge_hi (OrderDual.toDual i)

namespace Cell

variable [Finite D] {c : Cell L D} {β : Beta} {e : QEuler D}
variable {T : F L} {Y : HMat D} {x : QCol D}

lemma Problem.pass (h : c.Problem β e Y T) {C : ℝ} (R : ℝ)
    {p : FChain L}
    (hp : ∀ i, p.hi i = ⊤ ∨ ∃ r, p.hi i = cut (c.winner Y T) r)
    (est : ∀ (g : Levels), 0 < g.n → g.mesh ≤ 1 →
      ∀ (hl : cut (c.winner Y T) g.lo = ⊤) (hr : cut (c.winner Y T) g.hi = ⊥),
      (∀ u, p.Edge u → (bins _ _ hl hr).Edge u) →
      C - R * g.mesh * total L ≤ (c.probe x).fd (g.round (c.winner Y T))) :
    C ≤ (c.d.fd (c.winner Y T)).quad x := by
  let P := c.winner Y T
  rw [← h.base.fd_h h.adm x]
  by_contra! hc
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    ((h.base.good_h h.fit x).eventually_fd_lt hb)
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), s < 1 ∧ √(rate (F L)) * s < δ ∧
      b < C - R * s * total L :=
    (isOpen_lt continuous_id continuous_const |>.inter
      ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.sub
          ((continuous_const.mul continuous_id).mul continuous_const))))).mem_nhds
          (by simp [show 0 < δ from hδ, hb'])
  obtain ⟨ε, he, hh⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨l, r, hl, hr⟩ := h.ends
  have hi (i) : ∃ t, p.hi i = cut P t := by
    rcases hp i with htop|h'
    · exact ⟨_, htop.trans (hl _ (sub_one_lt l)).symm⟩
    · exact h'
  choose t ht using hi
  obtain ⟨g, gl, gr, gn, sub, ge⟩ := grid (Set.finite_range t) l r (half_pos he)
  obtain ⟨gm, gd, gb⟩ := hh (show dist g.mesh 0 < ε by
    rw [Real.dist_0_eq_abs, abs_of_nonneg g.mesh_nonneg]
    exact ge.trans_lt (half_lt_self he))
  have reg : c.d.FinReg (g.round P) := by
    refine ⟨(g.supports_round P).simple, (g.supports_round P).cases_cut
      h.base.ebase.top h.base.ebase.bot ?_⟩
    intro i
    rw [g.cut_round]
    exact h.reg _
  have cap : InCap g.lo g.hi P :=
    ⟨anchor_le_iff.mpr (hl _ gl), le_anchor_iff.mpr fun _ h => hr _ (gr.trans h)⟩
  have bad := hd ((g.dist_round cap).trans_lt gd)
    (h.base.adm_h (h.base.ebase.adm reg) x)
  apply bad.not_ge
  rw [h.base.fd_h (h.base.ebase.adm reg), ← fd_probe (h.base.ebase.adm reg)]
  refine gb.le.trans (est g gn gm.le (hl _ gl) (hr _ gr) ?_)
  rintro u (rfl|⟨i,rfl⟩)
  · exact FChain.edge_bot _
  · rw [ht]
    exact bins_edge _ _ _ _ (sub (Set.mem_range_self i))

lemma knots {S : Set ℝ} (hs : S.Finite) :
    ∃ k : Levels, 0 < k.n ∧ ((∀ r ∈ S, 0 ≤ r) → k.lo = 0) ∧
      ∀ r ∈ S, r ∈ Set.range k ∧ r ≤ k.hi - 1 := by
  obtain ⟨b, hb⟩ := (hs.insert 0).bddAbove
  have pos : 0 < b + 1 := (hb (Set.mem_insert _ _)).trans_lt (lt_add_one b)
  obtain ⟨k,hk⟩ := Levels.exists_range ((hs.insert 0).insert (b+1)) (Set.insert_nonempty _ _)
  obtain ⟨i, hi⟩ : (0:ℝ) ∈ Set.range k := by rw [hk]; exact Or.inr (Set.mem_insert _ _)
  obtain ⟨j, hj⟩ : b+1 ∈ Set.range k := by rw [hk]; exact Set.mem_insert _ _
  refine ⟨k, ?_, fun nn => ?_, fun r hr => ⟨?_, ?_⟩⟩
  · have lt := k.strictMono.lt_iff_lt.mp (hi.trans_lt (pos.trans_eq hj.symm))
    omega
  · refine le_antisymm ((k.lo_le i).trans hi.le) ?_
    have hm : k.lo ∈ Set.range k := ⟨0,rfl⟩
    rw [hk] at hm
    rcases hm with h | h | h
    · exact pos.le.trans h.ge
    · exact h.ge
    · exact nn _ h
  · rw [hk]; exact Or.inr (Or.inr hr)
  · exact (hb (Or.inr hr)).trans (le_sub_iff_add_le.mpr (hj.ge.trans (k.le_hi j)))

@[expose] public def rebate (c : Cell L D) (β : Beta) (x : QCol D) (Y : HMat D)
    (v : QCol D) (U : L) : ℝ :=
  2 * ⟪(c.d.deg U).mat * x, Y.mat * v⟫ - β.val⁻¹ * Y.quad v * len U

public lemma Problem.mesh (h : c.Problem β e Y T)
    (knot : KnotTheorem.{w})
    {p : FChain L}
    (hp : ∀ i, p.hi i = ⊤ ∨ ∃ r, p.hi i = cut (c.winner Y T) r)
    {u : QCol D} (hu : Y.mat * u = (2:ℝ)⁻¹ • x)
    {S : Set ℝ} (hs : S.Finite) (tw : Prop) (hn : tw → ∀ r ∈ S, 0 ≤ r)
    (v : p.ι → QCol D) (hv : ¬ tw → ∀ i, v i = 0)
    {J : Position D → ℝ} (hc : Continuous J)
    (bid : ∀ z : Position D, ∃ f, (c.h z.1).FinReg f ∧
      J z ≤ (c.h z.1).fd f + z.2 * len f - β.val⁻¹ * Y.quad u * dist T f ^ 2 ∧
      (∀ᵐ r ∂(displ T f), r ∈ S) ∧
      (tw → f = T)) :
    e x.cov Y + J (x,0) +
      ∑ i, (c.rebate β x Y (v i) (p.hi i) - c.rebate β x Y (v i) (p.lo i))
      ≤ (c.d.fd (c.winner Y T)).quad x := by
  by_cases u0 : u = 0
  · subst u
    simp at hu
    have hx : x = 0 := by simpa using hu.symm
    subst x
    simp [-Finset.sum_sub_distrib]
    apply add_nonpos
    · obtain ⟨f,hf,hj,-⟩ := bid (0,0)
      simp at hj
      apply hj.trans
      refine ((h.base.good_h h.fit 0).fd_le
        ((h.base.good_h h.fit 0).adm hf)).trans ?_
      apply mul_nonpos_of_nonpos_of_nonneg _ (size_nonneg _)
      simpa using h.base.sigma_le h.fit 0
    · refine Finset.sum_nonpos fun i _ => ?_
      have nn := mul_nonneg (inv_nonneg.mpr β.pos.le)
        (HMat.quad_nonneg h.pd.nonneg (v i))
      simpa [rebate] using mul_le_mul_of_nonneg_left (len_mono (p.le i)) nn
  obtain ⟨t, ht⟩ := h.charge.simple.levels
  obtain ⟨k, hk, kl, km⟩ := knots hs
  let z (q : QCol D × Fin k.n) :=
    |secant k (β.val⁻¹ * Y.quad u) (2 * β.val⁻¹ * ⟪u, Y.mat * q.1⟫) q.2|
  obtain ⟨R, hr⟩ := (((((Set.finite_range v).insert 0).prod
    (Set.finite_univ (α := Fin k.n))).image z).insert 0).bddAbove
  apply h.pass R hp
  intro g hg ge gl gr edges
  obtain ⟨v',hv',eq⟩ := transfer edges (c.rebate β x Y) v
  let s : Plan L D := ⟨c,β,e,Y,T,c.winner Y T,t,g,k,x,u,v',J,R,tw⟩
  have hs : s.Valid := by
    refine ⟨h.base, h.fit, h.dual, h.pd.nonneg, hu,
      mul_pos (inv_pos.mpr β.pos) (h.pd u0),
      ht, h.charge, h.reg, h.best, hg, gr, gl, ge, hk,
      fun i hn => ?_, fun h => kl (hn h), fun i j => ?_,
      hr (Set.mem_insert _ _), hc, fun p => ?_⟩
    · rcases hv' i with h|⟨j,h⟩
      · exact h
      · exact h.symm.trans (hv hn j)
    · exact hr (Or.inr ⟨(v' i,j), ⟨hv' i, trivial⟩, rfl⟩)
    · obtain ⟨f,hf,hb,hk,he⟩ := bid p
      exact ⟨f,hf,hb,hk.mono km,he⟩
  rw [← eq]
  have term (i : s.Bin) :
      c.rebate β x Y (v' i) (s.B i) - c.rebate β x Y (v' i) (s.A i) =
      s.mix i - s.fee i * s.mass i := by
    simp only [Plan.mix, Plan.fee, Plan.mass, Plan.offset, Plan.inc, Plan.a, s, rebate,
      HMat.mat_sub, QMat.sub_mul, inner_sub_left]
    ring
  change _ + ∑ i : s.Bin, (c.rebate β x Y (v' i) (s.B i) -
    c.rebate β x Y (v' i) (s.A i)) - _ ≤ _
  simp_rw [term]
  exact knot s hs

end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
