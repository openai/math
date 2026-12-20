module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Reading

/-! # Payment by cell subdivision -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}


lemma Away.measure_split {U : Set F.M} (h : Away U) (f : Fence F.M) :
    (Λ _).real (U ∩ f.side) + (Λ _).real (U ∩ f.flip.side) ≤ (Λ _).real U := by
  have dis : Disjoint (U ∩ f.side) (U ∩ f.flip.side) :=
    f.disjoint.mono Set.inter_subset_right Set.inter_subset_right
  rw [← measureReal_union dis (h.half ..).meas
    (h.half ..).finite.ne (h.half ..).finite.ne]
  exact measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left) h.finite.ne

namespace Sat
variable {s : Sat u} {v : View F x r}


/-- Guarded representative of a projection. -/
structure Piece (s : Sat u) (v : View F x r) (a : (v.model s).A)
    (U : Set F.M) (z : s.R) : Prop where
  guards : ∃ t, Plan U t ∧ s.Guards F.site t z
  reads : s.Reads v.place z ((v.model s).act.e v.base U a)

variable {a : (v.model s).A} {U V : Set F.M} {z : s.R}

lemma Reads.piece (v : View F x r) {a} (h : s.Reads v.place z a) :
    s.Piece v a Set.univ z where
  guards := ⟨_,.start, by simp [Guards]⟩
  reads := by rw [Action.univ]; exact h

namespace Piece

lemma cell (h : s.Piece v a U z) : IsCell U :=
  let ⟨_,plan,_⟩ := h.guards; plan.cell

lemma eval (h : s.Piece v a U z) : s.Eval (F.site x) z := by rw [v.here]; exact h.reads.eval

lemma norm (h : s.Piece v a U z) :
    ‖s.den (F.site x) z‖ = ‖(v.model s).act.e v.base U a‖ := by rw [v.here]; exact h.reads.norm

lemma le (h : s.Piece v a U z) : ‖s.den (F.site x) z‖ ≤ ‖a‖ := by
  rw [h.norm]; exact (v.model s).contraction v.base h.cell a


private lemma part (h : s.Piece v a U z) {t} (plan : Plan V t) (sub : V ⊆ U)
    {W l} (plan' : Plan W l) (dis : Disjoint W V)
    {y w} (eq : z = y + w)
    (ey : s.Eval (F.site x) y) (gy : s.Guards F.site t y)
    (ew : s.Eval (F.site x) w) (gw : s.Guards F.site l w) :
    s.Piece v a V y := by
  rw [v.here] at ey ew
  have e := h.reads.proj v plan.cell ey
    (proj_guards _ plan ey gy [w] (by simpa) (by
      simpa using (show s.Eval r w ∧ _ from ⟨ew,_,_,plan',dis,gw⟩)))
  rw [Action.inter _ v.base plan.cell h.cell, Set.inter_eq_left.mpr sub] at e
  exact ⟨⟨_,plan,gy⟩,e⟩


lemma cut (h : s.Piece v a U z) (f : Fence F.M) (ok : 0 ∈ U → f.b ≠ 0)
    {P} (cp : s.Captures F.site z P) :
    ∃ y w, z = y + w ∧
      s.Piece v a (U ∩ f.side) y ∧ s.Piece v a (U ∩ f.flip.side) w ∧ P y ∧ P w ∧
      s.Steep F.site x f y ∧ s.Steep F.site x f.flip w := by
  obtain ⟨t,plan,g⟩ := h.guards
  have c : IsCut U f.u f.b := ⟨h.cell,f.ne,ok⟩
  obtain ⟨_,_,eq,⟨⟨ey,gy⟩,py⟩,⟨⟨ew,gw⟩,pw⟩,ky,kw⟩ :=
    ((h.eval.capture.and g.capture).and cp).split (frame_isChart F) f h.eval
  have d : Disjoint (U ∩ f.side) (U ∩ f.flip.side) :=
    f.disjoint.mono Set.inter_subset_right Set.inter_subset_right
  have gy' := guards_insert.mpr ⟨⟨_,ky⟩,gy⟩
  have gw' := guards_insert.mpr ⟨⟨_,kw⟩,gw⟩
  exact ⟨_,_,eq,h.part (plan.cut f c) Set.inter_subset_left
    (plan.cut f.flip c.flip) d.symm eq ey gy' ew gw',
    h.part (plan.cut f.flip c.flip) Set.inter_subset_left (plan.cut f c) d
      (eq.trans (add_comm ..)) ew gw' ey gy',py,pw,ky,kw⟩


variable {b : ℝ} {y : F.M}

private lemma spend_away
    (h : s.Piece v a U z) (hU : Away U) (hy : s.Eval (F.site y) z) (hne : y ≠ x)
    (ha : ‖a‖ ≤ 1)
    (value : ∀ V ⊆ U, Away V → ∀ d : ℝ, 0 < d → (∀ q ∈ V, d ≤ b + ⟪y-x,q⟫) →
      ‖(v.model s).act.e v.base V a‖ ≤ exp (-d))
    (M : ℝ) (bd : ∀ q ∈ U, b + ⟪y-x,q⟫ ≤ M) :
    s.Spends (s.taps (flat (F.site y) b) z) 0 := by
  have tend : Tendsto (fun e : ℝ => (Λ _).real U * e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id'.mpr nhdsWithin_le_nhds).const_mul ((Λ _).real U)
  refine Spends.limit tend ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  obtain ⟨n,hn⟩ := exists_nat_gt (M/e)
  rw [div_lt_iff₀ he] at hn
  replace bd : ∀ q ∈ U, b + ⟪y-x,q⟫ ≤ (n+1:ℝ)*e := by
    intro q hq; linarith [bd q hq]
  clear tend M hn

  induction n generalizing U z with
  | zero =>
    obtain ⟨_,plan,g⟩ := h.guards
    exact g.spends (frame_isChart F) plan hU.not_zero h.eval hy (a:=0)
      (by simpa using h.le.trans ha) he.le (by simpa using bd)
  | succ n ih =>
    let d := (n+1:ℝ)*e
    have dp : 0 < d := mul_pos (by positivity) he
    let f : Fence F.M := ⟨y-x,d-b,sub_ne_zero.mpr hne⟩
    obtain ⟨l,w,eq,hl,hw,yl,yw,_⟩ := h.cut f (by simp [hU.not_zero]) hy.capture
    have left := ih hl (hU.half ..) yl
      (fun V sub => value V (sub.trans Set.inter_subset_left))
      (fun q hq => by
        have : ⟪y-x,q⟫ < d - b := hq.2
        change _ ≤ d; linarith)
    obtain ⟨_,plan,g⟩ := hw.guards
    have away : Away (U ∩ f.flip.side) := hU.half ..
    have right := g.spends (frame_isChart F) plan away.not_zero hw.eval yw
      (a:=d) (b:=b)
      (hw.norm.le.trans (value _ Set.inter_subset_left away d dp (fun q hq => by
        have : ⟪-(y-x),q⟫ < -(d-b) := hq.2; rw [inner_neg_left] at this; linarith)))
      he.le (fun q hq => (bd q hq.1).trans (by simp [d]; linarith))
    rw [eq]
    refine (left.tapAdd right).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hU.measure_split f) he.le


/-- Pay a displaced tap for free, when subcell values meet the line. -/
lemma spend (h : s.Piece v a U z) (gap : 0 ∈ U → b < 0)
    (hy : s.Eval (F.site y) z) (hne : y ≠ x)
    (ha : ‖a‖ ≤ 1)
    (value : ∀ V ⊆ U, Away V → ∀ d : ℝ, 0 < d → (∀ q ∈ V, d ≤ b + ⟪y-x,q⟫) →
      ‖(v.model s).act.e v.base V a‖ ≤ exp (-d))
    (M : ℝ) (bd : ∀ q ∈ U, b + ⟪y-x,q⟫ ≤ M) :
    s.Spends (s.taps (flat (F.site y) b) z) 0 := by
  by_cases hz : 0 ∉ U
  · exact h.spend_away ⟨h.cell,hz⟩ hy hne ha value M bd
  obtain ⟨c,hc,hc'⟩ := exists_between (neg_pos.mpr (gap (not_not.mp hz)))
  let f : Fence F.M := ⟨y-x,c,sub_ne_zero.mpr hne⟩
  obtain ⟨l,w,eq,hl,hw,yl,yw,_⟩ := h.cut f (fun _ => hc.ne') hy.capture
  have left : s.Tapped (flat (F.site y) b) l := by
    obtain ⟨_,plan,g⟩ := hl.guards
    refine yl.tap ((g.transport (frame_isChart F) plan hl.eval yl (d:=c)
      (fun q hq => le_of_lt hq.2)).trans_lt ?_)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (hl.le.trans ha)).trans_lt
      (Real.exp_lt_exp.mpr hc')
  have aw : Away (U ∩ f.flip.side) :=
    ⟨hw.cell, fun e => (neg_lt_zero.mpr hc).not_gt (f.flip.zero_mem.mp e.2)⟩
  have right := hw.spend_away aw yw hne ha
    (fun V sub => value V (sub.trans Set.inter_subset_left)) M (fun q hq => bd q hq.1)
  rw [eq]
  simpa only [zero_add] using left.spends.tapAdd right

end Piece


/-! ## Two-sided splits -/

variable {o d : F.M}

/-- If the sum is center-evaluable and each piece is evaluable
on its own side (of two opposite rays), both pieces are
center-evaluable. -/
lemma Eval.both {l w : s.R}
    (h : s.Eval (F.site o) (l+w)) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hl : s.Eval (F.site (o + t • d)) l)
    (hw : s.Eval (F.site (o + r • -d)) w) :
    s.Eval (F.site o) l ∧ s.Eval (F.site o) w := by
  by_cases hd : d = 0
  · simp [hd] at hl hw; exact ⟨hl,hw⟩
  let f : Fence F.M := ⟨d,0,hd⟩
  obtain ⟨y,z,e,ey,ez,ky,kz⟩ := h.capture.split (frame_isChart F) f h
  have el : s.Eval (F.site (o + t • d)) (l-y) :=
    hl.sub (ey.steep (frame_isChart F) ky ht.le)
  have ew : s.Eval (F.site (o + r • -d)) (l-y) := by
    rw [show l-y = z-w by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]]
    exact (ez.steep (frame_isChart F) kz hr.le).sub hw
  have pos := add_pos ht hr
  have hx := el.blend (frame_isChart F) ew (v:=t/(t+r))
    ⟨by positivity, (div_le_one pos).mpr (by linarith)⟩
  have eq : (1 - t/(t+r)) • (o + t • d) + (t/(t+r)) • (o + r • -d) = o := by
    match_scalars <;> field_simp <;> ring
  rw [eq] at hx
  have el : s.Eval (F.site o) l := by simpa using hx.add ey
  exact ⟨el, by simpa using h.sub el⟩


lemma Reads.tap_proj (v : View F x r)
    {a} (h : s.Reads v.place z a) (hU : IsCell U)
    {y : F.M} {b d : ℝ} (src : s.Tapped (flat (F.site y) b) z)
    (dom : ∀ q ∈ U, d ≤ b + ⟪y-x,q⟫) :
    ‖(v.model s).act.e v.base U a‖ ≤ exp (-d) := by
  rw [← h.eq, v.project_dense s hU]
  change ‖s.dense _ _‖ ≤ _
  rw [norm_dense]
  exact Sat.tap_proj _ hU h.eval src (fun q hq => by
    have := dom q hq
    change d + ⟪x-y,q⟫ ≤ _
    rw [← neg_sub y x,inner_neg_left]
    linarith)
