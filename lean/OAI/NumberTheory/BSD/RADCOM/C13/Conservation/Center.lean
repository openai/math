module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Chain
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Marked

/-!
# Quadratic behavior under centering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Function
open scoped RealInnerProductSpace Topology
open QMat (unitRow)

variable {T : Tower} {W : Coh} [W.Linear KB] {d : ℕ} {M : Marks d}
  {A H B : Pen T W.C} {L X Y : HMat ℕ → W.G.Cut}
  {ta tw : ℚ} {a w t : Fin d → ℚ} {i : Fin d} {b Q x y : HMat ℕ}
  {ν : ℝ} {P : ℕ → Partition W}

/-- Context to prove conservation. -/
structure Run (M : Marks d) (B : Pen T W.C) (ta tw : ℚ) : Prop
    extends Ambient M B ta tw where
  engine : Engine B M.markers M.free (M.tail ta tw)
  exp : Expansion B M.markers M.free

theorem EnergyOutput.run [ExpansionService] [RuleService] [T.Laws]
    [W.Strict] [W.Metric] [W.TensorCompat]
    (k : EnergyOutput M B ν P) (h : Ambient M B ta tw) :
    Run M B ta tw := ⟨h,h.both.engine,ExpansionService.expand h.both k.powered⟩

section
variable (M : Marks d)

def vert (i : Fin d) : HMat ℕ := (unitRow (M.Y i)).cross (unitRow M.vl)
def horiz (i : Fin d) : HMat ℕ := (unitRow (M.Z i)).cross (unitRow (M.vr i))

private def dFree (i : Fin d) (a w : ℚ) : HMat ℕ :=
  a • (unitRow M.vl).sq + w • (unitRow (M.vr i)).sq


private def dCross (i : Fin d) (a w : ℚ) : HMat ℕ :=
  a • vert M i + w • horiz M i

/-- The quadratic coefficient when moving one center. -/
def lead (f : HMat ℕ → ℝ) (b : HMat ℕ) (i : Fin d) (a w : ℚ) : ℝ :=
  a * diff f b (unitRow M.vl).sq + w * diff f b (unitRow (M.vr i)).sq -
    (a:ℝ)^2 * q f b (vert M i) (vert M i) -
    (w:ℝ)^2 * q f b (horiz M i) (horiz M i) -
    2 * a * w * q f b (vert M i) (horiz M i)

private theorem move (ht : t i = 0) (r : ℚ) :
    M.center a w (update t i r) =
      M.center a w t +
        ((-r) • dCross M i (a i) (w i) + r^2 • dFree M i (a i) (w i)) := by
  rw [M.center_update_t,ht]
  simp only [zero_smul,sub_zero,QMat.sq_sub,QMat.sq_rat_smul,QMat.cross_rat_smul,
    dCross,dFree,vert,horiz]
  module

end

namespace Run
variable (h : Run M B ta tw)
include h

theorem vert_mem (i) : vert M i ∈ shifts M.markers M.free :=
  h.both.cross (h.marks.rowY _) h.marks.rowVL

theorem horiz_mem (i) : horiz M i ∈ shifts M.markers M.free :=
  h.both.cross (h.marks.rowZ _) (h.marks.rowVR _)

theorem free (hX : Lex B X) : Free B.dom M.markers M.free (B.cutDeg X) :=
  ⟨h.marks.disjoint,fun _ _ _ hb hx hy => h.exp.free hX hy hb hx⟩


private theorem lead_eq (hX : Lex B X) (hb : b ∈ B.dom) (i) (a w : ℚ) :
    lead M (B.cutDeg X) b i a w =
      diff (B.cutDeg X) b (dFree M i a w) -
      q (B.cutDeg X) b (dCross M i a w) (dCross M i a w) := by
  have qd := h.exp.quad hX
  have f := h.free hX
  have vl := h.marks.rowVL.sq.width
  have vr := (h.marks.rowVR i).sq.width
  have p := h.vert_mem i
  have r := h.horiz_mem i
  have ap := (shifts _ _).smul_mem a p
  have wr := (shifts _ _).smul_mem w r
  rw [lead,dFree,dCross,f.add hb (vl.rat_smul _) (vr.rat_smul _),
    f.smul hb vl,f.smul hb vr,
    qd.add_self hb ap wr,qd.smul_self hb p,qd.smul_self hb r,
    qd.smul_left hb p wr,qd.smul_right hb p r]
  ring

theorem center_sub (a w t : Fin d → ℚ) :
    M.center a w t - M.diag a w ∈ shifts M.markers M.free := by
  rw [← h.marks.center_onSet_markers a w t]
  exact sub_shift (h.marks.width_center ..)

theorem center_poly (hX : Lex B X) (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
    (ht : t i = 0) :
    ∃ A : ℝ, ∀ r : ℚ,
      B.cutDeg X (M.center a w (update t i r)) =
        B.cutDeg X (M.center a w t) + r*A +
          (r:ℝ)^2 * lead M (B.cutDeg X) (M.diag a w) i (a i) (w i) := by

  let x := dCross M i (a i) (w i)
  have hx : x ∈ shifts M.markers M.free :=
    add_mem (Submodule.smul_mem _ _ (h.vert_mem _)) (Submodule.smul_mem _ _ (h.horiz_mem _))
  have hy : (dFree M i (a i) (w i)).Width M.free :=
    (h.marks.rowVL.sq.width.rat_smul _).add ((h.marks.rowVR i).sq.width.rat_smul _)
  have hb := h.center ha hw t
  have hd := h.diag ha hw
  have hc := h.center_sub a w t
  refine ⟨-(diff (B.cutDeg X) (M.center a w t) x +
    q (B.cutDeg X) (M.center a w t) x x),fun r => ?_⟩
  have f := h.free hX
  have qd := h.exp.quad hX
  have fe := f.inc hd hc hy
  have qe := qd.const hd hc hx hx
  rw [add_sub_cancel] at fe qe
  rw [move M ht, add_assoc, ← sub_eq_iff_eq_add', ← diff,h.lead_eq hX hd,
    ← fe,← qe,f.add_shift hb ((shifts _ _).smul_mem _ hx) (hy.rat_smul _),
    f.smul hb hy,qd.on_line hb hx,Rat.cast_pow,Rat.cast_neg]
  dsimp only [x]
  ring



omit h in
private theorem poly_bounded {a b c : ℝ} (d : ℝ)
    (h : ∀ r : ℚ, a + r*b + (r:ℝ)^2 * c ≤ d) :
    c ≤ 0 ∧ (0 ≤ c → b = 0) := by
  have hc : c ≤ 0 := by
    suffices 2*c ≤ 0 by linarith
    refine nat_curvature_nonpos (fun n => a + n*b + (n:ℝ)^2 * c) _ (fun n => ?_)
      ⟨d,fun n => by simpa using h n⟩
    apply le_of_eq
    push_cast
    ring
  refine ⟨hc,fun hc' => ?_⟩
  have he := le_antisymm hc hc'
  subst c
  simp only [mul_zero,add_zero] at h
  by_contra hb
  obtain ⟨n,hn⟩ := exists_rat_gt ((d-a)/|b|)
  have k := (div_lt_iff₀ (abs_pos.mpr hb)).mp hn
  rcases le_total 0 b with hp|hp
  · rw [abs_of_nonneg hp] at k
    linarith [h n]
  · rw [abs_of_nonpos hp] at k
    have i := h (-n)
    push_cast at i
    linarith

theorem center_upper (hX : Lex B X) (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) (t) :
    B.cutDeg X (M.center a w t) ≤ W.d (B.obj (M.diag a w)) :=
  (h.engine.interval.put (hX.reg (h.center ha hw t)) (h.put ha hw t)).trans
    (h.conserved ha hw t).le


theorem lead_nonneg (hX : Lex B X) (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
    (low : ∃ C, ∀ t, C ≤ B.cutDeg X (M.center a w t)) (i) :
    0 ≤ lead M (B.cutDeg X) (M.diag a w) i (a i) (w i) := by
  obtain ⟨A,hA⟩ := h.center_poly hX ha hw (t := 0) (i := i) rfl
  obtain ⟨C,hC⟩ := low
  refine neg_nonpos.mp (poly_bounded (a := -B.cutDeg X (M.center a w 0))
    (b := -A) (-C) (fun r => ?_)).1
  have k := hC (update 0 i r)
  rw [hA] at k
  linear_combination k

theorem constant (hX : Lex B X) (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
    (hn : ∀ i, 0 ≤ lead M (B.cutDeg X) (M.diag a w) i (a i) (w i)) (t) :
    B.cutDeg X (M.center a w t) = B.cutDeg X (M.diag a w) := by
  suffices k : ∀ s : Finset (Fin d), ∀ t : Fin d → ℚ, (∀ i, i ∉ s → t i = 0) →
      B.cutDeg X (M.center a w t) = B.cutDeg X (M.diag a w) from
    k Finset.univ t (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    have : t = 0 := funext (fun i => ht i (by simp))
    rw [this,M.center_zero]

  | @insert i s _ ih =>
    intro t ht
    obtain ⟨A,hA⟩ := h.center_poly hX ha hw (update_self i 0 t)
    have k := poly_bounded _ (fun r => (hA r).ge.trans (h.center_upper hX ha hw _))
    have hr := hA (t i)
    rw [k.2 (hn i),le_antisymm k.1 (hn i),mul_zero,mul_zero,add_zero,add_zero,
      update_idem,update_eq_self] at hr
    refine hr.trans (ih _ (fun j hj => ?_))
    by_cases e : j = i
    · rw [e,update_self]
    · rw [update_of_ne e,ht j (by simp [e,hj])]

theorem full_conserved : Amp.Conserved M ta tw (B.cutDeg B.gen.full) :=
  fun ha hw t => by simpa only [deg_full] using h.conserved ha hw t

theorem full_lead_nonneg (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) :
    ∀ i, 0 ≤ lead M (B.cutDeg B.gen.full) (M.diag a w) i (a i) (w i) :=
  h.lead_nonneg h.engine.rule.full.lex ha hw
    ⟨_,fun t => (h.full_conserved ha hw t).ge⟩


omit h in
theorem amp_diff (f : HMat ℕ → ℝ) (b x : HMat ℕ) : Amp.diff₂ f b x = d2 f b x x := by
  rw [Amp.diff₂,d2,diff,diff]
  ring

theorem second (hX : Flat B X) : Amp.Second M B X := by
  intro b hb c hc e i r hr
  dsimp only
  have p := ((h.marks.rowY i).sq.smul hr.le).left (u := M.free)
  rw [amp_diff,amp_diff,h.exp.second hX hb p,h.exp.second hX hc p,e]

theorem primary (hX : Flat B X)
    (hn : ∀ ⦃a w : Fin d → ℚ⦄, (∀ i, ta < a i) → (∀ i, tw < w i) →
      ∀ i, 0 ≤ lead M (B.cutDeg X) (M.diag a w) i (a i) (w i)) :
    Amp.Primary M B ta tw X :=
  ⟨hX.reg,hX.flat,fun ha hw => h.constant hX.lex ha hw (hn ha hw),h.second hX⟩

end Run
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
