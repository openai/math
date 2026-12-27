module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.InterpolationUpper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P1

namespace Profile

variable {a M r : ℝ} {p : Profile} {F : Level}

lemma factors_signal_iff :
    Function.FactorsThrough p.signal F.res ↔ p.AtLevel F := by
  constructor
  · intro h x y he
    have ht : x.t = y.t := by simpa using congrArg TimeType.t he
    have hs := congrFun (h (show F.res x.g = F.res y.g from congrArg TimeType.g he)) x.t
    rw [signal, signal, ht] at hs
    have hs' := mul_left_cancel₀ (Real.exp_ne_zero _) hs
    have hx : (⟨y.t, x.g⟩ : TimeAxis) = x := TimeType.ext ht.symm rfl
    rwa [hx] at hs'
  · intro h g g' he
    funext x
    exact congrArg (Real.exp (x / 2) * ·) (h (TimeType.ext rfl he))

lemma AtLevel.factors_signal (h : p.AtLevel F) : Function.FactorsThrough p.signal F.res :=
  factors_signal_iff.mpr h

private lemma _hull_nonneg (hb : Bound a M p) : 0 ≤ M :=
  (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans (hb 1)

/-- Smooth majorant by taking suprema in small intervals and mollifying.
Use with `0 < r`. -/
def hull (p : Profile) (r : ℝ) : Seam :=
  if hr : 0 < r then
    Seam.ofSignal (fun g => smoothHull r (p.signal g))
      (by
        obtain ⟨F, hF⟩ := p.level
        exact ⟨F, fun _ _ h => congrArg _ (hF.factors_signal h)⟩)
      (by
        obtain ⟨a, ha, M, hb⟩ := p.tail
        exact ⟨a, ha, (decay_smoothHull (fun g x => hb ⟨x,g⟩) (by linarith)
          (_hull_nonneg hb) hr).1⟩)
  else 0

lemma AtLevel.hull (hp : p.AtLevel F) (r : ℝ) : (p.hull r).AtLevel F := by
  unfold Profile.hull
  split
  · exact Seam.atLevel_ofSignal (fun _ _ h => congrArg _ (hp.factors_signal h))
  · exact AtLevel.zero

lemma hull_signal (p : Profile) (hr : 0 < r) :
    (p.hull r).signal = fun g => smoothHull r (p.signal g) := by
  rw [hull, _root_.dite_eq_left hr, Seam.signal_ofSignal]

lemma signal_bounded (p : Profile) (g : GQ) : ∃ M, ∀ x, |p.signal g x| ≤ M := by
  obtain ⟨a, ha, M, hb⟩ := p.tail
  refine ⟨M, fun x => le_trans ?_ (hb ⟨x,g⟩)⟩
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg (by linarith) (abs_nonneg _)))

lemma le_hull (p : Profile) (hr : 0 < r) : p ≤ (p.hull r).toProfile := by
  intro z
  apply le_of_mul_le_mul_left _ (Real.exp_pos (z.t / 2))
  change p.signal z.g z.t ≤ (p.hull r).signal z.g z.t
  rw [hull_signal p hr]
  exact le_smoothHull (p.signal_bounded z.g) hr z.t

lemma hull_support {z : TimeAxis} (h : p.hull r z ≠ 0) :
    ∃ x, dist x z.t < r ∧ p ⟨x, z.g⟩ ≠ 0 := by
  have hr : 0 < r := by
    by_contra hn
    exact h (by rw [hull, _root_.dite_eq_right hn]; rfl)
  have hs : (p.hull r).signal z.g z.t ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) h
  rw [hull_signal p hr] at hs
  obtain ⟨x, hx, hs'⟩ := smoothHull_support (p.signal_bounded z.g) hr hs
  exact ⟨x, hx, right_ne_zero_of_mul hs'⟩

lemma hull_supp {L : ℝ} (hs : ∀ z, p z ≠ 0 → |z.t| ≤ L) {z : TimeAxis} (hz : p.hull r z ≠ 0) :
    |z.t| ≤ r + L := by
  obtain ⟨x, hx, hn⟩ := hull_support hz
  rw [dist_comm, Real.dist_eq] at hx
  simpa using (abs_sub_le z.t x 0).trans (add_le_add hx.le (by simpa using hs _ hn))

lemma Compact.hull (hp : p.Compact) (r : ℝ) : (p.hull r).Compact := by
  obtain ⟨_, hs⟩ := hp
  exact ⟨_, fun _ => hull_supp hs⟩

@[simp] lemma hull_zero (r : ℝ) : hull 0 r = 0 := by
  ext z
  by_contra hn
  obtain ⟨_, _, h⟩ := hull_support hn
  exact h rfl

lemma decay_hull (hb : Bound a M p) (ha : 0 ≤ a) (hr : 0 < r) :
    (p.hull r).HasDecay a ∧
    ∀ k, (p.hull r).decayNorm a k ≤
      hullCost k * (max 1 r⁻¹)^k * Real.exp (a * r) * M := by
  simp only [HasDecay, decayNorm, hull_signal p hr]
  exact decay_smoothHull (fun g x => hb ⟨x,g⟩) ha (_hull_nonneg hb) hr

end Profile

variable {I : Type} {u : I → ℝ}

lemma Profile.ctrlDecay_hull {p : I → Profile} {a : ℝ} {M r : I → ℝ}
    (hp : ∀ i, Bound a (M i) (p i)) (ha : 0 ≤ a) (hM : ExpLin u M)
    (hr : ∀ i, 0 < r i) (hlin : Lin u r) (hinv : ExpLin u (fun i => (r i)⁻¹)) :
    Seam.CtrlDecay u (fun i => (p i).hull (r i)) a where
  decay i := (decay_hull (hp i) ha (hr i)).1
  norm k := Seam.expLin_norm_of_le
    (((ExpLin.const u (hullCost k)).mul (((ExpLin.const u 1).max hinv).pow k) |>.mul
      (hlin.const_mul a).exp).mul hM)
    (fun i => (decay_hull (hp i) ha (hr i)).2 k)

namespace Seam

/-- Canonical smooth majorant (of both signs). -/
def upper (p : Seam) : Seam := (|p.toProfile|).hull 1

lemma le_upper (p : Seam) : p ≤ p.upper :=
  (le_abs_self p.toProfile).trans (Profile.le_hull _ zero_lt_one)

lemma neg_le_upper (p : Seam) : -p ≤ p.upper :=
  (neg_le_abs p.toProfile).trans (Profile.le_hull _ zero_lt_one)

lemma upper_nonneg (p : Seam) : 0 ≤ p.upper :=
  (abs_nonneg p.toProfile).trans (Profile.le_hull _ zero_lt_one)

@[simp] lemma upper_zero : upper 0 = 0 := by simp [upper]

lemma atLevel_upper {p : Seam} {F : Level} (hp : p.AtLevel F) :
    p.upper.AtLevel F :=
  hp.abs.hull 1

lemma upper_support {p : Seam} {z : TimeAxis} (h : p.upper z ≠ 0) :
    ∃ x, dist x z.t < 1 ∧ p ⟨x, z.g⟩ ≠ 0 := by
  simpa using Profile.hull_support h

lemma upper_supp {p : Seam} {L : ℝ} (hs : ∀ z, p z ≠ 0 → |z.t| ≤ L)
    {z : TimeAxis} (hz : p.upper z ≠ 0) : |z.t| ≤ 1 + L :=
  Profile.hull_supp (by simpa) hz

lemma compact_upper {p : Seam} (hp : p.Compact) : p.upper.Compact := by
  obtain ⟨_,hs⟩ := hp
  exact ⟨_, fun _ => upper_supp hs⟩

lemma decay_upper {p : Seam} {a M : ℝ} (hb : Profile.Bound a M p)
    (ha : 0 ≤ a) :
    p.upper.HasDecay a ∧ ∀ k, p.upper.decayNorm a k ≤ hullCost k * Real.exp a * M := by
  simpa [upper] using Profile.decay_hull
    (show Profile.Bound a M (|p.toProfile|) from hb.mono_fun (by simp)) ha zero_lt_one

lemma Short.upper {p : I → Seam} (hp : Short u p) : Short u (fun i => (p i).upper) := by
  obtain ⟨_, hl, hs⟩ := hp
  exact ⟨_, (Lin.const u 1).add hl, fun i _ => upper_supp (hs i)⟩

lemma CtrlDecay.upper {p : I → Seam} {a : ℝ} (hp : CtrlDecay u p a) (ha : 0 ≤ a) :
    CtrlDecay u (fun i => (p i).upper) a where
  decay i := (decay_upper (hp.decay i).bound ha).1
  norm k := expLin_norm_of_le ((ExpLin.const u (hullCost k * Real.exp a)).mul (hp.norm 0))
    (fun i => (decay_upper (hp.decay i).bound ha).2 k)

end Seam

lemma Controlled.upper {p : I → Seam} (hp : Controlled u p) :
    Controlled u (fun i => (p i).upper) := by
  obtain ⟨⟨F,hF⟩, _, ha, hp⟩ := hp
  exact ⟨⟨F, fun i => Seam.atLevel_upper (hF i)⟩, _, ha, hp.upper (by linarith)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
