module

public import OAI.NumberTheory.BSD.C12.Recover.Series
import OAI.NumberTheory.BSD.C12.Recover.Calibration
import OAI.NumberTheory.BSD.C12.Amp.Witness
import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Deriv

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C12.Recover
open AG AG.Curve C11 MeasureTheory
open scoped Quaternion

variable {a : ℕ}

namespace Core

variable {C : ShaFiniteness.Stage} [C.Full] [C.Tensor] (c : Core C a)

lemma x_zero : c.x 0 = 0 := by simp [x]

lemma x_add (t s : Block a) : c.x (t + s) = c.x t + c.x s := by
  simp [x, add_smul, Finset.sum_add_distrib]

def xHom : Block a →+ Hom c.S.X (Curve auxCurve) :=
  ⟨⟨c.x, c.x_zero⟩, c.x_add⟩

lemma x_single (i : Col a) : c.x (Pi.single i 1) = c.marks i := by
  simp [x, Pi.single_apply, ite_smul]

lemma x₂_left (t : Block a) : c.x₂ t 0 = (c.x t).comp c.p := by
  rw [x₂, x_zero, show (0 : Hom c.S.X (Curve auxCurve)).comp c.q = 0 from rfl, add_zero]

lemma x₂_right (t : Block a) : c.x₂ 0 t = (c.x t).comp c.q := by
  rw [x₂, x_zero, show (0 : Hom c.S.X (Curve auxCurve)).comp c.p = 0 from rfl, zero_add]

lemma theta₂_left (t : Block a) :
    c.theta₂ t 0 = (c.theta t).pull c.p := by
  rw [theta₂, x₂_left]
  rfl

lemma theta₂_right (t : Block a) :
    c.theta₂ 0 t = (c.theta t).pull c.q := by
  rw [theta₂, x₂_right]
  rfl

lemma x₂_witness (t : Block a) (m : ℤ) :
    c.x₂ t 0 - m • c.x₂ 0 t = c.x₂ t (-(m • t)) := by
  have he : c.x (-(m • t)) = -(m • c.x t) :=
    (map_neg c.xHom _).trans (congrArg Neg.neg (map_zsmul c.xHom m t))
  rw [x₂_left, x₂_right, x₂, he, sub_eq_add_neg]
  rfl

def x₂Hom : (Col a ⊕ Col a → ℤ) →+ Hom c.T.X (Curve auxCurve) where
  toFun t := c.x₂ (t ∘ Sum.inl) (t ∘ Sum.inr)
  map_zero' := by
    change c.x₂ 0 0 = 0
    rw [x₂_left, x_zero]
    rfl
  map_add' t s := by
    change c.x₂ ((t ∘ Sum.inl) + _) ((t ∘ Sum.inr) + _) = _
    rw [x₂, x_add, x_add]
    exact add_add_add_comm ((c.x (t ∘ Sum.inl)).comp c.p)
      ((c.x (s ∘ Sum.inl)).comp c.p)
      ((c.x (t ∘ Sum.inr)).comp c.q)
      ((c.x (s ∘ Sum.inr)).comp c.q)

end Core

namespace Series

variable {A : AC} [A.Tensor] {c : Core A.G a} {P : Type*} (u : Series c P)

def experiment : Experiment P a where
  z := u.z
  d i t := (u.unary i).payoff c.snap (c.theta t)
  d₂ i j t :=
    (u.binary i j).payoff c.snap₂ (c.theta₂ (t ∘ Sum.inl) (t ∘ Sum.inr))

lemma d₂_elim (i j) (b b' : Block a) :
    u.experiment.d₂ i j (Sum.elim b b') =
      (u.binary i j).payoff c.snap₂ (c.theta₂ b b') :=
  rfl

lemma tensor_mass (i j) (L M : Line c.S.X)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (u.binary i j).payoff c.snap₂ (L.pull c.p + M.pull c.q) (s ×ˢ t) =
      (u.unary i).payoff c.snap L s * c.snap.mass.real t +
      c.snap.mass.real s * (u.unary j).payoff c.snap M t := by
  obtain ⟨e⟩ := u.tensor i j L M hs ht
  have he := e.mass_eq
  rw [AC.Bundle.mass_tens, (u.primed i).event_rank, (u.primed j).event_rank] at he
  rw [← (u.primed₂ ..).event_mass, ← (u.primed ..).event_mass, ← (u.primed ..).event_mass]
  exact he

variable [CubeAPI]

lemma tests : Tests c.snap.mass u.experiment where
  frame := u.aligned.frame
  nz := u.nz
  unary i := (u.primed i).theta_scores c.xHom
  pair i j := by
    rw [← u.aligned.mass]
    exact (u.primed₂ i j).theta_scores c.x₂Hom
  blocks i j := {
    left b s t hs ht := by
      rw [d₂_elim, c.theta₂_left]
      have h := u.tensor_mass i j (c.theta b) 0 hs ht
      have hz : (u.unary j).payoff c.snap 0 t = 0 :=
        ((u.primed j).degree t).zero
      rw [Line.zero_pull, add_zero, hz, mul_zero, add_zero] at h
      exact h
    right b s t hs ht := by
      rw [d₂_elim, c.theta₂_right]
      have h := u.tensor_mass i j 0 (c.theta b) hs ht
      have hz : (u.unary i).payoff c.snap 0 s = 0 :=
        ((u.primed i).degree s).zero
      rw [Line.zero_pull, zero_add, hz, zero_mul, zero_add] at h
      exact h
  }
  obs i j t s hs := by
    have mp : Measurable (photo (a := a)) := continuous_photo.measurable
    rw [← u.aligned.mass]
    change (u.binary i j).payoff _ _ _ = _
    rw [← (u.primed₂ ..).payoff_map mp _ hs,
      u.aligned.photo, BLex.Form.payoff, (u.test ..).price _ _ _ hs,
      ← u.aligned.photo, Label.mass_map _ mp]
    exact setIntegral_map hs
      ((continuous_photo_eval ..).norm.pow 2).aestronglyMeasurable
      mp.aemeasurable

/-! ### Slope resolution -/

private lemma witness (i j : P) (t : Block a) (k m : ℤ) (hm : 0 < m)
    (s) (hs : MeasurableSet s) :
    let b := ((u.event i s).sec (k • c.theta t)).bundle
    c.snap.mass.real s * b.residual ≤ |(k : ℝ)| *
      (18 * m *
        (u.experiment.d₂ i j (Sum.elim t (-(m • t))) (s ×ˢ s) +
         u.experiment.d₂ i j (Sum.elim 0 t) (s ×ˢ s))) := by
  dsimp only
  obtain ⟨e⟩ := u.tensor i j (k • c.theta t) (-(k • (m^2 • c.theta t))) hs hs
  rw [Line.zsmul_pull, Line.neg_pull, Line.zsmul_pull, Line.zsmul_pull,
      ← sub_eq_add_neg, ← smul_sub, ← c.theta₂_left, ← c.theta₂_right] at e
  have ha := (u.primed₂ i j).event (s ×ˢ s)
  have he := BLex.Exact.scaled_witness ha.exact ha.lines
    (AC.Bundle.Semistable.residual_eq ha.neutral)
    (c.x₂ t 0) (c.x₂ 0 t) hm k e
  have delta (b b') :
      ((u.primed₂ i j).act.event (s ×ˢ s)).toBLex.delta ((θ auxCurve).pull (c.x₂ b b')) =
        u.experiment.d₂ i j (Sum.elim b b') (s ×ˢ s) :=
    (sub_eq_self.mpr ha.mass_zero).trans ((u.primed₂ i j).event_mass ..)
  rw [(u.primed j).event_rank, c.x₂_witness, delta, delta] at he
  exact he

omit [CubeAPI] in
private lemma residual_calc {a b r m k c : ℝ} (hr : 0 < r)
    (h : r * c ≤ k * (18 * m * (a + b))) :
    c / r ≤ (k * 18) * m * (b / (r*r) + a / (r*r)) := by
  rw [← add_div, ← mul_div_assoc]
  have e : c / r = r*c / (r*r) := (mul_div_mul_left c r hr.ne').symm
  rw [e]
  exact div_le_div_of_nonneg_right (h.trans_eq (by ring)) (mul_pos hr hr).le

variable {Q : Multi a → ℝ}

lemma resolved (h : Calibration c.snap.mass u.experiment Q) (i : P) (t : Block a) (k : ℤ) :
    ((u.unary i).sec (k • c.theta t)).bundle.D.Resolved
      (c.F.label c.snap (.ofVB (k • c.theta t).vb))
      (fun y => k * Q (anchor (u.z i) y (rvec t))) := by
  apply h.resolved (AC.Bundle.closed_D _).regularUSC ((u.primed i).act.label _)
    ((u.primed i).label_mass _) i t k (|(k : ℝ)| * 18)
  · intro s _
    exact (((u.primed i).degree s).zsmul k (c.theta t)).trans (zsmul_eq_mul _ _)
  intro m hm
  obtain ⟨j, hj⟩ := u.scale i m hm
  refine ⟨j, hj, ?_⟩
  intro s hs hs0
  apply residual_calc hs0
  rw [← (u.primed i).act.event_call]
  have w := u.witness i j t k m hm s hs
  dsimp only [event, AC.Bundle.residual] at w
  have mass :
      (((u.primed i).act.event s).sec (k • c.theta t)).bundle.mass =
        (u.unary i).payoff c.snap (k • c.theta t) s :=
    (u.primed i).event_mass ..
  rw [mass, (u.primed i).event_rank] at w
  exact w

lemma normalized (h : Calibration c.snap.mass u.experiment Q) :
    Q = fun w => ‖w‖^2 := by
  obtain ⟨i,j,hi,hj,hc⟩ := u.compare
  apply h.is_norm i
  intro t
  change ∃ S, Dense S ∧ ∀ r ∈ S,
    (∫ y, max (Q (anchor (u.z i) y (rvec t)) - r) 0 ∂c.snap.mass) ≤
    ∫ y, max (‖Roster.eval (u.z i) t y.1‖^2 - r) 0 ∂c.snap.mass
  rw [hi]
  let b n := ((u.unary n).sec (c.theta t)).bundle
  let x := c.F.label c.snap (.ofVB (c.theta t).vb)
  let f (y : Snapshot a) := Q (anchor 1 y (rvec t))
  have hres n (hn : u.z n = 1) : (b n).D.Resolved x f := by
    have h' := u.resolved h n t 1
    rw [one_zsmul, hn, Int.cast_one] at h'
    simpa only [one_mul] using h'
  refine ⟨_, (b i).D.countable_not_differentiableAt_call.dense_compl (𝕜 := ℝ), ?_⟩
  intro r hr
  have hd : DifferentiableAt ℝ (b i).D.call r := not_not.mp hr
  have e : x.ev {y | r ≤ f y} = x.ev {y | r < f y} :=
    ((hres i hi).weak r).symm.trans
      (((b i).closed_D.differentiableAt_call_iff).mp hd |>.trans ((hres i hi).strict r))
  obtain ⟨v,hv⟩ := u.aligned.shared (.ofVB (c.theta t).vb) {y | r < f y}
  calc
    _ = (b i).call r := by
      have hx : x.mass = c.snap.mass := (u.primed i).label_mass _
      rw [← hx]
      exact ((hres i hi).call r).symm
    _ ≤ ∫ y, max (‖Roster.eval 1 t y‖^2 - r) 0 ∂c.Y.mass :=
      hc t r v
        (hv.trans ((hres i hi).strict r).symm)
        (hv.trans <| e.symm.trans ((hres i hi).weak r).symm)
        (hv.trans ((hres j hj).strict r).symm)
        (hv.trans <| e.symm.trans ((hres j hj).weak r).symm)
    _ = _ := by
      rw [← u.aligned.roster, Label.mass_map _ measurable_fst]
      exact integral_map measurable_fst.aemeasurable
        ((((continuous_roster ..).norm.pow 2).sub continuous_const).max
          continuous_const).aestronglyMeasurable

lemma calibration : Calibration c.snap.mass u.experiment (fun w => ‖w‖^2) := by
  obtain ⟨i, _⟩ := u.compare
  obtain ⟨Q,h⟩ := u.tests.calibration i
  exact (u.normalized h) ▸ h

public lemma precise {v ε s} (hs : TightEvent c.snap.mass v ε s) :
    u.Precise v ε s where
  measurable := hs.meas
  pos := hs.pos
  unary i ℓ k := by
    have h := hs.window k (u.z i) ℓ (u.resolved u.calibration i (Pi.single ℓ 1) k)
    rw [← (u.primed i).act.event_call, ← (u.primed i).act.event_put,
      Core.theta, Core.x_single] at h
    exact h
  binary i j ℓ ℓ' := by
    have h := u.calibration.tight_pair hs i j ℓ ℓ'
    rw [d₂_elim, ← (u.primed₂ i j).event_mass, Core.theta₂, Core.x₂, Core.x_single,
      Core.x_single] at h
    exact h

/-- A single target roster with arbitrarily precise event specialization,
simultaneously for all probes and pairs. -/
public theorem exists_precise :
    ∃ v, LinearIndependent ℝ v ∧ ∀ ε, 0 < ε → ∃ s, u.Precise v ε s := by
  obtain ⟨v,hv,ht⟩ := u.aligned.frame.exists_tight
  exact ⟨v,hv, fun ε hε => (ht ε hε).imp fun _ => u.precise⟩

end Series
end OAI.NumberTheory.BSD.C12.Recover
