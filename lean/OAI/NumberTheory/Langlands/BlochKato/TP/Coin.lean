module

import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Deck.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Erode
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid

/-!
# Paying the joint fee

To estimate gap with two simultaneous prior rectangles, erode
their priors on the first tape. After insertion both coherent
representatives land modulo ink in the same darkening. Moreover
each already fills the ambient generically in combination with
ink, so the afterimage of this sum with darkening is controlled.
This reduces payment to the Euler difference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith Filter _root_.Topology
open scoped NNReal

namespace Deck

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [PriorAPI] [SendAPI]
    {q : LieQuotient T.K}
attribute [local instance] MasterAPI.ambient
variable {e : T.Active true} [e.Valid] {d : e.Diagonal}
    (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    {a b : Pole T.K} {f : Profile T.K} {E : ℝ}

include hx

lemma sent_len :
    e.R.rk (X.send e).source.obj = X.w := by
  let := e.tower_valid
  have h := (X.send e).top_rk hx
  rw [Sb.rk_top] at h
  exact (X.send e).source.rank_eq_rk.symm.trans h

omit hx [PriorAPI] [SendAPI] in
private lemma coeff {a b c z : ℝ}
    (h : ∀ᶠ w in atTop, c + w * a ≤ b * (w - z)) : a ≤ b := by
  by_contra! p
  obtain ⟨w,h₁,h₂⟩ := (h.and (eventually_gt_atTop ((-(b*z)-c)/(a-b)))).exists
  linarith only [h₁, (div_lt_iff₀ (sub_pos.mpr p)).mp h₂]

lemma fills (h : Festival d) (tr : TransitLaw T)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (hf : GentleAt q f) (t : X.Ticket f E)
    (small : f.mass ≤ X.free a) :
    X.w ≤ e.R.rk ((X.gate d hx a b) ⊔ X.dye e f).obj := by
  have va : 0 ≤ X.free a := f.mass_nonneg.trans small
  have ga : e.R.rk (X.gate d hx a b).obj = X.free a := by
    rw [gate_eq d _ _ ha hb.nonneg, Form.rk_eclipse (coat_nonpos d hb.nonneg),
      white, (X.bright_clear hx ha).asRat.rk_at_sat]
    change rk (X.bright e hx a) = _
    rw [← (X.step_prior hx ha).rank,
      X.prior_rk hx ha]
    exact max_eq_left va
  let z := Pole.width b + f.moment
  have s : e.R.rk ((X.gate d hx a b) ⊓ X.dye e f).obj ≤ X.free a - f.mass := by
    apply coeff (z := z) (c := e.R.deg ((X.gate d hx a b) ⊓ X.dye e f).obj)
    filter_upwards [eventually_ge_atTop z] with w hw
    let Z := X.resize w
    have iz : Pole.width b ≤ w := (le_add_of_nonneg_right f.moment_nonneg).trans hw
    have vb : 0 ≤ Z.free b := sub_nonneg.mpr iz
    obtain ⟨s⟩ := h Z (hb.width_nonneg.trans iz)
    have m := (s.pair hx ha hb).inf (s.diagonal hx hf t.rational)
    calc
      _ ≤ e.R.capacity Z.w _ := e.R.chi_le_capacity Z.w ((X.gate d hx a b) ⊓ X.dye e f).obj
      _ = rk (X.Z Z f a b) := m.rk_eq.symm
      _ ≤ max (X.free a - f.mass) 0 * max (Z.free b - f.moment) 0 := by
        rw [tr.bill X Z hf ha hb va vb]
        exact J_upper _ _ va vb hf.onLevel hf.continuous
      _ = _ := by
        rw [max_eq_left (sub_nonneg.mpr small), show Z.free b - f.moment = w-z from sub_sub ..,
          max_eq_left (sub_nonneg.mpr hw)]
  have p := e.R.rk_sup_add_rk_inf (X.gate d hx a b) (X.dye e f)
  rw [ga, X.dye_rank e t.rational, t.rank] at p
  linarith only [s,p]

include hy in
lemma charge (h : Festival d) (tr : TransitLaw T)
    {a' b' j : Pole T.K} (hj : 0 ≤ j)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (ha' : Pole.Valid q a') (hb' : Pole.Valid q b')
    (hf : GentleAt q f) (t : X.Ticket f E)
    (small : f.mass ≤ X.free a) (wide : Pole.width b ≤ Y.w)
    (p : X.gate d hx a b ≤ X.soot d j ⊔ X.dye e f)
    (p' : X.gate d hx a' b' ≤ X.soot d j ⊔ X.dye e f) :
    gap (X.box Y a b ⊔ X.box Y a' b') (X.J Y f) ≤
      (Y.w - Pole.width j) * f.mass + (X.w - f.mass) * f.moment + E := by
  obtain ⟨s⟩ := h Y hy
  refine ((s.pair hx ha hb).price (s.pair hx ha' hb') (s.diagonal hx hf t.rational)
    p p' le_sup_right).trans ?_
  have le := sup_le p (le_sup_right (b := X.dye e f))
  have k : afterimage Y.w (X.soot d j ⊔ X.dye e f) ≤ afterimage Y.w (X.dye e f) := by
    have u := e.R.rk_mono (le_top (a := X.soot d j ⊔ X.dye e f))
    rw [Arith.rk_top, X.sent_len hx] at u
    refine (afterimage.reverse _ le ((e.R.rk_mono le).antisymm
      (u.trans (X.fills hx h tr ha hb hf t small)))).trans ?_
    simpa [X.gate_fade d hx ha hb.nonneg wide] using
      afterimage.sup_le Y.w (X.gate d hx a b) (X.dye e f)
  have v := coat_nonpos d hj
  have sj : e.R.chi Y.w (X.soot d j).obj = (Y.w - Pole.width j) * X.w := by
    rw [soot, ← (X.send e).source.eclipse_top v, Shade.chi v, Arith.chi_top, chi,
      ((X.send e).neutral hx).obj.deg, X.sent_len hx, coat_deg d hj, zero_add]
    rfl
  have meet : X.soot d j ⊓ X.dye e f = (coat d j).eclipse (X.dye e f) :=
    ((X.send e).source.eclipse_sat v _ (dye_sat e t.rational)).symm
  have bill := e.R.chi_sup_add_chi_inf Y.w (X.soot d j) (X.dye e f)
  have low := (Shade.chi v (X.dye e f) Y.w).trans (X.dye_chi e t.rational _)
  rw [coat_deg d hj, t.chi, ← meet] at low
  unfold afterimage at k
  linarith only [k,sj,bill,low]

/-- Apply the first-coordinate erosion, tint by the second fee. -/
lemma alongside [d.Good]
    {r j : Pole T.K} (ha : Pole.Valid q a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hj : 0 ≤ j)
    (le : j ≤ b+r)
    (on : OnLevel q f)
    (t : X.Ticket f E)
    (melt : Erode.Melt q a r (drop q f)) :
    X.gate d hx a b ≤ X.soot d j ⊔ X.dye e f := by
  have gm : X.white e hx a ≤ X.soot d r ⊔ X.dye e f := by
    rw [sup_comm]
    exact melt d X hx (on.mass_drop.le.trans t.width.le) t.rational
  rw [gate_eq d X hx ha hb]
  apply ((coat d b).eclipse_monotone gm).trans
  rw [Form.eclipse_sup]
  refine sup_le_sup ?_ (Form.eclipse_le ..)
  rw [soot, ← (X.send e).source.eclipse_top (coat_nonpos d hr),
    ← Form.add_eclipse (coat_nonpos d hb) (coat_nonpos d hr), ← coat_add d hb hr,
    (X.send e).source.eclipse_top (coat_nonpos d (add_nonneg hb hr))]
  exact (X.send e).source.dark_mono (coat_anti d hj le) (coat_nonpos d hj)

end Deck

namespace Tiny
variable {B : Base} {T : Tower B} [SecondCountableTopology T.K]
  {q : LieQuotient T.K}

lemma small (x : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ c : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), (c : ℝ) * x < a := by
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (NNReal.continuous_coe.mul continuous_const).continuousAt.eventually
    (gt_mem_nhds (by simpa))

lemma rays {P : Profile q.G → Prop} (h : ∀ᶠ f in Profile.thin q.G, P f) :
    ∃ V ∈ 𝓝 (1 : TimeGroup q.G), ∀ g : Profile T.K, OnLevel q g →
      Function.support (drop q g) ⊆ V →
      ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), P (drop q (c • g)) := by
  obtain ⟨V,hV,b,hb,h⟩ := Profile.eventually_thin.mp h
  refine ⟨V,hV,fun g hg hs ↦ ?_⟩
  obtain ⟨C,hC⟩ := (drop q g).bdd
  filter_upwards [small C hb] with c hc
  rw [hg.drop_smul]
  refine h _ (Profile.thin_one.mpr ⟨?_, fun x ↦ ?_⟩)
  · intro x hx
    apply hs
    rw [Function.mem_support, Profile.smul_apply] at hx
    exact (mul_ne_zero_iff.mp hx).2
  rw [Profile.smul_apply]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) c.coe_nonneg).trans hc.le

omit [SecondCountableTopology T.K] in
lemma moment {a : ℝ} (ha : 1 < a) :
    ∀ᶠ f in Profile.thin q.G, f.moment ≤ a * f.mass := by
  let U := {x : TimeGroup q.G | Real.exp x.1.toAdd < a}
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  refine Profile.eventually_thin.mpr
    ⟨U,hu.mem_nhds (by simpa [U]),1,zero_lt_one,fun f hf ↦ ?_⟩
  let c : ℝ≥0 := ⟨a, zero_le_one.trans ha.le⟩
  change _ ≤ c * f.mass
  rw [Profile.moment_eq_mass_weight, ← f.mass_smul c]
  apply Profile.mass_le_mass
  intro z
  rw [Profile.weight_apply, Profile.smul_apply, one_mul]
  by_cases h : f z = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (le_of_lt ((Profile.thin_one.mp hf).1 h)) (f.nonneg z)

lemma energy [Stabilizers T.K] [HasContact T.K]
    (R : Rates T.K) [R.Valid] {g : Profile T.K} (hg : GentleAt q g)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ≥0),
      R.energy (c • g) ≤ η * (c • g).mass := by
  rcases g.mass_nonneg.eq_or_lt with hz | hp
  · have e := MeasureTheory.Measure.eq_of_ae_eq (g.mass_eq_zero_iff.mp hz.symm)
      hg.continuous continuous_const
    have : g = 0 := Profile.ext (congrFun e)
    simp [this,R.energy_zero]
  filter_upwards [small (R.energy g) (mul_pos hη hp)] with c h
  rw [R.energy_smul hg.gentle, Profile.mass_smul]
  linarith only [mul_le_mul_of_nonneg_left h.le c.coe_nonneg]

end Tiny

namespace Deck

attribute [local instance] MasterAPI.ambient
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Stabilizers T.K] [HasContact T.K] [PriorAPI] [KnobSectorAPI] [DeepDiagonalAPI] [SendAPI]
    {e : T.Active true} [e.Valid] {d : e.Diagonal} [d.Good]

theorem Festival.coin (h : Festival d)
    {R : Rates T.K} [R.Valid] (t : Tariffs R) (tr : TransitLaw T) :
    Coin T where
  joint {q a b a' b'} ha hb ha' hb' u v wa wb _ _ ε hε := by
    have hu := lt_of_le_of_lt ha.width_nonneg wa
    have hv := lt_of_le_of_lt hb.width_nonneg wb
    let η := ε/4
    have hη : 0 < η := by positivity
    obtain ⟨r, hr, ir, wr, mr⟩ := Erode.uniform ha hη
    obtain ⟨r', hr', ir', wr', mr'⟩ := Erode.uniform ha' hη
    let j := (b+r) ⊓ (b'+r')
    have hj : 0 ≤ j := le_inf (hb.add hr).nonneg (hb'.add hr').nonneg
    have wj : Pole.width ((a+b) ⊓ (a'+b')) ≤ Pole.width j + 2 * η := by
      have k : (b+r) ⊔ (b'+r') ≤ (a+b) ⊔ (a'+b') := by
        rw [add_comm a b, add_comm a' b']
        exact sup_le_sup (by gcongr) (by gcongr)
      have val (x y : Pole T.K) := congrArg Pole.width (inf_add_sup x y)
      have y := val (a+b) (a'+b')
      have z := val (b+r) (b'+r')
      simp only [map_add] at y z
      dsimp only [j]
      linarith only [y,z,wr,wr', Pole.width_mono k]
    have hz : 1 < 1 + η / u := lt_add_of_pos_right _ (div_pos hη hu)
    obtain ⟨V,hV,m⟩ := Tiny.rays (mr.and (mr'.and (Tiny.moment hz)))
    refine ⟨V,hV,fun g hg hs ↦ ?_⟩
    filter_upwards [m g hg.onLevel hs, Tiny.small g.mass (sub_pos.mpr wa),
      Tiny.energy R hg hη] with c melt s tiny X Y hwx hwy
    obtain ⟨l,l',mom⟩ := melt
    have hf := hg.smul c
    rw [hf.onLevel.mass_drop,hf.onLevel.moment_drop] at mom
    let f := c • g
    change _ ≤ f.mass * _
    have sx : f.mass < X.free a := by simpa only [f,Profile.mass_smul,free,hwx]
    have ticket := t.ticket X hf (sx.trans_le (sub_le_self _ ha.width_nonneg))
    have hx := hwx.symm ▸ hu.le
    refine (X.charge Y hx (hwy.symm ▸ hv.le) h tr hj ha hb ha' hb' hf ticket sx.le
      (le_trans wb.le hwy.ge)
      (X.alongside hx ha hb.nonneg hr.nonneg hj inf_le_left hf.onLevel ticket l)
      (X.alongside hx ha' hb'.nonneg hr'.nonneg hj inf_le_right hf.onLevel ticket l')).trans ?_
    rw [hwx,hwy]
    have k : (u - f.mass) * f.moment ≤ (u + η) * f.mass := by
      have k : u * (1 + η/u) = u + η := by field_simp
      rw [← k,mul_assoc]
      exact mul_le_mul (sub_le_self _ f.mass_nonneg) mom f.moment_nonneg hu.le
    have he : ε = η * 4 := by dsimp [η]; ring
    rw [he]
    linarith only [tiny,k,mul_le_mul_of_nonneg_right wj f.mass_nonneg]

end Deck
end OAI.NumberTheory.Langlands.BlochKato.TP
