module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Real Set

namespace BSD.P2.Profile

/-- Room in duration after displacement. -/
structure Wiggle (F : Level) (q p : Profile) (δ η : ℝ) : Prop where
  pos : 0 < η
  slow : exp δ ≤ 1 + η
  room {z : TimeAxis} : 0 < q z → ∀ u : TimeAxis, |u.t| ≤ δ → F.res u.g = 1 →
    (1+η) * (z.R * q z + δ) < z.R * p (z*u)

variable {p q f : Profile} {F : Level}

theorem StrictlyInside.wiggle (h : q.StrictlyInside p)
    (hq : q.Basic) (hF : p.AtLevel F) :
    ∃ δ > 0, ∃ η, Wiggle F q p δ η := by
  obtain ⟨L,m⟩ := hq.compact
  obtain ⟨M,b⟩ := q.bounded
  obtain ⟨ε,e,g⟩ := h
  have lim : Tendsto (fun d : ℝ => (⟨d,1⟩ : TimeAxis)) (𝓝 0) (𝓝 1) :=
    (by fun_prop : Continuous _).tendsto _
  obtain ⟨r,hr,ng⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (lim.eventually g)
  have e₀ : 0 < exp (-L)*ε := by positivity
  obtain ⟨η,hη,l⟩ := exists_pos_mul_lt e₀ (exp L*M)
  obtain ⟨d,hd,d₁,d₂,d₃⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioi 0).and
    (((show ∀ᶠ d in 𝓝 (0:ℝ), d ≤ r from ge_mem_nhds hr).and
      (((Real.continuous_exp.tendsto _).eventually (ge_mem_nhds
          (by simpa using hη : exp 0 < 1+η))).and
        ((tendsto_id.const_mul (1+η)).eventually (gt_mem_nhds
          (by simpa using l : (1+η)*0 < exp (-L)*ε - exp L*M*η))))).filter_mono
      nhdsWithin_le_nhds)).exists
  rw [id_eq] at d₃
  refine ⟨d,hd,η,hη,d₂, ?_⟩
  intro z hz u s c
  rw [hF (show F.resTime (z*u) = F.resTime (z * ⟨u.t,1⟩)
    from TimeType.ext rfl (by simp [c]))]
  have g := @ng u.t (by simpa [Metric.mem_closedBall] using s.trans d₁) z hz
  have mz := abs_le.mp (m z hz.ne')
  have high : z.R * q z ≤ exp L*M :=
    mul_le_mul (exp_le_exp.mpr mz.2) (abs_le.mp (b z)).2 hz.le (exp_pos _).le
  have low : _ ≤ z.R := exp_le_exp.mpr mz.1
  have : 0 < z.R := z.R_pos
  linear_combination d₃ + z.R*g + η*high + ε*low

lemma Wiggle.test {δ η} (h : Wiggle F q p δ η) (hf : f.Within F 1 δ) :
    p.TestPair f q := by
  intro x y hx hy
  have d : |x.t| ≤ δ := by simpa using hf.radius x hx.ne'
  have c : F.res x.g = 1 := by simpa using hf.colour x hx.ne'
  have a : x.R ≤ 1+η := (exp_le_exp.mpr (abs_le.mp d).2).trans h.slow
  refine le_trans ?_ (h.room hy x⁻¹ (by simpa) (by simp [c])).le
  rw [mul_add,add_comm]
  exact add_le_add (le_mul_of_one_le_left (mul_nonneg y.R_pos.le hy.le)
    (le_add_of_nonneg_right h.pos.le))
      (mul_le_mul a (hf.height x) hx.le (x.R_pos.le.trans a))

lemma Wiggle.duration {δ η} (h : Wiggle F q p δ η) (hf : f.Within F 1 δ)
    {u v θ : TimeAxis} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (a : u.R * t + v.R * s ≤ v.R * q (v * u⁻¹)) (b : 0 < f (u*θ)) :
    (1+η) * (t + f (u*θ)) * (u*θ).R < (v*θ).R * (p (v*θ) - s) := by
  let z := v*u⁻¹
  have hz : 0 < q z := pos_of_mul_pos_right
    ((add_pos_of_pos_of_nonneg (mul_pos u.R_pos ht) (mul_nonneg v.R_pos.le hs)).trans_le a)
    v.R_pos.le
  have r := h.room hz (u*θ) (by simpa using hf.radius _ b.ne') (by simpa using hf.colour _ b.ne')
  have zm : z * u = v := inv_mul_cancel_right ..
  rw [← mul_assoc,zm] at r
  have az : t + z.R * s ≤ z.R * q z := by
    rw [← zm,TimeType.mul_R, mul_comm _ u.R, mul_assoc,← mul_add,mul_assoc,
      mul_le_mul_iff_right₀ u.R_pos] at a
    simpa using a
  have := h.pos
  have := z.R_pos
  have d : (1+η) * (t + f (u*θ)) < z.R * (p (v*θ) - s) := by
    linear_combination r + (1+η)*az + (1+η)*hf.height (u*θ) + η*z.R*hs
  exact (mul_lt_mul_of_pos_right d (u*θ).R_pos).trans_eq (by
    rw [mul_right_comm,← TimeType.mul_R,← mul_assoc z,zm])

namespace StrictlyInside

lemma zero : StrictlyInside 0 p := ⟨1,one_pos,by simp⟩

lemma sup (hq : q.StrictlyInside p) (hf : f.StrictlyInside p) :
    (q ⊔ f).StrictlyInside p := by
  obtain ⟨a,ha,hq⟩ := hq
  obtain ⟨b,hb,hf⟩ := hf
  refine ⟨_,lt_min ha hb,?_⟩
  filter_upwards [hq,hf] with x h g z
  rw [sup_apply]
  rcases le_total (f z) (q z) with l|l
  · rw [max_eq_left l]
    exact fun hz => le_trans (add_le_add le_rfl (min_le_left ..)) (h z hz)
  · rw [max_eq_right l]
    exact fun hz => le_trans (add_le_add le_rfl (min_le_right ..)) (g z hz)

end StrictlyInside

private def Buttons (F : Level) (p : Profile) :=
  {q : Profile | q.Lsc ∧ q.AtLevel F ∧ q.StrictlyInside p ∧
    (q = 0 ∨ ∃ (B : FreqBox) (g : F.G), q = B.pulse F g)}

private lemma zero_mem : 0 ∈ Buttons F p :=
  ⟨.zero, .zero, .zero, Or.inl rfl⟩

private lemma button (hp : p.Lsc) (lp : p.AtLevel F)
    (z : TimeAxis) (t : ℝ) (h : t < p z) :
    ∃ q ∈ Buttons F p, t < q z := by
  rcases lt_or_ge t 0 with ht|ht
  · exact ⟨_,zero_mem,ht⟩
  obtain ⟨a,ta,ap⟩ := exists_between h
  obtain ⟨b,tb,ba⟩ := exists_between ta
  have c : Tendsto (fun u : ℝ => (⟨u,z.g⟩ : TimeAxis)) (𝓝 z.t) (𝓝 z) :=
    (by fun_prop : Continuous _).tendsto _
  obtain ⟨r,hr,g⟩ := Metric.mem_nhds_iff.mp (c.eventually (hp.lsc z a ap))
  obtain ⟨d,d0,hd⟩ := exists_between (lt_min hr (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨dr,h⟩ := lt_min_iff.mp hd
  let C : FreqBox :=
    ⟨z.t-d,z.t+d,a,by linarith,by linarith,ht.trans_lt ta⟩
  let B : FreqBox :=
    ⟨z.t-d/2,z.t+d/2,b,by linarith,by linarith,ht.trans_lt tb⟩
  have cp : C.pulse F (F.res z.g) ≤ p := by
    intro x
    rw [FreqBox.pulse_apply]
    split
    · rename_i hx
      obtain ⟨⟨m,n⟩,e⟩ := hx
      rw [lp (show F.resTime x = F.resTime ⟨x.t,z.g⟩ from TimeType.ext rfl e)]
      exact le_of_lt (@g x.t (by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        dsimp [C] at m n
        constructor <;> linarith only [m,n,dr]))
    · exact hp.nonneg x
  refine ⟨B.pulse F (F.res z.g),⟨B.lsc_pulse .., B.atLevel_pulse .., ?_, Or.inr ⟨_,_,rfl⟩⟩, ?_⟩
  · obtain ⟨δ,e,k⟩ := FreqBox.strictlyInside_pulse F (F.res z.g) (B := B) (C := C)
      (by dsimp [B,C]; linarith) (by dsimp [B,C]; linarith) ba
    exact ⟨δ,e,k.mono fun _ g z h => (g z h).trans (cp _)⟩
  · rw [FreqBox.pulse_apply, _root_.ite_eq_left]
    · exact tb
    · exact ⟨⟨by dsimp [B]; linarith,by dsimp [B]; linarith⟩,rfl⟩

theorem Lsc.exhaust (hp : p.Lsc) (lp : p.AtLevel F) :
    ∃ q : ℕ → Profile, Monotone q ∧
      (∀ n, (q n).Lsc ∧ (q n).AtLevel F ∧ (q n).StrictlyInside p) ∧
      ∀ z, Tendsto (fun n => q n z) atTop (𝓝 (p z)) := by
  let s (b : Buttons F p) := {x : TimeAxis × ℝ | x.2 < b.val x.1}
  obtain ⟨t,ct,e⟩ := TopologicalSpace.isOpen_iUnion_countable s (fun b => by
    simpa [s,_root_.Set.compl_ofPred] using b.property.1.lsc.isClosed_epigraph.isOpen_compl)
  have cover z a (h : a < p z) : ∃ b ∈ t, (z,a) ∈ s b := by
    suffices (z,a) ∈ ⋃ i ∈ t, s i by simpa using this
    rw [e]
    obtain ⟨b,hb,d⟩ := button hp lp _ _ h
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,d⟩
  obtain ⟨g,rfl⟩ := ct.exists_eq_range ((cover 1 _ (sub_one_lt _)).imp fun _ => And.left)
  let f n := (g n).val
  let q := partialSups f
  have h n : (q n).Lsc ∧ (q n).AtLevel F ∧ (q n).StrictlyInside p := by
    have b n : (f n).Lsc ∧ (f n).AtLevel F ∧ (f n).StrictlyInside p :=
      let ⟨x,y,z,_⟩ := (g n).property; ⟨x,y,z⟩
    induction n with
    | zero => simpa [q] using b 0
    | succ n ih =>
      rw [show q (n+1) = q n ⊔ f (n+1) from partialSups_succ f n]
      obtain ⟨x,y,z⟩ := b (n+1)
      exact ⟨ih.1.sup x,ih.2.1.sup y,ih.2.2.sup z⟩
  refine ⟨q,q.monotone,h,fun z => tendsto_order.mpr ⟨fun a ha => ?_,fun a ha =>
    Eventually.of_forall fun n => ((h n).2.2.le hp.nonneg z).trans_lt ha⟩⟩
  obtain ⟨_,⟨n,rfl⟩,g⟩ := cover z a ha
  filter_upwards [eventually_ge_atTop n] with m hm
  exact lt_of_lt_of_le g (((le_partialSups f n).trans (q.monotone hm)) z)

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
