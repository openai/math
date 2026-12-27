module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slips
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth

def netK (b c : ℝ) := Real.exp (c * |b|)

def postage (b c h x y : ℝ) : ℝ :=
  -(max (x-y-h) 0 / netK b c)

variable {I : Type} {D : Type*} [Category* D] [Preadditive D] [CostCat D]

/-- Ordinary parameter u, geometric parameter v, displacement h.
`b` may count the entire geometric budget or only part (with the
rest at most logarithmic). For instance for nonnegative T,n with `v = T+ell n`,
`u = T+n`, can take `b = T`. For bounded T can take b = 0. -/
structure Kbit (u v h : I → ℝ) {X Y : I → DSeq D} (F : ∀ i, Mat (X i) (Y i)) : Prop where
  source : Format u (fun i => (X i).toShape)
  target : Format u (fun i => (Y i).toShape)
  digit {b : I → ℝ} (hb : Lin (fun i => |b i| + ell (u i)) v) :
    ∃ c, 0 ≤ c ∧ Weight (Entry.param u)
      (fun e => postage (b e.i) c (h e.i) e.dx e.dy)
      (fun e : MEntry X Y => F e.i e.y e.x)

variable {u v h b : I → ℝ}

lemma netK_pos (b c) : 0 < netK b c := Real.exp_pos _

lemma netK_one_le (b) {c} (hc : 0 ≤ c) : 1 ≤ netK b c :=
  Real.one_le_exp (by positivity)

private lemma returned {x y K k h H L p : ℝ}
    (hk : 1 ≤ k) (hK : 0 < K) (hL : K ≤ k * L) (hp : 0 ≤ p)
    (hh : H ≤ h+1) (hx : max (x-(y+H)) 0 / K ≤ p) :
    max (x-y-h) 0 / k ≤ L*p + 1 := by
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ hK] at hx
  have le : max (x-y-h) 0 ≤ p*K+1 :=
    max_le (by linarith [(le_max_left ..).trans hx]) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hL hp]

lemma Slips.lights {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {V : C ⥤ D}
    (s : Slips T u v 0 (fun i => ⌈h i⌉) F)
    (vis : Visible T V) (hh : Moderate u h) :
    Kbit u v h (fun i => (F i).map V) := by
  obtain ⟨d,_,w⟩ := s.slips
  refine ⟨s.source.format,s.target.format,fun {b} hb => ?_⟩
  obtain ⟨c,hc,kc⟩ := le_rate ((rate_expLin v d).mono hb)
  let L i := rate (ell (u i)) c
  have le (i) : rate (v i) d ≤ netK (b i) c * L i := by
    refine (kc i).trans (le_of_eq ?_)
    unfold netK L rate
    rw [← Real.exp_add, abs_of_nonneg (ell_nonneg _), abs_of_nonneg (show 0 ≤ |b i| + ell (u i) by positivity)]
    ring_nf
  have pull : Poly (Entry.param u)
      (fun e : MEntry X Y => (Redepth.mark (fun _ => bias 0) (fun i => bias ⌈h i⌉) e).param u) :=
    Redepth.pull (.const ..) hh.ceil
  refine ⟨c,hc,vis.of_charge (s.source.entry_src .L _) (s.target.entry_tgt .L _)
    ((w.entries.reindex _).mono pull) ?_⟩
  obtain ⟨p,hp⟩ := (w.charge.reindex _).mono pull
  obtain ⟨q,hq⟩ : Poly (Entry.param u) (fun e : MEntry X Y => L e.i) :=
    ((beam_rregular u c).poly_K.comp Entry.i).mono (Entry.poly u)
  refine ⟨q*p + 1,fun e t ht hr => ?_⟩
  specialize hp e t ht hr
  change -(beam (v e.i) d).phi (e.dx + 0 : ℤ) (e.dy + ⌈h e.i⌉ : ℤ) ≤ _ at hp
  rw [add_zero,Int.cast_add,beam_phi,neg_neg] at hp
  dsimp only [postage]
  rw [neg_neg]
  refine (returned (netK_one_le _ hc) (rate_pos ..) (le _) (p.nonneg _) (Int.ceil_lt_add_one _).le hp).trans ?_
  rw [Growth.add_apply,Growth.mul_apply,Growth.one_apply]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hq e).trans
      (q.mono (le_add_of_nonneg_right (zero_le_one.trans ht))))) (p.nonneg _)) le_rfl

/-- Weaken to an unclipped estimate with a small surcharge. At
fractional digit index n+1 and displacement bounded by C(n+1),
the surcharge can be εn for any fixed ε>0; enlarge the budget.
This weakening works also when the larger parameter (e.g. n plus
an endpoint depth) varies. -/
lemma Kbit.discount [Linear ℝ D] [CostLinear ℝ D]
    {X Y : I → DSeq D} {F : ∀ i, Mat (X i) (Y i)} {A m : I → ℝ}
    (k : Kbit u v h F)
    (hb : Poly u b) (hv : Lin (fun i => |b i| + ell (u i)) v)
    (hm : 0 ≤ m)
    (ha : ExpLin b A) (pay : ∀ i, h i ≤ A i * (1 + m i)) :
    Runs u b 0 0 (fun i => Real.exp (-m i) • F i) := by
  obtain ⟨c,hc,w⟩ := k.digit hv
  obtain ⟨d,_,p⟩ := le_rate (ha.max (rate_expLin b c))
  suffices pw : PWt u (fun i => beam (b i) d) m F from
    ⟨_, beam_cruise b d, (pw.smul (e := fun i => -m i) (by simp)).of_le (fun _ => (neg_add_cancel _).le)⟩
  refine ⟨k.source,k.target,beam_regular hb d,of_weight (w.of_le_add (.const _ 1) ?_)⟩
  intro e
  obtain ⟨i,x,y⟩ := e
  let t := ((X i).d x : ℝ) - (Y i).d y
  dsimp only
  rw [postage,beam_phi]
  have pos : 0 ≤ 1 + m i := add_nonneg zero_le_one (hm i)
  have q := rate_pos (b i) d
  have step : max t 0 ≤ max (t - h i) 0 + rate (b i) d * (1 + m i) :=
    max_le
      ((sub_add_cancel t (h i)).ge.trans (add_le_add (le_max_left ..)
        ((pay i).trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (p i)) pos))))
      (add_nonneg (le_max_right ..) (mul_nonneg q.le pos))
  have r : netK (b i) c ≤ rate (b i) d :=
    le_trans (show netK (b i) c ≤ rate (b i) c from
      Real.exp_le_exp.mpr (by linarith)) ((le_max_right ..).trans (p i))
  have st := div_le_div_of_nonneg_right step q.le
  rw [add_div,mul_div_cancel_left₀ _ q.ne'] at st
  change -(max (t - h i) 0 / netK (b i) c) ≤ m i + -(max t 0 / rate (b i) d) + 1
  linarith [div_le_div_of_nonneg_left (le_max_right (t - h i) 0) (netK_pos (b i) c) r]

lemma Kbit.windDigit [Linear ℝ D] [CostLinear ℝ D]
    {X Y : I → DSeq D} {F : ∀ i, Mat (X i) (Y i)} {A : I → ℝ} {n : I → ℕ}
    (k : Kbit u v h F)
    {ε : ℝ} (he : 0 < ε) (hb : Poly u b) (hv : Lin b v)
    (ha : ExpLin b A) (pay : ∀ i, h i ≤ A i * (1 + n i)) :
    Runs u b 0 0 (fun i => Real.exp (-(ε * n i)) • F i) := by
  refine k.discount hb (hv.mono ((Lin.refl _).of_le'
      (fun _ => le_add_of_nonneg_right (ell_nonneg _)))) (fun _ => by positivity)
    (ha.abs.mul (.const b (1 + ε⁻¹))) ?_
  intro i
  refine (pay i).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [add_mul,one_mul,mul_add,inv_mul_cancel_left₀ he.ne']
  linarith [mul_nonneg he.le (Nat.cast_nonneg (n i)), inv_nonneg.mpr he.le]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
