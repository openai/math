module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} {X : A.C} [Shifts A] {F : Level} [Neutral X]

lemma error_lower (ts : List (Test X)) : loss ts ≤ error ts :=
  le_add_of_nonneg_right (mul_nonneg (mass_nonneg _) (Real.sqrt_nonneg _))

lemma error_append (ts us : List (Test X)) :
    error (ts ++ us) ≤ error ts + error us := by
  rw [error,error,error,loss_append,var_append, add_add_add_comm (loss ts) (_ * √_),
    ← mul_add (mass X)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨by positivity, ?_⟩) (mass_nonneg _))
  rw [add_sq,Real.sq_sqrt (var_nn _),Real.sq_sqrt (var_nn _)]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

open FreqBox

private lemma small (F : Level) {d : ℝ} (hd : 0 < d) :
    ∃ c > 0, ∀ s ∈ Set.Icc 0 c, ∃ p : Profile, p.Lsc ∧ p.AtLevel F ∧
      p.Within F 1 d ∧ p.mu = s := by
  obtain ⟨i,h⟩ := ((testBox_thin 0).within_pulse (z := 1) F hd).exists
  let p := (testBox 0 i).pulse F (F.res (1 : TimeAxis).g)
  have pos : 0 < p.mu := mu_pulse_pos ..
  refine ⟨_,pos, ?_⟩
  rintro s ⟨nn,le⟩
  let a := s/p.mu
  have bp : p.Lsc := lsc_pulse ..
  have lev : p.AtLevel F := atLevel_pulse ..
  have nz x (ne : (a • p) x ≠ 0) : p x ≠ 0 := right_ne_zero_of_mul ne
  refine ⟨a • p, ⟨⟨fun x => mul_nonneg (div_nonneg nn pos.le) (bp.nonneg x), ?_⟩, ?_⟩,
    (fun _ _ e => congrArg (a * ·) (lev e)),
    ⟨fun x => (mul_le_of_le_one_left (bp.nonneg x) ((div_le_one pos).mpr le)).trans (h.height x),
      fun x e => h.radius x (nz x e), fun x e => h.colour x (nz x e)⟩, ?_⟩
  · obtain ⟨L,hL⟩ := bp.compact
    exact ⟨L, fun x e => hL x (nz x e)⟩
  · exact (continuous_id.const_mul a).comp_lowerSemicontinuous bp.lsc
      (fun _ _ le => mul_le_mul_of_nonneg_left le (div_nonneg nn pos.le))
  · rw [Profile.mu_smul]; exact div_mul_cancel₀ _ pos.ne'

def weight (ts : List (Test X)) := (ts.map Test.b).sum

def Targets (ts : List (Test X)) (f : Target X) := ∀ t ∈ ts, t.target = f

lemma Targets.toll_eq {ts : List (Test X)} {f} (h : Targets ts f) (z : TimeAxis) (x : Cut X) :
    toll (bill ts z) x = weight ts * dirDist x (f.f z) := by
  induction ts with
  | nil => simp [weight]
  | cons t ts ih =>
    rw [toll_bill, h _ (List.mem_cons_self ..), ih (fun u k => h u (by simp [k]))]
    exact (add_mul ..).symm

private lemma repeat_with (f : Target X) (b : ℝ≥0) (P : Profile → Prop)
    (s : ∀ η > 0, ∃ F : Level, ∃ δ > 0, ∀ p : Profile,
      p.AtLevel F → p.Within F 1 δ → Margin f.f p η ∧ P p)
    {ε} (he : 0 < ε) :
    ∃ ts, Targets ts f ∧ weight ts = b ∧ error ts ≤ ε ∧
      ∀ t ∈ ts, t.p.Lsc ∧ P t.p := by
  obtain ⟨η,hη,eh⟩ := shrink b (half_pos he)
  obtain ⟨F,δ,hδ,k⟩ := s η hη
  obtain ⟨c,hc,h⟩ := small F hδ
  have lim : Tendsto (fun n : ℕ => (b : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have err : Tendsto (fun n : ℕ => mass X * √(b * ((b : ℝ) / n))) atTop (𝓝 0) := by
    simpa using ((lim.const_mul (b : ℝ)).sqrt.const_mul (mass X))
  obtain ⟨n,pos,sm,er⟩ := ((eventually_gt_atTop 0).and
    ((lim.eventually_le_const hc).and (err.eventually_le_const (half_pos he)))).exists
  have pn : (0:ℝ) < n := by exact_mod_cast pos
  obtain ⟨p,bp,lev,w,eq⟩ := h _ ⟨by positivity,sm⟩
  obtain ⟨m,hp⟩ := k p lev w
  let t : Test X := ⟨f,p,bp.toBasic,η,hη.le,m⟩
  have e : t.e = η := rfl
  have target : t.target = f := rfl
  change t.b = _ at eq
  have mass : n * t.b = (b : ℝ) := by rw [eq,mul_div_cancel₀ _ pn.ne']
  refine ⟨List.replicate n t, fun u h => (List.eq_of_mem_replicate h).symm ▸ target,
    by simpa [weight], ?_, fun u h => ?_⟩
  · simp only [error,loss,variance,List.map_replicate,List.sum_replicate,nsmul_eq_mul,
      Test.loss,e,← mul_assoc (n : ℝ) t.b,mass]
    have v : n * (t.radius ^ 2) ≤ (b : ℝ) * ((b : ℝ) / n) := by
      calc
        _ ≤ n * (t.b ^ 2) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ t.rad.1 t.rad.2 _) pn.le
        _ = _ := by rw [sq, ← mul_assoc,mass,eq]
    linarith only [eh,er,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v) (mass_nonneg X)]
  · rw [List.eq_of_mem_replicate h]
    exact ⟨bp,hp⟩

variable [H.Good A]

lemma repeat_one (f : Target X) (b : ℝ≥0) {ε} (he : 0 < ε) :
    ∃ ts, Targets ts f ∧ weight ts = b ∧ error ts ≤ ε ∧ ∀ t ∈ ts, t.p.Lsc := by
  simpa using repeat_with f b (fun _ => True) (fun η hη => by
    obtain ⟨F,d,hd,k⟩ := f.act.thin hη
    exact ⟨F,d,hd,fun p _ h => ⟨k p h,trivial⟩⟩) he

lemma repeat_level (f : Target X) (lev : Function.FactorsThrough f.f F.resTime)
    (b : ℝ≥0) {ε d} (he : 0 < ε) (hd : 0 < d) :
    ∃ ts, Targets ts f ∧ weight ts = b ∧ error ts ≤ ε ∧
      ∀ t ∈ ts, t.p.Lsc ∧ t.p.AtLevel F ∧ t.p.Within F 1 d := by
  refine repeat_with f b (fun p => p.AtLevel F ∧ p.Within F 1 d) (fun η hη => ?_) he
  obtain ⟨δ,hδ,k⟩ := f.act.thin_level lev hη
  exact ⟨F,_,lt_min hδ hd,fun p l h =>
    ⟨k p (h.mono (min_le_left ..)),l,h.mono (min_le_right ..)⟩⟩

/-- Charge list on orbits. -/
def Demand (X : A.C) [Neutral X] := Tilt (Target X)

namespace Demand

def empty : Demand X := ([] : Tilt (Target X))

def add (d : Demand X) (f : Target X) (b : ℝ≥0) : Demand X :=
  (f,b) :: (d : Tilt (Target X))

def atZ (d : Demand X) (z : TimeAxis) : Tilt (Cut X) :=
  Tilt.via d (fun t => t.f z)

def bid (d : Demand X) (z : TimeAxis) := offer z (d.atZ z)

lemma repeats (d : Demand X) {ε : ℝ} (he : 0 < ε) :
    ∃ ts : List (Test X), error ts ≤ ε ∧ (∀ t ∈ ts, t.p.Lsc) ∧
      ∀ z, toll (bill ts z) = toll (d.atZ z) := by
  induction d generalizing ε with
  | nil =>
    refine ⟨[], ?_,by simp,fun _ => rfl⟩
    simpa [error] using he.le
  | cons r d ih =>
    obtain ⟨ts,h,e,et,lt⟩ := repeat_one r.1 r.2 (half_pos he)
    obtain ⟨us,eu,lu,k⟩ := ih (half_pos he)
    refine ⟨ts ++ us,(error_append ..).trans ((add_le_add et eu).trans_eq
      (add_halves ε)),by simpa [or_imp,forall_and] using And.intro lt lu,fun z => ?_⟩
    funext x
    rw [bill_append,toll_append,k,h.toll_eq,e]
    exact (toll_cons _ (r.1.f z,r.2) _).symm

end Demand

variable (T : Tape A) [T.Good] {w : ℝ}

lemma value_zero (z : TimeAxis) (b : Tilt (Cut X)) (t : Cut X) (hw : w ≤ 0) :
    (offer z b).value (Arena.cap t) w = 0 := by
  apply le_antisymm
  · refine Game.value_le _ fun x _ => ?_
    rw [offer_score]
    exact (sub_le_self _ (toll_nonneg ..)).trans (add_nonpos
      (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)
      (mul_nonpos_of_nonpos_of_nonneg hw (size_nonneg _)))
  · simpa [offer_score] using
      (offer z b).score_le (Arena.allows_cap (rational_bot _) (bot_le (a := t))) w

omit [Shifts A] [H.Good A] [Neutral X] in
lemma score_congr (z : TimeAxis) {b c : Tilt (Cut X)} (h : toll b = toll c) :
    (offer z b).score = (offer z c).score := by
  funext w x; rw [offer_score,offer_score,h]

lemma value_congr (z : TimeAxis) {b c : Tilt (Cut X)} (h : toll b = toll c) :
    (offer z b).value = (offer z c).value := by
  funext d w
  apply le_antisymm
  · exact Game.value_le _ fun _ hx => by rw [score_congr z h]; exact Game.score_le _ hx w
  · exact Game.value_le _ fun _ hx => by rw [score_congr z h.symm]; exact Game.score_le _ hx w

include T in
/-- Value invariance from repetition and the rank comparison. -/
lemma Demand.same (d : Demand X) (z u : TimeAxis) :
    (d.bid z).value ⊤ = (d.bid u).value ⊤ := by
  funext w
  unfold Demand.bid
  suffices ∀ y v, (offer y (d.atZ y)).value ⊤ w ≤ (offer v (d.atZ v)).value ⊤ w from
    (this z u).antisymm (this u z)
  refine fun y v => le_of_forall_pos_le_add fun ε he => ?_
  have h : 0 < ε/3 := by positivity
  obtain ⟨ts,err,-,eq⟩ := d.repeats h
  obtain ⟨U,s,b⟩ := rank_upper T w v ts h
  rw [← value_congr y (eq y), ← value_congr v (eq v)]
  linarith only [b, s.lower y, error_lower ts, err]

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
