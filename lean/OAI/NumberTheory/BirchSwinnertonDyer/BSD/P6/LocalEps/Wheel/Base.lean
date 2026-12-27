module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Wheel.Turning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CpTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology
open Module

namespace Wheel

open Function Box Ticket

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] [IsDomain R]

private lemma cycle {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [IsUltrametricDist X] [CompleteSpace X] (s : X →L[ℚ_[p]] X)
    {m : ℕ} [NeZero m] (b : Basis (ZMod m) ℚ_[p] X)
    (h : ∀ i, s (b i) = b (i+1))
    (v : R) (ne : v^m - 1 ≠ 0) :
    Ticket (drift v s) (Fee (v^m - 1)) := by
  obtain ⟨b',e⟩ := Box.basis R b
  refine Ticket.cycle b' _ v (fun i => ?_) ne
  change v • right p R s (b' i) = _
  rw [e,e,right_tmul,h]

private lemma turn (n : ℕ) (v : R) (small : (p.val:ℝ)^3 * ‖v^(p.val^n)-1‖ < 1)
    (ne : v^(p.val^n) - 1 ≠ 0) :
    Ticket (drift v (S p)) (Fee (v^(p.val^n) - 1)) := by
  have : CompleteSpace (Low p n) := FiniteDimensional.complete ℚ_[p] _
  refine Drift.peel (X:=Tail p n) (Z:=Low p n) (s := tailS p n) (u := lowS p n)
    (Tail p n).subtypeL (cut p n) Subtype.val_injective ?_ (cut_surj p n)
    (fun _ => rfl) (cut_S p n) ?_ ?_
  · intro y
    rw [cut_zero]
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩
  · obtain ⟨i,b⟩ := tail_invert p n
    exact Drift.invert _ _ _ i _ (by positivity) b (fun x => (tail_norm ..).le) small
  · obtain ⟨b,k⟩ := normal_low p n
    have kb (i) : lowS p n (b i) = b (i+1) := Subtype.ext (k i)
    have t := Wheel.cycle (p:=p) (X:=Low p n) (lowS p n) b kb v ne
    exact t

omit [IsUltrametricDist R] [IsDomain R] in
private lemma deep (w : R) (hw : ‖w‖ < 1) :
    Tendsto (fun n : ℕ => (1+w)^(p.val^n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (p.val:ℤ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))
  have z := ((continuous_binPow p hw).tendsto 0).comp h
  have b0 : binPow p w 0 = 1 := by simpa using binPow_nat p w 0
  rw [b0] at z
  exact z.congr (fun n => by
    rw [comp_apply, ←Nat.cast_pow, binPow_nat])

private lemma log_k (p : Nat.Primes) (k : ℤ) :
    let x := (1 + q p : ℚ_[p])
    IsLogUnit (x^k) ∧ ulog p (x^k) = k * gammaLog p := by
  intro x
  have hx : IsLogUnit x := isLogUnit_of_near (by
    rw [show x - 1 = q p by unfold x; ring]
    exact (norm_q_lt p).trans (by norm_num))
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact ⟨hx.pow n, by simpa [gammaLog,x,nsmul_eq_mul] using ulog_pow p hx n⟩
  | negSucc n =>
    rw [zpow_negSucc]
    have e : x^(n+1) * (x^(n+1))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ ((hx.isUnit).ne_zero))
    exact ⟨(hx.pow _).inv e,by rw [ulog_inv p (hx.pow _) e,ulog_pow p hx]; simp [x,gammaLog];ring⟩

lemma ticket (w : R) (hw : ‖w‖ < 1) (k : ℤ) (ne : ell p w + k ≠ 0) :
    Ticket (drift (1+w) ((1 + q p : ℚ_[p])^k • S p)) (Fee (ell p w + k)) := by
  let x := (1+q p : ℚ_[p])
  let f := Algebra.ofId ℚ_[p] R
  let v := (1+w) * f (x^k)
  rw [Drift.scaled]
  change Ticket (drift v (S p)) _
  have cf : Continuous f := continuous_algebraMap ℚ_[p] R
  have xpow : Tendsto (fun n : ℕ => x^(p.val^n)) atTop (𝓝 1) :=
    deep _ ((norm_q_lt p).trans (by norm_num))
  have vk : Tendsto (fun n : ℕ => v^(p.val^n)) atTop (𝓝 1) := by
    have h := (deep (p:=p) w hw).mul ((cf.tendsto _).comp (xpow.zpow₀ k (Or.inl one_ne_zero)))
    rw [one_zpow,map_one,mul_one] at h
    apply h.congr
    intro n
    rw [comp_apply]
    dsimp [v]
    rw [mul_pow, ←map_pow]
    rw [show (x ^ (p.val^n))^k = (x^k)^(p.val^n) by
      rw [← zpow_natCast, ←zpow_mul,mul_comm,zpow_mul,zpow_natCast]]
  have lim : Tendsto (fun n : ℕ => ‖v^(p.val^n)-1‖) atTop (𝓝 0) := by
    simpa using (vk.sub_const 1).norm
  obtain ⟨n,sm,h⟩ := ((lim.const_mul ((p.val:ℝ)^3)).eventually
    (gt_mem_nhds (show _ < 1 by simp)) |>.and (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists

  let N := p.val^n
  change ‖v^N-1‖ < 1/2 at h
  have wk := (log_k p k)
  have xm := isLogUnit_map p f cf wk.1
  have wm : IsLogUnit (1+w) := isLogUnit_of_near (by simpa using hw)
  have log : ulog p (v^N) = (ell p w + k) * f (N * gammaLog p) := by
    rw [ulog_pow p (wm.mul xm), ulog_mul p wm xm, ←map_ulog p f cf wk.1,wk.2]
    have e : ulog p (1+w) = f (gammaLog p) * ell p w :=
      (Algebra.smul_def _ _).symm.trans ?_ |>.symm
    · rw [e,map_mul,map_mul,map_intCast,map_natCast,nsmul_eq_mul]; ring
    · exact smul_inv_smul₀ (gammaLog_ne p) _
  have av : Associated (v^N-1) (ulog p (v^N)) := by
    exact ⟨(isUnit_divLog p h).unit, by
      rw [IsUnit.unit_spec,mul_comm,divLog_mul,add_sub_cancel]
      exact h.trans (by norm_num)⟩
  have af : Associated (ell p w + k) (ulog p (v^N)) :=
    let u := (isUnit_iff_ne_zero.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero n p.2.ne_zero)) (gammaLog_ne p))).map f
    ⟨u.unit,log.symm⟩
  have a := av.trans af.symm
  exact Ticket.assoc (turn n v sm (a.ne_zero_iff.mpr ne)) a

lemma rotated (k : ℤ) (ne : k ≠ 0) (x : Space p) :
    ∃ y : Space p,
      (1 + q p : ℚ_[p])^k • (gamma p • y.val) - y.val = x.val := by
  have hk : (k : ℚ_[p]) ≠ 0 := by exact_mod_cast ne
  have t := ticket (p:=p) (0:ℚ_[p]) (by simp) k (by simpa)
  rw [add_zero,ell_zero,zero_add] at t
  have t' := Drift.rational _ t
  have : Subsingleton (Fee (k:ℚ_[p])) := by
    unfold Fee
    rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
    exact isUnit_iff_ne_zero.mpr hk
  obtain ⟨y,hy⟩ := t'.surjective x
  exact ⟨y,congrArg Subtype.val hy⟩

end Wheel
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology
open Module

namespace Wheel


variable (p : Nat.Primes) (k : ℤ)

def action : Act (Gp p) (Cp p) where
  a g := {
    toFun := fun x => chiQp p g ^ k • (g • x)
    map_zero' := by simp
    map_add' := by intros; rw [smul_add,smul_add] }
  one x := by simp
  mul g h x := by
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [smul_comm g,map_mul,mul_zpow,mul_smul,mul_smul]
  continuous := ((continuous_chiQp p).comp continuous_fst |>.zpow₀ k
    (fun _ => Or.inl (chiQp_ne_zero _))).smul (continuous_fst.smul continuous_snd)

lemma soft :
    ∃ b, Nonempty (((action p k).sub (H' p)).Soft (Band.core p) b) := by
  let h := B.has_core p
  let f := (Jet.θ.restrictScalars ℚ_[p]).comp (B.expan (p:=p) h 1)
  let c : _ →L[ℚ_[p]] Cp p := ⟨f.toLinearMap,(Jet.continuous_θ _).comp (B.continuous_expan ..)⟩
  refine ⟨‖c‖,⟨{
    w := AddMonoidHom.mul.comp f.toRingHom.toAddMonoidHom
    one := fun x => show f 1 * x = x by rw [map_one,one_mul]
    action := ?_
    nonneg := norm_nonneg _
    norm := fun z x => by
      change ‖c z * x‖ ≤ _
      rw [norm_mul]
      gcongr
      exact c.le_opNorm _
  }⟩⟩
  intro g z x
  have eg : f (g • z) = g.val • f z := by
    change Jet.θ (B.expan _ _ (g.val • z)) = _
    rw [B.expan_gal,Jet.θ_smul]
    rfl
  change chiQp p g.val ^ k • (g.val • (f z * x)) =
    f (g • z) * (chiQp p g.val ^ k • (g.val • x))
  rw [smul_mul',eg,←mul_smul_comm]

lemma ruby : ∃ z : Cp p, z ≠ 0 ∧ gamma p • z = z ∧
    ∀ g ∈ H' p, chiQp p g ^ k • g • z = z := by
  obtain ⟨z,nz,h,g⟩ := untame p
  refine ⟨z^k,zpow_ne_zero _ nz, by rw [smul_zpow₀',h], fun a ha => ?_⟩
  rw [smul_zpow₀', Algebra.smul_def, map_zpow₀, ←mul_zpow,←Algebra.smul_def,
      g a ha, smul_inv_smul₀ (chiQp_ne_zero _)]


lemma division_fixed {z : Cp p} (hz : (action p k).Fixed z) (x)
    (hx : (action p k).Fixed x) (g) (hg : g ∈ H' p) : g • (x/z) = x/z := by
  have hx' : chiQp p g ^ k • (g • x) = x := hx g hg
  have hz' : chiQp p g ^ k • (g • z) = z := hz g hg
  rw [smul_div₀']
  nth_rw 2 [← hx']
  nth_rw 2 [← hz']
  rw [Algebra.smul_def,Algebra.smul_def, mul_div_mul_left _ _
    ((map_ne_zero _).mpr (chiQp_zpow_ne_zero _ _))]

private lemma nonzero (hk : k ≠ 0) (x) (hx : (action p k).Fixed x) :
    ∃ y, (action p k).Fixed y ∧ x = chiQp p (gamma p)^k • gamma p • y - y := by
  obtain ⟨z,nz,h,hz⟩ := ruby p k
  obtain ⟨y,e⟩ := rotated (p:=p) k hk
    ⟨_,division_fixed p k (z:=z) hz x hx⟩
  refine ⟨y.val*z,fun g hg => ?_,?_⟩
  · change chiQp p g ^ k • g • (y.val*z) = _
    rw [smul_mul',y.property _ hg, ←mul_smul_comm, hz g hg]
  · rw [smul_mul',h,←smul_mul_assoc,←sub_mul,chi_gamma,e]
    exact (div_mul_cancel₀ x nz).symm

-- A specialization to avoid carrying the Base wrapper in the action.
def log (g : Gp p) := ulog p (chiQp p g)

lemma eqLog (g : Gp p) : logChi (base p) g = log p g := by
  rw [logChi,tateChar_one]
  rfl

@[fun_prop] lemma continuous_log : Continuous (log p) :=
  have h : Continuous (fun g : Gp p => logChi (base p) g) := continuous_logChi (base p)
  h.congr fun g => eqLog p g

lemma log_mul (g h) : log p (g*h) = log p g + log p h := by
  rw [←eqLog,←eqLog,←eqLog]
  exact logChi_mul ..

lemma log_gamma : log p (gamma p) = gammaLog p := by rw [log,chi_gamma]; rfl

lemma low (g) (hg : g ∈ H' p) : log p g = 0 := by
  have m := (mem_H' _).mp hg
  have u : IsLogUnit (chiQp p g) := by
    have t := tateChar_logUnit (base p) 1 g
    rw [tateChar_one] at t
    exact t
  have t := ulog_pow p u (tame p)
  rw [m,ulog_one,nsmul_eq_mul] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (Nat.cast_ne_zero.mpr (tame_pos p).ne')

lemma a0 (g x) : (action p 0).a g x = g • x := by simp [action]

lemma solve (x : Cp p) (hx : (action p k).Fixed x) :
    ∃ (a : ℚ_[p]) (y : Cp p), (k ≠ 0 → a = 0) ∧ (action p k).Fixed y ∧
      x = (gammaLog p * a) • (1:Cp p) + ((action p k).a (gamma p) y - y) := by
  by_cases hk : k = 0
  · subst k
    let z : Space p := ⟨x,fun g hg => by rw [←a0, hx g hg]⟩
    obtain ⟨b,y,e⟩ := base_division p z
    refine ⟨(gammaLog p)⁻¹ * b,y.val,fun h => absurd rfl h,
      fun g hg => (a0 ..).trans (y.property g hg),?_⟩
    rw [a0,mul_inv_cancel_left₀ (gammaLog_ne _)]
    exact e
  · obtain ⟨y,h,e⟩ := nonzero p k hk x hx
    refine ⟨0,y,fun _ => rfl,h,?_⟩
    rw [mul_zero,zero_smul,zero_add]
    exact e

def line (a : ℚ_[p]) : C(Gp p, Cp p) := ⟨fun g => (log p g * a) • (1:Cp p),by fun_prop⟩

lemma line_infl (a : ℚ_[p]) (ha : k ≠ 0 → a = 0) :
    (action p k).Infl ((gammaLog p * a) • (1:Cp p)) (line p a) where
  cross g h := by
    simp only [line,ContinuousMap.coe_mk]
    by_cases hk : k = 0
    · rw [hk,a0,log_mul,add_mul,add_smul,smul_comm g,smul_one]
    · simp [ha hk]
  low g hg := by
    change (log p _ * _) • (1:Cp p) = _
    rw [low p g hg,zero_mul,zero_smul]
  val := by
    change (log p _ * _) • (1:Cp p) = _
    rw [log_gamma]

lemma independent (a : ℚ_[p]) (ha : k ≠ 0 → a = 0) (x)
    (h : (action p k).δ x = line p a) : a = 0 := by
  by_cases hk : k = 0
  · subst k
    have t := line_infl p 0 a ha
    rw [←h] at t
    let y : Space p := ⟨x,fun g hg => by
      rw [← a0]
      exact sub_eq_zero.mp (t.low g hg)⟩
    have v := t.val
    rw [Act.δ_apply,a0] at v
    exact (mul_eq_zero.mp (base_indep p y _ v)).resolve_left (gammaLog_ne _)
  · exact ha hk

lemma calculate (c) (hc : (action p k).Cross (c:C(Gp p,Cp p))) :
    ∃! a : ℚ_[p], (k ≠ 0 → a = 0) ∧ ∃ y, c = line p a + (action p k).δ y := by
  obtain ⟨b,⟨S⟩⟩ := soft p k
  obtain ⟨z,x,h,-⟩ := S.split hc 2 (by norm_num)
  obtain ⟨a,y,ha,hy,e⟩ := solve p k x h.fixed
  rw [e] at h
  have eq : c = line p a + (action p k).δ (y+z) := by
    rw [map_add, ← add_assoc, ←sub_eq_iff_eq_add]
    exact h.unique ((line_infl p k a ha).add hy.infl_delta)
  refine ⟨a,⟨ha,_,eq⟩,?_⟩
  rintro d ⟨hd,u,ed⟩
  rw [← sub_eq_zero]
  refine independent p k _ (fun hk => by rw [hd hk,ha hk,sub_self]) (y+z-u) ?_
  rw [map_sub,show line p (d-a) = line p d - line p a by
    ext g; simp [line,mul_sub,sub_smul]]
  exact (sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,←eq,ed]))

lemma answer : CpBaseTheorem p := by
  intro k f cf hf
  let c : C(Gp p,Cp p) := ⟨f, cf⟩
  have ch (g) : tateChar ℚ_[p] p ℚ_[p] k g = chiQp p g ^ k := by rw [tateChar_apply,chiQp_zpow]
  have hc : (action p k).Cross c := by
    intro g h
    have := hf g h
    rw [ch] at this
    exact this
  refine (existsUnique_congr (fun a => and_congr_right (fun _ =>
    exists_congr (fun y => ?_)))).mp (calculate p k c hc)
  rw [ContinuousMap.ext_iff]
  refine forall_congr' fun g => ?_
  rw [ch,eqLog]
  change (c g = (log p g * a) • (1:Cp p) + _) ↔ _
  rw [mul_smul, Algebra.smul_def a,mul_one]
  rfl

end Wheel
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
