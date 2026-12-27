module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Eisen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Root
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin

/-!
# Canonical representatives and descent
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open GF E
open scoped LaurentSeries Topology
open HahnSeries

variable {p : Nat.Primes} {U : Level} {m d : ℕ} {k : Khat}

namespace Canonical

/-! ### The order bound -/

open Polynomial in

private lemma poly (hd : 0 < d) (r : ℂ[X]) :
    ∃ s, (aeval F.j r).mer.HasQ d s ∧ s.order ≤ 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  induction r using poly_ac_induction with
  | const a =>
    rw [aeval_C,AlgHom.commutes]
    exact ⟨_,Mer.q_const hd a, (order_c a).le⟩
  | linear a =>
    let s := dilate d (F.qexp 1 F.j)
    have t : F.j.mer.HasQ d s := by simpa using F.q_j.dilate d
    have o : s.orderTop < 0 := by
      have g := F.good_j.dilate d
      rw [orderTop' g.ne,g.order,mul_neg_one]
      exact WithTop.coe_lt_coe.mpr (by omega)
    rw [map_sub,aeval_X,aeval_C,map_sub,AlgHom.commutes]
    refine ⟨_, t.sub (Mer.q_const hd a), ?_⟩
    apply le_of_lt
    rw [← not_le, ← zero_le_orderTop_iff, not_le,
      orderTop_sub (o.trans_le (zero_le_orderTop_iff.mpr (order_c _).ge))]
    exact o
  | mul r t hr ht =>
    obtain ⟨s,h,g⟩ := hr
    obtain ⟨v,h',g'⟩ := ht
    rw [map_mul,map_mul]
    refine ⟨_,h.mul h', ?_⟩
    by_cases n : s * v = 0
    · simp [n]
    · rw [order_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)]
      omega

private abbrev reps (U : Level) {n} (r : Fin n → Khat) :=
  Reps U.sub (⊤ : Level).sub (fun i => includeG (r i))

private lemma tags (U : Level) : ∃ n, ∃ r : Fin n → Khat, reps U r := by
  obtain ⟨n,t,h⟩ := U.reps ⊤
  choose r e using fun i => (⊤ : Level).le_range (h.mem i)
  exact ⟨n,r, by unfold reps; simp_rw [e]; exact h⟩

private lemma tag {n} {r : Fin n → Khat} (h : reps U r) (k : Khat) :
    ∃ i, eval (includeG (r i)) = eval (includeG k) (U := U) := by
  obtain ⟨i,hi⟩ := h.cover (includeG k) (by simp)
  exact ⟨i, AlgHom.ext fun x => eval_same x hi⟩

private abbrev Chart (U : Level) (d : ℕ) := ∀ k, Width U (includeG k) d

variable (w : Chart U d)

private lemma sum_le {n} {r : Fin n → Khat} (h : reps U r)
    {f : E U} (u : IsUnit f) (hf : Small m f) :
    ∑ i : Fin n, ((w (r i)).series f).order ≤ 0 := by
  classical
  let a i := eval (includeG (r i)) f
  have hd := (w 1).pos
  have step (I : Finset (Fin n)) :
      (∏ i ∈ I, a i).Hol ∧ ∃ s, (∏ i ∈ I, a i).mer.HasQ d s ∧ s ≠ 0 ∧
      s.order = ∑ i ∈ I, ((w (r i)).series f).order := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,map_one,Finset.sum_empty]
      exact ⟨F.holRing.one_mem,_,Mer.q_one hd,one_ne_zero,order_one⟩
    | insert i I hi ih =>
      obtain ⟨an,s,t,n,e⟩ := ih
      rw [Finset.prod_insert hi,map_mul,Finset.sum_insert hi]
      have n' := (u.map (w (r i)).series).ne_zero
      exact ⟨(hf.hol _).mul an,_, ((w _).hasQ f).mul t,mul_ne_zero n' n,
        by rw [order_mul n' n,e]⟩
  obtain ⟨an,s,t,_,e⟩ := step Finset.univ
  have l : (∏ i, a i).Level 1 := by
    simpa [(Corr.reps h).eval_prod,a] using eval_level le_top ((Corr.reps h).prod f) 1
      (N := 1)
  obtain ⟨p,pf⟩ := F.polynomial l an
  obtain ⟨v,vq,o⟩ := poly hd p
  rw [pf] at vq
  rwa [←e,t.unique vq]

private lemma bounded (m : ℕ) (k) :
    ∃ b : ℤ, ∀ f, IsUnit f → Small m f → ((w k).series f).order ≤ b := by
  obtain ⟨n,r,h⟩ := tags U
  obtain ⟨i,e⟩ := tag h k
  let C := (m*d : ℤ)
  refine ⟨(∑ _j : Fin n, C) - C, fun f u hf => ?_⟩
  have pos (j) : 0 ≤ ((w (r j)).series f).order + C :=
    neg_le_iff_add_nonneg.mp (hf.pole _ _)
  have q := Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)
  have v := sum_le w h u hf
  have eq : (w k).series f = (w (r i)).series f := by simp [Width.series_eq,e]
  rw [Finset.sum_add_distrib] at q
  rw [eq]
  linarith only [q,v]

/-! ### Recombining representatives -/

variable {f g h : E U} {y : Kummer m U}

private lemma small_gal (hf : Small m f) (σ) : Small m (gal U σ f) :=
  ⟨fun k => by rw [eval_gal_int]; exact (hf.hol _).gal σ,
   fun k _ w => by rw [w.series_gal_int,order_gal]; exact hf.pole _ _⟩

private lemma rep_mul (r : y.Rep f) (u : IsUnit g) : y.Rep (g ^ m * f) := by
  have total := (u.pow m).mul r.isUnit
  suffices Kum.unit m total.unit = y by exact (Kum.rep_iff _).mpr this
  apply (Kum.Rep.eq_iff _ r).mpr
  · exact ⟨g,rfl⟩
  · exact (Kum.rep_iff _).mpr rfl

private lemma small_const (hf : Small m f) (u : IsUnit f) {c : ℂ} (n : c ≠ 0) :
    Small m (algebraMap ℂ _ c * f) :=
  ⟨fun k => by
     rw [map_mul,AlgHom.commutes]
     exact F.holRing.mul_mem (F.holRing.algebraMap_mem _) (hf.hol _),
   fun k _ w => by
     rw [map_mul,AlgHom.commutes,order_mul ((map_ne_zero _).mpr n)
           (u.map w.series).ne_zero,order_c,zero_add]
     exact hf.pole _ _⟩

/-- Repair a zero on entire components. -/
private def fill (x : E U) := x + (1 - x * recip x)

private lemma fill_eval (t : G) (x : E U) :
    eval t (fill x) = eval t x ∧ eval t x ≠ 0 ∨ eval t (fill x) = 1 ∧ eval t x = 0 := by
  by_cases h : eval t x = 0
  · simp [fill,h]
  · left; simp [fill,h]

private lemma fill_unit (x : E U) : IsUnit (fill x) := by
  refine isUnit_iff.mpr fun k => ?_
  rcases fill_eval (includeG k) x with h|h
  · rw [h.1]; exact h.2
  · rw [h.1]; exact one_ne_zero

private lemma fill_point (v : E U →ₐ[ℂ] ℂ⸨X⸩) (x : E U) (n : v x ≠ 0) :
    v (fill x) = v x := by
  have h : v (recip x) = (v x)⁻¹ := map_recip v.toRingHom x
  simp [fill,h,n]

private lemma estimate (v : E U →ₐ[ℂ] ℂ⸨X⸩) (u : IsUnit h) :
    min (v h).order 0 ≤ (v (fill (h-1))).order := by
  by_cases n : v (h-1) = 0
  · simp [fill,n]
  rw [fill_point v _ n]
  apply WithTop.coe_le_coe.mp
  rw [←orderTop' n,WithTop.coe_min,←orderTop' (u.map v).ne_zero,
      map_sub,map_one,WithTop.coe_zero,←orderTop_one (Γ := ℤ) (R := ℂ)]
  exact min_orderTop_le_orderTop_sub

private lemma recombine (hf : Small m f) (hg : Small m (h ^ m * f))
    (u : IsUnit f) (uh : IsUnit h) :
    Small m (fill (h-1) ^ m * f) := by
  have aux {b : ℤ} (v : E U →ₐ[ℂ] ℂ⸨X⸩)
      (a : b ≤ (v f).order) (c : b ≤ (v (h ^ m * f)).order) :
      b ≤ (v (fill (h-1) ^ m * f)).order := by
    have eq {x} (n : IsUnit x) :
        (v (x ^ m * f)).order = m * (v x).order + (v f).order := by
      rw [map_mul,map_pow,order_mul (pow_ne_zero _ (n.map v).ne_zero)
        (u.map v).ne_zero,order_pow_mul]
    rw [eq (fill_unit _)]
    rw [eq uh] at c
    rcases min_le_iff.mp (estimate v uh) with e|e
    · exact c.trans (by gcongr)
    · exact a.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) e))
  refine ⟨fun k z => ?_, fun k _ w => aux w.series (hf.pole k w) (hg.pole k w)⟩
  let v := (Mer.expansion z).comp (readAt (includeG k) (U := U))
  have e (x) : (eval (includeG k) x).mer.Reg z ↔ 0 ≤ (v x).order :=
    (Mer.reg_iff _ _).trans zero_le_orderTop_iff
  exact (e _).mpr (aux v ((e _).mp (hf.hol k z)) ((e _).mp (hg.hol k z)))

/-! ### Champions -/

private structure Best (w : Chart U d) (y : Kummer m U) (k) (f : E U) : Prop where
  small : Small m f
  rep : y.Rep f
  lead : ((w k).series f).leadingCoeff = 1
  max (g : E U) : Small m g → y.Rep g →
    ((w k).series g).order ≤ ((w k).series f).order

private lemma exists_best (hm : Power p m) (hy : y.Clean ℂ) (k) : ∃ f, Best w y k f := by
  obtain ⟨x,hx⟩ := links_of_clean hm hy
  obtain ⟨u,r,s⟩ := hx.sharp hm
  let P (i : ℤ) := ∃ g, Small m g ∧ y.Rep g ∧ ((w k).series g).order = i
  obtain ⟨b,hb⟩ := bounded w m k
  obtain ⟨_,⟨g,hg,rg,rfl⟩,max⟩ := Int.exists_greatest_of_bdd (P := P)
    ⟨b, by rintro _ ⟨g,h,r,rfl⟩; exact hb _ r.isUnit h⟩
    ⟨_,u,s.small,r,rfl⟩
  have n := (rg.isUnit.map (w k).series).ne_zero
  let c := ((w k).series g).leadingCoeff
  have cn : c ≠ 0 := leadingCoeff_ne_zero.mpr n
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hm.pos
  have an : a ≠ 0 := by rintro rfl; exact inv_ne_zero cn (ha.symm.trans (zero_pow hm.pos.ne'))
  refine ⟨_, small_const hg rg.isUnit (inv_ne_zero cn), ?_, ?_, fun x h r => ?_⟩
  · rw [←ha,map_pow]
    exact rep_mul rg ((isUnit_iff_ne_zero.mpr an).map _)
  · rw [map_mul,AlgHom.commutes,leadingCoeff_mul,lead_c]
    exact inv_mul_cancel₀ cn
  · rw [map_mul,AlgHom.commutes,order_mul ((map_ne_zero _).mpr (inv_ne_zero cn)) n,
        order_c,zero_add]
    exact max _ ⟨x,h,r,rfl⟩

variable {w}

private lemma Best.force_one (hm : 0 < m) (hf : Best w y k f)
    (uh : IsUnit h) (hg : Small m (h ^ m * f))
    (o : ((w k).series h).order = 0)
    (l : ((w k).series h).leadingCoeff = 1) :
    (w k).series h = 1 := by
  let v := (w k).series
  by_contra n
  have nh := (uh.map v).ne_zero
  have nz : v (h-1) ≠ 0 := by rw [map_sub,map_one,sub_ne_zero]; exact n
  have hp : 0 < (v (h-1)).order := by
    rw [← zero_lt_orderTop_iff nz, map_sub,map_one]
    exact le_orderTop_of_leadingCoeff_eq (g := 0)
      (by rw [orderTop' nh,o]) (by simp) (by rw [l,leadingCoeff_one])
  have b := hf.max _ (recombine hf.small hg hf.rep.isUnit uh)
    (rep_mul hf.rep (fill_unit _))
  rw [map_mul,map_pow,fill_point v _ nz,
      order_mul (pow_ne_zero _ nz) (hf.rep.isUnit.map v).ne_zero,order_pow_mul] at b
  exact b.not_gt (lt_add_of_pos_left _ (mul_pos (by positivity) hp))

private lemma Best.unique (hm : 0 < m) (hf : Best w y k f) (hg : Best w y k g) :
    eval (includeG k) f = eval (includeG k) g := by
  let v := (w k).series
  have ord : (v g).order = (v f).order :=
    le_antisymm (hf.max g hg.small hg.rep) (hg.max f hf.small hf.rep)
  obtain ⟨h,e⟩ := (hg.rep.eq_iff hf.rep).mp rfl
  have uh : IsUnit h := (isUnit_pow_iff hm.ne').mp
    (isUnit_of_mul_isUnit_left (e ▸ hg.rep.isUnit))
  have n := (uh.map v).ne_zero
  have t := hg.lead
  have lp (s : ℂ⸨X⸩) (n : ℕ) : (s^n).leadingCoeff = s.leadingCoeff^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,leadingCoeff_mul,ih]
  rw [←e,map_mul,map_pow,leadingCoeff_mul,lp,hf.lead,mul_one] at t
  rw [←e,map_mul,map_pow,order_mul (pow_ne_zero _ n) (hf.rep.isUnit.map v).ne_zero,
      order_pow_mul, add_eq_right, mul_eq_zero] at ord
  let c := (v h).leadingCoeff⁻¹
  have cn : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr n)
  have cm : c ^ m = 1 := by simp [c,v,inv_pow,t]
  let x := algebraMap ℂ (E U) c * h
  have ux : IsUnit x := ((isUnit_iff_ne_zero.mpr cn).map _).mul uh
  have eq : x ^ m * f = g := by rw [←e]; simp [x,mul_pow,←map_pow,cm]
  have root : v x = 1 := by
    apply hf.force_one hm ux (eq.symm ▸ hg.small)
    · unfold x
      rw [map_mul,AlgHom.commutes,order_mul ((map_ne_zero _).mpr cn) n,
          order_c,zero_add]
      exact ord.resolve_left (by omega)
    · unfold x
      rw [map_mul,AlgHom.commutes,leadingCoeff_mul,lead_c]
      exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr n)
  rw [← sub_eq_zero,←map_sub,←(w k).series_zero,←eq,
      map_sub,map_mul,map_pow,root,one_pow,one_mul,sub_self]

private lemma Best.same {l} (hf : Best w y k f)
    (e : eval (includeG l) = eval (includeG k) (U := U)) :
    Best w y l f := by
  have eq g : (w l).series g = (w k).series g := by simp [Width.series_eq,e]
  exact ⟨hf.small,hf.rep,by rw [eq,hf.lead],
    fun g => by rw [eq,eq]; exact hf.max g⟩

private lemma Best.action (σ : ℂ ≃+* ℂ) (hf : Best w y (D σ * k) f) :
    Best w (σ • y) k (gal U σ f) := by
  refine ⟨small_gal hf.small σ, hf.rep.gal σ, ?_, ?_⟩
  · rw [Width.series_gal_int,lead_gal,hf.lead,map_one]
  · intro g sg rg
    have r := rg.gal σ⁻¹
    rw [inv_smul_smul] at r
    have h := hf.max _ (small_gal sg σ⁻¹) r
    rw [Width.series_gal_int,order_gal] at h ⊢
    simpa [Width.series_eq] using h

private lemma Best.fixed (hm : 0 < m) (hf : Best w y k f)
    (σ : ℂ ≃+* ℂ) (hy : σ • y = y) (hk : k⁻¹ * (D σ * k) ∈ U.compact) :
    F.gal σ (eval (includeG k) f) = eval (includeG k) f := by
  have e : eval (includeG (D σ * k)) = eval (includeG k) (U := U) :=
    AlgHom.ext fun x => (eval_same_int _ hk).symm
  have h := (hf.same e).action σ
  rw [hy] at h
  simpa only [eval_gal_int,e] using h.unique hm hf

private lemma clean_finite (hm : Power p m) :
    Finite {y : Kummer m U // y.Clean ℂ} := by
  have h (y : {y : Kummer m U // y.Clean ℂ}) := links_of_clean hm y.property
  choose x hx using h
  have fin : {x : Raw (PMod p) | Fixed U x ∧ m • x = 0}.Finite := by
    obtain ⟨n,rfl⟩ := hm
    exact Raw.finite_fixed_killed p U n
  have := fin.to_subtype
  exact Finite.of_injective
    (fun y => (⟨x y,(hx y).fixed,(hx y).killed⟩ :
      {x : Raw (PMod p) | Fixed U x ∧ m • x = 0}))
    (fun y z e => Subtype.ext ((hx y).unique
      (by rw [show x y = x z from congrArg Subtype.val e]; exact hx z) hm.pos))

private lemma Best.orbit (hm : Power p m) (hy : y.Clean ℂ)
    (hf : Best w y k f) :
    (F.galOrbit (eval (includeG k) f)).Finite := by
  have := clean_finite (U := U) hm
  obtain ⟨n,r,h⟩ := tags U
  choose g hg using fun t : {z : Kummer m U // z.Clean ℂ} × Fin n =>
    exists_best w hm t.1.property (r t.2)
  refine (Set.finite_range (fun t => eval (includeG (r t.2)) (g t))).subset ?_
  rintro _ ⟨σ,rfl⟩
  let l := (D σ)⁻¹ * k
  obtain ⟨i,e⟩ := tag h l
  let t := ((⟨σ • y,hy.gal σ⟩ : {z : Kummer m U // z.Clean ℂ}),i)
  refine ⟨t, ?_⟩
  have ek : D σ * l = k := mul_inv_cancel_left _ _
  have act := Best.action (k := l) σ (ek.symm ▸ hf)
  have eq := ((hg t).same e.symm).unique hm.pos act
  rw [eval_gal_int,ek,←e] at eq
  exact eq

private lemma ticket (hm : Power p m) (hy : y.Clean ℂ) (k) :
    ∃ f, Ticket y k f := by
  obtain ⟨d,w⟩ := Width.common U
  obtain ⟨f,hf⟩ := exists_best w hm hy k
  exact ⟨f,hf.small,hf.rep,
    fun v => (leading (v.hasQ _) ((w k).hasQ _)).trans hf.lead,
    hf.fixed hm.pos,fun v => (F.algebraic_iff_coeff (v.hasQ _)).mp
      (F.algebraic_of_finite (hf.orbit hm hy))⟩

/-! ### Continuity -/

/-- Equality tested on a list of tags even using separately adapted
representatives at each tag. -/
private lemma patch {n} {t : Fin n → Khat} (ht : reps U t) {z : Kummer m U}
    (h : ∀ i, ∃ a b, y.Rep a ∧ z.Rep b ∧
      eval (includeG (t i)) a = eval (includeG (t i)) b) : y = z := by
  obtain ⟨f,rf⟩ := y.rep_exists
  obtain ⟨g,rg⟩ := z.rep_exists
  let err (c) := c ^ m * g - f
  let v (i) := eval (includeG (t i)) (U := U)
  have step (s : Finset (Fin n)) : ∃ c, ∀ i ∈ s, v i (err c) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert i s _ ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨a,b,ra,rb,e⟩ := h i
      obtain ⟨x,ex⟩ := (rf.eq_iff ra).mp rfl
      obtain ⟨w,ew⟩ := (rb.eq_iff rg).mp rfl
      have hit : v i (err (x*w)) = 0 := by
        unfold err; rw [mul_pow,mul_assoc,ew,←ex,map_sub,map_mul,map_mul,sub_eq_zero]
        exact congrArg _ e.symm
      let u := err c * recip (err c)
      refine ⟨(1 - u) * c + u * (x*w), fun j hj => ?_⟩
      by_cases hjc : v j (err c) = 0
      · have : v j u = 0 := by simp [u,hjc]
        simpa [err,this] using hjc
      · have : v j u = 1 := by
          unfold u v; rw [map_mul,eval_recip,mul_inv_cancel₀ hjc]
        have ji := (Finset.mem_insert.mp hj).resolve_right (fun hj => hjc (hc j hj))
        subst j
        simpa [err,this] using hit
  obtain ⟨c,hc⟩ := step Finset.univ
  refine (rf.eq_iff rg).mpr ⟨c, sub_eq_zero.mp (E.ext fun k => ?_)⟩
  obtain ⟨i,e⟩ := tag ht k
  rw [←e,map_zero]
  exact hc i (Finset.mem_univ _)

open Filter

private lemma near_gal {K : Type} [Field K] (a : AlgebraicClosure K) :
    ∀ᶠ g : GalAbs K in 𝓝 1, g a = a :=
  (stabilizer_isOpen_of_isIntegral (K := K) a).mem_nhds (Subgroup.one_mem _)

private lemma near_const {x} (h : IsAlgebraic ℚ x) :
    ∀ᶠ g : Gℚ in 𝓝 1, ∀ σ, autRat σ = g → σ x = x := by
  obtain ⟨a,rfl⟩ := (mem_range_qbarComplex x).mpr h
  have t : ∀ᶠ g : Gℚ in 𝓝 1, g a = a :=
    near_gal a
  filter_upwards [t] with g hg σ e
  rw [← qbarComplex_autRat,e,hg]

private lemma near (t : Ticket y k f) :
    ∀ᶠ g : Gℚ in 𝓝 1, ∀ σ, autRat σ = g →
      eval (includeG k) (gal U σ f) = eval (includeG k) f := by
  obtain ⟨N,n,d⟩ := U.exists_principal_le
  have : NeZero N := ⟨n⟩
  let w := Width.principal d k
  obtain ⟨s,hs,e⟩ := F.detect_gal (w.hasQ f)
  have a := (eventually_all_finite hs).mpr (fun i _ => near_const (t.algebraic w i))
  have r : IsAlgebraic ℚ (qp N 1) := (((qp_primitive N).isIntegral (NeZero.pos _)).tower_top).isAlgebraic
  filter_upwards [near_const r,a] with g root h σ eg
  have dmat : Khat.reduce N (D σ) = 1 := by
    simp [GF.dmat,(cyc_one σ).mpr (root σ eg)]
  rw [eval_gal_int,eval_same_red d _ (l := k) (by rw [map_mul,dmat,one_mul]),
    e σ 1 (fun i hi => h i hi σ eg)]
  exact F.gal_one _

private lemma continuous (hm : Power p m) (hy : y.Clean ℂ) :
    ∀ᶠ g : Gℚ in 𝓝 1, ∀ σ, autRat σ = g → σ • y = y := by
  obtain ⟨n,r,h⟩ := tags U
  choose f t using fun i => ticket hm hy (r i)
  filter_upwards [eventually_all.mpr (fun i => near (t i))] with g fix σ e
  exact patch h fun i => ⟨_,_, (t i).rep.gal σ,(t i).rep, fix i σ e⟩

end Canonical

public theorem dictionary_impl (hm : Power p m) (hU : Marked U) : Entry p m U where
  right hx hk := (eisen hm hx hk).imp (fun _ h => h.1)
  left := links_of_clean hm
  clean := clean_of_links hm hU
  ticket := Canonical.ticket hm
  continuous := Canonical.continuous hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
