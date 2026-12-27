module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Tinsel.Tinsel
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Sequin: splitting a product by powers of the point coordinate
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spray.Drop.Sequin

open BSD.Modular.GF.Tinsel Finset

private def phase (s : Finset ℕ) := ∑ i ∈ s, i
private def sign (s : Finset ℕ) : ℤ := (-1)^s.card
private def term (q : ℂ) (s : Finset ℕ) (t : ℂ) : ℂ :=
  (sign s * q ^ phase s) * t ^ s.card

variable {q : ℂ}

private lemma sum_term (hq : ‖q‖ < 1) (t : ℂ) :
    HasSum (fun s => term q s t) (veil q t) := by
  have h : Summable (fun s : Finset ℕ => ∏ i ∈ s, -(q^i*t)) :=
    summable_finsetProd_of_summable_norm (by
      simpa using (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖t‖)
  rw [veil]
  simp_rw [sub_eq_add_neg]
  rw [tprod_one_add h]
  refine h.hasSum.congr_fun fun s => ?_
  rw [term,phase,sign]
  simp_rw [← neg_one_mul (q^_ * _),prod_mul_distrib]
  simp [← prod_pow_eq_pow_sum,mul_assoc]

private lemma sum_euler (hq : ‖q‖ < 1) (t : ℂ) :
    HasSum (fun s => s.card * term q s t) (t * deriv (veil q) t) := by
  rw [show veil q = fun z => ∑' s, term q s z from
    funext fun z => (sum_term hq z).tsum_eq.symm]
  let r := ‖t‖ + 1
  have h := Complex.hasSum_deriv_of_summable_norm
    (F := term q)
    (sum_term hq (r : ℂ)).summable.norm
    (fun _ => by unfold term; fun_prop)
    (isOpen_lt continuous_norm (continuous_const (y := r)))
    (fun s w hw => by
      rw [term,term,norm_mul,norm_mul _ ((r:ℂ)^_), norm_pow,norm_pow,
        Complex.norm_real,Real.norm_of_nonneg (by unfold r; positivity : 0 ≤ r)]
      gcongr
      exact (show ‖w‖ < r from hw).le)
    (z := t) (lt_add_one ‖t‖)
  refine (h.mul_left t).congr_fun fun s => ?_
  rw [term, show deriv (term q s) t = _ from
      ((hasDerivAt_pow _ t).const_mul _).deriv]
  cases s.card with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one];ring

variable (D m : ℕ) [NeZero D]

private def group (s : Finset ℕ) : Fin D × ℕ :=
  (⟨s.card % D,Nat.mod_lt _ (NeZero.pos _)⟩, phase s + m * (s.card / D))

private lemma small (u) : {s | group D m s = u}.Finite := by
  refine (powerset (range (u.2 + 1))).finite_toSet.subset ?_
  rintro s rfl
  refine mem_powerset.mpr fun i hi => mem_range.mpr (Nat.lt_add_one_iff.mpr ?_)
  exact (show i ≤ phase s from single_le_sum (fun j _ => Nat.zero_le j) hi).trans
    (Nat.le_add_right ..)

private def coeff (w : Finset ℕ → ℤ) (k : Fin D) (n : ℕ) : ℤ :=
  ∑ s ∈ (small D m (k,n)).toFinset, w s * sign s

private lemma collect (w : Finset ℕ → ℤ) (t : ℂ) (nt : t ≠ 0)
    (ht : t^D = q^m) {x}
    (hs : HasSum (fun s => w s * term q s t) x) :
    ∃ a : Fin D → ℂ, (∀ k, HasSum (fun n => coeff D m w k n * q^n) (a k)) ∧
      x = ∑ k, t^k.val * a k := by
  have h : HasSum (fun u : Fin D × ℕ => t^u.1.val * (coeff D m w u.1 u.2 * q^u.2)) x := by
    refine (hs.tsum_fiberwise (group D m)).congr_fun fun u => ?_
    rw [show (group D m ⁻¹' {u}) = ↑(small D m u).toFinset by simp; rfl]
    refine Eq.trans ?_ ((small D m u).toFinset.tsum_subtype (fun s => w s * term q s t)).symm
    rw [coeff, Int.cast_sum,
      sum_mul,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have : group D m s = u := (Set.Finite.mem_toFinset (small D m u)).mp hs
    subst u
    rw [term,Int.cast_mul]
    dsimp [group]
    rw [pow_add,pow_mul,← ht]
    conv_rhs => rw [← Nat.div_add_mod s.card D,pow_add,pow_mul]
    ring
  have ha (k) : Summable (fun n => coeff D m w k n * q^n) := by
    simpa [← mul_assoc,nt] using (h.summable.prod_factor k).mul_left ((t^k.val)⁻¹)
  refine ⟨_,fun k => (ha k).hasSum,?_⟩
  exact (h.prod_fiberwise (g := fun k => t^k.val * ∑' n, coeff D m w k n * q^n)
    (fun k => (ha k).hasSum.mul_left _)).unique (hasSum_fintype _)

private theorem split :
    ∃ A B : Fin D → ℕ → ℤ,
      ∀ q t : ℂ, ‖q‖ < 1 → t ≠ 0 → t^D = q^m →
      ∃ a b : Fin D → ℂ,
        (∀ k, HasSum (fun n => A k n * q^n) (a k)) ∧
        (∀ k, HasSum (fun n => B k n * q^n) (b k)) ∧
        veil q t = ∑ k, t^k.val * a k ∧
        t * deriv (veil q) t = ∑ k, t^k.val * (k.val * a k + D * b k) := by
  let A := coeff D m (fun _ => 1)
  let B := coeff D m (fun s => ((s.card / D : ℕ) : ℤ))
  let C := coeff D m (fun s => s.card)
  have carry k n : C k n = k.val * A k n + D * B k n := by
    unfold C A B
    rw [coeff,coeff,coeff,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have : group D m s = (k,n) := ((small D m (k,n)).mem_toFinset).mp hs
    have val : s.card % D = k.val := congrArg (fun u => u.1.val) this
    rw [← val]
    conv_lhs => rw [← Nat.div_add_mod s.card D]
    push_cast
    ring
  refine ⟨A,B,fun q t hq nt ht => ?_⟩
  obtain ⟨a,sa,va⟩ := collect D m (fun _ => 1) t nt ht (x := veil q t)
    (by simpa using sum_term hq t)
  obtain ⟨c,sc,vc⟩ := collect D m (fun s => s.card) t nt ht
    (x := t * deriv (veil q) t) (by simpa using sum_euler hq t)

  have nD := NeZero.ne (D:ℂ)
  refine ⟨a,fun k => (c k - k.val * a k) / D, sa,fun k => ?_,va,?_⟩
  · refine (((sc k).sub ((sa k).mul_left (k.val:ℂ))).div_const D).congr_fun fun n => ?_
    change _ = ((C k n * q^n) - k.val * (A k n * q^n)) / D
    rw [carry]; push_cast; field_simp;ring
  · rw [vc]
    simp [mul_div_cancel₀ _ nD]

end BSD.P6.Spray.Drop.Sequin

namespace BSD.P6.Spray.Drop.Filterglass

open Filter BSD.Modular GF Ell.Tate Tinsel UpperHalfPlane Topology Rift
open scoped LaurentSeries

private lemma reads_one {D : ℕ} [NeZero D] {s : ℂ⸨X⸩} {f : ℍ → ℂ}
    (h : ∀ᶠ τ : ℍ in atImInfty, Reads s (qp D τ) (f τ))
    (t : Tendsto f atImInfty (𝓝 1)) : s.coeff 0 = 1 := by
  let w := s - HahnSeries.C 1
  by_contra n
  have a : w.coeff 0 ≠ 0 := by
    simp [w,sub_eq_zero,n]
  have no : w.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr
    (fun z => a (by rw [z];simp))
  have l : w.order ≤ 0 :=
    le_of_not_gt fun i => a (HahnSeries.coeff_eq_zero_of_lt_order i)
  have k := Reads.tending (s := w) (f := fun τ => f τ - 1) (qp_lim (NeZero.pos D))
    (h.mono fun τ u => u.sub (Reads.C 1))
  have b := (t.sub_const 1).mul
    ((tendsto_nhdsWithin_iff.mp (qp_lim (NeZero.pos D))).1.pow (-w.order).toNat)
  rw [sub_self,zero_mul] at b
  refine no (tendsto_nhds_unique k (b.congr (fun _ => ?_)))
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_neg,div_eq_mul_inv]

open Geo

private lemma reads_int (p : Nat.Primes) (A : ℕ → ℤ) :
    ∃ a ∈ calm p, ∀ (ι : Cp p →+* ℂ) (q x : ℂ),
      HasSum (fun n => A n * q^n) x → Reads (laurMap ι (laur a)) q x := by
  let F (i : ℤ) := if i < 0 then 0 else A i.toNat
  have tb : RelTB (Set.range fun i => (F i : Cp p)) := by
    refine (RelTB.finite (Set.finite_singleton (1 : Cp p))).addClosure.subset ?_
    rintro _ ⟨i,rfl⟩
    beta_reduce
    exact (show F i • (1 : Cp p) = F i by simp) ▸
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_singleton 1)) (F i)
  obtain ⟨a,c⟩ := exists_coeff _ tb (by
    filter_upwards [eventually_lt_atBot 0] with i hi; simp [F,hi])
  refine ⟨a,⟨norm_le.mpr (fun i => ?_),fun g _ => ?_⟩, fun ι q x h => ?_⟩
  · rw [c]; exact IsUltrametricDist.norm_intCast_le_one ..
  · ext i
    rw [coeff_smul,c]
    exact map_intCast (MulSemiringAction.toRingHom _ _ g) _
  · unfold Reads
    simp_rw [laurMap_coeff,coeff_laur,c,map_intCast]
    refine (Int.ofNat_injective.hasSum_iff ?_).mp ?_
    · intro i hi
      have : i < 0 := lt_of_not_ge (fun h => hi ⟨i.toNat,Int.toNat_of_nonneg h⟩)
      simp [F,this]
    · simpa [Function.comp_def,F, not_lt.mpr (Int.natCast_nonneg _)] using h

variable {p : Nat.Primes} {Φ : Sea p ≃+* ℂ} {D : ℕ} [NeZero D] {x : Rift p}

private lemma still (A : ℕ → ℤ) {f : ℍ → ℂ}
    (h : ∀ τ, HasSum (fun n => A n * q τ ^ n) (f τ)) :
    ∃ a ∈ calm p, Mists Φ D f (pull (NeZero.pos D) a) := by
  obtain ⟨a,ma,w⟩ := reads_int p A
  refine ⟨a,ma,Mists.pull (D := 1) ?_ (NeZero.pos D) (mul_one D).symm⟩
  refine .of_forall (fun τ => ?_)
  rw [show qp 1 τ = q τ by simp [qp,Function.Periodic.qParam,q,Ell.Tate.v,rho]]
  exact w _ _ _ (h τ)

private lemma firm {f : ℍ → ℂ} {a : Rift p} (h : Mists Φ D f a)
    (t : Tendsto f atImInfty (𝓝 1)) : 1 ≤ ‖a‖ := by
  have e := reads_one h t
  rw [shot_coeff] at e
  have v : coeff 0 a = 1 := (thru Φ).injective (by rwa [map_one])
  simpa [v] using norm_coeff_le a 0

omit [NeZero D] in
private lemma tends {g : ℍ → ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ τ, g τ ^ D = q τ ^ m) :
    Tendsto (fun τ => veil (q τ) (g τ)) atImInfty (𝓝 1) := by
  have hq : Tendsto q atImInfty (𝓝 0) := by
    unfold q Ell.Tate.v rho
    simpa [qp,Function.Periodic.qParam] using
      (tendsto_nhdsWithin_iff.mp (qp_lim Nat.zero_lt_one)).1
  have h : Tendsto (fun τ => ‖g τ‖^D) atImInfty (𝓝 0) := by
    simp_rw [← norm_pow,hg]
    simpa [zero_pow hm.ne'] using (hq.pow m).norm
  have t : Tendsto g atImInfty (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h.eventually (gt_mem_nhds (pow_pos he D))] with τ ht
    rw [dist_zero_right]
    exact lt_of_not_ge fun a => not_le_of_gt ht (pow_le_pow_left₀ he.le a _)
  rw [← veil_zero 0]
  exact (continuousAt_veil (by simp)).tendsto.comp (hq.prodMk_nhds t)

private lemma strip (A B : ℕ → ℤ) {f g : ℍ → ℂ}
    (h : ∀ τ, HasSum (fun n => A n * q τ ^ n) (f τ))
    (k : ∀ τ, HasSum (fun n => B n * q τ ^ n) (g τ)) (n : ℤ) :
    ∃ a, Take Φ D x (fun τ z => f τ + D * (n * g τ) * z) a := by
  obtain ⟨a,ma,va⟩ := still (Φ := Φ) (D := D) A h
  obtain ⟨b,mb,vb⟩ := still (Φ := Φ) (D := D) B k
  have md : Mists Φ D (fun _ => D) D := by
    simpa using Mists.intCast (Φ := Φ) (D := D) D
  refine ⟨_,_,?_,Whorl.quiet (NeZero.pos D) ma (mul_mem (intCast_mem _ n) mb)⟩
  rw [map_mul,map_intCast]
  refine .make (by simpa) (md.mul ((Mists.intCast n).mul vb)) (fun τ => ?_)
  simpa using (((hasDerivAt_id' (0:ℂ)).const_mul (D * (n * g τ))).const_add (f τ))

public lemma Atom.positive {F : Film} (h : Atom Φ D x F) (hx : ‖x‖ ≤ 1)
    {m : ℕ} (hm : 0 < m) (hf : ∀ τ, F τ 0 ^ D = q τ ^ m) :
    Plays Φ D x (fun τ z => veil (q τ) (F τ z)) := by
  obtain ⟨n,d⟩ := h.deriv
  obtain ⟨A,B,s⟩ := Sequin.split D m
  choose f g ha hb va vb using fun τ => s _ _ (qnorm τ) (h.nz τ _) (hf τ)
  let P (k : Fin D) : Film := fun τ z => f τ k + D * (n * g τ k) * z
  let G := ∑ k : Fin D, F^k.val * P k
  obtain ⟨a,t⟩ : ∃ a, Take Φ D x G a := by
    obtain ⟨_,i,_⟩ := h.runs
    choose b j using fun k => strip (Φ := Φ) (D := D) (x := x)
      (A k) (B k) (fun τ => ha τ k) (fun τ => hb τ k) n
    exact ⟨_,Take.sum _ (fun k => (i.pow k.val).mul (j k))⟩
  obtain ⟨b,r,w⟩ := t
  have mv : Mists Φ D (fun τ => veil (q τ) (F τ 0)) a := by
    simp_rw [va]
    simpa [G,Finset.sum_apply,P] using r.value
  have no := le_antisymm (w.bounds hx).1 (firm mv (tends hm hf))
  refine Take.plays ⟨_,.make mv r.gradient (fun τ => ?_),w⟩ no

  convert! ((diff_veil (qnorm τ) _).hasDerivAt.comp 0 (d τ)) using 1
  rw [mul_comm, mul_assoc, vb, Finset.mul_sum]
  unfold G
  rw [Finset.sum_apply]
  refine (HasDerivAt.sum ?_).deriv
  intro k _
  have dP : HasDerivAt (P k τ) (D * (n * g τ k)) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (D * (n * g τ k))).const_add (f τ k))
  convert! ((d τ).pow k.val).mul dP using 1
  dsimp [P]
  generalize k.val = l
  cases l with
  | zero => push_cast;ring
  | succ l => rw [Nat.succ_sub_one,pow_succ];ring

end BSD.P6.Spray.Drop.Filterglass

end OAI.NumberTheory.BirchSwinnertonDyer
