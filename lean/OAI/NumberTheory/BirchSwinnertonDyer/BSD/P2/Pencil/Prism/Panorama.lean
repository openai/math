module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Ember
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.SpecialAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith

/-!
## The auxiliary pencil

Choose high tensor degree before seeing any list of marks. For the
marks, build auxiliary coordinates: marked fibers simple and
distinct, fibers at highly divisible integers simple and transitive.
Then local contact at good places.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P2.Pencil
open Filter

variable {P : Pencil} {k : ℕ} {F : Level} {M : Finset P.Point}

namespace Prism

def target (r : P.Prism k) := P.ratio r.S r.T
def roots (r : P.Prism k) (z) := (r.U z).zeros.support

structure Round (r : P.Prism k) (F : Level) (z : Qbar) : Prop where
  simple : P.Simple k (r.U z)
  transit : ∀ y ∈ r.roots z, ∀ y' ∈ r.roots z,
    ∃ σ : GQ, F.res σ = 1 ∧ P.Moves σ y y'

structure Banner (r : P.Prism k) (F : Level) (M : Finset P.Point) (p : Nat.Primes) : Prop where
  geo : P.IsGeom
  level : P.AtLevel F
  s : r.S.AtLevel F
  t : r.T.AtLevel F
  marks : ∀ x ∈ M, P.Based x F
  den : ∀ x ∈ M, P.uVal x r.T ≠ 0
  inj : Set.InjOn r.target M
  simple : ∀ x ∈ M, P.Simple k (r.U (r.target x))
  spins : ∀ z : ℤ, (p.val : ℤ)^2 ∣ z → r.Round F z


lemma modulus (w : FPlace ℚ) :
    ∃ p : Nat.Primes, ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ v : AbsPlace, v.base = .finite w → v.abs p.val = a := by
  have lt : 1 < (w.p.val : ℝ) := by exact_mod_cast w.p.prop.one_lt
  refine ⟨w.p,_,inv_pos.mpr (zero_lt_one.trans lt), inv_lt_one_of_one_lt₀ lt, ?_⟩
  intro v h
  have e := v.abs_base w.p.val
  rw [h, Rat.cast_natCast] at e
  rw [e]
  change ‖algebraMap ℚ w.Completion _‖ = _
  rw [map_natCast,← map_natCast (algebraMap ℚ_[w.p] w.Completion),
    norm_algebraMap',Padic.norm_p]

variable {v : AbsPlace}

private lemma denominator (M : Finset P.Point) (hv : ¬v.IsArch)
    {x} (xt : P.x0 x = 1) (xp : P.y0 x = 0) (k : ℕ) :
    ∃ t : P.USec, P.At k t ∧ P.WholeAt v t ∧ v.abs (P.nVal v k x t) = 1 ∧
      (∀ F, P.AtLevel F → t.AtLevel F) ∧ ∀ y ∈ M, P.uVal y t ≠ 0 := by
  obtain ⟨b,hb⟩ : ∃ b : ℕ, (b : Qbar) ∉ P.x0 '' M := by
    by_contra! h
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R:=Qbar)))
      ((M.finite_toSet.image _).subset (by rintro _ ⟨n,rfl⟩; exact h n))
  refine ⟨_,At.power_one (P.pure_linearForm b) k,
    WholeAt.pow hv (WholeAt.sub hv (P.whole_uMon v _)
      ((P.whole_uMon v _).smul (AbsPlace.abs_natCast_le_one hv b))) k,
    by simp [nVal_eq,normalizer,linearForm,xt,xp], ?_, ?_⟩
  · intro F hf
    exact Sec.AtLevel.pow (fun _ ↦ hf) (Sec.AtLevel.ofMon.sub
      (Sec.AtLevel.ofMon.smul (natCast_mem _ b))) _
  · intro y hy
    rw [map_pow]; refine pow_ne_zero _ (fun h => hb ?_)
    exact ⟨y,hy,((P.order_linearForm_ne_zero b y).mp ((P.order_ne_zero_iff ..).mpr h)).2⟩

/-- Choose the tensor degree (as high as desired) before the list.
We may enlarge a field arbitrarily before constructing the auxiliary
pencil. More precisely, for any sufficiently large Galois field
(fixed threshold defining initial data) defining the marks. -/
lemma panorama (h : P.IsGeom) (N : ℕ) :
    ∃ k > N, ∃ p : Nat.Primes, ∀ᶠ F in atTop,
      ∀ M : Finset P.Point, (∀ y ∈ M, P.Based y F) →
        ∃ r : P.Prism k, r.Banner F M p ∧ ∃ m, r.Rates m := by
  obtain ⟨x,hx⟩ := P.pure_uY.zeros_support_nonempty P.uY_ne_zero Nat.one_pos
  have xp : P.y0 x = 0 := by
    simpa using (At.mem_zeros_iff P.pure_uY P.uY_ne_zero x).mp hx
  have xt := ((P.y0_cases x).resolve_left (by simp [xp])).1
  have := h.radical.isArith
  obtain ⟨v,g,sel⟩ := (Grid.frequent_extreme h.isFull x).exists
  obtain ⟨k,le,a,pa,near⟩ := sel (max N P.very)
  have hk : 0 < k := by omega
  obtain ⟨w,hw⟩ : ∃ w, v.base = .finite w := by
    cases e : v.base
    · exact ⟨_,rfl⟩
    · exact (g.nonarch (e.trans (congrArg _ (Subsingleton.elim ..)))).elim
  obtain ⟨p,_,_,lt,hp⟩ := modulus w
  refine ⟨k,by omega,p,?_⟩

  let d := g.disk x
  filter_upwards [P.eventually_atLevel,a.eventually_atLevel,d.T.eventually_atLevel,
    d.E.eventually_atLevel,Level.eventually_mem_all (fun i : Fin (k*P.deg) =>
      PowerSeries.coeff i (d.expansion k a))]
    with F level la ld le' series M marks

  obtain ⟨t,ht,wt,unit,lt',den⟩ := denominator M g.nonarch xt xp k
  have tF := lt' F level
  have pt := g.metric.primitive_val ht wt x unit
  obtain ⟨f⟩ := fuel_exists g.nonarch F
  have start := Spark.start (d:=d) g hk pa near la (fun i hi => series ⟨i,hi⟩)
    ht wt tF unit f
  obtain ⟨s,hs,safe,⟨spark,sF⟩,inj,simple⟩ :=
    g.full.numerator (by omega) (Spark.palette g start) M ht pt.ne den
  obtain ⟨r,rfl,rfl⟩ := h.prism hk hs ht (fun y => by
    by_contra! bad; rw [P.order_ne_zero_iff,P.order_ne_zero_iff] at bad
    exact safe y bad.2 bad.1)
  obtain ⟨m,rates,-⟩ := r.rates g.nonarch g.bezout spark.prim pt
    (spark.separate g hk ht wt unit)
  refine ⟨r,⟨h,level,sF,tF,marks,den,inj,?_,?_⟩,m,rates⟩
  · intro y hy; rw [U_eq]; exact simple y hy
  intro z hz
  have tiny : v.abs z < Real.exp (-f.r) := by
    have small := (hp v hw).trans_lt lt
    obtain ⟨c,rfl⟩ := hz
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_mul,map_pow]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _)
      (AbsPlace.abs_intCast_le_one g.nonarch _))
    rw [sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (f.step (natCast_mem _ _) small)
      (v.abs.nonneg _)) (mul_lt_of_lt_one_right (Real.exp_pos _) small)
  have spark' : Spark f d k (r.U z) := by rw [U_eq]; exact spark.move g ht wt tiny
  have lev : (r.U z).AtLevel F := by rw [U_eq]; exact sF.sub (tF.smul (intCast_mem _ _))
  obtain ⟨y,hy⟩ := (r.at_U z).zeros_support_nonempty (r.ne_U z) hk
  exact ⟨(spark'.orbit g hk level ld le' lev hy).1, fun _ h₁ =>
    (spark'.orbit g hk level ld le' lev h₁).2⟩

structure Open (r : P.Prism k) (M : Finset P.Point) (v : AbsPlace) : Prop where
  sound : P.Sound v
  ws : P.WholeAt v r.S
  wt : P.WholeAt v r.T
  extendsHere (y) : v.abs (P.nVal v k y r.T) ≠ 1 → v.abs (P.nVal v k y r.S) = 1
  unit : ∀ x ∈ M, v.abs (P.nVal v k x r.T) = 1
  integral : ∀ x ∈ M, v.abs (r.target x) ≤ 1
  apart : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → v.abs (r.target x - r.target y) = 1
  spread : ∀ x ∈ M, P.Spread v k (r.U (r.target x))

variable {r : P.Prism k} {p : Nat.Primes}

private lemma baseFree (r : P.Prism k) (y) (hy : y ∈ r.T.zeros.support) :
    P.uVal y r.S ≠ 0 := by
  have ey := (At.mem_zeros_iff r.at_T r.ne_T y).mp hy
  rw [← P.order_ne_zero_iff,T,r.order_back r.Q.pure_uY,
    r.Q.order_ne_zero_iff,uVal_uY] at ey
  rw [Ne,← P.order_ne_zero_iff,S,r.order_back r.Q.pure_uX,r.Q.order_ne_zero_iff,uVal_uX]
  rw [((r.Q.y0_cases _).resolve_left (by simp [ey])).1]
  exact one_ne_zero

lemma Banner.opens (b : r.Banner F M p) : ∀ᶠ v in outside, r.Open M v := by
  have ap : ∀ᶠ v in outside, ∀ x ∈ M, ∀ y ∈ M,
      x ≠ y → v.abs (r.target x - r.target y) = 1 := by
    refine (eventually_all_finset M).mpr fun x hx =>
      (eventually_all_finset M).mpr fun y hy => ?_
    by_cases h : x=y
    · simp [h]
    exact (outside.abs_eq (sub_ne_zero.mpr (fun e => h (b.inj hx hy e)))).mono
      fun _ hv _ => hv
  have := b.geo.radical.isArith
  filter_upwards [b.geo.isFull.sound,outside.whole r.S,
    outside.primitive r.at_T r.ne_T,ap,
    (eventually_all_finset M).mpr (fun x hx => outside.unit x k _ (b.den x hx)),
    (eventually_all_finset M).mpr (fun x _ => outside.abs_le (r.target x)),
    (eventually_all_finset M).mpr (fun x hx => outside.spread (b.simple x hx)),
    (eventually_all_finset _).mpr (fun y hy => outside.unit y k _ (r.baseFree y hy))]
    with v g ws pt apart unit integral spread extendsAt
  refine ⟨g,ws,pt.wholeAt,?_,unit,integral,apart,spread⟩
  intro y hy
  obtain ⟨x,hx,near⟩ : ∃ x ∈ r.T.zeros.support, P.chord v x y < 1 := by
    by_contra! bad
    apply hy
    rw [g.endpoint pt]
    refine Finset.prod_eq_one fun x hx => ?_
    dsimp only
    rw [(P.chord_le_one ..).antisymm (bad x hx),one_pow]
  have lt := (g.metric.lip r.at_S ws x y).trans_lt near
  rw [← sub_sub_self (P.nVal v k x r.S) (P.nVal v k y r.S),
    NA.sub_eq g.nonarch,extendsAt x hx]
  rwa [extendsAt x hx]

namespace Open
open Real
variable (o : r.Open M v) {z : Qbar} {x : P.Point}
include o

lemma primitive (hz : v.abs z ≤ 1) : P.Primitive v k (r.U z) := by
  obtain ⟨y,hy⟩ := r.at_T.zeros_support_nonempty r.ne_T r.pos
  have zero := (P.nVal_eq_zero v k y _).mpr ((At.mem_zeros_iff r.at_T r.ne_T y).mp hy)
  exact o.sound.metric.primitive_val (r.at_U _) (by
      rw [U_eq]; exact o.ws.sub o.sound.nonarch (o.wt.smul hz)) y (by
    rw [U_eq,map_sub,map_smul,zero,smul_zero,sub_zero]
    exact o.extendsHere y (by simp [zero]))

lemma val (hx : x ∈ M) :
    v.abs (P.nVal v k x (r.U z)) = v.abs (z - r.target x) := by
  have nt : P.uVal x r.T ≠ 0 := by
    intro h
    have hu := o.unit x hx
    simp [(P.nVal_eq_zero v k x _).mpr h] at hu
  have t : P.uVal x r.S = r.target x * P.uVal x r.T := (div_mul_cancel₀ _ nt).symm
  have : P.nVal v k x (r.U z) = -(z-r.target x)*P.nVal v k x r.T := by
    rw [U_eq,map_sub,map_smul,smul_eq_mul,nVal_eq,nVal_eq,t]; ring
  rw [this,map_mul,AbsoluteValue.map_neg,o.unit x hx,mul_one]

lemma total (hx : x ∈ M) (hz : v.abs z ≤ 1) (ne : z ≠ r.target x)
    (simple : P.Simple k (r.U z)) :
    ∑ y ∈ r.roots z, P.contact v x y = -log (v.abs (z-r.target x)) := by
  have e := (o.val (z:=z) hx).symm.trans (o.sound.endpoint (o.primitive hz) x)
  have nz : P.rootProd v (r.U z) x ≠ 0 := e ▸ (v.abs.pos (sub_ne_zero.mpr ne)).ne'
  rw [e,rootProd,Finsupp.prod,log_prod (Finset.prod_ne_zero_iff.mp nz),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y hy => by
    dsimp only
    rw [simple.ones hy,pow_one,chord_symm,neg_log_chord]

lemma close_target (hx : x ∈ M) (hz : v.abs z ≤ 1)
    {y} (hy : y ∈ r.roots z) (pos : 0 < P.contact v x y) :
    v.abs (z-r.target x) < 1 := by
  rw [← o.val hx]
  have h := o.sound.metric.lip (r.at_U z) (o.primitive hz).wholeAt x y
  rw [(P.nVal_eq_zero ..).mpr ((At.mem_zeros_iff (r.at_U _) (r.ne_U _) _).mp hy),sub_zero] at h
  refine h.trans_lt ?_
  rw [chord]; split <;> simp [pos]

lemma one (hx : x ∈ M) (ne : z ≠ r.target x) (lt : v.abs (z-r.target x) < 1) :
    ∃! y, y ∈ r.roots z ∧ 0 < P.contact v x y := by
  have g := o.sound
  have spread : P.Spread v k (r.U z) := by
    have e : r.U z = r.U (r.target x) - (z-r.target x) • r.T := by
      rw [U_eq,U_eq,sub_smul]; abel
    rw [e]
    exact (o.spread x hx).tilt g.metric g.endpoint r.at_T o.wt lt
  have hz : v.abs z ≤ 1 := by
    rw [← sub_add_cancel z (r.target x)]
    exact (AbsPlace.nonarch g.nonarch ..).trans (max_le lt.le (o.integral x hx))
  obtain ⟨y,hy,pos⟩ : ∃ y ∈ r.roots z, 0 < P.contact v x y := by
    by_contra! bad
    have h := Finset.sum_nonpos bad
    rw [o.total hx hz ne spread.simple] at h
    exact not_lt_of_ge h (neg_pos.mpr (log_neg (v.abs.pos (sub_ne_zero.mpr ne)) lt))
  have near (t) (pos : 0 < P.contact v x t) : P.chord v x t < 1 := by
    rw [chord]; split <;> simp [pos]
  refine ⟨y,⟨hy,pos⟩,fun t h => spread.uniq h.1 hy
    (g.metric.near_chain (by rw [chord_symm]; exact near t h.2) (near y pos))⟩

lemma apart_contacts (hz : v.abs z ≤ 1) {y} (hy : y ∈ r.roots z)
    {x'} (hx : x ∈ M) (hx' : x' ∈ M)
    (px : 0 < P.contact v x y) (px' : 0 < P.contact v x' y) : x = x' := by
  by_contra ne
  apply (o.apart x hx x' hx' ne).not_lt
  rw [show r.target x - r.target x' = -(z-r.target x)+(z-r.target x') by abel]
  apply lt_of_le_of_lt (AbsPlace.nonarch o.sound.nonarch ..)
  rw [AbsoluteValue.map_neg]
  exact max_lt (o.close_target hx hz hy px) (o.close_target hx' hz hy px')

end Open
end Prism
end BSD.P2.Pencil

end

/-!
## Integrated contacts

We take a progression, keeping values of the differences bounded
away from zero over each exceptional finite place. Total mass from
the product formula; conjugacy divides this evenly.
-/

@[expose] public noncomputable section
namespace BSD.P2.Pencil.Prism
open Real Pole Filter

structure Stride where
  start : ℕ
  step : ℕ
  start_pos : 0 < start
  step_pos : 0 < step

def Stride.term (s : Stride) (n : ℕ) := s.start + n * s.step

lemma Stride.tends (s : Stride) : Tendsto s.term atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  exact le_trans (by simpa using Nat.mul_le_mul_left n s.step_pos)
    (Nat.le_add_left (n*s.step) s.start)

structure Removed (E : Ban) (u : Qbar) (b z : ℕ) : Prop where
  ne : (z : Qbar) ≠ u
  arch (v : AbsPlace) : v.IsArch → |log (v.abs (z-u)) - log z| ≤ log 2
  finite (v : AbsPlace) : ¬v.IsArch → v.base ∈ E → v.abs (z-u) = v.abs (b-u)

private lemma safe (u : Qbar) :
    ∀ᶠ z : ℕ in atTop, (z : Qbar) ≠ u ∧
      ∀ v : AbsPlace, v.IsArch → |log (v.abs (z-u))-log z| ≤ log 2 := by
  obtain ⟨C,hC⟩ := (AbsPlace.finite_range_abs u).bddAbove
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C))]
    with z zp zh
  have pos : 0 < (z:ℝ) := by exact_mod_cast zp
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨v,hv⟩ := AbsPlace.surjective_base (.infinite ratInf)
    have lo : (z:ℝ) ≤ C := by
      rw [← AbsPlace.IsArch.abs_natCast hv,h]
      exact hC ⟨v,rfl⟩
    linarith
  intro v hv
  have hi := v.abs.add_le (z:Qbar) (-u)
  rw [← sub_eq_add_neg,hv.abs_natCast,AbsoluteValue.map_neg] at hi
  have lo := v.abs.add_le (z-u) u
  rw [sub_add_cancel,hv.abs_natCast] at lo
  have : v.abs u ≤ C := hC ⟨v,rfl⟩
  have i : z / (2:ℝ) ≤ v.abs (z-u) := by linarith
  have j : v.abs (z-u) ≤ 2 * z := by linarith
  have l := log_le_log (by positivity) i
  have h := log_le_log (lt_of_lt_of_le (by positivity) i) j
  rw [log_div pos.ne' (by norm_num)] at l
  rw [log_mul (by norm_num) pos.ne'] at h
  rw [abs_le]
  constructor <;> linarith

private lemma close (u : Qbar) (ne : u ≠ 0) (base : Place ℚ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : AbsPlace, ¬v.IsArch → v.base = base →
      v.abs n.factorial < v.abs u := by
  cases base with
  | infinite w =>
    exact Eventually.of_forall fun _ _ hv e =>
      (hv (e.trans (congrArg _ (Subsingleton.elim ..)))).elim
  | finite w =>
    obtain ⟨p,a,pos,lt,hp⟩ := modulus w
    have : ∀ᶠ j : ℕ in atTop, ∀ t ∈ Set.range (fun v : AbsPlace => v.abs u), a^j < t := by
      apply (AbsPlace.finite_range_abs u).eventually_all.mpr
      rintro t ⟨v,rfl⟩
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).eventually
        (gt_mem_nhds (v.abs.pos ne))
    obtain ⟨j,hj⟩ := this.exists
    filter_upwards [eventually_ge_atTop (p.val^j)] with n hn v hv hbase
    obtain ⟨m,hm⟩ := Nat.dvd_factorial (pow_pos p.prop.pos _) hn
    rw [hm,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,hp v hbase]
    exact (mul_le_of_le_one_right (pow_nonneg pos.le _)
      (AbsPlace.abs_natCast_le_one hv m)).trans_lt (hj _ ⟨v,rfl⟩)

private lemma stride (E : Ban) {I : Type*} [Finite I] (u : I → Qbar) (q : ℕ) (hq : 0 < q) :
    ∃ s : Stride, ∀ n, q ∣ s.term n ∧ ∀ i, Removed E (u i) s.start (s.term n) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_all.mpr (fun i => safe (u i)))
  let b := (B+1)*q
  have hi : B < b := by simpa only [mul_one] using! Nat.mul_le_mul_left (B+1) (show 1 ≤ q from hq)
  obtain ⟨j,hj,lt⟩ := ((eventually_ge_atTop q).and (eventually_all.mpr
    (fun i => (eventually_all_finset E).mpr (fun w _ => close _
      (sub_ne_zero.mpr (hB b hi.le i).1) w)))).exists
  refine ⟨⟨b,j.factorial,by omega,j.factorial_pos⟩,fun n => ?_⟩
  change q ∣ b + n * _ ∧ ∀ i, Removed E (u i) b (b+n*j.factorial)
  refine ⟨dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right (Nat.dvd_factorial hq hj) _), ?_⟩
  intro i
  obtain ⟨ne,h⟩ := hB (b+n*j.factorial) (by omega) i
  refine ⟨ne,h,fun v hv he => ?_⟩
  rw [Nat.cast_add,Nat.cast_mul (m:=n),add_sub_right_comm]
  apply (AbsPlace.nonarch hv).add_eq_left_of_lt v.abs.map_neg
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.abs.nonneg _)
    (AbsPlace.abs_natCast_le_one hv n)).trans_lt (lt i _ he v hv rfl)


variable {P : Pencil} {k : ℕ} {r : P.Prism k} {M : Finset P.Point} {E : Ban}
  {F : Level} {p : Nat.Primes}

open MeasureTheory
variable (bn : r.Banner F M p) (out : ∀ v : AbsPlace, v.base ∉ E → r.Open M v)

include bn out in
private lemma width_equal {z} (h : r.Round F z) {x y y'} (hx : x ∈ M)
    (hy : y ∈ r.roots z) (hy' : y' ∈ r.roots z) :
    (P.crop E y x).width = (P.crop E y' x).width := by
  obtain ⟨σ,one,move⟩ := h.transit _ hy _ hy'
  rw [← (crop_pin E y x).pin_eq, ← (crop_pin E y' x).pin_eq,
    pin_width,pin_width]
  have i := (measurePreserving_smul σ AbsPlace.μ).integral_comp
    (measurableEmbedding_const_smul _)
    (fun v => P.crop E y' x (.inl v))
  rw [← i]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [crop_inl,crop_inl,AbsPlace.base_smul]
  split; rfl
  have g := (out v ‹_›).sound
  have mov := g.full.moves bn.level one x
  rw [mov.id g.full (bn.marks x hx) one] at mov
  exact (mov.contact move g.full g.nonarch).symm

private def envelope (u : Qbar) (b : ℕ) :=
  log 2 • H + |growth (b-u)|


include bn out in
private lemma width_est {b z : ℕ} (h : r.Round F z)
    {x y} (hx : x ∈ M) (good : Removed E (r.target x) b z)
    (hy : y ∈ r.roots z) :
    |(r.Q.deg : ℝ) * (P.crop E y x).width - log z| ≤ (envelope (r.target x) b).width := by
  let err := (∑ y ∈ r.roots z, P.crop E y x) + growth (z-r.target x) - log z • H
  have mass : err.width = (r.Q.deg : ℝ)*(P.crop E y x).width-log z := by
    simp only [err,width_sub,width_add,width_sum,width_growth,add_zero,width_smul,width_H,mul_one]
    rw [Finset.sum_congr rfl (fun y' h' => width_equal bn out h hx h' hy),Finset.sum_const,
      roots,h.simple.card,nsmul_eq_mul,r.deg]
  rw [← mass]
  suffices |err| ≤ envelope (r.target x) b by
    apply abs_le'.mpr
    exact ⟨width_le_width ((le_abs_self _).trans this),
      by rw [← width_neg]; exact width_le_width ((neg_le_abs _).trans this)⟩
  rintro (v|t)
  · simp only [err,abs_apply,envelope,sub_apply,add_apply,sum_apply,growth_inl,smul_apply,H_inl,crop_inl]
    by_cases e : v.base ∈ E
    · simp only [_root_.ite_eq_left e, Finset.sum_const_zero,zero_add]
      split
      · rw [mul_one,mul_one]
        exact (good.arch v ‹_›).trans (le_add_of_nonneg_right (abs_nonneg _))
      · simp [good.finite v ‹_› e]
    · have o := out v e
      simp only [_root_.ite_eq_right e, _root_.ite_eq_right o.sound.nonarch,mul_zero,sub_zero,zero_add]
      rw [o.total hx (AbsPlace.abs_natCast_le_one o.sound.nonarch z) good.ne h.simple]
      simp [abs_nonneg]
  · simp [err,envelope,isPin_H t, fun y => crop_pin E y x t]


/-- For any sufficiently large finite set of excluded rational places,
integrated contact estimates on a progression. -/
structure Roll (r : P.Prism k) (F : Level) (M : Finset P.Point)
    (E : Ban) (s : Stride) (p : Nat.Primes) (C : ℝ) : Prop where
  openAt (v : AbsPlace) : v.base ∉ E → r.Open M v
  prime (v : AbsPlace) : v.base ∉ E → v.abs p.val = 1
  dvd (n) : p.val^2 ∣ s.term n
  round (n) : r.Round F (s.term n)
  safety (n) : ∀ x ∈ M, Removed E (r.target x) s.start (s.term n)
  nonneg : 0 ≤ C
  est (n) : ∀ x ∈ M, ∀ y ∈ r.roots (s.term n),
    |(P.crop E y x).width - log (s.term n) / r.Q.deg| ≤ C

include bn in
lemma Banner.roll : ∀ᶠ E in atTop, ∃ s C, r.Roll F M E s p C := by
  filter_upwards [exclude bn.opens,
    exclude (outside.abs_eq (a:=(p.val : Qbar)) (by exact_mod_cast p.prop.ne_zero))]
    with E o p'
  obtain ⟨s,g⟩ := stride E (fun x : M => r.target x) (p.val^2) (pow_pos p.prop.pos _)
  have round n : r.Round F (s.term n) := by
    simpa using bn.spins (s.term n) (by exact_mod_cast (g n).1)
  obtain ⟨c,hc⟩ := (M.finite_toSet.image
    (fun x => (envelope (r.target x) s.start).width / r.Q.deg)).bddAbove
  refine ⟨_,_,o,p',fun n => (g n).1, round, fun n x hx => (g n).2 ⟨x,hx⟩,
    le_max_right c 0,fun n x hx y hy => ?_⟩
  have d : 0 < (r.Q.deg : ℝ) := by exact_mod_cast r.Q.deg_pos
  refine le_trans (le_trans ?_ (hc ⟨x,hx,rfl⟩)) (le_max_left _ _)
  rw [le_div_iff₀' d,← abs_of_pos d,← abs_mul,abs_of_pos d,mul_sub,
    mul_div_cancel₀ _ d.ne']
  exact width_est bn o (round n) hx ((g n).2 ⟨x,hx⟩) hy

end BSD.P2.Pencil.Prism

end
end OAI.NumberTheory.BirchSwinnertonDyer
