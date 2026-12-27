module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ETaleAccess


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop PowerSeries.WithPiTopology

variable {p : Nat.Primes}

open Brand

section
variable {b : Branch p}

private def Approaches (y : Target b → ℚ_[p]) : Prop :=
  ∀ (S : Finset (Target b)) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (c : ℚ_[p]) (_ : c ≠ 0) (j : ℤ) (u : (Λ p)ˣ),
      ∀ n ∈ S, Near ε (y n) (c * (p : ℚ_[p]) ^ ((n : ℤ)*j) * ev p n u)

private theorem touching {V : Hue p} {W : Wire V b} {x : V.Frames}
    (h : ∀ f, Approaches (W.y x f)) :
    Nonempty (Sail W x) := by
  classical
  obtain ⟨a, d, -, lt⟩ := Target.two b
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  obtain ⟨f, eq⟩ : ∃ f, ‖W.y x f a‖ = ‖W.y x f d‖ := by
    obtain ⟨c, -, j, u, hu⟩ := h 0 {a, d} (1/2) (by norm_num) (by norm_num)
    have both n (hn : n ∈ ({a, d} : Finset (Target b))) : ‖W.y x (-j) n‖ = ‖c‖ := by
      rw [Wire.y_zero, norm_mul, (hu n hn).norm_eq, norm_mul, norm_ev _ _ u.isUnit,
        mul_one, ← norm_mul, mul_neg, zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ hp)]
    exact ⟨_, (both a (by simp)).trans (both d (by simp)).symm⟩
  let y := W.y x f
  change ‖y a‖ = ‖y d‖ at eq
  have g : Approaches y := h f
  let k := Padic.valuation (y a)
  let q := (p : ℚ_[p]) ^ k
  have hq : q ≠ 0 := zpow_ne_zero _ hp
  have approx (S : Finset (Target b)) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
      ∃ u : (Λ p)ˣ, ∀ n ∈ S, Near ε (y n) (q * ev p n u) := by
    obtain ⟨c, hc, j, u, hu⟩ := g (insert a (insert d S)) ε he he'
    have ha := (hu a (by simp)).norm_eq
    have hd := (hu d (by simp)).norm_eq
    simp only [norm_mul, norm_ev _ _ u.isUnit, norm_zpow, mul_one] at ha hd
    rw [ha, hd] at eq
    have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have jj := (zpow_right_inj₀ (norm_pos_iff.mpr hp) (tiny_lt p).ne).mp
      (mul_left_cancel₀ hcn eq)
    obtain rfl : j = 0 := by
      by_contra hj; exact lt.ne (mul_right_cancel₀ hj jj)
    simp only [mul_zero, zpow_zero, mul_one] at ha hu
    have yc : y a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ hcn)
    have cq : ‖c / q‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hq), ←ha]
      rw [Padic.norm_eq_zpow_neg_valuation yc]
      simp [q, k]
    let z : ℤ_[p] := ⟨c/q, cq.le⟩
    have hu' : IsUnit (PowerSeries.C z * u.val) :=
      IsUnit.mul ((PadicInt.isUnit_iff.mpr cq).map PowerSeries.C) u.isUnit
    refine ⟨hu'.unit, fun n hn => ?_⟩
    rw [IsUnit.unit_spec, map_mul, ev_C, ← mul_assoc, show q * z = c by
      change q * (c/q) = _
      field_simp]
    exact hu n (by simp [hn])

  have : CompactSpace (Λ p) := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → ℤ_[p]))
  let t (i : Finset (Target b) × {ε : ℝ // 0 < ε}) : Set (Λ p)ˣ :=
    {u | ∀ n ∈ i.1, ‖y n - q * ev p n u‖ ≤ i.2.val * ‖q‖}
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  have mono {i j} (h : i.1 ⊆ j.1) (e : j.2.val ≤ i.2.val) : t j ⊆ t i := by
    intro u hu n hn
    exact (hu n (h hn)).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  have dir : Directed (· ⊇ ·) t := fun i j =>
    ⟨(i.1 ∪ j.1, ⟨min i.2.val j.2.val, lt_min i.2.property j.2.property⟩),
      mono Finset.subset_union_left (min_le_left ..),
      mono Finset.subset_union_right (min_le_right ..)⟩
  have cl i : IsClosed (t i) := by
    unfold t
    simp only [_root_.Set.ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (Continuous.norm (continuous_const.sub ?_)) continuous_const
    exact continuous_const.mul ((continuous_ev ..).comp Units.continuous_val)
  have ne i : (t i).Nonempty := by
    obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min i.2.property one_pos)
    obtain ⟨h, k⟩ := lt_min_iff.mp hε'
    obtain ⟨u, hu⟩ := approx i.1 hε k
    refine ⟨u, fun n hn => (hu n hn).bound.trans ?_⟩
    rw [norm_mul, norm_ev _ _ u.isUnit, mul_one]
    exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t dir ne (fun i => (cl i).isCompact) cl
  refine ⟨f, k, u, fun n => ?_⟩
  change y n = q * ev p n u
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  have hq' := norm_pos_iff.mpr hq
  have := Set.mem_iInter.mp hu ({n}, ⟨ε/‖q‖, div_pos hε hq'⟩) n (by simp)
  simpa only [div_mul_cancel₀ ε hq'.ne'] using this

end

section
variable (p)

private def skip (k : ℤ) : ℚ_[p] := if k = 0 then 1 else k

private lemma fact_two (n : ℕ) :
    fact p (n+2) = ((n : ℚ_[p])+2) * (n+1) * fact p (n+1) := by
  simp only [fact, Nat.succ_sub_one, Nat.factorial_succ]
  push_cast
  ring

private lemma step_succ (n : ℤ) :
    step p (n+1) = step p n * skip p n * skip p (n+1) := by
  by_cases h : 1 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ↑(m+1 : ℕ) := ⟨(n-1).toNat, by omega⟩
    unfold skip
    rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega),
      show (↑(m+1 : ℕ) : ℤ)+1 = ↑(m+2 : ℕ) by omega,
      step_pos, step_pos, fact_two]
    push_cast
    ring
  by_cases l : n ≤ -2
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -↑(m+2 : ℕ) := ⟨(-n-2).toNat, by omega⟩
    unfold skip
    rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega),
      show -(↑(m+2 : ℕ) : ℤ)+1 = -↑(m+1 : ℕ) by omega,
      step_neg _ _ (by omega), step_neg _ _ (by omega), fact_two]
    push_cast
    have nz (k : ℕ) : (↑k : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have nz' : (↑m : ℚ_[p])+2 ≠ 0 := by exact_mod_cast (m+1).succ_ne_zero
    field_simp
  rcases show n = -1 ∨ n = 0 by omega with rfl|rfl <;>
    norm_num [step, skip, fact]

private lemma base_step (n : ℤ) (t : ℕ) :
    step p (n+t) = step p n * baseJets p n t := by
  simp only [baseJets, Fintype.prod_prod_type]
  change step p (n+t) = step p n *
    ∏ i : Fin 2, ∏ j : Fin t, skip p (wt n i + j.val)
  simp only [Fin.prod_univ_two, wt, Fin.val_zero, Fin.val_one, Nat.cast_zero]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, step_succ, ih]
    simp [Fin.prod_univ_castSucc, show (1 : ℤ) + n + (t:ℤ) = n+t+1 by omega]
    ring

end

section
variable {T : Finset ℕ}

private lemma Lens.ct_p (D : Lens p) : D.ct (p : D.F) = p := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  simpa using D.ct_top _ ((isUnit_iff_ne_zero.mpr hp).map (algebraMap ℚ_[p] D.R))

private lemma bill (n t f J I m K : ℤ) (ht : n+t=m) (c d e s y P : ℚ_[p]) (hp : P ≠ 0) :
    d * P^(t*I) * ((c*y * P^(t*K)) / (e * P^(t*J))) * s * P^(n*f) =
    (d*c*s/e * P^(m*(I+K-J))) * P^(n*(f-(I+K-J))) * y := by
  have h :
      P^(m*(I+K-J)) * P^(n*(f-(I+K-J))) =
      P^(t*I) * P^(t*K) * P^(n*f) / P^(t*J) := by
    simp only [← zpow_add₀ hp, ← zpow_sub₀ hp, ← ht]
    congr 1
    ring
  rw [mul_assoc (d*c*s/e), h]
  ring

private lemma landed {b : Branch p} (v : Target b → ℚ_[p]) (A : Finset (Target b))
    (f m : ℤ) (ε : ℝ) (he : ε < 1)
    (S : Stage p T) (hd : S.Deep ε) (K : ℤ)
    (l : S.L.Rˣ) (r : S.H.Rˣ) (g : S.D.F) (hg : g ≠ 0)
    (page : ∀ n ∈ A, ∃ (t : ℕ) (ht : t ∈ T) (_ : n.val+t=m) (u : S.D.Rˣ),
      v n = S.L.spec t ht l * S.D.bot u * baseJets p n t ∧
      Near ε (S.H.spec t ht r * S.D.top u)
        (S.D.move (-t) g * (p : S.D.F)^((t:ℤ)*K))) :
    ∃ (a : ℚ_[p]) (_ : a ≠ 0) (j : ℤ) (u : (Λ p)ˣ),
      ∀ n ∈ A, Near ε (v n * step p n * (p : ℚ_[p]) ^ ((n:ℤ)*f))
        (a * (p : ℚ_[p]) ^ ((n : ℤ)*j) * ev p n u) := by
  obtain ⟨c, hc, y, hy⟩ := hd.translate m g hg
  obtain ⟨d, h₁, I, hI⟩ := hd.bottom l
  obtain ⟨e, h₂, J, hJ⟩ := hd.top r
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have ct {z : S.D.F} (hz : z ≠ 0) : S.D.ct z ≠ 0 := ((isUnit_iff_ne_zero.mpr hz).map _).ne_zero
  refine ⟨(d*c*step p m/S.D.ct e * (p : ℚ_[p])^(m*(I+K-J))), ?_, f-(I+K-J), y, ?_⟩
  swap
  · intro n hn
    obtain ⟨t, ht, hm, u, vn, h⟩ := page n hn
    have hr : S.H.spec t ht r ≠ 0 := (r.isUnit.map _).ne_zero
    have hCT := S.D.ct_near he h
    rw [map_mul, S.D.ct_top _ u.isUnit, map_mul, map_zpow₀, Lens.ct_p,
      show -(t:ℤ)=n.val-m by omega] at hCT
    have hR := S.D.ct_near he (hJ t ht)
    rw [map_mul, map_zpow₀, Lens.ct_p] at hR
    have hv := (hCT.trans ((hy n).mul_right _)).div hR
    rw [mul_div_cancel_left₀ _ (ct hr)] at hv
    rw [vn, mul_assoc (_ * _) (baseJets ..), mul_comm (baseJets ..), ← base_step, hm,
      ← bill n t f J I m K hm _ _ _ _ _ _ hp]
    exact (((hI t ht).mul hv).mul_right _).mul_right _
  · exact mul_ne_zero (div_ne_zero
      (mul_ne_zero (mul_ne_zero h₁ hc) (step_ne p m)) (ct h₂)) (zpow_ne_zero _ hp)

end

private lemma G_val (p : Nat.Primes) : G p = 1 + q p := by
  rw [G, val_γ]
  have : p.val ^ Brand.rad p = q p := by
    simp only [Brand.rad, q]
    split <;> simp_all
  rw [← this]
  simp

section
variable {F : Type} [NormedField F] [IsUltrametricDist F]

private lemma prod_near {ι : Type} {ε : ℝ} (he : 0 ≤ ε)
    {f g : ι → F} (h : ∀ i, Near ε (f i) (g i)) (S : Finset ι) :
    Near ε (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using Near.refl he (1 : F)
  | @insert i S hS ih =>
    rw [Finset.prod_insert hS, Finset.prod_insert hS]
    exact (h i).mul ih

variable [NormedAlgebra ℚ_[p] F] [CompleteSpace F]

omit [IsUltrametricDist F] in
private lemma shifted (t : ℕ) {w : F} (hw : ‖w‖ < 1) :
    ell p (shift p t w) = (t:F) + ell p w := by
  have h := isLogUnit_of_norm_one (norm_G p)
  let f := algebraMap ℚ_[p] F
  have h' : IsLogUnit (f (G p ^ t)) := by
    apply isLogUnit_of_near
    rw [← map_one f, ← map_sub, norm_algebraMap']
    simpa using (norm_sub_G p t).trans_lt (tiny_lt p)
  have h'' : IsLogUnit (1+w) := isLogUnit_of_near (by simpa)
  rw [ell, ell, one_shift, zpow_natCast, Algebra.smul_def (G p ^ t),
    ulog_mul p h' h'', smul_add]
  congr 1
  have log : ulog p (f (G p ^ t)) = f (ulog p (G p ^ t)) :=
    (map_ulog p (Algebra.ofId _ F) (continuous_algebraMap ..) (h.pow t)).symm
  rw [log, ulog_pow p h, G_val, ← gammaLog, Algebra.smul_def]
  rw [← map_mul, nsmul_eq_mul, mul_comm (t:ℚ_[p]), ← mul_assoc,
    inv_mul_cancel₀ (gammaLog_ne p), one_mul, map_natCast]

private lemma jets_close (n : ℤ) (t : ℕ) {w : F} (hw : ‖w‖ < 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (big : 1 ≤ ε * ‖ell p (shift p (-t) w)‖) :
    Near ε (jets p n t w) (ell p (shift p (-t) w) ^ (2*t)) ∧ jets p n t w ≠ 0 := by
  let L := ell p (shift p (-t) w)
  suffices h : Near ε (jets p n t w) (L ^ (2*t)) by
    have hL : L ≠ 0 := by intro e; change 1 ≤ ε * ‖L‖ at big; norm_num [e] at big
    exact ⟨h, mt h.eq_zero.mp (pow_ne_zero _ hL)⟩
  have h := shifted (p := p) t (shift_lt p (-t) hw)
  rw [← shift_add, add_neg_cancel, shift_zero] at h
  rw [jets, show L ^ (2*t) = ∏ _i : Fin 2 × Fin t, L by simp]
  refine prod_near he.le (fun i => Near.of_bound he' (le_trans ?_ big)) _
  have u := IsUltrametricDist.norm_intCast_le_one F (t+(wt n i.1+i.2.val))
  push_cast at u
  rw [h]
  rwa [add_right_comm, add_sub_cancel_right]

end

end BSD.P6.LocalEps.North

namespace BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

open Band Function

variable {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
variable {U V : Hue p} {v w : F}

/-- Identical Galois action in coordinates. -/
private def Same (U V : Hue p) (v w : F) : Prop :=
  ∀ {J : Band} (g) (x : U.c.Big F J), U.c.bigGal v g x = V.c.bigGal w g x

variable {J : Band}

private lemma incl (U : Hue p) :
    Injective (U.c.includeD (J := J) F) := by
  intro x y h
  rw [←sub_eq_zero, ←norm_eq_zero, ←U.c.norm_includeD F, map_sub, h]
  simp

variable (s : Same U V v w)
include s

private lemma get (x : Box F (U.c.D J)) :
    ∃ y, V.c.includeD F y = U.c.includeD F x := by
  apply (V.c.exact_bigGal w (U.c.includeD F x)).mp
  intro g hg
  exact (s g _).symm.trans ((U.c.exact_bigGal v _).mpr ⟨x, rfl⟩ g hg)

private def stepUp : Box F (U.c.D J) →ₗ[F] Box F (V.c.D J) where
  toFun x := (get s x).choose
  map_add' x y := incl V (by
    rw [map_add (V.c.includeD F), (get s _).choose_spec, (get s _).choose_spec, (get s _).choose_spec]
    exact map_add ..)
  map_smul' r x := incl V (by
    rw [RingHom.id_apply, map_smul (V.c.includeD F), (get s _).choose_spec, (get s _).choose_spec]
    exact map_smul ..)

private lemma eye (x : Box F (U.c.D J)) :
    V.c.includeD F (stepUp s x) = U.c.includeD F x := (get s x).choose_spec

private lemma up : Bijective (stepUp (J := J) s) := by
  constructor
  · intro x y h
    exact incl U ((eye s x).symm.trans ((congrArg _ h).trans (eye s y)))
  · intro y
    have rev : Same V U w v := fun g x => (s g x).symm
    exact ⟨stepUp rev y, incl V ((eye s _).trans (eye rev y))⟩

private lemma turn (x) :
    V.c.v w J (stepUp s x) = stepUp s (U.c.v v J x) := by
  apply incl V
  rw [eye, V.c.includeD_v, U.c.includeD_v, eye]
  exact congrArg (· - (U.c.includeD F x)) (s _ _).symm

private lemma bright (h : U.Bright v) : V.Bright w := by
  have inj (J : Band) (f : Injective (U.c.v v J)) : Injective (V.c.v w J) := by
    intro x y e
    obtain ⟨x, rfl⟩ := (up s).2 x
    obtain ⟨y, rfl⟩ := (up s).2 y
    rw [turn, turn] at e
    exact congrArg _ (f ((up s).1 e))
  refine ⟨inj _ h.inj, inj _ h.bij.1, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (up s).2 x
  obtain ⟨x, rfl⟩ := h.bij.2 x
  exact ⟨_, turn s x⟩

private def climbL : U.Vert v →ₗ[F] V.Vert w :=
  U.c.cokerLift v ((V.c.qv w _).comp (stepUp s)) (fun x => by
    rw [LinearMap.comp_apply, ← turn, Coord.qv_v])

private lemma climbL_q (x) :
    climbL s (U.c.qv v _ x) = V.c.qv w _ (stepUp s x) := rfl

private def climb : U.Vert v ≃ₗ[F] V.Vert w :=
  LinearEquiv.ofBijective (climbL s) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      obtain ⟨x, rfl⟩ := U.c.qv_surjective _ _ x
      rw [climbL_q, Coord.qv_eq_zero] at h
      obtain ⟨a, h⟩ := h
      obtain ⟨a, rfl⟩ := (up s).2 a
      rw [turn] at h
      rw [←(up s).1 h, Coord.qv_v]
    · intro x
      obtain ⟨x, rfl⟩ := V.c.qv_surjective _ _ x
      obtain ⟨x, rfl⟩ := (up s).2 x
      exact ⟨_, climbL_q s x⟩)

private lemma climb_q (x) :
    climb s (U.c.qv v _ x) = V.c.qv w _ (stepUp s x) := rfl

private lemma climb_send (x : U.c.D _) (y : V.c.D _) (e : x.val = y.val) :
    climb s (U.send v x) = V.send w y := by
  rw [Hue.send, climb_q, Hue.send]
  congr 1
  apply incl V
  rw [eye, U.c.includeD_tmul, V.c.includeD_tmul]
  exact congrArg (fun z : U.c.Full (core p) => Box.tmul (1:F) z) e

variable [CompleteSpace F] (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)

private def stepEt : CRep.SHom (RingHom.id F) (U.et v hv) (V.et w hw) where
  hom := LinearMap.id
  cont := continuous_id
  comm g x := by
    have inj : Injective (U.c.bridgeIn F (core p)) := by
      intro x y h
      rw [←sub_eq_zero, ← norm_eq_zero, ← U.c.norm_bridgeIn F (core p), map_sub, h]
      simp
    apply inj
    exact (U.c.bridge_etGal v hv g x).trans ((s g _).trans
      (V.c.bridge_etGal w hw g x).symm)

omit s

/-- Read the edge of an étale class using just H' and gamma. -/
private def Tells (U : Hue p) {v : F} (hv : ‖v‖ < 1) (y : (U.live v hv).Z)
    (x : Box F (U.c.D (core p))) : Prop :=
  ∃ b,
    (∀ g ∈ H' p, U.c.bridgeIn F (core p) (y.val (fun _ => g)) +
      (U.c.bigGal v g b - b) = 0) ∧
    U.c.bridgeIn F (core p) (y.val (fun _ => gamma p)) +
      (U.c.bigGal v (gamma p) b - b) = U.c.includeD F x

private lemma read (y : (U.live v hv).Z) :
    ∃ x, Tells U hv y x ∧ U.c.etProj v hv ((U.live v hv).q1 y) = U.c.qv v _ x := by
  obtain ⟨a, e⟩ := (U.c.cube 1 v).q1_surjective
    ((U.c.etEquiv v hv).symm ((U.live v hv).q1 y))
  refine ⟨a.val.1, ?_, ?_⟩
  · rw [LinearEquiv.eq_symm_apply] at e
    rw [Coord.etEquiv_apply, Coord.et_access, Coord.comparison_read] at e
    obtain ⟨b, _, h⟩ := e
    exact ⟨b, h⟩
  · change U.c.proj _ _ ((U.c.etEquiv v hv).symm _) = _
    rw [←e, Coord.proj_q1]

private lemma read_at (y : (U.live v hv).Z) (x) (h : Tells U hv y x) :
    U.c.etProj v hv ((U.live v hv).q1 y) = U.c.qv v _ x := by
  obtain ⟨a, ⟨b, bH, bγ⟩, ha⟩ := read hv y
  obtain ⟨c, cH, cγ⟩ := h
  have fix (g) (hg : g ∈ H' p) : U.c.bigGal v g (b-c) = b-c := by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact add_left_cancel ((bH g hg).trans (cH g hg).symm)
  obtain ⟨z, hz⟩ := (U.c.exact_bigGal v _).mp fix
  rw [ha, Coord.qv_eq]
  refine ⟨z, incl U ?_⟩
  rw [Coord.includeD_v, hz, map_sub, map_sub, ←bγ, ←cγ]
  abel

include s in
private lemma climb_et (y) :
    V.c.etProj w hw ((stepEt s hv hw).live.h1 y) = climb s (U.c.etProj v hv y) := by
  obtain ⟨y, rfl⟩ := Trio.q1_surjective _ y
  obtain ⟨a, ⟨b, bH, bγ⟩, ha⟩ := read hv y
  rw [ha, climb_q, Trio.Map.h1_q1]
  apply read_at
  refine ⟨b, ?_, ?_⟩
  · intro g hg
    rw [←s g b]
    exact bH g hg
  · rw [←s (gamma p) b, eye]
    exact bγ

private lemma see (h : U.Bright v) (a : U.Edge v) (i) :
    U.c.etProj v hv (U.upper h a hv i) = a i := by
  simp only [Coord.etProj, Hue.upper, Basis.map_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact U.proj_high ..

private lemma once (h : U.Bright v) : Injective (U.c.etProj v hv) :=
  (U.c.proj_bijective h.bij 1).1.comp (U.c.etEquiv v hv).symm.injective

include s in
private lemma climb_upper (h : U.Bright v) (a : U.Edge v) (i) :
    (stepEt s hv hw).live.h1 (U.upper h a hv i) =
      V.upper (bright s h) (a.map (climb s)) hw i := by
  apply once hw (bright s h)
  rw [climb_et, see, see, Basis.map_apply]

variable (V) (t : ℕ) (dt : tame p ∣ t)

include dt

private lemma χt {g} (hg : g ∈ H' p) : chiQp p g ^ t = 1 := by
  obtain ⟨n, rfl⟩ := dt
  rw [pow_mul, (mem_H' _).mp hg, one_pow]

omit [IsUltrametricDist F] in
private lemma twist_tw (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (h : shift p t v = w) (g) :
    chiQp p g ^ t • tw p v g = tw p w g := by
  let P g := chiQp p g ^ t • tw p v g = tw p w g
  have mul (a b : Gp p) (x : P a) (y : P b) : P (a*b) := by
    unfold P at *
    rw [map_mul, mul_pow, tw_mul _ hv, tw_mul _ hw, ←x, ←y, mul_smul, smul_mul_assoc, mul_smul_comm]
  refine closure_minimal (t := {g | P g}) ?_ (isClosed_eq
    (((continuous_chiQp p).pow _).smul (continuous_tw p hv)) (continuous_tw p hw)) (cyc_dense p g)
  rintro _ ⟨n, a, ha, rfl⟩
  induction n with
  | zero =>
    simp only [_root_.Set.mem_ofPred_eq, pow_zero, one_mul, P]
    rw [χt t dt ha, one_smul, tw_H' _ _ ha, tw_H' _ _ ha]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine mul _ _ ?_ ih
    unfold P
    rw [chi_gamma, ←G_val, tw_gamma, tw_gamma, ←h, one_shift, zpow_natCast]

private lemma same_t (hw : ‖w‖ < 1) :
    Same (V.atT t) V (shift p (-t) w) w := by
  intro J g x
  let v := shift p (-t) w
  change (V.atT t).c.bigGal v g x = _
  have he := twist_tw t dt (shift_lt p (-t) hw) hw (by
    rw [← shift_add, add_neg_cancel, shift_zero]) g
  induction x using Box.induction with
  | tmul r y =>
    rw [Coord.bigGal_tmul]
    erw [V.c.bigGal_tmul w g r y]
    have diag : (V.atT t).c.diagL g y = chiQp p g ^ t • V.c.diagL g y := V.c.twist_diag t g y
    rw [diag, ←he, smul_mul_assoc]
    exact (map_smul (Box.mkL p (tw p v g * r)) _ (V.c.diagL g y)).trans (Box.smul_t ..)
  | add a b i j =>
    rw [map_add, i, j]
    exact (map_add (V.c.bigGal w g) a b).symm
  | closed =>
    exact isClosed_eq ((V.atT t).c.bigGal v g).continuous (V.c.bigGal w g).continuous

private def back (x : V.c.D J) : (V.atT t).c.D J :=
  ⟨x.val, fun g hg => by
    change (V.c.twist t).diag g x.val = _
    rw [V.c.twist_diag, χt t dt hg, one_smul, x.property g hg]⟩

private lemma climb_tone (hw : ‖w‖ < 1) (x : (V.atT t).c.D (core p)) :
    V.c.toneVert t w le_rfl ((V.atT t).send w x) =
      climb (same_t V t dt hw) ((V.atT t).send (shift p (-t) w)
        (back V t dt (V.c.timesT t le_rfl x))) := by
  rw [climb_send _ (back V t dt (V.c.timesT t le_rfl x)) (V.c.timesT t le_rfl x) rfl]
  change V.c.qv w _ (Box.right p F (V.c.timesT t le_rfl) (Box.tmul 1 x)) = _
  rw [Box.right_tmul]
  rfl

variable {T : Finset ℕ} {K : ℕ} {ε : ℝ}

omit dt in
private lemma clear_map (σ : F →ₐ[ℚ_[p]] F) (hσ : Continuous σ) (hs : σ v = w)
    {x} (A : U.Clear x T K ε v) (B : U.Clear x T K ε w) (i) :
    (U.c.etCoeff σ hσ hv hw hs).live.h1
      (U.upper A.toBright A.edge hv i) = U.upper B.toBright B.edge hw i := by
  rw [Hue.upper, Hue.upper, Basis.map_apply, Basis.map_apply,
    Coord.etEquiv_apply, Coord.etEquiv_apply]
  have h : (U.c.cubeMap σ hσ (map_one σ) hs).h1 (U.high A.toBright A.edge 1 i)
      = U.high B.toBright B.edge 1 i := by
    apply (U.c.proj_bijective B.bij 1).1
    rw [Coord.proj_cubeMap, Hue.proj_high, Hue.proj_high, A.eqn, B.eqn,
      Hue.send, Hue.send, Coord.cokerMap_qv, Box.coeff_tmul, map_one]
  exact ((U.c.etMap σ hσ hv hw hs).comp_h1 (U.c.et_map v hv) _).symm.trans (by
    rw [Coord.et_map_natural, Trio.Map.comp_h1, h])

/-- Move the top-edge center frame to the target, via the mode at the
shifted weight. -/
private theorem slide (hw : ‖w‖ < 1) (ht : t ∈ T) (e : U = V.atT t)
    (σ : F →ₐ[ℚ_[p]] F) (hσ : Continuous σ) (hs : σ w = shift p (-t) w)
    {x} (A : U.Clear x T K ε w) (B : U.Clear x T K ε (shift p (-t) w)) :
    ∃ (f : CRep.SHom σ.toRingHom (U.et w hw) (V.et w hw)),
      (∀ y i, f y i = σ (y i)) ∧
      ∃ (h : V.Bright w) (z : V.Edge w),
        (∀ i, f.live.h1 (U.upper A.toBright A.edge hw i) = V.upper h z hw i) ∧
        Near ε (z.det (fun i =>
            V.c.toneVert t w le_rfl ((e ▸ A.edge : (V.atT t).Edge w) i)))
          (((p:F)^K * ell p (shift p (-t) w))^(2*t)) := by
  subst U
  have hv := shift_lt p (-t) hw
  have same : Same (V.atT t) V (shift p (-t) w) w := same_t V t dt hw
  let f := (V.atT t).c.etCoeff σ hσ hw hv hs
  let g := stepEt same hv hw
  refine ⟨g.comp f, fun y i => rfl, bright same B.toBright, B.edge.map (climb same), ?_, ?_⟩
  · intro i
    change (Trio.Map.comp (υ:=σ.toRingHom) g.live f.live).h1 _ = _
    rw [Trio.Map.comp_h1, clear_map _ _ _ _ _ A B i]
    exact climb_upper ..
  · rw [Basis.det_map]
    change Near ε (B.edge.det ((climb same).symm ∘ (fun i =>
      V.c.toneVert t w le_rfl (A.edge i)))) _
    simp only [comp_def, A.eqn, climb_tone V t dt hw, LinearEquiv.symm_apply_apply]
    exact B.det t ht _ (fun _ => rfl)

end BSD.P6.LocalEps.North

namespace BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

open Band Brand

variable {T : Finset ℕ}

/-- Substitute the determinant estimate in the top equation. -/
private lemma rising {F : Type} [NormedField F] [IsUltrametricDist F]
    (P : F) (ε : ℝ) (t K : ℕ) {J r d a L : F}
    (page : a * d = r * J)
    (close : Near ε J (L^(2*t))) (nz : J ≠ 0)
    (det : Near ε d ((P^K * L)^(2*t))) :
    Near ε r (a * P^((t : ℤ) * (2*(K:ℤ)))) := by
  rw [mul_pow] at det
  have h := (det.trans (close.symm.mul_left _)).mul_left a
  rw [page, ←mul_assoc, ←pow_mul] at h
  have h := h.mul_right J⁻¹
  rw [mul_inv_cancel_right₀ nz, mul_inv_cancel_right₀ nz] at h
  rw [show (t:ℤ)*(2*(K:ℤ)) = ((K*(2*t) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  exact h

variable {V : Hue p} {b : Branch p} (W : Wire V b)

private lemma noon (h : V.Nice) {m : ℤ} (hm : 2 ≤ m) :
    Positive (V.atT m).V := by
  refine ⟨h.dr_atT _, le_bot_iff.mp ?_⟩
  intro x hx
  rw [Submodule.mem_bot]
  apply (V.atT m).d.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => (h.ad_atT m 0 x).mp (by rwa [neg_zero]) i (by unfold wt; omega)

private lemma tidy {D : Lens p} (h : V.Bright D.w) : (V.live D.w D.small).Pure := by
  apply (V.c.et_map_quasi _ _).pure_iff.mp
  have e := V.c.cube_acyclic_edges h.bij.2 h.inj 1
  exact ⟨e.1, e.2⟩

private def clasp (D : Lens p) (m : ℤ) (h : On b m) : Clasp D (V.atT m) where
  I := W.I
  col := W.light m h _ _
  bot := W.light m h _ _
  top := W.light m h _ _
  low := W.burn h h D.bot
    ((shift_map p D.bot.toAlgHom m D.X).trans (congrArg _ D.bot_X))
    ((V.atT m).c.etCoeff _ _ _ _ _) (fun _ _ => rfl)
  high := W.burn h h D.top
    ((shift_map p D.top.toAlgHom m D.X).trans (congrArg _ D.top_X))
    ((V.atT m).c.etCoeff _ _ _ _ _) (fun _ _ => rfl)

/-- Columnwise formula from the band law and slide.
`g` is the cost of the frame at top. The scalar `u` absorbs
the vertical motion; it's a disk unit so CT reads it at bottom. -/
private lemma page (h : V.Nice)
    (S : Stage p T) {m : ℤ} (hm : On b m)
    {x K} {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (A : (V.atT m).Clear x T K ε S.D.w)
    {l r} (thread : Thread S m (V.atT m) A.edge l r)
    (n : Target b) (t : ℕ) (ht : t ∈ T) (ht' : 1 ≤ t) (dt : tame p ∣ t) (hn : n.val+t=m)
    (B : (V.atT m).Clear x T K ε (shift p (-t) S.D.w))
    (a : (V.atT n).Frame) (bk : (V.atT n).BK n a) :
    let g := cost (W.light m hm S.D.w S.D.small)
        ((V.atT m).upper A.toBright A.edge S.D.small)
    ∃ u : S.D.Rˣ,
      W.origin n n.property.1 a * ratio (V.atT n) 1 =
        S.L.spec t ht l * S.D.bot u * baseJets p n t ∧
      Near ε (S.H.spec t ht r * S.D.top u)
        (S.D.move (-t) g * (p:S.D.F)^((t:ℤ)*(2*(K:ℤ)))) := by
  intro g
  have e : V.atT m = (V.atT n).atT t := by rw [Hue.atT_atT, hn]
  let σ := S.D.move (-t)
  obtain ⟨f, hf, k, z, hz, det⟩ := slide (V.atT n) t dt S.D.small ht e
    σ.toAlgHom σ.cont (S.D.move_w _) A B
  have hs : σ (shift p m S.D.w) = shift p n S.D.w := by
    refine (shift_map p σ.toAlgHom m S.D.w).trans ?_
    change shift p m (S.D.move (-t) _) = _
    rw [S.D.move_w, ← shift_add, show m + -(t:ℤ) = n.val by omega]
  obtain ⟨map⟩ := W.burn hm n.property.1 σ hs f hf
  let Y := clasp W S.D n n.property.1
  have cost_z : cost Y.top ((V.atT n).upper k z S.D.small) = S.D.move (-t) g :=
    pricing_move map (tidy A.toBright) (tidy k) _ _ hz
  obtain ⟨close, nz⟩ := jets_close n t S.D.small he he' B.big
  obtain ⟨u, low, high⟩ := thread t ht ht' n n.property.2 hn _ e
    (h.dr_atT _) (h.int_atT _) (h.reg _ n.property.2) nz a bk k z Y
  rw [cost_z] at high
  exact ⟨u, low, rising _ _ _ _ high close nz det⟩

private lemma plan (N : Finset (Target b)) :
    ∃ m, On b m ∧ 2 ≤ m ∧
      ∃ T : Finset ℕ, (∀ t ∈ T, tame p ∣ t) ∧
        ∀ n ∈ N, ∃ t ∈ T, 1 ≤ t ∧ n.val+t=m := by
  classical
  obtain ⟨k, hk⟩ := ((N.finite_toSet).image Subtype.val).bddAbove
  obtain ⟨m, hm, r⟩ := exists_on b (max k 1)
  have lt (n) (hn : n ∈ N) : n.val < m :=
    lt_of_le_of_lt (hk ⟨n, hn, rfl⟩) (lt_of_le_of_lt (le_max_left ..) r)
  let t (n : Target b) := (m-n.val).toNat
  have tt (n) (hn : n ∈ N) : (t n:ℤ) = m-n.val :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (lt _ hn).le)
  refine ⟨m, hm, by omega, N.image t, ?_, ?_⟩
  · intro s hs
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
    change period p ∣ t n
    rw [←ZMod.natCast_eq_zero_iff, ← Int.cast_natCast, tt n hn, Int.cast_sub]
    exact sub_eq_zero.mpr (Eq.trans hm (Eq.symm n.property.1))
  · intro n hn
    have := tt n hn
    have := lt n hn
    exact ⟨t n, Finset.mem_image_of_mem _ hn, by omega, by omega⟩

/-- Glue the three auxiliary theorems to obtain interpolation. -/
public theorem glue (band : BandLaw p)
    (reach : Reach p) (mode : HasMode p) : Interpolation p := by
  intro V h b W a
  apply touching
  intro f N ε he he'
  -- Choose the center weight m, the gaps T, the mode, the stage.
  obtain ⟨m, hm, mpos, T, dt, plan⟩ := plan N
  obtain ⟨s, hs, floor⟩ := reach T ε he he'
  obtain ⟨r, hr, hr', solo, K, x, modes⟩ := mode (V.atT m) (h.int_atT m) T dt
    ε (max s (tiny p)) he he' (max_lt hs (tiny_lt _))
  rw [max_lt_iff] at hr
  obtain ⟨S, hw, deep⟩ := floor r hr.1 hr' solo
  obtain ⟨A⟩ := modes S.D.w hw

  -- The band law gives the annulus units.
  obtain ⟨l, j, thread⟩ := band S m mpos (V.atT m) (noon h mpos)
    (h.int_atT m) (h.ad_atT m) (h.reg m (.inl mpos)) A.toBright A.edge
  -- Apply CT to the columnwise formula.
  let g := cost (W.light m hm S.D.w S.D.small)
        ((V.atT m).upper A.toBright A.edge S.D.small)
  let v (n : Target b) := W.origin n n.property.1 (a.x n n.property.2) * ratio (V.atT n) 1
  refine landed v N f m ε he' S deep (2*K) l j g (pricing_ne _ (tidy A.toBright) _) ?_
  intro n hn
  obtain ⟨t, ht, tp, sum⟩ := plan n hn
  obtain ⟨B⟩ := modes (shift p (-t) S.D.w) ((norm_shift _ _ (by rw [hw]; exact hr.2)).trans hw)
  exact ⟨t, ht, sum, page W h S hm he he' A thread n t ht tp
    (dt t ht) sum B _ (a.bk n n.property.2)⟩

end BSD.P6.LocalEps.North

end OAI.NumberTheory.BirchSwinnertonDyer
