module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Unramified
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Halving
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Local solubility of both families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local

open BSD.Common

variable (p : Nat.Primes) (F : EC ℚ)

abbrev Av : AV ℚ_[p] := F.locAV (ratPlace p)

local notation "K" => ℚ_[p]
local notation "A" => Av p F

abbrev op (g : GalAbs K) := F.mapPts (onQ g)

lemma smallTwo : Fast.SmallTwo (F.pts (Ω K)) := by
  have h := F.card_ntors (algebraMap ℚ (Ω K)) 2
  rw [F.dim_eq_one] at h
  have := F.finite_ntors (algebraMap ℚ (Ω K)) 2
  intro x hx hi
  let f (i : ZMod 5) : ntors (F.pts (Ω K)) 2 := ⟨x i, hx i⟩
  have e := Nat.card_le_card_of_injective f (fun _ _ e => hi (congrArg Subtype.val e))
  have := e.trans_eq h
  simp at this

def compare : F.pts (Ω K) ≃+ (A).pts (Ω K) :=
  F.transport (Subsingleton.elim _ _)

lemma compare_op (g : GalAbs K) (x) :
    compare p F (op p F g x) = g • compare p F x := by
  unfold compare
  rw [GS.smul_pts]
  let f := (algebraMap ℚ (ratPlace p).Completion)
  let s := (algebraMap K (Ω K)).comp f
  let u := (onQ g).toRingHom
  have h : (RingHom.id _).comp (algebraMap ℚ (Ω K)) = s := Subsingleton.elim ..
  have hu : u.comp s = s := Subsingleton.elim ..
  change F.map _ h (F.map u _ x) = F.map u hu (F.map _ h x)
  rw [GS.map_map, GS.map_map]
  exact F.map_congr rfl _

lemma op_compare (g : GalAbs K) (y) :
    op p F g ((compare p F).symm y) = (compare p F).symm (g • y) :=
  (compare p F).injective (by rw [compare_op]; simp)

lemma op_ext (g : GalAbs K) (x : F.pts K) :
    op p F g (F.extend K (Ω K) x) = F.extend K (Ω K) x := by
  rw [op, GS.extend, GS.mapPts_mapPts, show (onQ g).comp (IsScalarTower.toAlgHom ℚ K (Ω K)) =
    IsScalarTower.toAlgHom ℚ K (Ω K) from AlgHom.ext g.commutes]

variable {p} (c : Chart (Ω ℚ_[p]))

abbrev a (g : GalAbs K) := c.idx c (onQ g)

lemma a_mul (g h : GalAbs K) : a c (g * h) = a c g + a c h :=
  (c.idx_comp c c (onQ h) (onQ g)).trans (add_comm ..)

lemma a_one : a c 1 = 0 := c.idx_eq c _ (by rw [rot_zero]; intro; rfl)

lemma a_pow (g : GalAbs K) (i : ℕ) : a c (g ^ i) = (i : Five) * a c g := by
  induction i with
  | zero => simp [a_one]
  | succ i ih => rw [pow_succ, a_mul, ih, Nat.cast_succ, add_mul, one_mul]

abbrev r5 (g : GalAbs K) : Five := residueStep 5 g

lemma a_step (hp : p.val ≠ 11) (g : GalAbs K) :
    a c g = r5 g * a c (localFrob K) := by
  have hz (s : GalAbs K) (hs : residueStep 5 s = 0) : a c s = 0 := by
    obtain ⟨h, i, hi, rfl⟩ := factor_step_zero 5 s hs
    have e : a c i = 0 :=
      c.idx_eq c _ (by rw [rot_zero]; exact fun x => (unram p hp c.emb.toRingHom i hi x).symm)
    rw [a_mul, a_pow, e, show ((↑(5 : ℕ+) : ℕ) : Five) = 0 by decide, zero_mul, add_zero]
  let j := residueStep 5 g
  let f := localFrob K ^ j.val
  have h := hz (f⁻¹ * g) (by
    rw [step_mul, step_inv, step_pow, ZMod.natCast_zmod_val]; exact neg_add_cancel _)
  conv_lhs => rw [← mul_inv_cancel_left f g]
  rw [ a_mul, h, add_zero, a_pow, show (j.val : Five) = r5 g from ZMod.natCast_zmod_val _]

variable (p)

lemma trace_act (ht : F.tamagawa (ratPlace p) = 1) (hp : p.val ≠ 11)
    (x : F.pts (Ω K)) (hx : ∀ g : GalAbs K, op p F g x = x) :
    ∃ y : Tuple F (Ω K), ∑ i, y i = x ∧ ∀ g : GalAbs K, c.act c (onQ g) y = y := by
  classical
  let s := a c (localFrob K)
  by_cases h : s = 0
  · refine ⟨Pi.single 0 x, by simp, fun g => funext fun i => ?_⟩
    have e : a c g = 0 := (a_step c hp g).trans (mul_eq_zero_of_right _ h)
    rw [c.act_apply, show c.idx c (onQ g) = 0 from e, sub_zero]
    by_cases i0 : i = 0
    · subst i; rw [Pi.single_eq_same]; exact hx g
    · rw [Pi.single_eq_of_ne i0, map_zero]
  obtain ⟨z, e, hz⟩ := trace 5 A ht (compare p F x)
    (fun g => by rw [← compare_op, hx])
  change Five → _ at z
  let t : Five ≃ Five := Equiv.divRight₀ s h
  refine ⟨(fun i => (compare p F).symm (z (t i))), ?_, ?_⟩
  · rw [← map_sum, Equiv.sum_comp t z]
    exact (congrArg (compare p F).symm e).trans (AddEquiv.symm_apply_apply _ _)
  · intro g; funext i
    change op p F g ((compare p F).symm (z ((i - a c g)/s))) = (compare p F).symm (z (i/s))
    rw [show a c g = r5 g * s from a_step c hp g, sub_div, mul_div_cancel_right₀ _ h,
      op_compare]
    change ∀ (g : GalAbs K) (i : Five), g • z i = z (i + r5 g) at hz
    rw [hz, sub_add_cancel]

open IsLocalRing

lemma prime_norm {r : ℕ} (hr : r.Prime) (hne : p.val ≠ r) :
    ‖(r : K)‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.2 hr).mpr hne)

lemma prime_nonzero {r : ℕ} (hr : r.Prime) (hne : p.val ≠ r) :
    (r : LocalRes K) ≠ 0 := by
  rw [← map_natCast (residue (LocalInt K)) r]
  exact (residue_ne_zero_iff_isUnit _).mpr (LocalInt.isUnit_iff.mpr (by
    change ‖((r : LocalInt K) : K)‖ = _
    simpa using prime_norm p hr hne))

lemma local_trace
    (ht : F.tamagawa (ratPlace p) = 1)
    (hc : p.val = 11 → Nat.card ((A).special.pts (LocalRes K)) = 8)
    (x : F.pts K) :
    ∃ y : Tuple F (Ω K), ∑ i, y i = F.extend K (Ω K) x ∧
      ∀ g : GalAbs K, c.act c (onQ g) y = y := by
  by_cases hp : p.val = 11
  · obtain ⟨z, hz⟩ := lift_of_coprime A 5
      (prime_nonzero p (by decide) (by omega)) (by rw [hc hp]; decide) x
    refine ⟨fun _ => F.extend K (Ω K) z, ?_, fun g => funext fun _ => op_ext p F g z⟩
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card Five = 5 from ZMod.card _,
      ← map_nsmul]
    exact congrArg _ hz
  · exact trace_act p F c ht hp _ (fun g => op_ext p F g x)

lemma eleven_idx (hp : p.val = 11) : ∃ g, a c g ≠ 0 := by
  obtain ⟨g, _, _, hg⟩ := eleven_lift p hp c.emb.toRingHom c.u c.sq 1
  exact ⟨g, (c.idx_eq c (onQ g) (fun x => (hg x).symm)).trans_ne one_ne_zero⟩

lemma sign (g : GalAbs K) : g c.u = c.u ∨ g c.u = -c.u := c.sign c (onQ g)

open scoped LocalNorm Classical

lemma u_inertia (h2 : p.val ≠ 2) (h11 : p.val ≠ 11) (g) (hg : g ∈ localInertia K) :
    g c.u = c.u := by
  have hn {r : ℕ} (hr : r.Prime) (hne : p.val ≠ r) : ‖(r : Ω K)‖ = 1 := by
    rw [← map_natCast (algebraMap K (Ω K)), norm_algebraMap']
    exact prime_norm p hr hne
  have h : ‖c.u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← norm_pow, c.sq, one_pow]
    exact_mod_cast hn (by decide) h11
  refine (sign p c g).resolve_right fun hneg => (hg c.u h.le).ne ?_
  rw [hneg, ← neg_add', ← two_mul, norm_neg, norm_mul, h, mul_one]
  exact_mod_cast hn (by decide) h2

lemma u_here (h2 : p.val ≠ 2) (h11 : p.val ≠ 11) :
    Here K 2 c.u := by
  intro g hg
  obtain ⟨s, i, hi, rfl⟩ := factor_step_zero 2 g hg
  rw [mul_smul, show i • c.u = c.u from u_inertia p c h2 h11 i hi]
  change (s ^ 2) • c.u = c.u
  rw [sq, mul_smul]
  change s (s c.u) = c.u
  rcases sign p c s with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

lemma u_character (h2 : p.val ≠ 2) (h11 : p.val ≠ 11)
    (s : GalAbs K) (hs : s c.u ≠ c.u) (g : GalAbs K) :
    g c.u = c.u ↔ residueStep 2 (g : GalAbs K) = 0 := by
  have hu := u_here p c h2 h11
  refine ⟨fun h => ?_, hu g⟩
  by_contra h'
  have hs' : residueStep 2 s ≠ 0 := mt (hu s) hs
  exact hs ((hu.eq _ _ ((by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hs' h')).trans h)

def Opp (R : Tuple F (Ω K)) : Prop :=
  ∀ g : GalAbs K, c.act c (onQ g) R = if g c.u = c.u then R else -R

def cocycle (R : Tuple F (Ω K)) (g : GalAbs K) :=
  if g c.u = c.u then 0 else R

lemma split
    (ht : F.tamagawa (ratPlace p) = 1) (h2 : p.val ≠ 2)
    (hs : ∀ g, a c g = 0)
    (R : Tuple F (Ω K)) (hR : Opp p F c R) (hr : ∑ i, R i = 0) :
    Solves c (cocycle p F c R) := by
  by_cases h : ∀ g : GalAbs K, g c.u = c.u
  · exact ⟨0, by simp, by simp [cocycle, h]⟩
  obtain ⟨s, hneg⟩ := not_forall.mp h
  have h11 (e : p.val = 11) : False := by
    obtain ⟨g, hg⟩ := eleven_idx p c e
    exact hg (hs g)
  have hu := u_character p c h2 h11 s hneg
  have act (g : GalAbs K) (z : Tuple F (Ω K)) i :
      c.act c (onQ g) z i = op p F g (z i) := by
    rw [c.act_apply, show c.idx c _ = 0 from hs g, sub_zero]
  let x (i : Five) := compare p F (R i)
  have hx i : Here K 2 (x i) := by
    intro g hg
    unfold x; rw [ ← compare_op, ← act, hR, _root_.ite_eq_left ((hu g).mpr hg)]
  have hf i : localFrob K • x i = -x i := by
    unfold x
    rw [← compare_op, ← act, hR, _root_.ite_eq_right (by rw [hu, step_frob]; decide), Pi.neg_apply, map_neg]
  choose y hy using fun i => difference A ht (x i) (hx i) (hf i)
  let z (i : Five) := (compare p F).symm (y i)
  have hz g i : op p F g (z i) - z i = cocycle p F c R g i := by
    unfold z cocycle
    rw [op_compare, ← map_sub, hy, hu]
    split
    · simp
    · exact (compare p F).symm_apply_apply _
  let t := ∑ i, z i
  have keep g : op p F g t = t := by
    unfold t
    rw [← sub_eq_zero, map_sum, ← Finset.sum_sub_distrib]
    simp_rw [hz]
    unfold cocycle; split <;> simp [hr]
  let w : Tuple F (Ω K) := Pi.single 0 t
  have hw g i : op p F g (w i) = w i := by
    unfold w; by_cases hi : i = 0 <;> simp [hi, keep]
  refine ⟨z-w, by simp [w, t, Finset.sum_sub_distrib], fun g => funext fun i => ?_⟩
  rw [Pi.sub_apply, act, Pi.sub_apply, map_sub, hw, sub_sub_sub_cancel_right, hz]

lemma nonsplit
    (h2 : p.val ≠ 2)
    (g : GalAbs K) (hg : a c g ≠ 0)
    (R : Tuple F (Ω K)) (hR : Opp p F c R) (hr : ∑ i, R i = 0) :
    Solves c (cocycle p F c R) := by
  have hn : (2 : LocalRes K) ≠ 0 := by
    exact_mod_cast prime_nonzero p (by decide) h2
  obtain ⟨U, m, hU, stable, hx⟩ := fast_subgroup A hn (fun i => compare p F (R i))
  let f := (compare p F).symm
  let u := U.map f.toAddMonoidHom
  have hu : Fast u := hU.map f.injective
  have move (s : GalAbs K) : ∀ t ∈ u, op p F s t ∈ u := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, stable s y hy, (op_compare ..).symm⟩
  have high i : (2 : ℕ) ^ m • R i ∈ u := by
    refine ⟨_, hx i, ?_⟩
    change f _ = _
    rw [map_nsmul, show f _ = R i from (compare p F).symm_apply_apply (R i)]
  have eq i := congrFun (hR g) (i + a c g)
  simp only [Chart.act_apply, a, add_sub_cancel_right] at eq
  have low : ∀ i, R i ∈ u := by
    split at eq
    · exact hu.descent (smallTwo p F) _ hg (op p F g) (move g) R hr eq m high
    · exact hu.descent (smallTwo p F) _ hg (-(op p F g))
        (fun z hz => u.neg_mem (move g z hz)) R hr
        (fun i => (congrArg Neg.neg (eq i)).trans (neg_neg _)) m high
  choose y hy e using fun i => (hu _ (low i)).exists
  have sum := hu.unique_sum y hy (by simp_rw [e, hr])
  have d : (2 : ℕ) • y = R := funext e
  refine ⟨-y, by simp [sum], ?_⟩
  intro s
  let z := c.act c (onQ s) y
  have mz i : z i ∈ u := move s _ (hy _)
  have dz : (2 : ℕ) • z = if s c.u = c.u then R else -R := by
    unfold z; rw [← map_nsmul, d, hR]
  rw [map_neg]
  change -z - -y = if s c.u = c.u then 0 else R
  by_cases h : s c.u = c.u
  · rw [_root_.ite_eq_left h] at dz
    have : z = y :=
      funext fun i => hu.unique (mz i) (hy i) (congrFun (dz.trans d.symm) i)
    rw [this, sub_self, _root_.ite_eq_left h]
  · have e' : (2 : ℕ) • z = (2 : ℕ) • (-y) := by rw [dz, _root_.ite_eq_right h, smul_neg, d]
    have : z = -y :=
      funext fun i => hu.unique (mz i) (u.neg_mem (hy i)) (congrFun e' i)
    rw [this, neg_neg, sub_neg_eq_add, _root_.ite_eq_right h]
    simpa only [two_smul] using d

lemma local_second (ht : F.tamagawa (ratPlace p) = 1) (h2 : p.val ≠ 2)
    (R : Tuple F (Ω K)) (hR : Opp p F c R) (hr : ∑ i, R i = 0) :
    Solves c (cocycle p F c R) := by
  by_cases h : ∀ g, a c g = 0
  · exact split p F c ht h2 h R hR hr
  · obtain ⟨g, hg⟩ := not_forall.mp h
    exact nonsplit p F c h2 g hg R hR hr

lemma local_quadratic (ht : F.tamagawa (ratPlace p) = 1)
    (h2 : p.val ≠ 2) (s : Signed F) : Solves c (quadratic s c) :=
  local_second p F c ht h2 (s.R c) (fun g => s.act_R c c (onQ g)) (s.sum_R c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local
