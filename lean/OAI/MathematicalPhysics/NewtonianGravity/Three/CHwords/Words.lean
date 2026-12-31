module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Ambient
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Cocycle

noncomputable section

/-!
## Nominal actions on the algebra

We start by constructing:

* `sp`: action of symplectic linear changes on the truncated
  positive-weight Lie algebra.
* `ad`: elementary shear derivations. Bracketing with an axis
  Hamiltonian is locally nilpotent even for full degree.
* Transport lemmas for verifying words via `Residual`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open Poisson PolyHam MvPolynomial

variable {R : Type*} [CommRing R] [Poisson R] [Algebra ℚ R]
  {c : Seed R} {d e j : ℕ} {t : Trunc}
  {p q : PolyHam d R}

namespace Seed

lemma split_W : Split (c.W d e j) := split_space _ _ fun _ _ _ => le_rfl

lemma split_discard : Split (c.discard d t) := by
  apply split_space
  intro m n h
  rw [h]

lemma push_W (g : Sp d ℚ) (hp : p ∈ c.W d e j) :
    push g p ∈ c.W d e j := split_W.push_mem g hp

end Seed

open Seed

namespace Cut

variable (J : Cut c d t)

private theorem section_exists :
    ∃ f : J.L →ₗ[ℚ] PolyHam d R, ∀ x, f x ∈ c.W d 1 1 ∧ J.proj (f x) = x := by
  let M := c.W d 1 1
  obtain ⟨f, h⟩ := (J.proj.domRestrict M).exists_rightInverse_of_surjective
    (top_unique fun x _ => let ⟨p, hp, e⟩ := J.surj x; ⟨⟨p, hp⟩, e⟩)
  exact ⟨M.subtype.comp f, fun x => ⟨(f x).property, LinearMap.congr_fun h x⟩⟩

private def down (f : Module.End ℚ (PolyHam d R)) : Module.End ℚ J.L :=
  J.proj.comp (f.comp J.section_exists.choose)

private lemma down_proj (f) (hf : ∀ p ∈ c.discard d t, f p ∈ c.discard d t)
    (hp : p ∈ c.W d 1 1) : J.down f (J.proj p) = J.proj (f p) := by
  obtain ⟨h, e⟩ := J.section_exists.choose_spec (J.proj p)
  have z := J.zero (hf _ ((J.eq_iff h hp).mp e))
  rw [map_sub, map_sub, sub_eq_zero] at z
  exact z

variable (g : Sp d ℚ)

private def spOp : Module.End ℚ J.L :=
  J.down { toFun := push g, map_add' := map_add _, map_smul' := fun _ _ => push_smul .. }

private theorem op_proj (hp : p ∈ c.W d 1 1) :
    J.spOp g (J.proj p) = J.proj (push g p) :=
  J.down_proj _ (fun _ h => split_discard.push_mem g h) hp

private lemma invOp : Function.LeftInverse (J.spOp g⁻¹) (J.spOp g) := by
  intro x
  obtain ⟨p, hp, rfl⟩ := J.surj x
  rw [op_proj _ _ hp, op_proj _ _ (push_W g hp), push_inv_push]

/-- Symplectic linear action. -/
@[no_expose] def sp : J.L ≃ₗ⁅ℚ⁆ J.L where
  __ := J.spOp g
  invFun := J.spOp g⁻¹
  left_inv := J.invOp g
  right_inv := by
    have h := J.invOp g⁻¹
    rw [inv_inv] at h
    exact h
  map_lie' := by
    intro x y
    obtain ⟨p, hp, rfl⟩ := J.surj x
    obtain ⟨q, hq, rfl⟩ := J.surj y
    change J.spOp g _ = ⁅J.spOp g _, J.spOp g _⁆
    rw [← J.bracket hp hq, op_proj _ _ (pb_positive hp hq),
      op_proj _ _ hp, op_proj _ _ hq, push_pb, J.bracket (push_W g hp) (push_W g hq)]

lemma sp_proj (hp : p ∈ c.W d 1 1) :
    J.sp g (J.proj p) = J.proj (push g p) :=
  J.op_proj g hp

lemma sp_inv : J.sp g⁻¹ = (J.sp g).symm := LieEquiv.ext fun _ => rfl

lemma sp_one : J.sp 1 = LieEquiv.refl := by
  refine LieEquiv.ext fun x => ?_
  obtain ⟨p, hp, rfl⟩ := J.surj x
  rw [sp_proj _ _ hp, push_one]
  rfl

lemma sp_mul (b) : J.sp (g * b) = (J.sp b).trans (J.sp g) := by
  refine LieEquiv.ext fun x => ?_
  obtain ⟨p, hp, rfl⟩ := J.surj x
  change _ = J.sp g (J.sp b _)
  rw [sp_proj _ _ hp, sp_proj _ _ hp, sp_proj _ _ (push_W b hp), push_mul]

lemma sp_orbit (x : J.L) :
    ∃ V : Submodule ℚ J.L, Module.Finite ℚ V ∧ ∀ n, (J.sp g)^[n] x ∈ V := by
  have iter n : (J.sp g)^[n] x = J.sp (g ^ n) x := by
    induction n with
    | zero => rw [pow_zero, sp_one]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', sp_mul]; rfl
  obtain ⟨p, hp, rfl⟩ := J.surj x
  obtain ⟨M, hM, h⟩ := push_orbit p
  refine ⟨M.map J.proj, Module.Finite.map M _, fun n => ?_⟩
  rw [iter, sp_proj _ _ hp]
  exact ⟨_, h _, rfl⟩

end Cut

/-! ### Shears in full degree -/

/-- Full-degree truncation at weight h. -/
abbrev Whole (c : Seed R) (d h : ℕ) := Cut c d ⟨h, none⟩

namespace Cut

variable {h : ℕ} (N : Whole c d h)

/-- Infinitesimal action by Poisson bracket (well-defined on weight-zero
Hamiltonians). -/
@[no_expose] def ad (p : PolyHam d R) : Module.End ℚ N.L :=
  N.down (pbLinear p)

lemma ad_proj (hp : p ∈ c.W d 1 0) (hq : q ∈ c.W d 1 1) :
    N.ad p (N.proj q) = N.proj (pb p q) := by
  refine N.down_proj (pbLinear p) ?_ hq
  change ∀ z ∈ c.W d 1 (h + 1), pb p z ∈ c.W d 1 (h + 1)
  exact fun z hz => zero_add (h + 1) ▸ pb_mem_W hp hz

lemma ad_deriv (hp : p ∈ c.W d 1 0) (x y : N.L) :
    N.ad p ⁅x, y⁆ = ⁅N.ad p x, y⁆ + ⁅x, N.ad p y⁆ := by
  obtain ⟨q, hq, rfl⟩ := N.surj x
  obtain ⟨w, hw, rfl⟩ := N.surj y
  rw [← N.bracket hq hw, N.ad_proj hp (pb_positive hq hw), N.ad_proj hp hq, N.ad_proj hp hw,
    jacobi, map_add, N.bracket (pb_mem_W hp hq) hw, N.bracket hq (pb_mem_W hp hw)]

lemma sp_ad (hp : p ∈ c.W d 1 0) {g : Sp d ℚ} {m : ℚ}
    (hm : push g p = m • p) (x : N.L) :
    N.sp g (N.ad p x) = m • N.ad p (N.sp g x) := by
  obtain ⟨q, hq, rfl⟩ := N.surj x
  rw [N.ad_proj hp hq, N.sp_proj g (pb_mem_W hp hq), push_pb, hm, smul_pb, map_smul,
    N.sp_proj g hq, N.ad_proj hp (push_W g hq)]

open Finsupp (single)

private lemma cross_lt {a i l : Axis d} {k : ℕ} {m : Index d} (e : Opposite i l)
    (h₁ : single a k i ≠ 0) (h₂ : m l ≠ 0) :
    cross (single a k) m i l a.swap < m a.swap := by
  have ia : i = a := not_not.mp (fun ne => h₁ (Finsupp.single_eq_of_ne ne))
  subst i
  have el : l = a.swap := by rcases e with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl
  subst l
  rw [cross, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
    Finsupp.single_eq_of_ne a.swap_ne_self, zero_tsub, zero_add, Finsupp.single_eq_same]
  exact Nat.sub_lt (Nat.pos_of_ne_zero h₂) Nat.zero_lt_one

private lemma axis_step (a : Axis d) (k : ℕ) (S : Submodule ℚ (PolyHam d R))
    (step : ∀ p ∈ c.W d 1 j, pb (nmono c.s (single a k) 1) p ∈ S → p ∈ S)
    (high : c.W d 1 (j + 1) ≤ S) : c.W d 1 j ≤ S := by
  have hm (m : Index d) (x : R) (hx : x ∈ c.A 1 j) : nmono c.s m x ∈ S := by
    induction he : m a.swap using Nat.strong_induction_on generalizing m with
    | h n ih =>
      apply step _ (nmono_mem_W m hx)
      refine pb_nmono_mem ?_ ?_
      · have b := baseCoeff_mem (e := 1) one_mem_A hx
        rw [zero_add] at b
        exact high (nmono_mem_W _ (b _ _))
      · intro i l e h₁ h₂
        rw [one_mul]
        exact ih _ ((cross_lt e h₁ h₂).trans_eq he) _ rfl
  refine space_le ?_ hm
  intro b hb
  apply step _ (C_mem_W hb)
  rw [← pb_skew, pb_C_nmono]
  exact S.neg_mem (hm _ _ (onCoeff_mem hb one_mem_A _))

/-- Iterated adjoint action is locally nilpotent: on normal monomials a
bracket raises weight or lowers the exponent of the opposite variable;
on pure terms one bracket lands in the normal space. -/
lemma ad_nil (a : Axis d) (k : ℕ) (x : N.L) :
    ∃ n : ℕ, (N.ad (nmono c.s (single a k) 1) ^ n) x = 0 := by
  let D := N.ad (nmono c.s (single a k) 1)
  let S := (D.maxGenEigenspace 0).comap N.proj
  have mem {p} : p ∈ S ↔ ∃ n : ℕ, (D ^ n) (N.proj p) = 0 := by simp [S]
  have low (j : ℕ) (hj : j ≤ h + 1) (hj' : 1 ≤ j) : c.W d 1 j ≤ S := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro p hp
      rw [mem, N.high_zero hp]
      exact ⟨0, map_zero _⟩
    | of_succ j _ ih =>
      refine axis_step a k S ?_ (ih (Nat.succ_pos _))
      intro p hp
      rw [mem, mem]
      rintro ⟨n, hn⟩
      exact ⟨n + 1, by
        rw [pow_succ, Module.End.mul_apply,
          N.ad_proj (nmono_mem_W _ one_mem_A) (W_anti hj' hp)]
        exact hn⟩
  obtain ⟨p, hp, rfl⟩ := N.surj x
  exact mem.mp (low 1 (Nat.succ_pos _) le_rfl hp)

/-- To transport by an adjoint exponential in one step of
`Residual`, one can choose a truncation length with vanishing tail
modulo the full-degree cutoff, giving the desired action. -/
def Transports (p : PolyHam d R) (f : N.L → N.L) :=
  ∀ q ∈ c.W d 1 1, ∃ n : ℕ, 0 < n ∧ pbIter n p q ∈ c.W d 1 (h + 1) ∧
    f (N.proj q) = N.proj (pbExp n p q)

lemma transports_zero : N.Transports 0 id := by
  intro q _
  refine ⟨1, Nat.zero_lt_one, ?_, ?_⟩
  · rw [pbIter_succ, zero_pb]
    exact Submodule.zero_mem _
  · rw [pbExp_zero Nat.zero_lt_one]; rfl

lemma transports_act (hp : p ∈ c.W d 1 0) {r : ℚ} {f} (hact : BCH.FinExp (r • N.ad p) f) :
    N.Transports (r • p) f := by
  intro q hq
  have pos n : pbIter n (r • p) q ∈ c.W d 1 1 := pbIter_mem ((c.W d 1 0).smul_mem r hp) hq _
  have eqn (n : ℕ) : N.proj (pbIter n (r • p) q) = ((r • N.ad p) ^ n) (N.proj q) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pbIter_succ, smul_pb, map_smul, ← N.ad_proj hp (pos n), ih,
        pow_succ', Module.End.mul_apply, LinearMap.smul_apply]
  obtain ⟨n, hn⟩ := hact.nil (N.proj q)
  have hn' := Module.End.pow_map_zero_of_le (Nat.le_succ n) hn
  refine ⟨_, Nat.succ_pos n, (N.zero_iff (pos (n + 1))).mp ?_, ?_⟩
  · rw [eqn, hn']
  · rw [hact.eq hn', BCH.cut_apply, pbExp_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, eqn]

/-! ### Linear root transport -/

private lemma transports_root_of
    {g : Sp d ℚ} {D : Module.End ℚ (PolyHam d R)}
    (ha : BCH.FinExp D (push g)) (hd : ∀ q, pb p q = D q) :
    N.Transports p (N.sp g) := by
  intro q hq
  obtain rfl : pbLinear p = D := LinearMap.ext hd
  obtain ⟨n, hn⟩ := ha.nil q
  have hn' := Module.End.pow_map_zero_of_le (Nat.le_succ n) hn
  refine ⟨_, Nat.succ_pos n, ?_, ?_⟩
  · rw [pbIter, hn']
    exact Submodule.zero_mem _
  · rw [N.sp_proj g hq, ha.eq hn', pbExp]

private lemma pbX (a : Axis d) (q : PolyHam d R) :
    pb (X a) q = -(a.sign : ℚ) • pderiv a.swap q := by
  cases a with
  | inl => rw [pb_q, Axis.sign, neg_neg, one_smul]; rfl
  | inr => rw [pb_p, Axis.sign, neg_smul, one_smul]; rfl

omit [Poisson R] in
private lemma mono_two (a b : Axis d) (r : ℚ) :
    nmono c.s (single a 1 + single b 1) (r • (1 : R)) = r • (X a * X b) := by
  rw [nmono_smul, nmono_def, map_add, Finsupp.degree_single, Finsupp.degree_single,
    factor_two, Units.val_one, one_mul]
  congr 1
  change _ = monomial _ 1 * monomial _ 1
  rw [monomial_mul_monomial, one_mul]

private lemma pb_two (a b : Axis d) (r : ℚ) (q : PolyHam d R) :
    pb (nmono c.s (single a 1 + single b 1) (r • (1 : R))) q =
      -r • ((a.sign : ℚ) • xfer b a.swap q + (b.sign : ℚ) • xfer a b.swap q) := by
  rw [mono_two, smul_pb, mul_pb, pbX, pbX, mul_comm _ (X b), mul_smul_comm, mul_smul_comm,
    neg_smul, neg_smul, ← neg_add_rev, xfer_apply, xfer_apply, smul_neg, neg_smul]

lemma transports_root (r : Root d) (u : ℚ) :
    N.Transports (r.shape.ham c.s (algebraMap ℚ R u)) (N.sp (r.sp u)) := by
  rw [Shape.ham, Algebra.algebraMap_eq_smul_one, smul_smul]
  cases r with
  | long a =>
    apply N.transports_root_of (long_flow a u)
    intro q
    have val : -(1 / 2 * u) * 2 = -u := by ring
    rw [LinearMap.smul_apply, Root.shape, Shape.index, Shape.coeff, show single a 2 = single a 1 + single a 1 from
        Finsupp.single_add a (1 : ℕ) 1, pb_two, ← two_smul ℚ, smul_smul, val, smul_smul]
  | short a b =>
    rw [Root.shape, Shape.index, Shape.coeff]
    split
    · rename_i e
      have he : (Root.short a b).sp u = 1 := by
        refine Sp.ext fun z => ?_
        rw [Root.sp_apply, Root.shape, Shape.step, Shape.X, ite_eq_left e, smul_zero, add_zero,
          Sp.one_apply]
      rw [he, N.sp_one, zero_mul, zero_smul, map_zero]
      exact N.transports_zero
    · rename_i e
      apply N.transports_root_of (short_flow e u)
      intro q
      rw [LinearMap.smul_apply, one_mul, pb_two, crossD_apply]

end Cut

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

end -- public

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open PolyHam

variable {R : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}

namespace Framing

/-- At the weight-j layer we have a linearized lifting problem. The
residual of a lift of g gives a polynomial, uniquely up to an
ambiguity space. -/
structure Lifts (M : Submodule ℚ (PolyHam d R)) where
  ok : Sp d ℚ → PolyHam d R → Prop
  mem : ∀ {g p}, ok g p → p ∈ M
  one : ok 1 0
  mul : ∀ {g p b q}, ok g p → ok b q → ok (g * b) (p + push g q)
  inv : ∀ {g p}, ok g p → ok g⁻¹ (-(push g⁻¹ p))
  smul : ∀ {p}, ok 1 p → ∀ r : ℚ, ok 1 (r • p)

namespace Lifts

variable {M : Submodule ℚ (PolyHam d R)} (L : Lifts M) {g : Sp d ℚ} {p q : PolyHam d R}

lemma add (hp : L.ok 1 p) (hq : L.ok g q) : L.ok g (p + q) := by
  have h := L.mul hp hq
  rwa [one_mul, push_one] at h

def ker : Submodule ℚ (PolyHam d R) where
  carrier := {p | L.ok 1 p}
  zero_mem' := L.one
  add_mem' := L.add
  smul_mem' r _ h := L.smul h r

lemma sub (hp : L.ok g p) (hq : L.ok g q) : p - q ∈ L.ker := by
  have h := L.mul hp (L.inv hq)
  rw [mul_inv_cancel, map_neg, push_push_inv, ← sub_eq_add_neg] at h
  exact h

lemma solve (hM : Split M) (root : ∀ r : Root d, ∃ p, L.ok (r.sp (1 / 2)) p) :
    ∃ p ∈ M, ∀ g ∈ linearGp d, L.ok g (push g p - p) := by
  have hK : Split L.ker := by
    refine RootStable.split fun r => ⟨1 / 2, by norm_num, fun q hq => ?_⟩
    obtain ⟨p, hp⟩ := root r
    have h := L.mul hp hq
    rw [mul_one] at h
    simpa only [add_sub_cancel_left] using L.sub h hp
  have exists_lift : ∀ g ∈ linearGp d, ∃ p, L.ok g p := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem _ h => obtain ⟨r, rfl⟩ := h; exact root r
    | one => exact ⟨_, L.one⟩
    | mul _ _ _ _ h k => exact ⟨_, L.mul h.choose_spec k.choose_spec⟩
    | inv _ _ h => exact ⟨_, L.inv h.choose_spec⟩
  choose! z hz using exists_lift
  obtain ⟨p, hp, h⟩ := coboundary hM hK z (fun _ hg => L.mem (hz _ hg)) fun _ hg _ hb =>
    L.sub (hz _ ((linearGp d).mul_mem hg hb)) (L.mul (hz _ hg) (hz _ hb))
  refine ⟨p, hp, fun g hg => ?_⟩
  have s := L.add (L.ker.neg_mem (h g hg)) (hz g hg)
  rwa [neg_sub, sub_add_cancel] at s

end Lifts
end Framing

open BCH Seed

@[expose] public section

variable [Poisson R] {c : Seed R} {t : Trunc} {J : Cut c d t}

def realSp : Sp d ℚ →* Sp d ℝ := Sp.map (algebraMap ℚ ℝ)

namespace Ambient

variable (H : Ambient J.L (Lift d ℝ))

/-- The nominal symplectic action in the ambient group. -/
def linear : Sp d ℚ →* H.carrier where
  toFun g := H.nom (Lift.linear (realSp g)) (J.sp g)
  map_one' := by rw [map_one, map_one, J.sp_one, H.nom_one]
  map_mul' g b := by rw [H.mul_nom, map_mul, map_mul, J.sp_mul]

lemma acts_linear (g) : Acts H.error (H.linear g) (J.sp g) :=
  H.acts _ _

/-- Include a positive polynomial as an error. -/
def err (p : PolyHam d R) := H.error (exp (J.proj p))

lemma err_zero : H.err 0 = 1 := by rw [err, map_zero, exp_zero, map_one]

lemma err_neg (p) : H.err (-p) = (H.err p)⁻¹ := by rw [err, map_neg, exp_neg, map_inv, err]

variable {p q : PolyHam d R}

lemma err_pbTrunc {xs} (hx : ∀ x ∈ xs, x ∈ c.W d 1 1) :
    H.err (pbTrunc t.h xs) = (xs.map H.err).prod := by
  rw [err, J.proj_pbTrunc _ hx, exp_trunc J.lower_nil, map_list_prod]
  rw [List.map_map, List.map_map]
  rfl

lemma err_pair (hp : p ∈ c.W d 1 1) (hq : q ∈ c.W d 1 1) :
    H.err (pbTrunc t.h [p, q]) = H.err p * H.err q := by
  rw [H.err_pbTrunc (List.forall_mem_cons.mpr ⟨hp, List.forall_mem_singleton.mpr hq⟩),
    List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton]

lemma linear_err (g) (hp : p ∈ c.W d 1 1) :
    H.linear g * H.err p = H.err (push g p) * H.linear g := by
  rw [err, H.acts_linear, J.sp_proj g hp, err]

end Ambient

namespace Engine

variable {H : Ambient J.L (Lift d ℝ)} (E : Engine H.error)

/-- Successful straightening through all weights. -/
def Straight := ∀ g ∈ linearGp d, H.linear g ∈ E.sat

/-- Representatives of the loop Lie algebra. -/
def loops : Submodule ℚ (PolyHam d R) :=
  c.W d 1 1 ⊓ E.K.toSubmodule.comap J.proj

lemma mem_loops {p} : p ∈ E.loops ↔ p ∈ c.W d 1 1 ∧ J.proj p ∈ E.K := Iff.rfl

lemma err_sat {p} (hp : p ∈ c.W d 1 1) : H.err p ∈ E.sat ↔ p ∈ E.loops := by
  rw [mem_loops, E.mem_K_iff, and_iff_right hp, Ambient.err]

lemma loops_bracket {p q} (hp : p ∈ E.loops) (hq : q ∈ E.loops) :
    pb p q ∈ E.loops := by
  rw [mem_loops] at *
  rw [J.bracket hp.1 hq.1]
  exact ⟨pb_positive hp.1 hq.1, E.K.lie_mem hp.2 hq.2⟩

lemma loops_split (s : E.Straight) : Split E.loops := by
  refine RootStable.split fun r => ⟨1 / 2, ?_, fun p hp => ?_⟩
  · exact show (1 / 2 : ℚ) ≠ 0 by norm_num
  · rw [mem_loops] at hp ⊢
    rw [← J.sp_proj _ hp.1]
    exact ⟨push_W _ hp.1, E.invariant (H.acts_linear _) (s _ (linearGp_half r)) hp.2⟩

lemma linear_power (s : E.Straight) {g} (hg : g ∈ linearGp d) :
    ∃ n : ℕ, 0 < n ∧ H.linear g ^ n ∈ E.group :=
  E.signed_power (H.acts_linear g) (s g hg) (J.sp_orbit g)

end Engine

lemma Seed.positive {j : ℕ} (hj : 0 < j) : c.W d 0 j ≤ c.W d 1 1 :=
  (W_anti hj).trans weak

end -- public

namespace Framing

variable [Poisson R] {c : Seed R} {t : Trunc} {J : Cut c d t}
  {p q : PolyHam d R} {j : ℕ}

local notation "M" => c.W d 0
local notation "Pos" => c.W d 1 1

lemma weak_succ {i : ℕ} : M (i + 1) ≤ M i := W_anti (Nat.le_succ _)

variable {H : Ambient J.L (Lift d ℝ)} {x y : H.carrier} {g b : Sp d ℚ}

/-- `x` approximately equal to `exp p * g` through strong weight j.
Both are required to have errors of strong weight ≥ j. -/
def Approx (j : ℕ) (x : H.carrier) (g : Sp d ℚ) (p : PolyHam d R) :=
  ∃ a ∈ M j, a - p ∈ M (j + 1) ∧ H.err a * H.linear g = x

lemma Approx.mem (h : Approx j x g p) : p ∈ M j :=
  let ⟨_, ha, m, _⟩ := h
  ((M j).sub_mem_iff_right ha).mp (weak_succ m)

lemma approx_exact (hp : p ∈ M j) :
    Approx j (H.err p * H.linear g) g p :=
  ⟨p, hp, by rw [sub_self]; exact Submodule.zero_mem _, rfl⟩

lemma approx_err (hp : p ∈ M j) :
    Approx j (H.err p) 1 p := by
  simpa only [map_one, mul_one] using approx_exact (H := H) (g := 1) hp

lemma approx_one : Approx j (1 : H.carrier) 1 0 := by
  rw [← H.err_zero]
  exact approx_err (Submodule.zero_mem _)

lemma Approx.mul (ht : 0 < t.h) (hj : 0 < j)
    (hx : Approx j x g p) (hy : Approx j y b q) :
    Approx j (x * y) (g * b) (p + push g q) := by
  obtain ⟨a, ha, ma, rfl⟩ := hx
  obtain ⟨z, hz, mz, rfl⟩ := hy
  have pos : ∀ v ∈ [a, push g z], v ∈ M j :=
    List.forall_mem_cons.mpr ⟨ha, List.forall_mem_singleton.mpr (push_W g hz)⟩
  refine ⟨_, pbTrunc_mem t.h pos, ?_, ?_⟩
  · have e := push_W g mz
    rw [map_sub] at e
    have n := (M (j + 1)).add_mem ma e
    rw [← add_sub_add_comm] at n
    have tail := trunc_tail ht pos
    rw [List.sum_cons, List.sum_singleton] at tail
    simpa only [sub_add_sub_cancel] using (M (j + 1)).add_mem
      (W_anti (Nat.add_le_add_left hj _) tail) n
  · have ap := positive hj ha
    have zp := positive hj hz
    rw [H.err_pair ap (push_W g zp), map_mul, mul_assoc, ← mul_assoc (H.err (push g z)),
      ← H.linear_err g zp, mul_assoc, mul_assoc]

lemma Approx.inv (hj : 0 < j) (hx : Approx j x g p) :
    Approx j x⁻¹ g⁻¹ (-push g⁻¹ p) := by
  obtain ⟨a, ha, ma, rfl⟩ := hx
  refine ⟨_, push_W g⁻¹ ((M j).neg_mem ha), ?_, ?_⟩
  · rw [← map_neg, ← map_sub, neg_sub_neg, ← neg_sub]
    exact push_W _ ((M (j + 1)).neg_mem ma)
  · rw [← H.linear_err _ ((Pos).neg_mem (positive hj ha)), map_inv, H.err_neg, mul_inv_rev]

def lifts (E : Engine H.error) (ht : 0 < t.h) (hj : 0 < j) : Lifts (M j) where
  ok g p := ∃ x ∈ E.sat, Approx j x g p
  mem := by rintro _ _ ⟨_, _, h⟩; exact h.mem
  one := ⟨1, E.sat.one_mem, approx_one⟩
  mul := by
    rintro _ _ _ _ ⟨_, a, h⟩ ⟨_, b, k⟩
    exact ⟨_, E.sat.mul_mem a b, h.mul ht hj k⟩
  inv := by rintro _ _ ⟨_, a, h⟩; exact ⟨_, E.sat.inv_mem a, h.inv hj⟩
  smul := by
    rintro p ⟨_, h, a, ha, ma, rfl⟩ r
    rw [map_one, mul_one, E.err_sat (positive hj ha)] at h
    have hr := (M j).smul_mem r ha
    refine ⟨H.err (r • a), (E.err_sat (positive hj hr)).mpr (E.loops.smul_mem _ h),
      r • a, hr, ?_, by rw [map_one, mul_one]⟩
    rw [← smul_sub]
    exact (M (j + 1)).smul_mem r ma

variable (B : PolyHam d R → Engine H.error)

def Ready (j : ℕ) (f : PolyHam d R) :=
  ∀ r : Root d, ∃ a ∈ M j, H.err a * H.linear (r.sp (1 / 2)) ∈ (B f).sat

lemma step
    (cov : ∀ {p f z}, H.err p * H.err f = H.err z →
      ∀ x ∈ (B f).pos, MulAut.conj (H.err p) x ∈ (B z).pos)
    (ht : 0 < t.h) (hj : 0 < j)
    (ih : ∃ f ∈ M 1, Ready B j f) :
    ∃ z ∈ M 1, Ready B (j + 1) z := by
  obtain ⟨f, hf, ready⟩ := ih
  obtain ⟨p, hp, h⟩ := (lifts (B f) ht hj).solve split_W (fun r =>
    let ⟨a, ha, e⟩ := ready r
    ⟨a, _, e, approx_exact ha⟩)
  have hp1 := W_anti hj hp
  let z := pbTrunc t.h [p, f]
  have ez : H.err p * H.err f = H.err z := (H.err_pair (weak hp1) (weak hf)).symm
  refine ⟨z, pbTrunc_mem _
    (List.forall_mem_cons.mpr ⟨hp1, List.forall_mem_singleton.mpr hf⟩), fun r => ?_⟩
  obtain ⟨x, xs, xa⟩ := h _ (linearGp_half r)
  have sat := (B f).transport (B z) _ (cov ez) xs
  have t1 := approx_err (H := H) hp
  have t2 := (t1.mul ht hj xa).mul ht hj (t1.inv hj)
  rw [one_mul, inv_one, mul_one, push_one, push_one, map_neg, add_sub_cancel,
    add_neg_cancel] at t2
  obtain ⟨a, _, ma, e⟩ := t2
  rw [sub_zero] at ma
  exact ⟨a, ma, e.symm ▸ sat⟩

/-- Straightening in a family of frames B. In frame f the words are
conjugated by exp(f), a fact used through the covariance hypothesis. -/
public theorem straighten
    (cov : ∀ {p f z}, H.err p * H.err f = H.err z →
      ∀ x ∈ (B f).pos, MulAut.conj (H.err p) x ∈ (B z).pos)
    (root : ∀ r : Root d, ∃ a ∈ M 1, H.linear (r.sp (1 / 2)) * H.err a ∈ (B 0).pos)
    (ht : 0 < t.h) :
    ∃ f ∈ M 1, (B f).Straight := by
  have all (k : ℕ) : ∃ f ∈ M 1, Ready B (k + 1) f := by
    induction k with
    | zero =>
      refine ⟨0, (M 1).zero_mem, fun r => ?_⟩
      obtain ⟨_, ha, e⟩ := root r
      rw [H.linear_err _ (weak ha)] at e
      exact ⟨_, push_W _ ha, (B 0).sat_of e⟩
    | succ k ih => exact step B cov ht (Nat.succ_pos _) ih
  obtain ⟨f, hf, h⟩ := all t.h
  suffices linearGp d ≤ (B f).sat.comap H.linear from ⟨f, hf, fun _ hg => this hg⟩
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨r, rfl⟩
  obtain ⟨_, ha, e⟩ := h r
  rw [Ambient.err, J.high_zero (weak ha), exp_zero, map_one, one_mul] at e
  exact e

end Framing

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

/-!
## The words in the ambient group

Interpret letters directly as ambient elements. There's no need for a
presentation or a chosen action of an entire geometric nominal group.
We allow any automorphism giving certified transport in the sense of
`Residual`. We use only nominally reversible generators.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open Seed BCH

/-! ### Building the positive submonoid -/

namespace Engine

variable {L A : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L] [Group A]

variable {i : G L →* A} (E : Engine i)

def frame (x : A) : Engine i where
  pos := E.pos.map (MulAut.conj x)
  normal := E.normal
  turn := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨b, hb, h⟩ := E.turn g hg
    refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
    rw [← map_mul]
    exact E.normal.conj_mem _ h x

lemma frame_cov (x y : A) {z} (h : z ∈ (E.frame y).pos) :
    MulAut.conj x z ∈ (E.frame (x * y)).pos := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hg, by rw [map_mul]; rfl⟩

end Engine

variable {R : Type*} [CommRing R] [Poisson R] [Algebra ℚ R]
  {d : ℕ} [NeZero d] {c : Seed R}

/-- Nominal strict lift. -/
@[expose] public def strict (a : Letter d) : Lift d ℝ :=
  a.shape.lift (a.time 0)

lemma liftWord_cons (a : Letter d) (w) :
    liftWord (a :: w) = liftWord w * strict a := by
  rw [liftWord, List.reverse_cons, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]
  rfl

namespace Ambient

variable {h : ℕ} {N : Whole c d h}
  (H : Ambient N.L (Lift d ℝ))
  (I : Input c d)

@[expose] public def Valid (a : Letter d) (x : H.carrier) :=
  ∃ f, H.nom (strict a) f = x ∧ N.Transports (-nominal c a) f.symm

def extra (a : Letter d) := H.err (small c a) * H.err (I.err a)

lemma extra_range (a) : H.extra I a ∈ H.error.range :=
  H.error.range.mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩

def raw := Submonoid.closure {z | ∃ a x, H.Valid a x ∧ x * H.extra I a = z}

/-- Positive words in a given frame. -/
public def words (F : PolyHam d R) : Engine H.error :=
  (Engine.reversible (H.raw I) H.normal).frame (H.err F)

variable {a b : Letter d} {x y : H.carrier}

public lemma letter (F) (hx : H.Valid a x) (hy : H.Valid b y) (inv : x * y = 1) :
    H.err F * (x * (H.err (small c a) * H.err (I.err a))) * (H.err F)⁻¹ ∈ (H.words I F).pos := by
  refine ⟨x * H.extra I a, ⟨Submonoid.subset_closure ⟨a, x, hx, rfl⟩, y * H.extra I b,
    Submonoid.subset_closure ⟨b, y, hy, rfl⟩, ?_⟩, rfl⟩
  rw [show y = x⁻¹ from eq_inv_of_mul_eq_one_right inv, ← mul_assoc]
  exact H.error.range.mul_mem (H.normal.conj_mem _ (H.extra_range I a) x)
    (H.extra_range I b)

/-! #### Root letters and the frame -/

lemma valid_linear (r : Root d) (neg : Bool) :
    H.Valid (.linear r neg) (H.linear (r.sp (Letter.linear r neg).nominal)) := by
  let u := (Letter.linear r neg).nominal
  refine ⟨N.sp (r.sp u), ?_, ?_⟩
  · change _ = H.nom (Lift.linear (realSp (r.sp u))) _
    rw [strict, Letter.time_zero, realSp, Sp.map_sp, r.linear_sp]
    rfl
  · rw [← N.sp_inv, ← r.sp_neg, nominal, Letter.time_zero, ← Shape.ham_neg, ← map_neg]
    exact N.transports_root r _

public lemma frame_exists (ht : 0 < h) :
    ∃ F ∈ c.W d 0 1, (H.words I F).Straight := by
  refine Framing.straighten (H.words I) ?_ ?_ ht
  · intro p F z e x hx
    unfold words
    rw [← e]
    exact Engine.frame_cov _ _ _ hx
  · intro r
    refine ⟨_, I.err_mem (.linear r false), ?_⟩
    have hw := H.letter I 0 (H.valid_linear r false) (H.valid_linear r true)
      (by rw [← map_mul, ← Root.sp_add]; simp [Letter.nominal])
    rw [H.err_zero, one_mul, inv_one, mul_one, small, ite_eq_right (by nofun), H.err_zero, one_mul] at hw
    exact hw

/-! #### Evaluating words -/

variable {F : PolyHam d R}

lemma eval (hF : F ∈ c.W d 1 1) (hx : x ∈ H.raw I) :
    ∃ w p f, Residual I F h w p ∧ p ∈ c.W d 1 1 ∧
      H.err F * x = H.nom (liftWord w) f * H.err p := by
  induction hx using Submonoid.closure_induction_right with
  | one =>
    exact ⟨[], F, LieEquiv.refl, .nil, hF, by
      rw [show liftWord [] = (1 : Lift d ℝ) by rfl, H.nom_one, one_mul, mul_one]⟩
  | mul_right x _ _ hy ih =>
    obtain ⟨a, _, ⟨g, rfl, t⟩, rfl⟩ := hy
    obtain ⟨w, p, f, r, hp, e⟩ := ih
    obtain ⟨n, hn, tail, adj⟩ := t p hp
    let q := pbExp n (-nominal c a) p
    have hq : q ∈ c.W d 1 1 :=
      pbExp_mem ((c.W d 1 0).neg_mem (nominal_mem a)) hp n
    have pos : ∀ v ∈ [q, small c a, I.err a], v ∈ c.W d 1 1 :=
      List.forall_mem_cons.mpr ⟨hq, List.forall_mem_cons.mpr ⟨small_pos a,
        List.forall_mem_singleton.mpr (I.err_pos a)⟩⟩
    have m : H.err p * H.nom (strict a) g = H.nom (strict a) g * H.err q := by
      rw [err, err, H.acts, ← adj, g.apply_symm_apply]
    refine ⟨_, _, g.trans f, r.cons hp n hn tail rfl hq, pbTrunc_mem h pos, ?_⟩
    rw [← mul_assoc, e, mul_assoc, ← mul_assoc (H.err p), m, liftWord_cons, ← H.mul_nom,
      H.err_pbTrunc pos]
    rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
      List.prod_singleton, extra, mul_assoc, mul_assoc]

/-- From an ambient realization by a positive word we get the
certificate needed, at full degree. -/
public lemma realizes (hF : F ∈ c.W d 1 1)
    {g : Sp d ℚ} {q} (hq : q ∈ c.W d 1 1)
    (m : H.linear g * H.err q ∈ (H.words I F).pos) :
    ∃ w, Realizes I F ⟨h, none⟩ w (realSp g) q := by
  obtain ⟨x, ⟨hx, _⟩, e⟩ := m
  obtain ⟨w, p, f, r, hp, he⟩ := H.eval I hF hx
  have hn := (c.W d 1 1).neg_mem hF
  rw [MulAut.conj_apply, he, mul_assoc, ← H.err_neg, ← H.err_pair hp hn] at e
  change H.nom _ _ * H.error _ = H.nom (Lift.linear (realSp g)) _ * H.error (exp (N.proj q)) at e
  obtain ⟨lift, eq⟩ := H.separate e
  have pos := pbTrunc_mem h (List.forall_mem_cons.mpr ⟨hp, List.forall_mem_singleton.mpr hn⟩)
  exact ⟨w, lift, p, r, hp, (N.eq_iff pos hq).mp (exp_injective eq)⟩

/-! #### Translation signals in the loop algebra -/

lemma valid_trivial (e : a.nominal = 0) : H.Valid a 1 := by
  refine ⟨LieEquiv.refl, ?_, ?_⟩
  · rw [strict, Letter.time_zero, e, map_zero, Shape.lift_zero, H.nom_one]
  · rw [nominal, Letter.time_zero, e, map_zero, Shape.ham_zero, neg_zero]
    exact N.transports_zero

lemma signal (ht : 0 < h) (hF : F ∈ c.W d 0 1) (e : a.nominal = 0)
    (j : ℕ) (hj : j ≤ 1) (hs : small c a ∈ c.W d 0 j) :
    ∃ p ∈ (H.words I F).loops, p - (small c a + I.err a) ∈ c.W d 0 (j + 1) := by
  let xs := [F, small c a, I.err a, -F]
  have pos : ∀ x ∈ xs, x ∈ c.W d 1 1 := by
    unfold xs; rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
        List.forall_mem_singleton]
    exact ⟨weak hF, small_pos _, I.err_pos a, (c.W d 1 1).neg_mem (weak hF)⟩
  refine ⟨pbTrunc h xs, ((H.words I F).err_sat (pbTrunc_mem h pos)).mp ?_, ?_⟩
  · apply (H.words I F).sat_of
    have hw := H.letter I F (H.valid_trivial e) (H.valid_trivial e) (one_mul _)
    rw [one_mul, mul_assoc, mul_assoc] at hw
    rw [H.err_pbTrunc pos]
    simpa only [xs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      H.err_neg] using hw
  · have all : ∀ x ∈ xs, x = small c a ∨ x ∈ c.W d 0 1 := by
      unfold xs; rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
        List.forall_mem_singleton]
      exact ⟨.inr hF, .inl rfl, .inr (I.err_mem a), .inr ((c.W d 0 1).neg_mem hF)⟩
    have wt : ∀ x ∈ xs, x ∈ c.W d 0 j := by
      intro x hx
      rcases all x hx with rfl | hx
      · exact hs
      · exact W_anti hj hx
    rw [show small c a + I.err a = xs.sum by
      unfold xs; rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_singleton]; abel]
    apply pbTrunc_tail ht
    · intro x hx y hy
      rcases all y hy with rfl | hy
      · rcases all x hx with rfl | hx
        · rw [Poisson.pb_self]; exact Submodule.zero_mem _
        rw [add_comm]
        exact pb_mem_W hx hs
      exact pb_mem_W (wt x hx) hy
    · exact fun x hx y hy => W_anti (Nat.le_add_left ..) (pb_mem_W (wt x hx) hy)

open PolyHam
open Finsupp (single)

public lemma blank (ht : 0 < h) (hF : F ∈ c.W d 0 1) :
    ∃ p ∈ (H.words I F).loops, p - I.err .blank ∈ c.W d 0 2 := by
  have e : small c (.blank : Letter d) = 0 := ite_eq_right (by nofun)
  simpa only [e, zero_add] using H.signal I ht hF (a := .blank) rfl 1 le_rfl
    (by rw [e]; exact Submodule.zero_mem _)

public lemma small_letter (ht : 0 < h) (hF : F ∈ c.W d 0 1) :
    ∃ p ∈ (H.words I F).loops,
      p - nmono c.s (single (.inr 0) 1) c.eta ∈ c.W d 0 1 := by
  have e : small c (.small : Letter d) = nmono c.s (single (.inr 0) 1) c.eta := by
    rw [small, ite_eq_left rfl, Letter.shape, Shape.ham, Shape.index, Shape.coeff, one_smul]
  obtain ⟨p, hp, a⟩ := H.signal I ht hF (a := .small) rfl 0 (Nat.zero_le _)
    (by rw [e]; exact nmono_mem_W _ eta_mem_A)
  rw [e, ← sub_sub] at a
  exact ⟨p, hp, (Submodule.sub_mem_iff_left _ (I.err_mem .small)).mp a⟩

end Ambient

/-! ### Drift and pulses -/

open PolyHam
open MvPolynomial (C)

/-- Arbitrary finite signed pulses can be preceded, in product order,
by one common drift and realized positively. At jet cutoff this
drift has a representative in offset degree zero (also in the loop
algebra). -/
@[expose] public def Engine.Clear (t : Trunc) {N : Whole c d t.h}
    {H : Ambient N.L (Lift d ℝ)} (E : Engine H.error) :=
  ∀ S : Set H.carrier, S.Finite → S ⊆ E.group →
    ∃ D : R, C D ∈ E.loops ∧
      ∃ p, p - C D ∈ c.discard d t ∧ ∀ x ∈ S, H.err p * x ∈ E.pos

namespace Bank

variable {t : Trunc} {N : Whole c d t.h} {H : Ambient N.L (Lift d ℝ)}
    {I : Input c d} {w : List (Letter d)} {F p q : PolyHam d R} {g : Sp d ℚ} {D : R}

lemma weaken (hr : Realizes I F t.full w (realSp g) p)
    (m : p - q ∈ c.discard d t) : Realizes I F t w (realSp g) q := by
  obtain ⟨h, x, r, s, e⟩ := hr
  refine ⟨h, x, r, s, ?_⟩
  simpa only [sub_add_sub_cancel, Trunc.full] using (c.discard d t).add_mem (high_discard e) m

variable (hF : F ∈ c.W d 1 1)
  (hd : C D ∈ c.W d 1 1) (gap : p - C D ∈ c.discard d t)

include hd gap

omit [NeZero d] in
lemma pos : p ∈ c.W d 1 1 :=
  (Submodule.sub_mem_iff_left _ hd).mp (discard_positive gap)

include hF

lemma linear (hpulse : H.err p * H.linear g ∈ (H.words I F).pos) :
    ∃ w, Realizes I F t w (realSp g) (C D) := by
  have m := push_W g⁻¹ (pos hd gap)
  have hit : H.linear g * H.err (push g⁻¹ p) ∈ (H.words I F).pos := by
    rwa [H.linear_err _ m, push_push_inv]
  obtain ⟨w, r⟩ := H.realizes I hF m hit
  have d := split_discard.push_mem g⁻¹ gap
  rw [map_sub, push_C] at d
  exact ⟨w, weaken r d⟩

lemma axis (hq : q ∈ c.W d 1 1) (hpulse : H.err p * H.err q ∈ (H.words I F).pos) :
    ∃ w, Realizes I F t w 1 (pbTrunc t.h [C D, q]) := by
  have hp := pos hd gap
  have pair {x} (hx : x ∈ c.W d 1 1) : ∀ y ∈ [x, q], y ∈ c.W d 1 1 :=
    List.forall_mem_cons.mpr ⟨hx, List.forall_mem_singleton.mpr hq⟩
  obtain ⟨w, r⟩ := H.realizes I hF (g := 1) (pbTrunc_mem t.h (pair hp))
    (by rwa [H.err_pair hp hq, map_one, one_mul])
  refine ⟨w, ?_⟩
  let J := Classical.ofNonempty (α := Cut c d t)
  rw [← map_one realSp]
  exact weaken r ((J.eq_iff (pbTrunc_mem _ (pair hp)) (pbTrunc_mem _ (pair hd))).mp (by
    rw [J.proj_pbTrunc _ (pair hp), J.proj_pbTrunc _ (pair hd), List.map_cons, List.map_cons (l := [q]),
      (J.eq_iff hp hd).mpr gap]))

end Bank

lemma uniform {A U : Type*} [Group A] (P : Subgroup A) [Finite U] (x : U → A)
    (h : ∀ u, ∃ n : ℕ, 0 < n ∧ x u ^ n ∈ P) :
    ∃ n : ℕ, 0 < n ∧ ∀ u, x u ^ n ∈ P := by
  choose n hn h using h
  let := Fintype.ofFinite U
  refine ⟨∏ u, n u, Finset.prod_pos fun _ _ => hn _, fun u => ?_⟩
  obtain ⟨m, eq⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ u)
  rw [eq, pow_mul]
  exact P.pow_mem (h u) _

namespace Bank

abbrev Lin (d : ℕ) := Root d ⊕ Fin d

def gen : Lin d → Sp d ℚ
  | .inl r => r.sp 1
  | .inr i => Sp.squeeze i ratTwo

omit [NeZero d] in
lemma gen_mem : ∀ u : Lin d, gen u ∈ linearGp d
  | .inl r => by
    rw [gen, show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, r.sp_add]
    exact (linearGp d).mul_mem (linearGp_half _) (linearGp_half _)
  | .inr i => linearGp_squeeze i

def lg (k : ℕ) (u : Lin d) (neg : Bool) :=
  if neg then (gen u ^ k)⁻¹ else gen u ^ k

omit [NeZero d] in
lemma lg_root (r : Root d) (k : ℕ) (neg : Bool) :
    realSp (lg k (.inl r) neg) = r.sp (if neg then -(k : ℝ) else k) := by
  have e (n : ℕ) : realSp (gen (.inl r) ^ n) = r.sp (n : ℝ) := by
    induction n with
    | zero => rw [pow_zero, map_one, Nat.cast_zero, r.sp_zero]
    | succ n ih =>
      rw [pow_succ, map_mul, ih, Nat.cast_succ, r.sp_add, gen, realSp, Sp.map_sp, map_one]
  unfold lg
  split
  · rw [map_inv, e, r.sp_neg]
  · exact e k

omit [NeZero d] in
lemma lg_squeeze (i : Fin d) (k : ℕ) (neg : Bool) :
    realSp (lg k (.inr i) neg) =
      Sp.squeeze i (if neg then (twoUnit ^ k)⁻¹ else twoUnit ^ k) := by
  have map : Units.map (algebraMap ℚ ℝ).toMonoidHom ratTwo = twoUnit :=
    Units.ext (show algebraMap ℚ ℝ 2 = 2 from map_ofNat _ _)
  have e (n : ℕ) : realSp (gen (.inr i) ^ n) = Sp.squeeze i (twoUnit ^ n) := by
    induction n with
    | zero => rw [pow_zero, map_one, pow_zero, Sp.squeeze_one]
    | succ n ih =>
      rw [pow_succ, map_mul, ih, pow_succ, Sp.squeeze_mul, gen, realSp, Sp.map_squeeze, map]
  unfold lg
  split
  · rw [map_inv, e, Sp.squeeze_inv]
  · exact e k

lemma squeeze_length {k : ℕ} (hk : 0 < k) (w : List (Letter d))
    (hw : liftWord w = Lift.linear (Sp.squeeze 0 (twoUnit ^ k))) :
    0 < w.length := by
  cases w with
  | cons => exact Nat.succ_pos _
  | nil =>
    have e := congrArg (fun l => Lift.f l (fun _ => 1) (.inl 0)) hw
    rw [Lift.f_linear, Sp.squeeze_q, mul_one, Units.val_pow_eq_pow_val] at e
    exact False.elim ((one_lt_pow₀ (show (1 : ℝ) < 2 by norm_num) hk.ne').ne e)

variable {t : Trunc} {N : Whole c d t.h}
  (H : Ambient N.L (Lift d ℝ)) (I : Input c d)
  (T : Table d R)

abbrev Ax := (a : Axis d) × Fin (T.size a)

abbrev Cmd := Option ((Lin d ⊕ Ax T) × Bool)

variable (c) in
def ax (a : Ax T) (neg : Bool) :=
  let p := (T.pulse a.1 a.2).ham c.s a.1
  if neg then -p else p

def request (k : ℕ) : Cmd T → H.carrier
  | none => 1
  | some (.inl u, neg) => H.linear (lg k u neg)
  | some (.inr a, neg) => H.err (ax c T a neg)

omit [NeZero d] in
lemma signed
    (E : Engine H.error) (s : E.Straight)
    (pulse : ∀ a i, H.err ((T.pulse a i).ham c.s a) ∈ E.group) :
    ∃ k, 0 < k ∧ ∀ r, request H T k r ∈ E.group := by
  obtain ⟨k, hk, l⟩ := uniform E.group (fun u => H.linear (gen u))
    (fun u => E.linear_power s (gen_mem u))
  refine ⟨k, hk, ?_⟩
  rintro (_ | ⟨u | a, neg⟩)
  · exact E.group.one_mem
  · rw [request, lg]
    split
    · rw [map_inv, map_pow]; exact E.group.inv_mem (l u)
    · rw [map_pow]; exact l u
  · rw [request, ax]
    split
    · rw [H.err_neg]; exact E.group.inv_mem (pulse _ _)
    · exact pulse _ _

/-- Fill in the fields `D`, `length`, and `k` for the common-drift
table once clearing in the loop algebra is available. -/
public theorem fill (s : (H.words I T.frame).Straight)
    (clear : Engine.Clear t (H.words I T.frame)) (ht : 0 < t.h)
    (hF : T.frame ∈ c.W d 1 1)
    (pulse : ∀ a i, (T.pulse a i).coeff ∈ c.A 1 1 ∧
      H.err ((T.pulse a i).ham c.s a) ∈ (H.words I T.frame).group) :
    ∃ D length k, C D ∈ (H.words I T.frame).loops ∧
      ({ T with D, length, k } : Table d R).Words I t := by
  obtain ⟨k, hk, all⟩ := signed H T _ s (fun _ _ => (pulse _ _).2)
  obtain ⟨D, hd, p, gap, won⟩ := clear _ (Set.finite_range (request H T k))
    (by rintro _ ⟨r, rfl⟩; exact all r)
  have won' (r) := won _ ⟨r, rfl⟩
  obtain ⟨idle, ri⟩ := linear (H := H) (I := I) hF hd.1 gap (g := 1)
    (by rw [map_one]; exact won' none)
  rw [map_one] at ri
  have noise : C D - C D ∈ c.noise d := by rw [sub_self]; exact Submodule.zero_mem _
  have len {w g q} (hr : Realizes I T.frame t w g q) (hn : q - C D ∈ c.noise d) :
      w.length = idle.length :=
    Nat.cast_injective (R := ℚ) ((hr.length_eq hF ht hn).trans (ri.length_eq hF ht noise).symm)
  have lin u neg :
      ∃ w, w.length = idle.length ∧
        Realizes I T.frame t w (realSp (lg k u neg)) (C D) :=
    let ⟨w, h⟩ := linear hF hd.1 gap (g := lg k u neg) (won' (some (.inl u, neg)))
    ⟨w, len h noise, h⟩
  refine ⟨D, idle.length, k, hd, {
    length := ?_
    k := hk
    idle := ⟨idle, rfl, ri, ri.calibration hF ht⟩
    axis := ?_
    shear := fun r neg => lg_root r k neg ▸ lin (.inl r) neg
    squeeze := fun i neg => lg_squeeze i k neg ▸ lin (.inr i) neg
  }⟩
  · change 0 < idle.length
    obtain ⟨w, e, h⟩ := lin (.inr 0) false
    rw [lg_squeeze] at h
    rw [← e]
    exact squeeze_length hk w h.1
  · intro a i neg
    have hn : ax c T ⟨a, i⟩ neg ∈ c.noise d := by
      have pos : (T.pulse a i).ham c.s a ∈ c.noise d :=
        nmono_mem_space (pulse a i).1
      unfold ax
      dsimp only
      split
      · exact (c.noise d).neg_mem pos
      · exact pos
    obtain ⟨w, h⟩ := axis hF hd.1 gap (noise_positive hn) (won' (some (.inr ⟨a, i⟩, neg)))
    refine ⟨w, len h ?_, h⟩
    have tail := two_noise (trunc_tail ht (List.forall_mem_cons.mpr
      ⟨hd.1, List.forall_mem_singleton.mpr (noise_positive hn)⟩))
    rw [List.sum_cons, List.sum_singleton, ← sub_sub] at tail
    exact (Submodule.sub_mem_iff_left _ hn).mp tail

end Bank

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords
