module

public import OAI.GroupTheory.Langlands.GC.Tate.Absolute
public import OAI.GroupTheory.Langlands.Global
import OAI.GroupTheory.Langlands.GC.Tate.Reduction
import OAI.GroupTheory.Langlands.GC.GMod.LowMap
import Mathlib.Topology.Instances.ZMod
import OAI.NumberTheory.Langlands.ArchClosure
import OAI.GroupTheory.Langlands.GC.DM
import OAI.GroupTheory.Langlands.GC.Mu.MuDual
import Mathlib.FieldTheory.Galois.Infinite
import OAI.GroupTheory.Langlands.GS.GSInflation
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic.Abel

/-!
# Tate vanishing: Poitou–Tate argument

We prove the result from the Frobenius
input and finite Poitou–Tate. The key steps are:

* `test_at`: a criterion at one finite coefficient level, using a perfect
  partner for a constant cyclic coefficient module.
* `rigid_of_detect`: control of global cocycles using finitely many split
  places and normalization at an anchor.

The choices of finite level and finite set of places are made in
`vanishes_of_probe` at the end.
-/

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Tate

open NumberTheory.Langlands

/-! ## A cochain criterion killing cup against compact H¹

Normalize the compact representative at an anchor. A rigidity lemma
at that anchor controls the global coordinate by local invariants, then
local invariants control the remaining local coordinates. A cup against
a sufficiently divisible cochain will thus vanish identically (provided
the cochain restricts to zero at any uncontrolled places).
-/

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Fixing a representative by its restriction to the anchor forces
all its global values into the anchor-local invariants. -/
def Rigid (L : Loc G) (w : L.I) (B : GMod G) : Prop :=
  ∀ z : B.C 1, B.cx.d 1 z = 0 →
    (∀ v : L.I, B.resH (L.r v) 1 (B.cx.cls z) = 0) →
    (B.restrict (L.r w)).f 1 z = 0 →
    ∀ g, (B.res (L.r w)).Inv (B.eval1 z g)

def Limit (n : ℕ) (B : GMod G) : Prop :=
  ∀ x : B, B.Inv x → n • x = 0

variable {L : Loc G} {w : L.I} {A B D : GMod G} {n : ℕ}

/-- Represent a class by a cochain with local component zero at a chosen place. -/
theorem anchored (w : L.I) (x : L.Hc B 1) :
    ∃ b, (L.compact B).d 1 b = 0 ∧ (L.compact B).cls b = x ∧ b.2 w = 0 := by
  obtain ⟨b, hb, rfl⟩ := (L.compact B).exists_cls x
  let y := B.mk0 ((B.res (L.r w)).eval0 (b.2 w))
  have hy : (B.restrict (L.r w)).f 0 y = b.2 w := by
    apply (B.res (L.r w)).eval0_inj
    rw [GMod.eval0_restrict, GMod.eval0_mk0]
  refine ⟨b - (L.compact B).d 0 (y, 0), ?_, ?_, ?_⟩
  · rw [map_sub, hb, Cx.d_d, sub_self]
  · rw [Cx.cls_sub _ hb (Cx.d_d ..), Cx.cls_d, sub_zero]
  · rw [Cx.Hom.rel_d, Cx.dPrev_zero, sub_zero]
    exact sub_eq_zero.mpr hy.symm

omit [IsTopologicalGroup G] in
theorem bounds (hr : Rigid L w B) (hw : Limit n (B.res (L.r w)))
    (b) (hb : (L.compact B).d 1 b = 0) (hbw : b.2 w = 0) :
    (n * n) • b.1 = 0 ∧ ∀ v : L.I, Limit n (B.res (L.r v)) → (n * n) • b.2 v = 0 := by
  obtain ⟨h, h'⟩ := ((L.loc B).rel_cycle b).mp hb
  have loc v : (B.restrict (L.r v)).f 1 b.1 = (B.res (L.r v)).cx.d 0 (b.2 v) :=
    congrFun h' v
  have lc v : B.resH (L.r v) 1 (B.cx.cls b.1) = 0 := by
    rw [GMod.resH, Cx.Hom.h_cls _ h, loc, Cx.cls_d]
  have hb1 : n • b.1 = 0 := by
    apply B.eval1_inj
    rw [map_nsmul, map_zero]
    exact funext fun g => hw _ (hr _ h lc (by rw [loc, hbw, map_zero]) g)
  refine ⟨by rw [mul_smul, hb1, smul_zero], fun v hv => ?_⟩
  have cyc : (B.res (L.r v)).cx.d 0 (n • b.2 v) = 0 := by
    rw [map_nsmul, ← loc, ← map_nsmul, hb1, map_zero]
  rw [mul_smul]
  apply (B.res (L.r v)).eval0_inj
  rw [map_nsmul, map_zero]
  exact hv _ (((B.res (L.r v)).d0_zero _).mp cyc)

theorem ann {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y →+ Z) {x : X} {y : Y} (hx : ∃ z, n • z = x) (hy : n • y = 0) :
    f x y = 0 := by
  obtain ⟨_, rfl⟩ := hx
  rw [map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, hy, map_zero]

theorem cup_zero (hr : Rigid L w B) (hw : Limit n (B.res (L.r w)))
    (e : GMod.Pair A B D) (a : A.C 2) (ha : A.cx.d 2 a = 0)
    (hdiv : ∃ z, (n * n) • z = a)
    (hlocal : ∀ v, Limit n (B.res (L.r v)) ∨ (A.restrict (L.r v)).f 2 a = 0)
    (x : L.Hc B 1) :
    e.cupCpt L (show 2 + 1 = 3 by rfl) (A.cx.cls a) x = 0 := by
  obtain ⟨b, hb, rfl, hbw⟩ := anchored w x
  obtain ⟨h1, h2⟩ := bounds hr hw b hb hbw
  suffices hz : (e.compactPair L).mul (show 2 + 1 = 3 by rfl) a b = 0 by
    rw [GMod.Pair.cupCpt, Cx.Pair.cup_cls _ _ ha hb, hz, Cx.cls_zero]
  have hence : (e.localPair L).prevMul (show 2 + 1 = 3 by rfl) ((L.loc A).f 2 a) b.2 = 0 := by
    funext v
    change (e.res (L.r v)).cxPair.mul (show 2 + 0 = 2 by rfl)
      ((A.restrict (L.r v)).f 2 a) (b.2 v) = 0
    rcases hlocal v with hv | hv
    · refine ann _ ?_ (h2 v hv)
      obtain ⟨z, hz⟩ := hdiv
      exact ⟨(A.restrict (L.r v)).f 2 z, by rw [← map_nsmul, hz]⟩
    · rw [hv, map_zero, AddMonoidHom.zero_apply]
  rw [e.compact_mul, hence, map_zero, ann _ hdiv h1]
  rfl

end

/-! ## A constant coefficient test via finite Poitou–Tate
-/

section

variable {p : ℕ}

abbrev Constant (G : Type) [Group G] [TopologicalSpace G] (m : ℕ) :=
  GMod.trivial G (ZMod m)

theorem finite_constant (G : Type) [Group G] [TopologicalSpace G] [NeZero p] (k : ℕ) :
    (Constant G (p ^ k)).FiniteP p where
  finite := inferInstanceAs (Finite (ZMod (p ^ k)))
  discrete := inferInstanceAs (DiscreteTopology (ZMod (p ^ k)))
  killed := ⟨k, ZModModule.char_nsmul_eq_zero _⟩

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]

theorem high (d : ℕ) (x : ZMod p) :
    ∃ y, (p ^ d * p ^ d) • y = raise p (d + d) x := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨m, by rw [← pow_add, ← zsmul_one, smul_comm, ← raise_one,
    ← map_zsmul, zsmul_one]⟩

/-- Raising the coefficient level: a cocycle which is divisible as a cochain. -/
theorem exists_cochain {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (d : ℕ) (π : G →ₜ* Q) (a : Q → Q → ZMod p) (ha : Cocycle a) :
    let A := Constant G (p ^ (d + d + 1))
    ∃ c : A.C 2, A.cx.d 2 c = 0 ∧ (∃ z, (p ^ d * p ^ d) • z = c) ∧
      ∀ x y, A.eval2 c x y = raise p (d + d) (a (π x) (π y)) := by
  intro A
  choose y hy using high (p := p) d
  let f (x x') := y (a (π x) (π x'))
  have hf : Continuous (Function.uncurry f) :=
    (continuous_of_discreteTopology (f := fun w : Q × Q => y (a w.1 w.2))).comp
      (π.continuous.prodMap π.continuous)
  let z := A.mk2 f hf
  let c := (p ^ d * p ^ d) • z
  have hc (x x') : A.eval2 c x x' = raise p (d + d) (a (π x) (π x')) := by
    rw [show c = (p ^ d * p ^ d) • z from rfl, map_nsmul, GMod.eval2_mk2]
    exact hy _
  refine ⟨c, (A.d2_zero _).mpr ?_, ⟨z, rfl⟩, hc⟩
  intro i j k
  change A.eval2 c j k = _
  rw [hc, hc, hc, hc, map_mul, map_mul, ← map_sub, ← map_sub]
  exact congrArg _ (by rw [sub_sub_eq_add_sub, eq_sub_iff_add_eq,
    ← ha, add_comm])

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}
  {N : OpenNormalSubgroup (AbsGal K)}

/-- Pass the prime test via a restricted-ramification group with duality,
if we have rigidity for the partner module. -/
theorem test_at [NeZero p] (d : ℕ) (π : GS S →ₜ* Q) (a : Q → Q → ZMod p)
    (ha : Cocycle a) (h1 : a 1 1 = 0) (t : GlobalTheory p N S)
    {B : GMod (GS S)}
    (e : GMod.Pair (Constant (GS S) (p ^ (d + d + 1))) B t.d.down)
    (hb : B.FiniteP p) (he : Nondegenerate e.mul)
    (w : S) (hr : Rigid (GS.locs S) w B)
    (hw : Limit (p ^ d) (B.res (GS.loc S w.1)))
    (hl : ∀ v : S, Limit (p ^ d) (B.res (GS.loc S v.1)) ∨
      ∀ g, π (GS.loc S v.1 g) = 1) :
    Boundary (fun x y => raise p (d + d) (a (π x) (π y))) := by
  let A := Constant (GS S) (p ^ (d + d + 1))
  obtain ⟨c, hc, hdiv, hval⟩ := exists_cochain d π a ha
  have hlocal (v : S) : Limit (p ^ d) (B.res (GS.loc S v.1)) ∨
      (A.restrict (GS.loc S v.1)).f 2 c = 0 := by
    refine (hl v).imp_right fun hv => (A.res (GS.loc S v.1)).eval2_inj ?_
    rw [map_zero]
    funext g g'
    rw [GMod.eval2_restrict, hval, hv, hv, h1, map_zero]
    rfl
  have hz : A.cx.cls c = 0 := by
    have hs : SplitModP p N A := fun _ _ x => ⟨0, (smul_zero p).trans (sub_self x).symm⟩
    refine t.dual_two e (finite_constant ..) hb he hs _ (fun x => ?_)
    rw [post_apply, cup_zero hr hw e c hc hdiv hlocal x, map_zero]
  obtain ⟨f, hf, hf'⟩ := (A.cls2_eq_zero hc).mp hz
  refine ⟨f, (IsLocallyConstant.iff_continuous _).mpr hf, ?_⟩
  intro g g'
  beta_reduce
  rw [← hval, ← hf']
  change f g + f g' = f g' - (f (g * g') - f g) + f (g * g')
  abel

end

/-! ## Bound on p-power roots of unity in the local field

In the nonarchimedean case use compactness and that a nontrivial p-power
root has a power among the finitely many nontrivial p-th roots.
-/

section

variable {p : ℕ} [NeZero p]
variable {K : Type} [NontriviallyNormedField K]

omit [NeZero p] in
theorem root_mono {n m : ℕ} (h : n ≤ m) {x : K} (hx : x ^ (p ^ n) = 1) :
    x ^ (p ^ m) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul, hx, one_pow]

theorem root_norm {x : K} (h : ∃ n : ℕ, x ^ (p ^ n) = 1) : ‖x‖ = 1 := by
  obtain ⟨n, hn⟩ := h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne (p ^ n))).mp
    (by rw [← norm_pow, hn, norm_one, one_pow])

theorem dist_pow_le [IsUltrametricDist K] {x : K} (hx : ‖x‖ = 1) (n : ℕ) :
    dist (x ^ n) 1 ≤ dist x 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (IsUltrametricDist.dist_triangle_max _ (x ^ n) _).trans (max_le ?_ ih)
    rw [pow_succ, dist_eq_norm, ← mul_sub_one, norm_mul, norm_pow, hx,
      one_pow, one_mul, dist_eq_norm]

variable (K p)

theorem gap [IsUltrametricDist K] :
    ∃ ε > (0 : ℝ), ∀ (z : K), dist z 1 < ε → ∀ n : ℕ, z ^ (p ^ n) = 1 → z = 1 := by
  have hf : {x : K | x ^ p = 1}.Finite :=
    (Polynomial.nthRoots p (1 : K)).finite_toSet.subset
      (fun _ h => (Polynomial.mem_nthRoots (NeZero.pos p)).mpr h)
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp
    (hf.sdiff (t := {1})).isClosed.isOpen_compl 1 (by simp)
  refine ⟨ε, hε, fun z hz n hn => ?_⟩
  have hzn : ‖z‖ = 1 := root_norm (p := p) ⟨n, hn⟩
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    rw [pow_succ, pow_mul] at hn
    by_contra ht
    exact h ((dist_pow_le hzn _).trans_lt hz) ⟨hn, ht⟩

variable [LocalFld K]

theorem finite_ultra [IsUltrametricDist K] :
    {x : K | ∃ n : ℕ, x ^ (p ^ n) = 1}.Finite := by
  obtain ⟨ε, hε, h⟩ := gap (K := K) (p := p)
  have ht : TotallyBounded {x : K | ∃ n : ℕ, x ^ (p ^ n) = 1} :=
    (isCompact_closedBall (0 : K) 1).totallyBounded.subset
      (fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right, root_norm hx]))
  obtain ⟨s, hs, hf, hcov⟩ := Metric.finite_approx_of_totallyBounded ht ε hε
  refine hf.subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have hyn := root_norm (hs hy)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)
  have hd : dist (x / y) 1 < ε := by
    rw [dist_eq_norm, div_sub_one hy0, norm_div, hyn, div_one, ← dist_eq_norm]
    exact hxy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hs hy
  have he := h _ hd (max m n) (by
    rw [div_pow, root_mono (le_max_left _ _) hm, root_mono (le_max_right _ _) hn, div_one])
  exact (div_eq_one_iff_eq hy0).mp he ▸ hy

theorem finite_real [IsArch K] (h : absDegree K = 1) :
    {x : K | ∃ n : ℕ, x ^ (p ^ n) = 1}.Finite := by
  refine (Set.finite_singleton (-1 : K) |>.insert 1).subset fun x hx => ?_
  obtain ⟨y, rfl⟩ := surjective_realHom h x
  have hy : |y| = 1 := by
    rw [← Real.norm_eq_abs, ← dist_zero_right, ← (isometry_realHom K).dist_eq,
      map_zero, dist_zero_right]
    exact root_norm hx
  rcases (abs_eq zero_le_one).mp hy with rfl | rfl <;> simp

theorem trivial_complex [IsArch K] (h : absDegree K = 2) :
    Subsingleton (AbsGal K) := by
  have onto : Function.Surjective (algebraMap K (AlgClosure K)) := by
    intro x
    obtain ⟨y, hy⟩ := surjective_archEmb h (archAlgEquiv K x)
    exact ⟨y, (archAlgEquiv K).injective (by simpa)⟩
  constructor
  intro g g'
  ext x
  obtain ⟨y, rfl⟩ := onto x
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

open Filter

theorem eventually_limit :
    ∀ᶠ d : ℕ in atTop,
      (∀ x : K, (∃ n : ℕ, x ^ (p ^ n) = 1) → x ^ (p ^ d) = 1) ∨
        (¬ IsUltrametricDist K ∧ Subsingleton (AbsGal K)) := by
  suffices {x : K | ∃ n : ℕ, x ^ (p ^ n) = 1}.Finite ∨
      (¬ IsUltrametricDist K ∧ Subsingleton (AbsGal K)) by
    rcases this with hf | h
    case inr => exact Eventually.of_forall (fun _ => Or.inr h)
    let s := {x : K | ∃ n : ℕ, x ^ (p ^ n) = 1}
    have : ∀ᶠ d : ℕ in atTop, ∀ x ∈ s, x ^ (p ^ d) = 1 := by
      rw [eventually_all_finite hf]
      rintro x ⟨n, hn⟩
      exact (eventually_ge_atTop n).mono fun _ h => root_mono h hn
    exact this.mono fun _ h => Or.inl h
  by_cases hu : IsUltrametricDist K
  · exact Or.inl (finite_ultra (p := p) (K := K))
  have := (LocalFld.dichotomy K).resolve_right hu
  rcases absDegree_arch K with h | h
  · exact Or.inl (finite_real (p := p) (K := K) h)
  · exact Or.inr ⟨hu, trivial_complex K h⟩

end

/-! ## Helpers for enlarging the set of places

Keep the definitional equality comparisons involving two groups
(coefficient carriers and iterated restrictions) abstract.
-/

section

variable {Γ G H : Type} [Group Γ] [Group G] [Group H]
  [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace H]

theorem inflate_pair {D : GMod Γ} {q : Γ →ₜ* G} {hq : IsOpenQuotientMap q}
    {d : ∀ g, q g = 1 → ∀ x, D.ρ g x = x}
    {m : ℕ} {B : GMod G} (e : GMod.Pair (Constant G m) B (D.down q hq d))
    (he : Nondegenerate e.mul) (r : H →ₜ* G)
    (q' : Γ →ₜ* H) (hq' : IsOpenQuotientMap q')
    (d' : ∀ g, q' g = 1 → ∀ x, D.ρ g x = x)
    (comm : ∀ g, r (q' g) = q g) :
    ∃ e' : GMod.Pair (Constant H m) (B.res r) (D.down q' hq' d'),
      Nondegenerate e'.mul := by
  suffices hc : ∀ g x y, e.mul x (B.ρ (r g) y) = (D.down q' hq' d').ρ g (e.mul x y) from
    ⟨⟨e.mul, e.cont, hc⟩, he⟩
  intro g x y
  obtain ⟨σ, rfl⟩ := hq'.surjective g
  rw [comm, GMod.down_act, ← D.down_act q hq d]
  exact e.comm _ _ _

theorem restrict_fixed (A : GMod G) (r : H →ₜ* G) (g : H) (h : ∀ x, A.ρ (r g) x = x) :
    ∀ x, (A.res r).ρ g x = x :=
  h

theorem restrict_zero (A : GMod G) (r : H →ₜ* G) (s : Γ →ₜ* H) (u : Γ →ₜ* G)
    (comm : ∀ g, r (s g) = u g) (x : A.H 1) :
    (A.res r).resH s 1 (A.resH r 1 x) = 0 ↔ A.resH u 1 x = 0 := by
  have e : r.comp s = u := by ext; exact comm _
  subst u
  rw [GMod.resH_comp]
  rfl

end

/-! ## A perfect partner and two of its properties
-/

section

variable {p : ℕ}

theorem commute_roots {K : Type} [Field K] [NeZero p] (g h : AbsGal K)
    (x : Mu K p) :
    (roots K p).ρ g ((roots K p).ρ h x) =
    (roots K p).ρ h ((roots K p).ρ g x) := by
  obtain ⟨n, hn⟩ := Mu.root x
  have : NeZero (orderOf (Mu.val x)) := ⟨(Nat.pos_of_dvd_of_pos
    (orderOf_dvd_of_pow_eq_one hn) (NeZero.pos _)).ne'⟩
  have step (σ : AbsGal K) : σ (Mu.val x) ^ orderOf (Mu.val x) = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have r := IsPrimitiveRoot.orderOf (Mu.val x)
  obtain ⟨i, -, hi⟩ := r.eq_pow_of_pow_eq_one (step g)
  obtain ⟨j, -, hj⟩ := r.eq_pow_of_pow_eq_one (step h)
  apply Mu.ext
  rw [Mu.val_act, Mu.val_act, Mu.val_act, Mu.val_act]
  rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, mul_comm]

open Filter

theorem eventually_local (F : Type) [NontriviallyNormedField F] [LocalFld F]
    (p : ℕ) [NeZero p] :
    ∀ᶠ d : ℕ in atTop, Limit (p ^ d) (roots F p) ∨
      (¬ IsUltrametricDist F ∧ Subsingleton (AbsGal F)) := by
  filter_upwards [eventually_limit (p := p) (K := F)] with d hd
  refine hd.imp_left (fun h x hx => ?_)
  have : Mu.val x ∈ Set.range (algebraMap F _) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact fun σ => by rw [← Mu.val_act, hx σ]
  obtain ⟨y, hy⟩ := this
  obtain ⟨n, hn⟩ := Mu.root x
  have hy' : y ^ (p ^ n) = 1 :=
    (algebraMap F (AlgClosure F)).injective (by rw [map_pow, map_one, hy, hn])
  exact Mu.ext (by rw [Mu.val_nsmul, ← hy, ← map_pow, h y ⟨n, hy'⟩, map_one, Mu.val_zero])

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}
  {d : GS.Descends S (roots K p)}

theorem partner_exists [Fact p.Prime] (d : GS.Descends S (roots K p)) (k : ℕ) :
    ∃ (B : GMod (GS S)) (e : GMod.Pair (Constant (GS S) (p ^ k)) B d.down),
      B.FiniteP p ∧ Nondegenerate e.mul :=
  DM.exists_pair ⟨inferInstanceAs (DiscreteTopology (Mu K p)), Mu.divisible p,
    fun h => Mu.good p h⟩ _ (finite_constant ..)

variable {m : ℕ} {B : GMod (GS S)} (e : GMod.Pair (Constant (GS S) m) B d.down)
  (he : Nondegenerate e.mul)
include he

theorem partner_larger {S' : Finset (Place K)} (h : S ⊆ S')
    (d' : GS.Descends S' (roots K p)) :
    ∃ e' : GMod.Pair (Constant (GS S') m) (B.res (GS.restrict h)) d'.down,
      Nondegenerate e'.mul :=
  inflate_pair e he _ _ (GS.openQuotient S') d' (GS.restrict_pi h)

variable [NeZero p]

theorem partner_limit (v : Place K) (n : ℕ) (h : Limit n (roots v.Comp p)) :
    Limit n (B.res (GS.loc S v)) := by
  intro y hy
  apply (nondegenerate_pairLoc d e v he).right
  intro x
  rw [map_nsmul]
  refine h _ (fun g => ?_)
  rw [← (pairLoc d e v).comm, hy g]
  rfl

/-- The action on the partner module factors through an abelian quotient:
pairings with constants detect elements and roots have commuting action. -/
theorem partner_comm (g g' : GS S) (y) : B.ρ g (B.ρ g' y) = B.ρ g' (B.ρ g y) := by
  refine he.right.injective (AddMonoidHom.ext fun x => ?_)
  change e.mul x (B.ρ _ _) = e.mul x (B.ρ _ _)
  have h (g) (y) : e.mul x (B.ρ g y) = d.down.ρ g (e.mul x y) := e.comm _ _ _
  obtain ⟨σ, rfl⟩ := GS.surjective S g
  obtain ⟨τ, rfl⟩ := GS.surjective S g'
  rw [h, h, h, h, d.down_act, d.down_act, d.down_act, d.down_act]
  exact commute_roots ..

end

/-! ## Finitely many detecting places suffice
-/

section

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}

open Filter Topology

theorem finite_one [GlobalPT] {p : ℕ} [Fact p.Prime]
    (A : GMod (GS S)) (ha : A.FiniteP p) : Finite (A.H 1) := by
  -- Enlarge S arbitrarily here; H¹ only increases by inflation.
  have := ha.finite
  have := ha.discrete
  have h : ∀ᶠ g in 𝓝 (1 : AbsGal K), ∀ x, A.ρ (GS.pi S g) x = x := by
    have hc : Tendsto (GS.pi S) (𝓝 1) (𝓝 1) := by
      simpa using (GS.pi S).continuous.tendsto 1
    exact eventually_all.mpr fun x => hc.eventually (A.eventually_act x)
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  obtain ⟨T, ⟨t⟩, ht⟩ := ((GlobalPT.eventually_theory p N).and (eventually_ge_atTop S)).exists
  have hs : SplitModP p N (A.res (GS.restrict ht)) := by
    intro g hg x
    refine ⟨0, ?_⟩
    rw [smul_zero, restrict_fixed, sub_self]
    rw [GS.restrict_pi]
    exact hU (hN hg)
  have := (t.finite (ha.res _) hs).one
  exact Finite.of_injective _ (A.resH_injective_one _ (GS.surjective_restrict ht))

theorem restrict_iff {T} (h : S ⊆ T) (A : GMod (GS S))
    (v : Place K) (x : A.H 1) :
    (A.res (GS.restrict h)).resH (GS.loc T v) 1 (A.resH (GS.restrict h) 1 x) = 0 ↔
      A.resH (GS.loc S v) 1 x = 0 :=
  restrict_zero A _ _ _ (GS.restrict_loc h v) x

/-- Any class restricting to zero at S also restricts to zero at the
proposed set of places. -/
def Detect (P : Place K → Prop) (A : GMod (GS S)) : Prop :=
  ∀ x : A.H 1, (∀ v ∈ S, A.resH (GS.loc S v) 1 x = 0) →
    ∀ v, P v → A.resH (GS.loc S v) 1 x = 0

theorem exists_detect [GlobalPT] {p : ℕ} [Fact p.Prime]
    (P : Place K → Prop) (A : GMod (GS S)) (ha : A.FiniteP p) :
    ∃ T, ∃ h : S ⊆ T, (∀ v ∈ T, v ∈ S ∨ P v) ∧ Detect P (A.res (GS.restrict h)) := by
  classical
  have := finite_one A ha
  have := ha.discrete
  -- Choose a detecting place for each class which can be detected.
  let I := {x : A.H 1 // ∃ v, P v ∧ A.resH (GS.loc S v) 1 x ≠ 0}
  choose w hw hw' using fun i : I => i.property
  let T := S ∪ (Set.finite_range w).toFinset
  have h : S ⊆ T := Finset.subset_union_left
  refine ⟨T, h, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact .inl h1
    · obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).mp h2
      exact .inr (hw i)
  intro y hy v hv
  -- The class descends, being locally trivial at all added places.
  obtain ⟨x, rfl⟩ := GS.mem_range_restrict_one h A y (fun u hu _ => hy _ hu)
  apply (restrict_iff h A v x).mpr
  by_contra hn
  let i : I := ⟨x, v, hv, hn⟩
  have hi : w i ∈ T :=
    Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self _))
  exact hw' i ((restrict_iff h A (w i) x).mp (hy _ hi))

end

/-! ## Rigidity from split probes by a cocycle commutator argument
-/

section

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}
  {Q : Type} [Group Q] [TopologicalSpace Q] {π : AbsGal K →ₜ* Q}

@[expose] public section

def Split (π : AbsGal K →ₜ* Q) (v : Place K) : Prop :=
  ∀ g, π (v.loc.galMap g) = 1

/-- Frobenius input. -/
structure Probe (π : AbsGal K →ₜ* Q) : Prop where
  factor : ∀ᶠ S in Filter.atTop, ∃ ρ : GS S →ₜ* Q, ∀ g, ρ (GS.pi S g) = π g
  density : ∀ C : Set (AbsGal K), IsClosed C →
    (∀ v : FinPlace K, Split π v.toPlace → ∀ g h, g * v.loc.galMap h * g⁻¹ ∈ C) →
    ∀ g, π g = 1 → g ∈ C

end

theorem Probe.anchor (h : Probe π) : ∃ v : FinPlace K, Split π v.toPlace := by
  by_contra hn
  exact h.density ∅ isClosed_empty (fun v hv => False.elim (hn ⟨v, hv⟩)) 1 (map_one _)

section Cocycle
variable {G : Type} [Group G] [TopologicalSpace G] (B : GMod G)

/-- Pointwise coboundary. -/
def Good (z : G → B) (g : G) : Prop := ∃ x, z g = B.ρ g x - x

variable {B} {z : G → B}

theorem closed_good [Finite B] [DiscreteTopology B] (hc : Continuous z) :
    IsClosed {g | Good B z g} := by
  unfold Good
  rw [Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun x => isClosed_eq hc ?_
  exact (B.continuous_act_comp continuous_id continuous_const).sub continuous_const

theorem conjugate (hz : B.Z1 z) (g : G) {h} (hh : Good B z h) :
    Good B z (g * h * g⁻¹) := by
  obtain ⟨x, hx⟩ := hh
  let k := g * h * g⁻¹
  have hk : k * g = g * h := inv_mul_cancel_right _ _
  refine ⟨B.ρ g x - z g, ?_⟩
  change z k = B.ρ k _ - _
  rw [map_sub, ← B.act_mul, hk, B.act_mul]
  have eq := hz k g
  rw [hk, hz, hx, map_sub] at eq
  exact (eq_sub_iff_add_eq.mpr eq.symm).trans (by abel)

theorem transport (hz : B.Z1 z) {a b} (hab : Good B z (a⁻¹ * b))
    (he : ∀ x, B.ρ a x = B.ρ b x) : z b = z a := by
  obtain ⟨x, hx⟩ := hab
  have h := hz a (a⁻¹ * b)
  rwa [hx, map_sub, ← B.act_mul, mul_inv_cancel_left, he x, sub_self, add_zero] at h

theorem restriction {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (r : H →ₜ* G)
    (c : B.C 1) (hc : B.cx.d 1 c = 0) (hr : B.resH r 1 (B.cx.cls c) = 0)
    (g : H) : Good B (B.eval1 c) (r g) := by
  rw [GMod.resH, Cx.Hom.h_cls _ hc, GMod.cls1_eq_zero _ ((B.restrict r).cycle hc)] at hr
  obtain ⟨x, hx⟩ := hr
  exact ⟨x, (GMod.eval1_restrict r c g).symm.trans (hx g).symm⟩

end Cocycle

theorem rigid_of_detect (hp : Probe π) (w : S) (hw : Split π w.1)
    (B : GMod (GS S)) [Finite B] [DiscreteTopology B]
    (hd : Detect (Split π) B)
    (comm : ∀ g h x, B.ρ g (B.ρ h x) = B.ρ h (B.ρ g x)) :
    Rigid (GS.locs S) w B := by
  intro c hc lc cw
  let z := B.eval1 c
  have hz : B.Z1 z := (B.d1_zero _).mp hc
  -- Coboundary test on the kernel of π via split places.
  have ker : ∀ σ, π σ = 1 → Good B z (GS.pi S σ) := by
    let C := (GS.pi S) ⁻¹' {g | Good B z g}
    apply hp.density C
    · exact (closed_good (B.continuous_eval1 c)).preimage (GS.pi S).continuous
    · intro v hv σ τ
      change Good B z (GS.pi S _)
      rw [map_mul, map_mul, map_inv]
      apply conjugate hz
      exact restriction (GS.loc S v) c hc
        (hd _ (fun u hu => lc ⟨u, hu⟩) v.toPlace hv) τ
  intro g h
  let τ := w.val.loc.galMap h
  let j := GS.pi S τ
  have hj : z j = 0 := by
    rw [show z j = _ from (GMod.eval1_restrict ((GS.locs S).r w) c h).symm, cw, map_zero]
    rfl
  change B.ρ j (z g) = z g
  -- j acts like a central element here: commutators with j pass the
  -- pointwise coboundary test and act trivially.
  suffices eq : z (j * g) = z (g * j) by
    rwa [hz, hz, hj, map_zero, zero_add, add_zero] at eq
  refine transport hz ?_ (fun x => by rw [B.act_mul, B.act_mul, comm])
  obtain ⟨σ, rfl⟩ := GS.surjective S g
  have k : π τ = 1 := hw h
  simpa only [map_mul, map_inv] using ker ((σ * τ)⁻¹ * (τ * σ)) (by simp [k])

end

/-! ## Proof from the Frobenius input and finite Poitou–Tate
-/

section

open Filter

/-- Vanishing for a given field, assuming the PT and Frobenius inputs. -/
public theorem vanishes_of_probe [GlobalPT] {K : Type} [Field K] [NumberField K]
    (probes : ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
      (π : AbsGal K →ₜ* Q), Probe π) :
    Vanishes (AbsGal K) := by
  apply PrimeTest.vanishes
  intro p _ Q _ _ _ _ π a ha h1
  have hp := probes Q π
  obtain ⟨w, hw⟩ := hp.anchor
  let N : OpenNormalSubgroup (AbsGal K) := ⟨⊤, (inferInstance : (⊤ : Subgroup _).Normal)⟩
  -- First prepare S₀: arbitrary enlargements OK for factorization and PT.
  obtain ⟨S₀, h₀⟩ := eventually_atTop.mp
    (((GlobalPT.eventually_theory p N).and hp.factor).and
      (eventually_finset_mem_atTop w.toPlace))
  obtain ⟨⟨⟨t₀⟩, -⟩, hw₀⟩ := h₀ S₀ le_rfl
  have h : ∀ᶠ d : ℕ in atTop, ∀ v ∈ (S₀ : Set (Place K)), Limit (p ^ d) (roots v.Comp p) ∨
      (¬ IsUltrametricDist v.Comp ∧ Subsingleton (AbsGal v.Comp)) := by
    rw [eventually_all_finite S₀.finite_toSet]
    exact fun v _ => eventually_local v.Comp p
  obtain ⟨d, hd⟩ := h.exists
  have aw := (hd w.toPlace hw₀).resolve_right (fun h => h.1 inferInstance)

  -- At this level choose a partner, then add enough split places.
  obtain ⟨B, e, hb, he⟩ := partner_exists t₀.d (d + d + 1)
  obtain ⟨S, hS, hs, det⟩ := exists_detect (Split π) B hb
  obtain ⟨⟨⟨t⟩, ρ, hρ⟩, hwS⟩ := h₀ S hS
  obtain ⟨q, hq⟩ := partner_larger e he hS t.d
  have hb' := hb.res (GS.restrict hS)
  have := hb'.finite
  have := hb'.discrete
  suffices hy : Boundary (fun x y => raise p (d + d) (a (ρ x) (ρ y))) by
    obtain ⟨b, lc, eq⟩ := hy
    refine ⟨d + d, b ∘ GS.pi S, lc.comp_continuous (GS.pi S).continuous, ?_⟩
    intro x y
    simpa only [Function.comp_apply, hρ, map_mul] using eq (GS.pi S x) (GS.pi S y)
  refine test_at d ρ a ha h1 t q hb' hq ⟨_, hwS⟩
    (rigid_of_detect hp _ hw _ det (partner_comm q hq))
    (partner_limit q hq _ _ aw) ?_
  intro v
  rcases hs _ v.2 with hv | hv
  · rcases hd _ hv with h | ⟨_, sub⟩
    · exact .inl (partner_limit q hq _ _ h)
    · exact .inr (fun g => by rw [sub.allEq g 1, map_one, map_one])
  · exact .inr (fun g => (hρ _).trans (hv g))

end

end OAI.GroupTheory.Langlands.GC.Tate
