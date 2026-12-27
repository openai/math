module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Hecke

/-!
# Simultaneous projection to generalized eigensystems

Applied to the prime Hecke operators, but works for any family. We use
products of approximate spectral projectors. In order to get naturality
even for Hecke equivariance that only holds away from varying finite
exceptional sets, we take a limit as the support escapes to infinity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

namespace Projection

/-- A sequence of primes and exponents to form approximate projectors.
The actual power used will be the factorial. -/
abbrev Word := List (Nat.Primes × ℕ)

private def build (bad sample : Finset Nat.Primes) (n : ℕ) : Word :=
  (sample \ bad).toList.map fun q => (q,n)

private def base : Filter Word :=
  atTop.bind fun bad => atTop.bind fun sample => atTop.map (build bad sample)

private instance : base.NeBot := by
  refine ⟨fun h => ?_⟩
  have h' : ∀ᶠ _ in base, False := by simp [h]
  obtain ⟨_, hs⟩ := (eventually_bind.mp h').exists
  obtain ⟨_, hn⟩ := (eventually_bind.mp hs).exists
  exact hn.exists.choose_spec

/-- One ultrafilter for all the projections. -/
def ultra : Ultrafilter Word :=
  Ultrafilter.of base

lemma good {P : Nat.Primes → ℕ → Prop}
    (h : ∀ᶠ q in cofinite, ∀ᶠ n in atTop, P q n) :
    ∀ᶠ w in (ultra : Filter Word), ∀ a ∈ w, P a.1 a.2 := by
  have hs : {q | ¬ ∀ᶠ n in atTop, P q n}.Finite := h
  refine Ultrafilter.of_le base (eventually_bind.mpr ?_)
  filter_upwards [eventually_ge_atTop hs.toFinset] with bad hb
  refine eventually_bind.mpr (Eventually.of_forall fun sample => eventually_map.mpr ?_)
  have hp : ∀ᶠ n in atTop, ∀ q ∈ sample \ bad, P q n :=
    (Finset.eventually_all _).mpr fun q hq => not_not.mp fun hh =>
      (Finset.mem_sdiff.mp hq).2 (hb (hs.mem_toFinset.mpr hh))
  filter_upwards [hp] with n hn a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  exact hn q (Finset.mem_toList.mp hq)

lemma hit {P : Nat.Primes → Prop} (h : ∃ᶠ q in cofinite, P q) :
    ∀ᶠ w in (ultra : Filter Word), ∃ a ∈ w, P a.1 := by
  refine Ultrafilter.of_le base (eventually_bind.mpr (Eventually.of_forall fun bad =>
    eventually_bind.mpr ?_))
  have hb : ∀ᶠ q in cofinite, q ∉ bad := bad.finite_toSet.eventually_cofinite_notMem
  obtain ⟨q,hp,hq⟩ := (h.and_eventually hb).exists
  filter_upwards [eventually_ge_atTop ({q} : Finset Nat.Primes)] with sample hs
  exact eventually_map.mpr (Eventually.of_forall fun n => ⟨(q,n), by simp
    [build, hq, hs (Finset.mem_singleton_self q)], hp⟩)

end Projection

open Projection

variable {p : Nat.Primes} {V W : Type*} [AddCommGroup V] [AddCommGroup W]

namespace Projection

@[expose] def delta (t : Packet p) (T : Nat.Primes → AddMonoid.End V)
    (q : Nat.Primes) : AddMonoid.End V :=
  T q - t q • 1

lemma delta_apply (t : Packet p) (T : Nat.Primes → AddMonoid.End V)
    (q) (x) : delta t T q x = T q x - t q • x := rfl

/-- Sequential projector. -/
@[expose] def op (t : Packet p) (T : Nat.Primes → AddMonoid.End V)
    (w : Word) : AddMonoid.End V :=
  (w.map (fun a => 1 - delta t T a.1 ^ a.2.factorial)).prod

lemma op_nil (t : Packet p) (T : Nat.Primes → AddMonoid.End V) :
    op t T [] = 1 := rfl

lemma op_cons (t : Packet p) (T : Nat.Primes → AddMonoid.End V) (a) (w) (x) :
    op t T (a :: w) x = op t T w x - (delta t T a.1 ^ a.2.factorial) (op t T w x) := by
  rw [op, List.map_cons, List.prod_cons]
  rfl

end Projection

/-- y is the projection of x. -/
@[expose] def Projects (t : Packet p) (T : Nat.Primes → AddMonoid.End V)
    (x y : V) : Prop :=
  ∀ᶠ w in (ultra : Filter Word), op t T w x = y

/-- Localized for an arbitrary operator family (`Localized` in the
special case of Hecke operators). -/
@[expose] def Located (t : Packet p) (T : Nat.Primes → AddMonoid.End V) (x : V) : Prop :=
  ∀ᶠ q in cofinite, ∃ n : ℕ, (delta t T q ^ n) x = 0

lemma located_hecke [DistribMulAction G V] (t : Packet p) (x : V) :
    Located t hecke x ↔ Localized t x := Iff.rfl

variable {t : Packet p} {T : Nat.Primes → AddMonoid.End V}
    {U : Nat.Primes → AddMonoid.End W} {x y : V}

lemma Located.projects (hx : Located t T x) : Projects t T x x := by
  have hg : ∀ᶠ q in cofinite, ∀ᶠ n : ℕ in atTop,
      (delta t T q ^ n.factorial) x = 0 := by
    filter_upwards [hx] with q hq
    obtain ⟨m, hm⟩ := hq
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hn.trans (Nat.self_le_factorial n))
    rw [hk, add_comm, pow_add, end_mul_apply, hm, map_zero]
  filter_upwards [good hg] with w hw
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.forall_mem_cons] at hw
    rw [op_cons, ih hw.2, hw.1, sub_zero]

lemma Localized.projects [DistribMulAction G V] (hx : Localized t x) :
    Projects t hecke x x :=
  Located.projects hx

namespace Projects

lemma unique (h : Projects t T x y) {z} (h' : Projects t T x z) : y = z := by
  obtain ⟨_,hy,hz⟩ := (Eventually.and h h').exists
  exact hy.symm.trans hz

@[simp] lemma zero : Projects t T 0 0 := Eventually.of_forall fun _ => map_zero _

lemma add (h : Projects t T x y) {x' y'} (h' : Projects t T x' y') :
    Projects t T (x+x') (y+y') := by
  filter_upwards [h, h'] with w hw hw'
  rw [map_add, hw, hw']

lemma neg (h : Projects t T x y) : Projects t T (-x) (-y) := by
  filter_upwards [h] with w hw
  rw [map_neg, hw]

lemma sub (h : Projects t T x y) {x' y'} (h' : Projects t T x' y') :
    Projects t T (x-x') (y-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

end Projects

/-! ## Naturality with respect to stable relations -/

lemma Projection.op_rel (t : Packet p) {R : V → W → Prop}
    (hs : ∀ {a b c d}, R a c → R b d → R (a-b) (c-d))
    (h : ∀ᶠ q in cofinite, ∀ a b, R a b → R (T q a) (U q b))
    {x z} (hx : R x z) :
    ∀ᶠ w in (ultra : Filter Word), R (op t T w x) (op t U w z) := by
  have h0 : R 0 0 := by simpa using hs hx hx
  let M : AddSubgroup (V × W) := {
    carrier := {p | R p.1 p.2}
    zero_mem' := h0
    neg_mem' := fun {p} hp => show R _ _ by simpa using hs h0 hp
    add_mem' := fun {p r} hp hr => show R _ _ by simpa using hs hp (hs h0 hr)
  }
  have hg : ∀ᶠ q in cofinite, ∀ᶠ n : ℕ in atTop, ∀ a b, R a b →
      R ((delta t T q ^ n.factorial) a) ((delta t U q ^ n.factorial) b) := by
    filter_upwards [h] with q hq
    refine Eventually.of_forall fun n a b hab => ?_
    generalize n.factorial = m
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ', pow_succ', end_mul_apply, end_mul_apply, delta_apply, delta_apply]
      exact hs (hq _ _ ih) (M.zsmul_mem (show (_,_) ∈ M from ih) (t q))
  filter_upwards [good hg] with w hw
  induction w with
  | nil => exact hx
  | cons a w ih =>
    simp only [List.forall_mem_cons] at hw
    rw [op_cons, op_cons]
    exact hs (ih hw.2) (hw.1 _ _ (ih hw.2))

lemma Projection.op_preserve (t : Packet p) {P : V → Prop}
    (hs : ∀ {a b}, P a → P b → P (a-b))
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (T q a))
    (hx : P x) :
    ∀ᶠ w in (ultra : Filter Word), P (op t T w x) :=
  op_rel (U := T) (z := x) (R := fun a _ => P a) t
    (fun ha hb => hs ha hb) (h.mono fun _ hq a _ => hq a) hx

namespace Projects

lemma rel (hp : Projects t T x y) {z z'} (hp' : Projects t U z z')
    {R : V → W → Prop}
    (hs : ∀ {a b c d}, R a c → R b d → R (a-b) (c-d))
    (h : ∀ᶠ q in cofinite, ∀ a b, R a b → R (T q a) (U q b))
    (hx : R x z) : R y z' := by
  obtain ⟨_, he, rfl, rfl⟩ :=
    ((op_rel t hs h hx).and (Eventually.and hp hp')).exists
  exact he

lemma preserve (hp : Projects t T x y) {P : V → Prop}
    (hs : ∀ {a b}, P a → P b → P (a-b))
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (T q a))
    (hx : P x) : P y := by
  obtain ⟨_, he, rfl⟩ := ((op_preserve t hs h hx).and hp).exists
  exact he

end Projects

lemma Projection.op_map_on (t : Packet p) (f : V → W) {P : V → Prop}
    (hs : ∀ {a b}, P a → P b → P (a-b))
    (hf : ∀ {a b}, P a → P b → f (a-b) = f a - f b)
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (T q a) ∧ f (T q a) = U q (f a))
    (hx : P x) :
    ∀ᶠ w in (ultra : Filter Word), f (op t T w x) = op t U w (f x) := by
  let R (a : V) (b : W) := P a ∧ f a = b
  suffices ∀ᶠ w in (ultra : Filter Word), R (op t T w x) (op t U w (f x)) from
    this.mono fun _ => And.right
  refine op_rel t ?_ ?_ ⟨hx, rfl⟩
  · rintro _ _ _ _ ⟨ha,rfl⟩ ⟨hb,rfl⟩
    exact ⟨hs ha hb, hf ha hb⟩
  · filter_upwards [h] with q hq
    rintro _ _ ⟨ha,rfl⟩
    exact hq _ ha

lemma Projects.map_on (hp : Projects t T x y) (f : V → W) {P : V → Prop}
    (hs : ∀ {a b}, P a → P b → P (a-b))
    (hf : ∀ {a b}, P a → P b → f (a-b) = f a - f b)
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (T q a) ∧ f (T q a) = U q (f a))
    (hx : P x) :
    Projects t U (f x) (f y) := by
  filter_upwards [hp, op_map_on t f hs hf h hx] with w hw he
  rw [← he, hw]

section
variable {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]

lemma Projection.op_map (t : Packet p) (f : F)
    (h : ∀ᶠ q in cofinite, ∀ a, f (T q a) = U q (f a)) (x : V) :
    ∀ᶠ w in (ultra : Filter Word), f (op t T w x) = op t U w (f x) :=
  op_map_on t f (P := fun _ => True) (by simp) (by simp)
    (h.mono fun _ hq a _ => ⟨trivial, hq a⟩) trivial

lemma Projects.map (hp : Projects t T x y) (f : F)
    (h : ∀ᶠ q in cofinite, ∀ a, f (T q a) = U q (f a)) :
    Projects t U (f x) (f y) :=
  hp.map_on f (P := fun _ => True) (by simp) (by simp)
    (h.mono fun _ hq a _ => ⟨trivial, hq a⟩) trivial

lemma projects_map_iff (f : F) (hf : Function.Injective f)
    (h : ∀ᶠ q in cofinite, ∀ a, f (T q a) = U q (f a)) :
    Projects t U (f x) (f y) ↔ Projects t T x y := by
  refine ⟨fun hp => ?_, fun hp => hp.map f h⟩
  filter_upwards [hp, op_map t f h x] with w hw he
  exact hf (he.trans hw)

end

lemma Projects.pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    {D : ∀ i, Nat.Primes → AddMonoid.End (A i)}
    {a b : ∀ i, A i} (h : ∀ i, Projects t (D i) (a i) (b i)) :
    Projects t (fun q => AddMonoidHom.piMap (fun i => D i q)) a b := by
  simp only [Projects, funext_iff, eventually_all]
  intro i
  filter_upwards [op_map (T := fun q => AddMonoidHom.piMap (fun i => D i q)) (U := D i)
    t (Pi.evalAddMonoidHom A i) (Eventually.of_forall fun _ _ => rfl) a, h i] with w he hw
  exact he.trans hw

/-! ## Existence on finite pieces -/

lemma exists_projects_of_finite (t : Packet p) {P : V → Prop}
    (hfin : Set.Finite {z | P z}) (hs : ∀ {a b}, P a → P b → P (a-b))
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (T q a)) (hx : P x) :
    ∃ y, Projects t T x y := by
  have : Finite {z // P z} := hfin.to_subtype
  have hh : ∃ᶠ w in (ultra : Filter Word), ∃ y : {z // P z}, op t T w x = y :=
    ((op_preserve t hs h hx).mono (fun _ hy => ⟨⟨_,hy⟩,rfl⟩)).frequently
  obtain ⟨y,hy⟩ := frequently_exists.mp hh
  exact ⟨y, Ultrafilter.frequently_iff_eventually.mp hy⟩

private lemma idempotent_at (f : AddMonoid.End V) {S : Set V}
    (hfin : S.Finite) (h : ∀ x ∈ S, f x ∈ S) (hx : x ∈ S) :
    ∀ᶠ n : ℕ in atTop, (f ^ n.factorial) ((f ^ n.factorial) x) = (f ^ n.factorial) x := by
  have := hfin.to_subtype
  have hs (i : ℕ) : (f^i) x ∈ S := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ', end_mul_apply]; exact h _ ih
  obtain ⟨i,j,hne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨_, hs i⟩ : S))
  have he : ∃ i j : ℕ, i < j ∧ (f^j) x = (f^i) x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_,_,h, congrArg Subtype.val e.symm⟩
    · exact ⟨_,_,h, congrArg Subtype.val e⟩
  obtain ⟨a,b,hab,he⟩ := he
  filter_upwards [eventually_ge_atTop b] with n hn
  have hm := hab.le.trans (hn.trans (Nat.self_le_factorial n))
  have hp : (f^(b-a)) ((f ^ n.factorial) x) = (f ^ n.factorial) x := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, ← end_mul_apply, ← pow_add, show b-a+(a+k)=k+b by omega,
        add_comm a k, pow_add, pow_add, end_mul_apply, end_mul_apply, he]
  have hk (k : ℕ) : (f^((b-a)*k)) ((f ^ n.factorial) x) = (f ^ n.factorial) x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, end_mul_apply, hp, ih]
  obtain ⟨k,hd⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) ((Nat.sub_le _ _).trans hn)
  simpa only [← hd] using hk k

private lemma kill_at {q : Nat.Primes} {n : ℕ} (w : Word) (hw : (q,n) ∈ w)
    (hc : ∀ r, Commute (delta t T q) (delta t T r))
    (hid : (delta t T q ^ n.factorial) ((delta t T q ^ n.factorial) x) =
      (delta t T q ^ n.factorial) x) :
    (delta t T q ^ n.factorial) (op t T w x) = 0 := by
  let d := delta t T q ^ n.factorial
  have h₁ (v : Word) : Commute d (op t T v) := by
    induction v with
    | nil => rw [op_nil]; exact Commute.one_right _
    | cons a v ih =>
      rw [op, List.map_cons, List.prod_cons]
      exact ((Commute.one_right d).sub_right
        (((hc _).pow_left _).pow_right _)).mul_right ih
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hw
  have he : d * op t T (u ++ (q,n) :: v) =
      op t T u * op t T v * (d * (1-d)) := by
    have h₂ : Commute (d * (1-d)) (op t T v) :=
      (h₁ v).mul_left ((Commute.one_left _).sub_left (h₁ v))
    rw [op, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    change d * (op t T u * ((1-d) * op t T v)) = _
    rw [← mul_assoc, (h₁ u).eq, mul_assoc, ← mul_assoc d, h₂.eq, mul_assoc]
  rw [← end_mul_apply, he, end_mul_apply, end_mul_apply]
  change (op t T u * op t T v) (d (x - d x)) = 0
  change d (d x) = d x at hid
  rw [map_sub, hid, sub_self, map_zero]

lemma Projection.delta_commute (t : Packet p) {q r} (hc : Commute (T q) (T r)) :
    Commute (delta t T q) (delta t T r) := by
  simp only [delta, zsmul_eq_mul, mul_one]
  exact (hc.sub_left (Commute.intCast_left ..)).sub_right (Commute.intCast_right ..)

lemma Projects.located (hp : Projects t T x y) {P : V → Prop}
    (hfin : Set.Finite {z | P z}) (hs : ∀ {a b}, P a → P b → P (a-b))
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (T q a)) (hx : P x)
    (hc : ∀ q r, Commute (T q) (T r)) :
    Located t T y := by
  have h0 : P 0 := by simpa using hs hx hx
  let S : AddSubgroup V := {
    carrier := {z | P z}
    zero_mem' := h0
    add_mem' := fun ha hb => by simpa using hs ha (hs h0 hb)
    neg_mem' := fun ha => by simpa using hs h0 ha
  }
  have hg : ∀ᶠ q in cofinite, ∀ᶠ n : ℕ in atTop,
      (delta t T q ^ n.factorial) ((delta t T q ^ n.factorial) x) =
        (delta t T q ^ n.factorial) x := by
    filter_upwards [h] with q hq
    exact idempotent_at _ hfin (fun z hz => hs (hq z hz) (S.zsmul_mem hz _)) hx
  by_contra hbad
  have hf := not_eventually.mp hbad
  obtain ⟨w,rfl,hw,⟨q,n⟩,hq,he⟩ := (Eventually.and hp ((good hg).and (hit hf))).exists
  exact he ⟨_, kill_at w hq (fun r => delta_commute _ (hc q r)) (hw (q,n) hq)⟩

section
variable {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]

lemma Projection.map_delta_pow (t : Packet p) (f : F) {q}
    (h : ∀ a, f (T q a) = U q (f a)) (n : ℕ) (x : V) :
    f ((delta t T q ^ n) x) = (delta t U q ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', end_mul_apply, delta_apply, map_sub, map_zsmul, h, ih]

lemma Located.map (hx : Located t T x) (f : F)
    (h : ∀ᶠ q in cofinite, ∀ a, f (T q a) = U q (f a)) : Located t U (f x) := by
  filter_upwards [hx,h] with q hxq hq
  obtain ⟨n,hn⟩ := hxq
  exact ⟨n, by rw [← map_delta_pow _ _ hq, hn, map_zero]⟩

lemma located_map_iff (f : F) (hf : Function.Injective f)
    (h : ∀ᶠ q in cofinite, ∀ a, f (T q a) = U q (f a)) :
    Located t U (f x) ↔ Located t T x := by
  refine ⟨fun hx => ?_, fun hx => hx.map f h⟩
  filter_upwards [hx,h] with q hxq hq
  obtain ⟨n,hn⟩ := hxq
  exact ⟨n, hf (by rw [map_delta_pow _ _ hq, hn, map_zero])⟩

end

/-- Scalar target, e.g. ZMod. -/
lemma located_scalar (t : Packet p) {R : Type*} [CommRing R]
    (a : Nat.Primes → R)
    (h : ∀ᶠ q in cofinite, IsNilpotent (a q - (t q : R))) (z : R) :
    Located t (fun q => AddMonoidHom.mulLeft (a q)) z := by
  let T (q) := AddMonoidHom.mulLeft (a q)
  filter_upwards [h] with q hq
  have e (n : ℕ) : (delta t T q ^ n) z = (a q - (t q : R))^n * z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', end_mul_apply, ih, delta_apply, pow_succ', mul_assoc, sub_mul,
        zsmul_eq_mul]
      rfl
  obtain ⟨n,hn⟩ := hq
  exact ⟨n, (e n).trans (by rw [hn, zero_mul])⟩

lemma Projects.smul {R : Type*} [DistribSMul R V] (hp : Projects t T x y)
    (c : R) (h : ∀ᶠ q in cofinite, ∀ z, T q (c • z) = c • T q z) :
    Projects t T (c • x) (c • y) :=
  hp.map (show V →+ V from ⟨⟨(c • ·), smul_zero _⟩, smul_add _⟩)
    (h.mono fun _ hq z => (hq z).symm)

lemma exists_linear_projects {R : Type*} [Semiring R] [Module R V]
    (hex : ∀ x, ∃ y, Projects t T x y)
    (h : ∀ᶠ q in cofinite, ∀ (c : R) z, T q (c • z) = c • T q z) :
    ∃ f : V →ₗ[R] V, ∀ x, Projects t T x (f x) := by
  choose f hf using hex
  exact ⟨⟨⟨f, fun x y => (hf _).unique ((hf x).add (hf y))⟩,
    fun c x => (hf _).unique ((hf x).smul c (h.mono fun _ hq => hq c))⟩, hf⟩

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
