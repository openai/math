module
public import OAI.NumberTheory.BSD.AG.QC.Open
public import OAI.NumberTheory.BSD.AG.Space.Prime
public import Mathlib.RingTheory.Localization.BaseChange
public import OAI.NumberTheory.BSD.AG.Space.QCS

/-!
# Global sections of a sheaf presented on an affine

If `l` gives a chart on an affine, then it is a bijection, and
therefore pulling back between affines gives base change on sections.
In particular, on principal opens we have denominator clearing.

At this stage we assume a chart on the whole affine, as opposed to
only local charts. Then use this for clearing on QCS.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open Filter Topology
variable {X Y : Space}

namespace BC

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
variable {f : M →ₛₗ[algebraMap R S] N}

/-- Localization criterion in semilinear form. -/
theorem localization_iff (P : Submonoid R) [IsLocalization P S] :
    BC f ↔
    (∀ y, ∃ a ∈ P, ∃ x, algebraMap R S a • y = f x) ∧
    (∀ x x', f x = f x' → ∃ a ∈ P, a • x = a • x') := by
  let := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  rw [iff_isBaseChange, ← isLocalizedModule_iff_isBaseChange P]
  constructor
  · intro h
    constructor
    · intro y
      obtain ⟨⟨x, a⟩, e⟩ := IsLocalizedModule.surj P (linearize f) y
      exact ⟨a, a.property, x, e⟩
    · intro x x' e
      obtain ⟨a, h⟩ := IsLocalizedModule.exists_of_eq (S := P) (f := linearize f) e
      exact ⟨a, a.property, h⟩
  · rintro ⟨h, k⟩
    constructor
    · intro a
      exact (IsLocalization.map_units S a).map (Algebra.lsmul R R N)
    · intro y
      obtain ⟨a, ha, x, e⟩ := h y
      exact ⟨(x, ⟨a, ha⟩), e⟩
    · intro x y e
      obtain ⟨a, ha, h⟩ := k _ _ e
      exact ⟨⟨a, ha⟩, h⟩

theorem away_iff (a : R) [IsLocalization.Away a S] :
    BC f ↔
    (∀ y, ∃ (n : ℕ) (x : M), algebraMap R S (a^n) • y = f x) ∧
    (∀ x x', f x = f x' → ∃ n : ℕ, a^n • x = a^n • x') := by
  rw [localization_iff (Submonoid.powers a)]
  simp [Submonoid.mem_powers_iff]

end BC

namespace Affine

variable [Affine X] {V : Type*} [AddCommMonoid V] [Module (O X) V]

theorem mem_of_cover (N : Submodule (O X) V) (v : V)
    (h : ∀ x, ∃ b : O X, x ∈ basicOpen b ∧ b • v ∈ N) : v ∈ N := by
  exact N.mem_of_span_top_of_smul_mem {b | b • v ∈ N}
    (span_top fun x => (h x).imp fun _ => And.symm) v (fun r => r.property)

theorem pow_mem_of_cover (N : Submodule (O X) V) (a : O X) (v : V)
    (h : ∀ x ∈ basicOpen a, ∃ b : O X, x ∈ basicOpen b ∧ b • v ∈ N) :
    ∃ n : ℕ, a^n • v ∈ N := by
  change a ∈ Ideal.radical (N.comap (LinearMap.toSpanSingleton _ _ v))
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro I ⟨hi, _⟩
  obtain ⟨x, rfl⟩ := exists_prime I

  by_contra hn
  obtain ⟨b, hb, h⟩ := h x (Germ.notMem_prime.mp hn)
  exact Germ.notMem_prime.mpr hb (hi h)

end Affine

namespace Sh

variable {M : Sh X}

theorem cancel_basic {x : Point X} {a : O X} (ha : x ∈ basicOpen a) {s t : M.stalk x} :
    a • s = a • t ↔ s = t :=
  ((Germ.algebraMap_unit _ _).mpr (Germ.notMem_prime.mpr ha)).smul_left_cancel

theorem basic_pow {x : Point X} {a : O X} (ha : x ∈ basicOpen a) (n : ℕ) :
    x ∈ basicOpen (a^n) := by
  rw [← Germ.notMem_prime]
  exact (Germ.prime x).primeCompl.pow_mem (Germ.notMem_prime.mpr ha) _

variable [Affine X]

namespace IsChart

variable {V : Type*} [AddCommGroup V] [Module (O X) V] {l : V →ₗ[O X] M.Γ}

theorem clear (hl : IsChart l) (x) (t : M.stalk x) :
    ∃ b : O X, x ∈ basicOpen b ∧ ∃ v, b • t = (l v).val x := by
  obtain ⟨b, hb, h⟩ := ((BC.localization_iff (Germ.prime x).primeCompl).mp (hl.bc x)).1 t
  exact ⟨b, Germ.notMem_prime.mp hb, h⟩

theorem eq_zero (hl : IsChart l) (x) (v)
    (h : (l v).val x = 0) : ∃ b : O X, x ∈ basicOpen b ∧ b • v = 0 := by
  obtain ⟨b, hb, e⟩ := ((BC.localization_iff (Germ.prime x).primeCompl).mp (hl.bc x)).2
    v 0 (by rw [map_zero]; exact h)
  exact ⟨b, Germ.notMem_prime.mp hb, e.trans (smul_zero _)⟩

theorem injective (hl : IsChart l) : Function.Injective l :=
  (injective_iff_map_eq_zero l).mpr fun v hv =>
    Affine.mem_of_cover ⊥ v fun x => hl.eq_zero x v (by rw [hv]; rfl)

/-- If a section is zero where a is a unit, locally a power of a
kills it. Compare with a chart section v after multiplying through by
a local unit b; then on D(ac) for some local unit c the section v is
itself zero and so v is killed by some power of ac. -/
private theorem kill_at (hl : IsChart l) (a : O X) (s : M.Γ)
    (h : ∀ x ∈ basicOpen a, s.val x = 0) (x) :
    ∃ n : ℕ, a^n • s.val x = 0 := by
  obtain ⟨b, hb, v, e⟩ := hl.clear x (s.val x)
  obtain ⟨c, hc, hc'⟩ := Affine.mem_nhds_iff.mp
    (((s.property x).smulO b).determines ((l v).property x) e)
  have hv : ∃ n : ℕ, (a*c)^n • v = 0 := by
    refine Affine.pow_mem_of_cover ⊥ _ v ?_
    rw [basicOpen_mul]
    intro y hy
    apply hl.eq_zero y v
    have : b • s.val y = (l v).val y := hc' hy.2
    rw [← this, h y hy.1, smul_zero]
  obtain ⟨n, hn⟩ := hv

  refine ⟨n, (cancel_basic hb).mp ((cancel_basic (basic_pow hc n)).mp ?_)⟩
  rw [smul_zero, smul_zero, smul_comm b, e, ← mul_smul, mul_comm, ← mul_pow]
  change (((a*c)^n) • l v).val x = 0
  rw [← l.map_smul, hn, map_zero]
  rfl

theorem kill (hl : IsChart l) (a : O X) (s : M.Γ)
    (h : ∀ x ∈ basicOpen a, s.val x = 0) :
    ∃ n : ℕ, a^n • s = 0 := by
  let U (n : ℕ) := {x | a^n • s.val x = 0}
  have mono : Monotone U := by
    intro n m he x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    change a^(n+k) • _ = _
    change _ • _ = (0 : M.stalk x) at hx
    rw [add_comm, pow_add, mul_smul, hx, smul_zero]
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U
    (fun n => isOpen_iff_mem_nhds.mpr fun x hx =>
      ((s.property x).smulO (a^n)).determines M.zero hx)
    (fun x _ => Set.mem_iUnion.mpr (hl.kill_at a s h x)) mono.directed_le
  exact ⟨n, Γ.ext fun x => hn (Set.mem_univ x)⟩

theorem surjective (hl : IsChart l) : Function.Surjective l := by
  intro s
  refine Affine.mem_of_cover (LinearMap.range l) s ?_
  intro x
  obtain ⟨b, hb, v, e⟩ := hl.clear x (s.val x)
  obtain ⟨c, hc, hc'⟩ := Affine.mem_nhds_iff.mp
    (((s.property x).smulO b).determines ((l v).property x) e)
  obtain ⟨n, hn⟩ := hl.kill c (b • s - l v)
    (fun _ hy => sub_eq_zero.mpr (hc' hy))
  refine ⟨c^n * b, by rw [basicOpen_mul]; exact ⟨basic_pow hc n, hb⟩, c^n • v, ?_⟩
  rw [mul_smul, map_smul]
  rw [smul_sub, sub_eq_zero] at hn
  exact hn.symm

theorem bijective (hl : IsChart l) : Function.Bijective l :=
  ⟨hl.injective, hl.surjective⟩

theorem id (hl : IsChart l) :
    IsChart (LinearMap.id : M.Γ →ₗ[O X] M.Γ) :=
  isChart_iff.mpr fun x =>
    (((BC.linear_iff l).mpr hl.bijective).comp_iff _).mp (hl.bc x)

theorem charted (hl : IsChart l) : M.Charted :=
  ⟨_, _, _, _, hl.id⟩

end IsChart

theorem Charted.id (h : M.Charted) :
    IsChart (LinearMap.id : M.Γ →ₗ[O X] M.Γ) := by
  obtain ⟨_, _, _, _, hl⟩ := h
  exact hl.id

theorem isChart_iff_bijective (h : M.Charted) {V : Type*}
    [AddCommGroup V] [Module (O X) V] (l : V →ₗ[O X] M.Γ) :
    IsChart l ↔ Function.Bijective l :=
  ⟨IsChart.bijective, fun hl => isChart_iff.mpr fun x =>
    (h.id.bc x).comp ((BC.linear_iff l).mpr hl)⟩

/-- An intrinsic pull between affines gives base change on global sections. -/
theorem Charted.bc [Affine Y] {N : Sh Y} {f : Hom Y X}
    {φ : Map f M N} (h : M.Charted) (hφ : φ.IsPull) :
    BC φ.Γ := by
  have hv := BC.bc_tensor M.Γ f.reg
  obtain ⟨k, ek, -⟩ := hv.lift_unique φ.Γ
  have hk : IsChart k := (h.id.change_iff φ hv fun s => (ek s).symm).mp hφ
  exact (hv.comp_iff_of k φ.Γ (fun _ => rfl) ek).mpr ((BC.linear_iff k).mpr hk.bijective)

/-- Clearing denominators on a principal open. -/
theorem Charted.clear (h : M.Charted) (a : O X) (s : M.Raw)
    (hs : ∀ x ∈ basicOpen a, M.RegAt x s) :
    ∀ᶠ n : ℕ in atTop, ∃ t : M.Γ, ∀ x ∈ basicOpen a, a^n • s x = t.val x := by
  obtain ⟨n, t, ht⟩ := ((BC.away_iff a).mp (h.bc (M.isPull _))).1 (M.onOpen (basicOpen a) s hs)
  have h' (x) (hx : x ∈ basicOpen a) : a^n • s x = t.val x := by
    let y : Point (basicOpen a).space := ⟨x.R, x.x, hx⟩
    apply (M.toRestrict_bijective _).1 y
    rw [Map.map_smulO]
    exact congrArg (fun z => z.val y) ht
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨a^k • t, fun x hx => by rw [add_comm, pow_add, mul_smul, h' x hx]; rfl⟩

theorem Charted.kill (h : M.Charted) (a : O X) (s t : M.Γ)
    (e : ∀ x ∈ basicOpen a, s.val x = t.val x) :
    ∀ᶠ n : ℕ in atTop, a^n • s = a^n • t := by
  obtain ⟨n, hn⟩ := h.id.kill a (s - t) (fun x hx => sub_eq_zero.mpr (e x hx))
  rw [smul_sub, sub_eq_zero] at hn
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, mul_smul, mul_smul, hn]

end Sh
end OAI.NumberTheory.BSD.AG

/-!
## Clearing denominators

A flexible form of clearing denominators on QCS spaces. We consider
a ladder of sheaves and transition maps, locally given by copies of
a single sheaf with transition multiplication by a scalar, on
patches. A section over the invertibility locus extends globally
after climbing high enough, and global extensions eventually agree.

This includes ordinary clearing for a QC sheaf and a scalar, and will
also apply to twisting by line bundles.
-/

namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology

variable {X : Space} {M : Sh X}

/-- A countable system of sheaves, with a separate starting sheaf.
No relations required a priori. -/
structure Ladder (M : Sh X) where
  layer : ℕ → Sh X
  start : ∀ n, Arrow M (layer n)
  jump : ∀ n k, Arrow (layer n) (layer (n + k))

namespace Ladder

/-- A model on an open V identifying all the sheaves with the
same charted sheaf and the maps with multiplication by the scalar. -/
structure Patch (L : Ladder M) (U V : Open X) where
  a : O V.space
  locus : ∀ y, y ∈ basicOpen a ↔ V.incl.point y ∈ U
  N : Sh V.space
  charted : N.Charted
  p : Map V.incl M N
  q : ∀ n, Map V.incl (L.layer n) N
  hp : p.IsPull
  hq : ∀ n, (q n).IsPull
  init : ∀ n y v, (q n).app y ((L.start n).app _ v) = a^n • p.app y v
  step : ∀ n k y v, (q (n+k)).app y ((L.jump n k).app _ v) = a^k • (q n).app y v

def Regular (L : Ladder M) (U : Open X) : Prop :=
  ∀ x, ∃ V : Open X, x ∈ V ∧ Nonempty (L.Patch U V)

variable {L : Ladder M} {U V : Open X}

namespace Patch

def restrict (P : L.Patch U V) {W : Open X} (h : W ≤ V) : L.Patch U W where
  a := (Open.map h).reg P.a
  locus y := P.locus ((Open.map h).point y)
  N := P.N.pull (Open.map h)
  charted := P.charted.pull (P.N.isPull _)
  p := (P.N.toPull (Open.map h)).comp P.p
  q n := (P.N.toPull (Open.map h)).comp (P.q n)
  hp := (P.N.isPull _).comp P.hp
  hq n := (P.N.isPull _).comp (P.hq n)
  init n y v := by erw [Map.comp_app, P.init, Map.map_smulO, map_pow]; rfl
  step n k y v := by erw [Map.comp_app, P.step, Map.map_smulO, map_pow]; rfl

theorem comp (P : L.Patch U V) (n k) (x) (hx : x ∈ V) (v) :
    (L.jump n k).app x ((L.start n).app x v) = (L.start (n + k)).app x v := by
  let y : Point V.space := ⟨x.R, x.x, hx⟩
  apply ((P.hq _).bijective V.isOpenImmersion_incl).1 y
  erw [P.step, P.init, P.init, pow_add, ← mul_smul, mul_comm]

variable [Affine V.space]

theorem clear (P : L.Patch U V) (s : M.Raw) (hs : ∀ x ∈ U, M.RegAt x s) :
    ∀ᶠ n in atTop, ∃ t : (L.layer n).Raw,
      (∀ x ∈ V, (L.layer n).RegAt x t) ∧
      (∀ x ∈ V, x ∈ U → (L.start n).act s x = t x) := by
  filter_upwards [P.charted.clear P.a (P.p.act s)
    (fun y hy => P.p.reg_act (hs _ ((P.locus y).mp hy)))] with n hn
  obtain ⟨w, hw⟩ := hn
  obtain ⟨t, ht⟩ := (P.hq n).act_surjective V.isOpenImmersion_incl w.val
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    exact ((P.hq n).reg_iff V.isOpenImmersion_incl ⟨x.R, x.x, hx⟩ t).mp
      (by rw [ht]; exact w.property _)
  · intro x hx hxU
    let y : Point V.space := ⟨x.R, x.x, hx⟩
    apply ((P.hq n).bijective V.isOpenImmersion_incl).1 y
    exact (P.init n y _).trans ((hw y ((P.locus y).mpr hxU)).trans (congrFun ht y).symm)

theorem equalize (P : L.Patch U V) (n) (s t : (L.layer n).Raw)
    (hs : ∀ x ∈ V, (L.layer n).RegAt x s)
    (ht : ∀ x ∈ V, (L.layer n).RegAt x t)
    (e : ∀ x ∈ V, x ∈ U → s x = t x) :
    ∀ᶠ k in atTop, ∀ x ∈ V, (L.jump n k).act s x = (L.jump n k).act t x := by
  let s' : P.N.Γ := ⟨(P.q n).act s, fun y => (P.q n).reg_act (hs _ y.x.property)⟩
  let t' : P.N.Γ := ⟨(P.q n).act t, fun y => (P.q n).reg_act (ht _ y.x.property)⟩
  filter_upwards [P.charted.kill P.a s' t' (fun y hy => congrArg ((P.q n).app y)
    (e _ y.x.property ((P.locus y).mp hy)))] with k hk x hx
  let y : Point V.space := ⟨x.R, x.x, hx⟩
  apply ((P.hq _).bijective V.isOpenImmersion_incl).1 y
  exact (P.step n k y _).trans
    ((congrArg (fun z => z.val y) hk).trans (P.step n k y _).symm)

end Patch

namespace Regular
variable [QCS X]

theorem cover (h : L.Regular U) :
    ∃ (ι : Type 1) (_ : Finite ι) (V : ι → Open X),
      (∀ i, Affine (V i).space) ∧
      Nonempty (∀ i, L.Patch U (V i)) ∧
      ∀ x, ∃ i, x ∈ V i := by
  have H (x) : ∃ V : Open X, x ∈ V ∧ Affine V.space ∧ Nonempty (L.Patch U V) := by
    obtain ⟨W, hx, ⟨P⟩⟩ := h x
    obtain ⟨V, hx, hV, ha⟩ := QCS.affine_basis (W.isOpen.mem_nhds hx)
    exact ⟨V, hx, ha, ⟨P.restrict hV⟩⟩
  choose V hx ha hP using H
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set (Point X)))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s, inferInstance, fun i => V i, fun i => ha i, ⟨fun i => (hP i).some⟩, ?_⟩
  exact fun x => by simpa using hs (Set.mem_univ x)

theorem equalize (h : L.Regular U) (n) (s t : (L.layer n).Γ)
    (e : ∀ x ∈ U, s.val x = t.val x) :
    ∀ᶠ k in atTop, (L.jump n k).Γ s = (L.jump n k).Γ t := by
  obtain ⟨ι, _, V, ha, ⟨P⟩, hV⟩ := h.cover
  filter_upwards [eventually_all.mpr fun i => (P i).equalize n s.val t.val
    (fun x _ => s.property x) (fun x _ => t.property x) (fun x _ => e x)] with k hk
  exact Γ.ext fun x => by obtain ⟨i, hx⟩ := hV x; exact hk i x hx

theorem clear (h : L.Regular U) (s : M.Raw) (hs : ∀ x ∈ U, M.RegAt x s) :
    ∀ᶠ n in atTop, ∃ t : (L.layer n).Γ, ∀ x ∈ U, (L.start n).act s x = t.val x := by
  obtain ⟨ι, _, V, ha, ⟨P⟩, hV⟩ := h.cover
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => (P i).clear s hs).exists
  choose t ht et using hn
  choose I hI using hV
  have aff (i j) := QCS.affine_inf (V i) (V j)
  rw [← map_add_atTop_eq_nat n, eventually_map]
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((P i).restrict (W := V i ⊓ V j) inf_le_left).equalize n (t i) (t j)
      (fun x hx => ht i x hx.1) (fun x hx => ht j x hx.2)
      (fun x hx hU => (et i x hx.1 hU).symm.trans (et j x hx.2 hU))] with k hk
  rw [add_comm k n]
  refine ⟨⟨fun x => (L.jump n k).act (t (I x)) x, ?_⟩, ?_⟩
  · intro x
    apply ((L.jump n k).reg_act (ht _ _ (hI x))).congr
    filter_upwards [(V _).isOpen.mem_nhds (hI x)] with y hy
    exact hk _ _ y ⟨hy, hI y⟩
  · intro x hx
    exact ((P _).comp n k x (hI x) _).symm.trans
      (congrArg ((L.jump n k).app x) (et _ x (hI x) hx))

end Regular

@[implicit_reducible] def scalar (M : Sh X) (a : O X) : Ladder M where
  layer _ := M
  start n := a^n • Sh.id M
  jump _ k := a^k • Sh.id M

theorem scalar_regular (h : M.QC) (a : O X) :
    (scalar M a).Regular (basicOpen a) := by
  intro x
  obtain ⟨V, hx, hV⟩ := qc_iff.mp h x
  refine ⟨V, hx, ⟨⟨V.incl.reg a, fun _ => Iff.rfl, _, hV, M.toRestrict V,
    fun _ => M.toRestrict V, M.isPull _, fun _ => M.isPull _, ?_, ?_⟩⟩⟩
  · intro n y v
    rw [← map_pow]
    exact Map.map_smulO _ _ _ _
  · intro n k y v
    rw [← map_pow]
    exact Map.map_smulO _ _ _ _

end Ladder

variable [QCS X]

theorem QC.clear (h : M.QC) (a : O X) (s : M.Raw)
    (hs : ∀ x ∈ basicOpen a, M.RegAt x s) :
    ∀ᶠ n : ℕ in atTop, ∃ t : M.Γ, ∀ x ∈ basicOpen a, a^n • s x = t.val x :=
  (Ladder.scalar_regular h a).clear s hs

theorem QC.kill (h : M.QC) (a : O X) (s t : M.Γ)
    (e : ∀ x ∈ basicOpen a, s.val x = t.val x) :
    ∀ᶠ n : ℕ in atTop, a^n • s = a^n • t :=
  (Ladder.scalar_regular h a).equalize 0 s t e

theorem Map.IsPull.bc_basicOpen {a : O X} {N : Sh (basicOpen a).space}
    {φ : Map (basicOpen a).incl M N} (hφ : φ.IsPull) (h : M.QC) :
    BC φ.Γ := by
  have i := (basicOpen a).isOpenImmersion_incl
  refine (BC.away_iff a).mpr ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨s, rfl⟩ := hφ.act_surjective i s
    obtain ⟨n, t, e⟩ := (h.clear a s (fun x hx =>
      (hφ.reg_iff i ⟨x.R, x.x, hx⟩ s).mp (hs _))).exists
    refine ⟨n, t, Sh.Γ.ext fun y => ?_⟩
    exact (φ.map_smulO y (a^n) _).symm.trans (congrArg (φ.app y) (e _ y.x.property))
  · intro s t e
    exact (h.kill a s t (fun x hx =>
      (hφ.bijective i).1 ⟨x.R, x.x, hx⟩ (congrArg (fun z => z.val ⟨x.R, x.x, hx⟩) e))).exists

theorem QC.bc_basicOpen (h : M.QC) (a : O X) :
    BC (M.toRestrict (basicOpen a)).Γ :=
  (M.isPull _).bc_basicOpen h

end OAI.NumberTheory.BSD.AG.Sh
