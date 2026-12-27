module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Inflation criterion away from S
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Mazur.Coef

open Nat (Primes)
open Topology Filter Function Common
open CRep (H1)

private lemma power_fixed {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [CompactSpace G]
    (D : CRep R G) [DiscreteTopology D] (g : G) (x : D) :
    ∃ n : ℕ, 0 < n ∧ D.ρ (g^n) x = x := by
  have hf : (Set.range (fun t : G ↦ D.ρ t x)).Finite :=
    (isCompact_range (CRep.continuous_ρ continuous_id continuous_const)).finite_of_discrete
  have := hf.to_subtype
  suffices ∃ i j : ℕ, i < j ∧ D.ρ (g^i) x = D.ρ (g^j) x by
    obtain ⟨i, j, h, e⟩ := this
    refine ⟨j-i, by omega, ?_⟩
    have e' := congrArg (D.ρ (g^i)⁻¹) e
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      ← Module.End.mul_apply, ← map_mul, show g^j = g^i * g^(j-i) by rw [← pow_add, Nat.add_sub_of_le h.le],
      inv_mul_cancel_left] at e'
    exact e'.symm
  obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ ↦ Set.rangeFactorization (fun t ↦ D.ρ t x) (g^i))
  exact (lt_or_gt_of_ne h).elim (fun l ↦ ⟨_, _, l, congrArg Subtype.val e⟩)
    fun l ↦ ⟨_, _, l, congrArg Subtype.val e.symm⟩

variable {p : Primes} {R B : Type} [CommRing R] [AddCommGroup B]

open Multiplicative

private lemma ticker {t : ℤ_[p]ˣ} (ht : P6.Brand.index p t ≠ 1) (n : ℕ) :
    ∃ i : ℤ_[p]ˣ → ZMod (p.val^n), IsLocallyConstant i ∧ ∀ a, i (a * t) = i a + 1 := by
  let Z := Multiplicative ℤ_[p]
  have : TotallyDisconnectedSpace Z := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  let c := (P6.Brand.index p t).toAdd
  let m : Z →ₜ* Z :=
    ⟨(AddMonoidHom.mulLeft c).toMultiplicative, show Continuous (fun x : ℤ_[p] ↦ c * x) by fun_prop⟩
  obtain ⟨r, -, hr⟩ := exists_slice m (by
    change Injective (fun x : ℤ_[p] ↦ c * x)
    exact fun _ _ h ↦ mul_left_cancel₀ ht h)
  have hc : Continuous fun a ↦ (r (P6.Brand.index p a)).toAdd :=
    r.continuous.comp (P6.Brand.continuous_index p)
  refine ⟨_, (IsLocallyConstant.iff_continuous _).mpr ((P6.Brand.continuous_red p n).comp hc),
    fun a ↦ ?_⟩
  have e : P6.Brand.index p t = m (ofAdd 1) := (mul_one c).symm
  simp [e, hr]
  change P6.Brand.red p n (_ + (1 : ℤ_[p])) = _
  rw [map_add, map_one]

private lemma tick_smul {n : ℕ} [NeZero n] (i : ZMod n) (x : B) (h : n • x = 0) :
    (i + 1).val • x = i.val • x + x := by
  have e : i + 1 = (↑(i.val + 1) : ZMod n) := by simp
  rw [e, ZMod.val_natCast]
  calc
    _ = ((i.val + 1)%n + n * ((i.val + 1)/n)) • x := by
      rw [add_smul, mul_comm, mul_smul, h, smul_zero, add_zero]
    _ = _ := by rw [Nat.mod_add_div, add_smul, one_smul]

private lemma uniform {S : Set B} (hf : S.Finite) (ht : ∀ x ∈ S, Tiny p x) :
    ∃ n : ℕ, ∀ x ∈ S, p.val^n • x = 0 := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert _ _ ih =>
    obtain ⟨n, hn⟩ := ih fun x h ↦ ht x (.inr h)
    obtain ⟨m, hm⟩ := ht _ (.inl rfl)
    refine ⟨m + n, ?_⟩
    rintro x (rfl|h) <;> rw [pow_add]
    · rw [mul_comm, mul_smul, hm, smul_zero]
    · rw [mul_smul, hn x h, smul_zero]

private lemma frob_sub_surj {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {κ : G →ₜ* ℤ_[p]ˣ} {ρ : G →* AddMonoid.End B} {D : CRep R G} [DiscreteTopology D]
    (s : Slots p κ ρ D) (g : G) (hg : ∀ n : ℕ, 0 < n → κ g ^ n ≠ 1) (d : D) :
    ∃ x, D.ρ g x - x = d := by
  obtain ⟨m, mp, me⟩ := power_fixed D g d
  obtain ⟨n, hn⟩ := uniform (s.lc d).range_finite (by rintro _ ⟨a, rfl⟩; exact s.tiny a d)
  have hidx : P6.Brand.index p (κ (g^m))⁻¹ ≠ 1 := by
    apply P6.Brand.index_ne_one
    rw [inv_pow, map_pow, ← pow_mul]
    simpa using hg (m * P6.Brand.period p) (mul_pos mp (P6.Brand.period_pos p))
  obtain ⟨i, lc, shift⟩ := ticker hidx n
  obtain ⟨y, hy⟩ := s.lift (fun a ↦ (i a).val • s.slot a d)
    (lc.comp₂ (s.lc d) (fun j x => j.val • x))
    (fun a ↦ (s.tiny a d).map ((i a).val • AddMonoidHom.id B))
  refine ⟨(∑ j ∈ Finset.range m, (D.ρ g)^j) y, ?_⟩
  change (D.ρ g - 1) ((∑ j ∈ Finset.range m, (D.ρ g)^j) y) = d
  rw [← Module.End.mul_apply, mul_geom_sum, ← map_pow]
  change D.ρ (g^m) y - y = d
  refine s.ext fun a ↦ ?_
  rw [map_sub, s.act, hy, hy, map_nsmul, ← s.act, me, div_eq_mul_inv, shift,
    tick_smul _ _ (hn _ ⟨_, rfl⟩)]
  abel

private lemma frob_detect {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {D : CRep R (GalAbs F)} [DiscreteTopology D] {c : D.H1}
    (hur : localInertia F ≤ c.ker)
    (hs : ∀ d : D, ∃ x, D.ρ (localFrob F) x - x = d) :
    c = 0 := by
  obtain ⟨z, rfl⟩ := CRep.H1.mk_surjective c
  rw [CRep.H1.ker_mk] at hur
  obtain ⟨x, hx⟩ := hs (z (localFrob F))
  rw [CRep.H1.mk_eq_zero_iff]
  refine ⟨x, ?_⟩
  ext g
  induction g using GalAbs.local_induction with
  | inertia g hg =>
    obtain ⟨h, e⟩ := hur hg
    simpa [h] using e.symm
  | frob => exact hx
  | mul g h a b => rw [CRep.Z1.mul, a, b, z.mul]
  | closed => exact isClosed_eq (CRep.Z1.continuous _) z.continuous

/-- Cyclotomic character on the absolute global group. -/
abbrev kappa (p : Primes) : GalAbs ℚ →ₜ* ℤ_[p]ˣ := ⟨cyc ℚ p, cyc_continuous ..⟩

variable {S : Finset Primes} {D : CRep R (GalS ℚ S)} [DiscreteTopology D]
  {ρ : GalAbs ℚ →* AddMonoid.End B}

theorem Slots.auto (s : Slots p (kappa p) ρ D.absGal)
    (c : D.H1) {q : Primes} (hne : q ≠ p) (h : q ∉ S) :
    D.locH1 (.canon _) (.finite (ratPlace q)) c = 0 := by
  apply frob_detect (D.unram_locH1 _ _ _ h)
  let g := (ratPlace q).arithFrob
  suffices ∀ n : ℕ, 0 < n → kappa p g ^ n ≠ 1 from frob_sub_surj s g this
  intro n hn eq
  have e := congrArg Units.val eq
  change ((cyc ℚ p (ratPlace q).arithFrob)^n).val = 1 at e
  rw [Units.val_pow_eq_pow_val, P6.Brand.cyc_frob _ _ hne] at e
  exact (one_lt_pow₀ q.prop.one_lt hn.ne').ne' (by exact_mod_cast e)

theorem descends (z : D.absGal.Z1)
    (hz : ∀ q : Primes, q ∉ S → D.absGal.restH1 (ratPlace q).loc (H1.mk z) = 0) :
    ∃ w : D.Z1, D.restZ1 (GalS.proj ℚ S) w = z := by
  have sub : (GalRam.proj ℚ S).ker ≤ z.ker := by
    rw [GalRam.proj_ker]
    refine GalRam.subgroup_le z.isClosed_ker ?_
    intro v hv t ht
    have pt : t ∈ (GalRam.proj ℚ S).ker := by
      rw [GalRam.proj_ker]
      exact GalRam.inertia_le_subgroup v hv ht
    have ht' : D.absGal.ρ t = 1 := by
      change D.ρ (GalRam.proj ℚ S t) = _
      change GalRam.proj ℚ S t = 1 at pt
      rw [pt, map_one]
    refine ⟨ht', ?_⟩
    obtain ⟨g, -, rfl⟩ := ht
    have : H1.mk (D.absGal.restZ1 v.loc z) = 0 := hz v hv
    obtain ⟨x, e⟩ := (CRep.H1.mk_eq_zero_iff _).mp this
    have := DFunLike.congr_fun e g
    change D.absGal.ρ (v.loc.toMonoidHom g) x - x = _ at this
    rw [ht', Module.End.one_apply, sub_self] at this
    exact this.symm
  exact (D.mem_range_restZ1 _ (GalRam.isQuotientMap_proj ℚ S) z).mpr
    fun _ h ↦ (sub h).2

end BSD.P8.Mazur.Coef

/-!
# Kummer graph on slots

Abstract comparison on a local field. Identify a quotient of logarithms
with the Kummer subgroup in the discrete module's local cohomology.
We give an explicit graph criterion for every cocycle representative.
-/

namespace BSD.P8.Mazur.Coef

open Nat (Primes)
open Common Function TopologicalSpace CategoryTheory
open CRep (H1)

variable {p : Primes} {G A B X Y V : Type}
  [Group G] [TopologicalSpace G]
  [CommGroup A] [TopologicalSpace A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]

/--
G: Galois; A: cyclotomic quotient;
Y: points over tower; B: points over algebraic closure;
V: tower; X: quotient of tower by log points.
-/
structure Dock (p : Primes) (κ : G →ₜ* A) (ρ : G →* AddMonoid.End B)
    (X Y V : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] where
  inc : Y →+ B
  inj : Injective inc
  fixed u : (∀ g, κ g = 1 → ρ g u = u) ↔ ∃ y, inc y = u
  log : Y →+ V
  ask : V →+ X
  asks : Surjective ask
  zero v : ask v = 0 ↔ ∃ y, log y = v
  fin : Finite log.ker
  full v : ∃ (r : ℕ) (y : Y), p.val^r • v = log y
  roots (r : ℕ) y : ∃ u, p.val^r • u = inc y
  onto : Surjective κ

variable {κ : G →ₜ* A} {ρ : G →* AddMonoid.End B}

namespace Dock

variable (L : Dock p κ ρ X Y V)

def Tag (x : X) (u : B) : Prop :=
  ∃ (r : ℕ) (y : Y) (v : V), p.val^r • u = L.inc y ∧ p.val^r • v = L.log y ∧ L.ask v = x

lemma tag_inc (y) : L.Tag 0 (L.inc y) :=
  ⟨0, y, L.log y, by simp, by simp, (L.zero _).mpr ⟨_, rfl⟩⟩

lemma tag_tiny {u : B} (h : Tiny p u) : L.Tag 0 u := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, 0, 0, by simp [hr], by simp, map_zero _⟩

lemma tag_sub {x x' u u'} (h : L.Tag x u) (h' : L.Tag x' u') :
    L.Tag (x - x') (u - u') := by
  obtain ⟨r, y, v, hu, hv, rfl⟩ := h
  obtain ⟨s, z, w, hu', hw, rfl⟩ := h'
  refine ⟨r + s, p.val^s • y - p.val^r • z, v - w, ?_, ?_, map_sub ..⟩
  · rw [pow_add, smul_sub, mul_smul _ _ u', hu', mul_comm, mul_smul, hu,
      map_sub, map_nsmul, map_nsmul]
  · rw [pow_add, smul_sub, mul_smul _ _ w, hw, mul_comm, mul_smul, hv,
      map_sub, map_nsmul, map_nsmul]

lemma tag_of_zero [IsAddTorsionFree V] {x} (h : L.Tag x 0) : x = 0 := by
  obtain ⟨r, y, v, hu, hv, rfl⟩ := h
  have : y = 0 := L.inj (by rw [← hu, smul_zero, map_zero])
  have : v = 0 := nsmul_right_injective (pow_ne_zero r p.prop.ne_zero)
    (by dsimp only; rw [hv, this, map_zero, smul_zero])
  rw [this, map_zero]

private lemma pump (r : ℕ) (y) (hy : L.log y = 0) :
    ∃ z, Tiny p (y - p.val^r • z) := by
  have := L.fin
  let f (n : ℕ) : L.log.ker := p.val^(r * n) • (⟨y, hy⟩ : L.log.ker)
  obtain ⟨a, b, h, e⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a, b, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact (lt_or_gt_of_ne h).elim (fun l => ⟨_, _, l, e⟩) (fun l => ⟨_, _, l, e.symm⟩)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have he : p.val^(r * a) • y = p.val^(r * (a + 1 + c)) • y := congrArg Subtype.val e
  refine ⟨p.val^(r * c) • y, r * a, ?_⟩
  rw [smul_sub, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add,
    show r * a + r + r * c = r * (a + 1 + c) by ring, sub_eq_zero]
  exact he

lemma tag_zero {u} (h : L.Tag 0 u) : ∃ y, Tiny p (u - L.inc y) := by
  obtain ⟨r, y, v, hu, hv, ha⟩ := h
  obtain ⟨z, rfl⟩ := (L.zero _).mp ha
  obtain ⟨e, he⟩ := L.pump r (y - p.val^r • z) (by rw [map_sub, map_nsmul, hv, sub_self])
  obtain ⟨s, hs⟩ := he.map L.inc
  refine ⟨z + e, s + r, ?_⟩
  rw [pow_add, mul_smul, smul_sub, hu, ← map_nsmul, ← map_sub, smul_add, ← sub_sub]
  exact hs

lemma fixed_inc (y) (g) (hg : κ g = 1) :
    ρ g (L.inc y) = L.inc y :=
  (L.fixed _).mpr ⟨_, rfl⟩ g hg

variable {R : Type} [CommRing R] {D : CRep R G} (s : Slots p κ ρ D)

def Hit (x : X) (z : D.Z1) : Prop :=
  ∃ u, L.Tag x u ∧ ∀ g, κ g = 1 → s.slot 1 (z g) = ρ g u - u

lemma hit_sub {x y z w} (h : L.Hit s x z) (h' : L.Hit s y w) :
    L.Hit s (x - y) (z - w) := by
  obtain ⟨u, hu, au⟩ := h
  obtain ⟨v, hv, av⟩ := h'
  refine ⟨u-v, L.tag_sub hu hv, fun g hg => ?_⟩
  rw [CRep.Z1.sub_apply, map_sub, map_sub, au g hg, av g hg]; abel

lemma hit_transport {x x'} {z} (h : L.Hit s x z)
    (g : G) (tw : ∀ u, L.Tag x u → L.Tag x' (ρ g u))
    (w : D.Z1) (e : ∀ n, s.slot 1 (w n) = s.slot (κ g) (z n)) :
    L.Hit s x' w := by
  obtain ⟨u, hu, au⟩ := h
  refine ⟨ρ g u - s.slot (κ g) (z g), ?_, fun n hn => ?_⟩
  · simpa only [sub_zero] using L.tag_sub (tw u hu) (L.tag_tiny (s.tiny (κ g) (z g)))
  let n' := g⁻¹ * n * g
  have he : g * n' = n * g := by unfold n'; group
  have c := s.transport z g he hn 1
  rw [one_mul, au n' (by simp [n', hn]), map_sub,
    show ρ g (ρ n' u) = ρ n (ρ g u) from
      DFunLike.congr_fun ((map_mul ρ g n').symm.trans ((congrArg ρ he).trans (map_mul ..))) _] at c
  rw [e, map_sub, sub_sub_sub_comm, c]
  abel

lemma hit_of_zero [IsAddTorsionFree V] {x} (h : L.Hit s x 0) : x = 0 := by
  obtain ⟨u, hu, au⟩ := h
  obtain ⟨y, rfl⟩ := (L.fixed u).mp (fun g hg => sub_eq_zero.mp (by rw [← au g hg]; simp))
  apply L.tag_of_zero
  simpa only [sub_zero, sub_self] using L.tag_sub hu (L.tag_inc y)

include L s in
lemma invs [IsAddTorsionFree V] : Finite D.invariants := by
  let f (d : D.invariants) := s.slot 1 d.val
  have fixed (d : D.invariants) (g : G) (a : A) :
      s.slot a d.val = ρ g (s.slot (a / κ g) d.val) :=
    (congrArg (s.slot a) (d.property g).symm).trans (s.act ..)
  have inj : Injective f := by
    intro d e h
    refine Subtype.ext (s.ext fun a => ?_)
    obtain ⟨g, rfl⟩ := L.onto a
    rw [fixed d g, fixed e g, div_self']
    exact congrArg (ρ g) h
  have lift (d : D.invariants) : ∃ y : L.log.ker, L.inc y = f d := by
    obtain ⟨y, hy⟩ := (L.fixed (f d)).mp (fun g hg => by simpa [hg] using (fixed d g 1).symm)
    obtain ⟨r, hr⟩ := s.tiny 1 d.val
    have hz : p.val^r • y = 0 := L.inj (by rw [map_nsmul, map_zero, hy]; exact hr)
    refine ⟨⟨y, nsmul_right_injective (pow_ne_zero r p.prop.ne_zero) ?_⟩, hy⟩
    dsimp only
    rw [smul_zero, ← map_nsmul, hz, map_zero]
  choose y hy using lift
  have := L.fin
  exact Finite.of_injective y fun d e h => inj (by rw [← hy, ← hy, h])

variable [CompactSpace G] [IsTopologicalGroup A] [T2Space A]

section
variable [IsTopologicalGroup G] [T2Space G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]

lemma exists_hit (x : X) : ∃ z, L.Hit s x z := by
  obtain ⟨v, rfl⟩ := L.asks x
  obtain ⟨r, y, hy⟩ := L.full v
  obtain ⟨u, hu⟩ := L.roots r y
  obtain ⟨z, hz⟩ := s.build_one L.onto (fun g => ρ g u - u)
    (((s.smooth u).comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const _))
    (fun g => ⟨r, by rw [smul_sub, ← map_nsmul, hu, L.fixed_inc _ _ g.property, sub_self]⟩)
    (fun g h => by
      rw [Subgroup.coe_mul, map_mul, map_sub]
      change ρ g (ρ h u) - u = _
      abel)
  exact ⟨z, u, ⟨r, y, v, hu, hy, rfl⟩, fun g hg => hz ⟨g, hg⟩⟩

end

variable [DiscreteTopology D] [CompactSpace A]
  [TotallyDisconnectedSpace A] [SecondCountableTopology A]

lemma hit_zero (z) : L.Hit s 0 z ↔ H1.mk z = 0 := by
  rw [s.detect_one L.onto]
  constructor
  · rintro ⟨u, hu, au⟩
    obtain ⟨y, hy⟩ := L.tag_zero hu
    refine ⟨_, hy, fun g hg => ?_⟩
    rw [au g hg, map_sub, L.fixed_inc _ _ hg]; abel
  · rintro ⟨u, hu, au⟩
    exact ⟨u, L.tag_tiny hu, au⟩

variable [IsTopologicalGroup G] [T2Space G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]

lemma join_exists [IsAddTorsionFree V] :
    ∃ j : X →+ D.H1, Injective j ∧ ∀ x z, j x = H1.mk z ↔ L.Hit s x z := by
  choose z hz using L.exists_hit s
  let j (x) := H1.mk (z x)
  have e (x w) : j x = H1.mk w ↔ L.Hit s x w := by
    rw [show j x = H1.mk (z x) from rfl, ← sub_eq_zero, ← map_sub, ← hit_zero L s]
    exact ⟨fun h => by simpa using L.hit_sub s (hz x) h,
      fun h => by simpa using L.hit_sub s (hz x) h⟩
  have sub (x y) : j (x - y) = j x - j y :=
    ((e _ _).mpr (L.hit_sub s (hz x) (hz y))).trans (map_sub ..)
  refine ⟨AddMonoidHom.ofMapSub j sub, ?_, e⟩
  intro x y h
  refine sub_eq_zero.mp (L.hit_of_zero s ((e _ _).mp ?_))
  rw [sub, map_zero]
  exact sub_eq_zero.mpr h

end Dock

variable {R : Type} [CommRing R] {D : CRep R G}

lemma Slots.build_twist [CompactSpace A] [IsTopologicalGroup A] (s : Slots p κ ρ D)
    (u : A → B) (lc : IsLocallyConstant u) (r : ℕ)
    (h : ∀ g a, ρ g (p.val^r • u (a / κ g)) = p.val^r • u a) :
    ∃ z : D.Z1, ∀ g a, s.slot a (z g) = ρ g (u (a / κ g)) - u a := by
  apply s.build
  · exact (lcBind (lc.comp_continuous
      (continuous_snd.div' (κ.continuous.comp continuous_fst)))
      (fun v q => ρ q.1 v) (fun v => (s.smooth v).comp_continuous continuous_fst)).sub
        (lc.comp_continuous continuous_snd)
  · exact fun g a => ⟨r, by rw [smul_sub, ← map_nsmul, h, sub_self]⟩
  · intro g k a
    rw [map_mul, map_mul, map_sub, div_div]
    change ρ g (ρ k _) - _ = _
    abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef
