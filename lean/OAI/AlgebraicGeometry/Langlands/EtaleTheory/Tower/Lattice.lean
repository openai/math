module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Exact
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Lattice towers and finite generation -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower

open Function

variable {ℓ : ℕ} {T U V : Tower ℓ}

section

variable (ℓ) (M : Type*) [AddCommGroup M]

def multiples (k : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (ℓ ^ k)).range

abbrev Mod (k : ℕ) := M ⧸ multiples ℓ M k

def mod (k : ℕ) : M →+ Mod ℓ M k :=
  QuotientAddGroup.mk' _

lemma mod_zero (k : ℕ) (x : M) :
    mod ℓ M k x = 0 ↔ ∃ y, (ℓ ^ k : ℕ) • y = x :=
  QuotientAddGroup.eq_zero_iff _

lemma mod_surjective (k) : Surjective (mod ℓ M k) :=
  QuotientAddGroup.mk'_surjective _

lemma mod_killed (k) (x : Mod ℓ M k) : (ℓ ^ k : ℕ) • x = 0 := by
  obtain ⟨y,rfl⟩ := mod_surjective ℓ M k x
  rw [← map_nsmul,mod_zero]
  exact ⟨_,rfl⟩

variable {M} {N : Type*} [AddCommGroup N]

def modLift (k) (h : ∀ x : N, (ℓ ^ k : ℕ) • x = 0) (f : M →+ N) :
    Mod ℓ M k →+ N :=
  QuotientAddGroup.lift _ f (by
    rintro _ ⟨x,rfl⟩
    change f ((ℓ ^ k : ℕ) • x) = 0
    rw [map_nsmul,h])

end

section

variable (ℓ) (M : Type 1) [AddCommGroup M]

/-- Tower of successive quotients. -/
@[instance_reducible]
def lattice : Tower ℓ where
  obj n := Ab.of (Mod ℓ M (n+1))
  step n := modLift ℓ _ (by
    intro x; rw [pow_succ', mul_smul, mod_killed, smul_zero]) (mod ℓ M _)
  killed n := mod_killed ℓ M (n+1)

def enter : M →+ (lattice ℓ M).lim :=
  .mk' (fun x => ⟨fun _ => mod ℓ M _ x, fun _ => rfl⟩)
    (fun x y => lim.ext' fun n => map_add (mod ℓ M (n+1)) x y)

lemma enter_val (x : M) (n) : (enter ℓ M x).val n = mod ℓ M (n+1) x := rfl

variable {ℓ M}

def realize (f : M →+ T.lim) : (lattice ℓ M).Hom T where
  app n := modLift ℓ _ (T.killed n) ((T.π n).comp f)
  comm n x := by
    obtain ⟨x,rfl⟩ := mod_surjective ℓ M (n+2) x
    exact (f x).compat _

lemma realize_mod (f : M →+ T.lim) (x) (n) :
    (realize f).app n (mod ℓ M (n+1) x) = (f x).val n := rfl

lemma realize_enter [Fact ℓ.Prime] (f : M →+ T.lim) (x) :
    (realize f).lim (enter ℓ M x) = f x := rfl

lemma lattice_ext {f g : (lattice ℓ M).Hom T}
    (h : ∀ n x, f.app n (mod ℓ M (n+1) x) = g.app n (mod ℓ M (n+1) x)) :
    f = g := by
  ext n x
  obtain ⟨x,rfl⟩ := mod_surjective ℓ M (n+1) x
  exact h n x

variable (ℓ) {N : Type 1} [AddCommGroup N]

def latticeMap (f : M →+ N) : (lattice ℓ M).Hom (lattice ℓ N) :=
  realize ((enter ℓ N).comp f)

lemma latticeMap_mod (f : M →+ N) (x) (n) :
    (latticeMap ℓ f).app n (mod ℓ M (n+1) x) = mod ℓ N (n+1) (f x) := rfl

end

variable [Fact ℓ.Prime]

/-- Finite generation of limit. -/
def FG (T : Tower ℓ) := Module.Finite ℤ_[ℓ] T.lim

/-- Reductions of a lattice. -/
structure Sound (T : Tower ℓ) : Prop where
  finite : Module.Finite ℤ_[ℓ] T.lim
  free : Module.Free ℤ_[ℓ] T.lim
  surj (n) : Surjective (T.π n)
  ker (n) (x : T.lim) : x.val n = 0 → ∃ y, (ℓ ^ (n+1) : ℕ) • y = x

/-! ## Compactness of finitely generated modules -/

variable {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
open Filter

lemma compact_mod (ℓ : ℕ) [Fact ℓ.Prime] {N : Type*}
    [AddCommGroup N] [Module ℤ_[ℓ] N] [Module.Finite ℤ_[ℓ] N] (x : ℕ → N) :
    ∃ a, ∀ k, ∃ᶠ i in atTop, mod ℓ N k (x i) = mod ℓ N k a := by
  obtain ⟨n,f,h⟩ := Module.Finite.exists_fin' ℤ_[ℓ] N
  choose y e using fun i => h (x i)
  obtain ⟨b,-,g,hg,u⟩ := isCompact_univ.tendsto_subseq (x := y) (fun _ => trivial)
  refine ⟨f b,fun k => ?_⟩
  apply hg.tendsto_atTop.frequently
  have d : ∀ᶠ i in atTop, ∀ j, (ℓ : ℤ_[ℓ]) ^ k ∣ y (g i) j - b j := by
    rw [eventually_all]
    intro j
    have := (Fact.out (p := ℓ.Prime)).pos
    have : (0 : ℝ) < (ℓ : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast this) _
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp u j) _ this] with i hi
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact hi.le
  apply Eventually.frequently
  filter_upwards [d] with i hi
  choose z hz using hi
  rw [← e, ← sub_eq_zero, ← map_sub, mod_zero, ← map_sub]
  refine ⟨f z, ?_⟩
  rw [← map_nsmul]
  exact congrArg f (funext fun j => by
    simpa only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_pow] using (hz j).symm)

section

variable (ℓ) [Module.Finite ℤ_[ℓ] M]

lemma finite_mod (k) : Finite (Mod ℓ M k) := by
  cases finite_or_infinite (Mod ℓ M k)
  · assumption
  let f := Infinite.natEmbedding (Mod ℓ M k)
  choose x hx using fun i => mod_surjective ℓ M k (f i)
  obtain ⟨a,h⟩ := compact_mod ℓ x
  obtain ⟨i,hi⟩ := (h k).exists
  obtain ⟨j,hj,hij⟩ := ((h k).and_eventually (eventually_gt_atTop i)).exists
  rw [hx] at hi hj
  exact False.elim (hij.ne (f.injective (hi.trans hj.symm)))

lemma separate_mod (x : M) (h : ∀ k, mod ℓ M k x = 0) : x = 0 := by
  let I := IsLocalRing.maximalIdeal ℤ_[ℓ]
  change x ∈ (⊥ : Submodule ℤ_[ℓ] M)
  rw [← I.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.IsPrime.ne_top inferInstance),
    Submodule.mem_iInf]
  intro k
  obtain ⟨y,e⟩ := (mod_zero ..).mp (h k)
  rw [← e, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ],Nat.cast_pow]
  refine Submodule.smul_mem_smul ?_ trivial
  rw [show I = _ from PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
end

section

variable [Module.Finite ℤ_[ℓ] M] (f : M →+ T.lim)

/-- Dense implies surjective. -/
lemma surj_dense (h : ∀ n (x : T.lim), ∃ y, (f y).val n = x.val n) : Surjective f := by
  intro x
  choose y e using fun n => h n x
  obtain ⟨a,k⟩ := compact_mod ℓ y
  refine ⟨a,lim.ext' fun n => ?_⟩
  obtain ⟨j,hj,d⟩ := ((k (n+1)).and_eventually (eventually_ge_atTop n)).exists
  rw [← x.drop d,← e j,lim.drop]
  exact congrArg (modLift ℓ (n+1) (T.killed n) ((T.π n).comp f)) hj.symm

lemma nakayama (h : ∀ x : T.lim, ∃ y z, x = f y + ℓ • z) : Surjective f := by
  have it k (x : T.lim) : ∃ y z, x = f y + (ℓ ^ k : ℕ) • z := by
    induction k generalizing x with
    | zero => exact ⟨0,x, by simp⟩
    | succ k ih =>
      obtain ⟨y,z,rfl⟩ := h x
      obtain ⟨w,v,rfl⟩ := ih z
      exact ⟨y + ℓ • w,v, by rw [smul_add,map_add,map_nsmul,pow_succ',mul_smul,add_assoc]⟩
  apply surj_dense
  intro n x
  obtain ⟨y,z,rfl⟩ := it (n+1) x
  exact ⟨y, by simp [T.killed]⟩

end

lemma FG.module (h : T.FG) : Module.Finite ℤ_[ℓ] T.lim := h

lemma fg_iff : T.FG ↔ Finite (Mod ℓ T.lim 1) := by
  constructor
  · intro h; have := h.module; exact finite_mod ..
  · intro h
    choose s hs using mod_surjective ℓ T.lim 1
    let N := Submodule.span ℤ_[ℓ] (Set.range s)
    have : Module.Finite ℤ_[ℓ] N :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range s))
    apply Module.Finite.of_surjective N.subtype
    apply nakayama N.subtype.toAddMonoidHom
    intro x
    let y : N := ⟨s (mod ℓ T.lim 1 x), Submodule.subset_span ⟨_,rfl⟩⟩
    have : mod ℓ T.lim 1 (x - y.val) = 0 := by unfold y; rw [map_sub,hs,sub_self]
    rw [mod_zero, pow_one] at this
    obtain ⟨z,e⟩ := this
    exact ⟨y,z, by rw [e]; exact (add_sub_cancel y.val x).symm⟩

lemma FG.deep (h : T.FG) (k) :
    ∃ n, ∀ x : T.lim, x.val n = 0 → ∃ y, (ℓ ^ k : ℕ) • y = x := by
  have := h.module
  by_contra! bad
  choose x hx hz using bad
  obtain ⟨a,u⟩ := compact_mod ℓ x
  have : a = 0 := lim.ext' fun n => by
    obtain ⟨j,e,d⟩ := ((u (n+1)).and_eventually (eventually_ge_atTop n)).exists
    have g : a.val n = (x j).val n :=
      congrArg (modLift ℓ _ (T.killed n) (T.π n)) e.symm
    rw [g, ← lim.drop _ d, hx,map_zero,lim.zero_val]
  obtain ⟨j,e⟩ := (u k).exists
  rw [this,map_zero,mod_zero] at e
  obtain ⟨y,ey⟩ := e
  exact hz j y ey

section

variable (ℓ) (N : Type 1) [AddCommGroup N] [Module ℤ_[ℓ] N] [Module.Finite ℤ_[ℓ] N]

lemma bijective_enter : Bijective (enter ℓ N) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x e
    apply separate_mod ℓ
    rintro (_|n)
    · rw [mod_zero,pow_zero]
      exact ⟨x, one_smul ..⟩
    · exact congrArg (fun y => y.val n) e
  · exact surj_dense _ fun n x => mod_surjective _ _ _ (x.val n)

def latticeEquiv : N ≃ₗ[ℤ_[ℓ]] (lattice ℓ N).lim :=
  .ofBijective (linear (enter ℓ N)) (bijective_enter ℓ N)

lemma lattice_fg : (lattice ℓ N).FG :=
  Module.Finite.equiv (latticeEquiv ℓ N)

lemma lattice_finiteLevels : (lattice ℓ N).FiniteLevels :=
  fun n => finite_mod ℓ (n+1)

end


/-- Exhibit reductions of a finite free module. -/
lemma sound_of [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] (f : M →+ T.lim)
    (s : ∀ n, Surjective (fun x => (f x).val n))
    (k : ∀ n x, (f x).val n = 0 → ∃ y, (ℓ ^ (n+1) : ℕ) • y = x) :
    T.Sound ∧ Bijective f := by
  have hf : Bijective f := by
    refine ⟨?_, surj_dense f (fun n x => s n (x.val n))⟩
    rw [injective_iff_map_eq_zero]
    intro x e
    apply separate_mod ℓ
    rintro (_|n)
    · rw [mod_zero,pow_zero]
      exact ⟨x, one_smul ..⟩
    · rw [mod_zero]
      exact k n x (by rw [e];rfl)
  let e := LinearEquiv.ofBijective (linear f) hf
  refine ⟨⟨Module.Finite.equiv e, Module.Free.of_equiv e, ?_, ?_⟩, hf⟩
  · intro n x; obtain ⟨x,rfl⟩ := s n x; exact ⟨f x,rfl⟩
  · intro n x h
    obtain ⟨x,rfl⟩ := hf.2 x
    obtain ⟨y,g⟩ := k n x h
    exact ⟨f y, by rw [← map_nsmul,g]⟩

theorem lattice_sound (ℓ : ℕ) [Fact ℓ.Prime] (N : Type 1)
    [AddCommGroup N] [Module ℤ_[ℓ] N] [Module.Finite ℤ_[ℓ] N] [Module.Free ℤ_[ℓ] N] :
    (lattice ℓ N).Sound :=
  (sound_of (enter ℓ N) (fun _ => mod_surjective _ _ _) (fun _ _ => (mod_zero ..).mp)).1

lemma Sound.fg (h : T.Sound) : T.FG := h.finite

def fromLattice (T : Tower ℓ) : (lattice ℓ T.lim).Hom T :=
  realize (AddMonoidHom.id _)

lemma FG.fromLattice (h : T.FG) : Bijective T.fromLattice.lim := by
  have := h.module
  exact ((bijective_enter ℓ T.lim).of_comp_iff _).mp bijective_id

lemma Sound.fromLattice (h : T.Sound) : T.fromLattice.Bijective := by
  intro n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x k
    obtain ⟨x,rfl⟩ := mod_surjective _ _ _ x
    rw [mod_zero]
    exact h.ker n x k
  · intro x
    obtain ⟨y,e⟩ := h.surj n x
    exact ⟨mod _ _ _ y,e⟩

lemma Sound.finiteLevels (h : T.Sound) : T.FiniteLevels := by
  have := h.finite
  intro n
  have := lattice_finiteLevels ℓ T.lim n
  exact Finite.of_surjective _ (h.fromLattice n).2

open scoped TensorProduct

lemma FG.Q (h : T.FG) : Module.Finite ℚ_[ℓ] T.Q := by
  have := h.module
  change Module.Finite ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T.lim)
  infer_instance

lemma Exact.fg {f : T.Hom U} {g : U.Hom V} (h : Exact f g)
    (s : T.FiniteLevels) (a : T.FG) (b : V.FG) : U.FG := by
  have := a.module
  have := b.module
  refine Module.Finite.of_exact (f := f.lim) ?_ g.lim.surjective_rangeRestrict
  intro x
  rw [← h.lim s x, Subtype.ext_iff]
  rfl

lemma FG.torsion (h : T.FG) :
    ∃ k : ℕ, ∀ x : T.lim, T.of x = 0 → (ℓ ^ k : ℕ) • x = 0 := by
  have := h.module
  let I (n : ℕ) : Submodule ℤ_[ℓ] T.lim :=
    LinearMap.ker ((ℓ ^ n : ℕ) • LinearMap.id)
  have m : Monotone I := by
    refine monotone_nat_of_le_succ (fun n x hx => ?_)
    change (ℓ ^ n : ℕ) • x = 0 at hx
    change (ℓ ^ (n+1) : ℕ) • x = 0
    rw [pow_succ', mul_smul,hx,smul_zero]
  obtain ⟨k,e⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨I,m⟩
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := (of_eq_zero x).mp hx
  have t : I k = I (max k j) := e _ (le_max_left ..)
  exact (m (le_max_right k j)).trans (le_of_eq t.symm) hj

lemma FG.finite_of_Q (h : T.FG) (z : Subsingleton T.Q) : Finite T.lim := by
  have := h.module
  obtain ⟨k,e⟩ := h.torsion
  have := finite_mod ℓ (M := T.lim) k
  apply Finite.of_injective (mod ℓ T.lim k)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (mod_zero ..).mp hx
  exact e y (z.allEq ..)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
