module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.ModelWash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Abelian
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! A fixed number field extension as an integral module, up to isogeny. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

namespace BSD.H.Model
open P2 P2.Count

variable {σ : Scale}

open NumberField

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

structure Spread where
  ι : Type
  [ft : Fintype ι]
  card : Module.finrank ℚ L = Module.finrank ℚ K * Fintype.card ι
  fw : 𝓞 L →ₗ[𝓞 K] (ι → 𝓞 K)
  bw : (ι → 𝓞 K) →ₗ[𝓞 K] 𝓞 L
  n : ℕ
  pos : 0 < n
  left x : bw (fw x) = n • x
  right x : fw (bw x) = n • x

attribute [instance] Spread.ft

theorem spread_exists : Nonempty (Spread K L) := by
  obtain ⟨s,b,hb⟩ := FiniteDimensional.exists_is_basis_integral (𝓞 K) K L
  let := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  have card : Module.finrank ℚ L = Module.finrank ℚ K * Fintype.card s := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_mul_finrank]
  let z (i) : 𝓞 L := ⟨b i, isIntegral_trans _ (hb i)⟩
  let f : (s → 𝓞 K) →ₗ[𝓞 K] 𝓞 L := {
    toFun x := ∑ i, x i • z i
    map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero f]
    intro x hx
    have hli : LinearIndependent (𝓞 K) b :=
      b.linearIndependent.restrict_scalars (by
        simp only [Algebra.smul_def,mul_one]
        exact FaithfulSMul.algebraMap_injective ..)
    change ∑ i, x i • z i = 0 at hx
    have hm := congrArg ((IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L)) hx
    simp only [map_sum,map_smul,map_zero] at hm
    exact funext (Fintype.linearIndependent_iff.mp hli x hm)
  let M := LinearMap.range (f.restrictScalars ℤ)
  have hM : Module.finrank ℤ M = Module.finrank ℤ (𝓞 L) := by
    rw [LinearMap.finrank_range_of_inj (f := f.restrictScalars ℤ) hinj, Module.finrank_pi_fintype,
      RingOfIntegers.rank L,card,Finset.sum_const, RingOfIntegers.rank K]
    simp [mul_comm]
  have := M.finiteQuotientOfFreeOfRankEq hM
  let n := Nat.card (𝓞 L ⧸ M)
  have hlo (x) : ∃ y, f y = n • x :=
    M.toAddSubgroup.nsmul_index_mem x
  choose g hg using hlo
  let g' : 𝓞 L →ₗ[𝓞 K] (s → 𝓞 K) := {
    toFun := g
    map_add' _ _ := hinj (by rw [map_add, hg, hg, hg, smul_add])
    map_smul' a x := hinj (by
      rw [RingHom.id_apply, map_smul, hg, hg, smul_comm n]) }
  exact ⟨{
    ι := s, card := card, fw := g', bw := f, n := n, pos := Nat.card_pos
    left := hg
    right := fun x => hinj ((hg _).trans (map_nsmul f n x).symm)
  }⟩

namespace Spread
variable {K L} (s : Spread K L) (c : Coords σ)

def idx : Index where val n := c n × s.ι

theorem tendsto :
    Tendsto (fun n => (σ.k n:ℝ) * (s.idx c).card n / σ.s n)
      σ.f (𝓝 (c.volume * Fintype.card s.ι)) :=
  (c.tendsto.mul_const _).congr fun n => by
    have h : (s.idx c).card n = c.card n * Fintype.card s.ι := Fintype.card_prod (c n) s.ι
    rw [h,Nat.cast_mul]
    ring

def copies : Coords σ where
  val n := c n × s.ι
  fits := Index.fits_of_tendsto (s.tendsto c)

lemma copies_volume : (s.copies c).volume = c.volume * Fintype.card s.ι :=
  (s.copies c).volume_eq (s.tendsto c)

variable (I : Type)

def fwList : (I → 𝓞 L) →ₗ[𝓞 K] (I × s.ι → 𝓞 K) where
  toFun x ij := s.fw (x ij.1) ij.2
  map_add' x y := funext fun ij => congrFun (s.fw.map_add (x ij.1) (y ij.1)) ij.2
  map_smul' a x := funext fun ij => congrFun (s.fw.map_smul a (x ij.1)) ij.2

def bwList : (I × s.ι → 𝓞 K) →ₗ[𝓞 K] (I → 𝓞 L) where
  toFun x i := s.bw (fun j => x (i,j))
  map_add' x y := funext fun i => s.bw.map_add (fun j => x (i,j)) (fun j => y (i,j))
  map_smul' a x := funext fun i => s.bw.map_smul a (fun j => x (i,j))

lemma leftList (x) : s.bwList I (s.fwList I x) = s.n • x :=
  funext fun i => s.left (x i)

lemma rightList (x) : s.fwList I (s.bwList I x) = s.n • x :=
  funext fun ij => congrFun (s.right (fun j => x (ij.1,j))) ij.2

open CountCat
variable (M : Radix σ)

abbrev fwMod (n) : spool L c M n →+ spool K (s.copies c) M n :=
  modMap dvd_rfl (s.fwList (c n)).toAddMonoidHom

abbrev bwMod (n) : spool K (s.copies c) M n →+ spool L c M n :=
  modMap dvd_rfl (s.bwList (c n)).toAddMonoidHom

def toCopies : spool L c M ⟶ spool K (s.copies c) M :=
  ofAdd _ _ (s.fwMod c M)

def fromCopies : spool K (s.copies c) M ⟶ spool L c M :=
  ofAdd _ _ (s.bwMod c M)

lemma bw_fw (n) (x) : s.bwMod c M n (s.fwMod c M n x) = s.n • x := by
  obtain ⟨x,rfl⟩ := record_surj L (c n) (M n) x
  unfold fwMod bwMod
  erw [modMap_record (x := x),modMap_record, ← map_nsmul]
  exact congrArg (record L _ _) (s.leftList (c n) x)

lemma fw_bw (n) (x) : s.fwMod c M n (s.bwMod c M n x) = s.n • x := by
  obtain ⟨x,rfl⟩ := record_surj K _ (M n) x
  unfold fwMod bwMod
  erw [modMap_record (x := x),modMap_record, ← map_nsmul]
  exact congrArg (record K _ _) (s.rightList (c n) x)

lemma to_from : s.toCopies c M ≫ s.fromCopies c M = s.n • 𝟙 _ :=
  ((rep_ofAdd _).comp (rep_ofAdd _)).eq_of_eventually (Rep.id.nsmul _)
    (Eventually.of_forall fun _ _ => s.bw_fw ..)

lemma from_to : s.fromCopies c M ≫ s.toCopies c M = s.n • 𝟙 _ :=
  ((rep_ofAdd _).comp (rep_ofAdd _)).eq_of_eventually (Rep.id.nsmul _)
    (Eventually.of_forall fun _ _ => s.fw_bw ..)

instance : IsIso (s.toCopies c M) := by
  have hn : (s.n:ℚ) ≠ 0 := by exact_mod_cast s.pos.ne'
  refine ⟨(s.n:ℚ)⁻¹ • s.fromCopies c M, ?_, ?_⟩
  · rw [Linear.comp_smul,to_from, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]
  · rw [Linear.smul_comp,from_to, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

lemma digit_to (p : Nat.Primes) (x : ℝ) :
    s.toCopies c M ≫ digit K (s.copies c) M p x =
      digit L c M p x ≫ s.toCopies c (pRadix σ p x) := by
  obtain ⟨C,hC⟩ := coeff_bound L s.fw.toAddMonoidHom
  refine digit_natural (rep_ofAdd (s.fwMod c M))
    (fun n => (s.fwList (c n)).toAddMonoidHom) ?_ p le_rfl
  refine cost_carry K (s.copies c) M (fun n z => s.fwList (c n) (unpack L c M n z)) C ?_
  filter_upwards with n z ij k
  exact hC (unpack L c M n z ij.1) _ (fun j => coeff_recover ..) ij.2 k

instance : IsIso (s.fromCopies c M) := by
  have hn : (s.n:ℚ) ≠ 0 := by exact_mod_cast s.pos.ne'
  refine ⟨(s.n:ℚ)⁻¹ • s.toCopies c M, ?_, ?_⟩
  · rw [Linear.comp_smul,from_to, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]
  · rw [Linear.smul_comp,to_from, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

lemma digit_from (p : Nat.Primes) (x : ℝ) :
    s.fromCopies c M ≫ digit L c M p x =
      digit K (s.copies c) M p x ≫ s.fromCopies c (pRadix σ p x) := by
  rw [← cancel_epi (s.toCopies c M), ← Category.assoc, to_from,
    Preadditive.nsmul_comp,Category.id_comp, ← Category.assoc,digit_to,
    Category.assoc,to_from,Preadditive.comp_nsmul,Category.comp_id]

end Spread

open Ink

variable {p : Nat.Primes}

section
variable {A D : Type} [Field A] [Field D] {c d : Coords σ}
  (U : Wash p A) (V : Wash p D) (B : FreqBox) (t : ℝ)
  (e : Lines A c D d)

lemma Wash.sub_pull (he : ∀ j n (k : ℕ) z,
    Work.act (Ink p) (e n) (U.gen j ^ k • z) = V.gen j ^ k • Work.act _ (e n) z) :
    U.job B c t ≤ Job.pull e (V.job B d t) := by
  intro n r z hz
  rw [mem_job] at hz
  rw [Job.pull,Submodule.mem_comap,mem_job]
  by_cases hj : ∃ j, r ∈ slice p B j
  · obtain ⟨j,hj⟩ := hj
    simp only [cell_on _ _ _ _ _ hj, mem_slab] at hz ⊢
    choose x y hz using hz
    rw [show z = U.gen j ^ rounds σ B.h n • x + shade p (σ.k n*r*t) • y from funext hz,
      map_add,he,map_smul]
    intro i; exact ⟨_,_,rfl⟩
  · rw [cell_off _ _ _ _ _ (not_exists.mp hj)]
    exact fun _ => Submodule.mem_top

lemma relay_raise {R : Type} [CommRing R] (f : A →+* D) (x : Twist R A) :
    Work.relay R (RingOfIntegers.mapRingHom f) x = Twist.raise R f x := by
  induction x using Twist.induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | simple r x => rw [map_smul,map_smul,Twist.raise_inc]; rfl

lemma relay_id {R : Type} [CommRing R] (x : Twist R A) :
    Work.relay R (.id _) x = x := by
  induction x using Twist.induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | simple r x => rw [map_smul]; rfl

end

namespace Spread
variable {K L} (s : Spread K L) (c : Coords σ) (W : Wash p K) (B : FreqBox) (t : ℝ)

def fwLines : Lines L c K (s.copies c) :=
  fun _ => (s.fwList _).toAddMonoidHom

def bwLines : Lines K (s.copies c) L c :=
  fun _ => (s.bwList _).toAddMonoidHom

lemma fw_job :
    (W.raise (algebraMap K L)).job B c t ≤ Job.pull (s.fwLines c) (W.job B (s.copies c) t) := by
  let f := RingOfIntegers.mapRingHom (algebraMap K L)
  refine Wash.sub_pull _ _ _ _ _ fun j n k z => ?_
  have lin (x y) : s.fwLines c n (f x • y) = x • s.fwLines c n y := by
    rw [show f x • y = x • y from algebraMap_smul (𝓞 L) x y]
    exact (s.fwList _).map_smul ..
  have h := Work.act_relay _ _ f (.id _) lin (W.gen j ^ k) z
  rw [relay_raise,relay_id,map_pow] at h
  exact h

lemma bw_job :
    W.job B (s.copies c) t ≤ Job.pull (s.bwLines c) ((W.raise (algebraMap K L)).job B c t) := by
  let f := RingOfIntegers.mapRingHom (algebraMap K L)
  refine Wash.sub_pull _ _ _ _ _ fun j n k z => ?_
  have lin (x y) : s.bwLines c n (x • y) = f x • s.bwLines c n y := by
    rw [show f x • s.bwLines c n y = x • s.bwLines c n y from algebraMap_smul (𝓞 L) x _]
    exact (s.bwList _).map_smul ..
  have h := Work.act_relay _ _ (.id _) f lin (W.gen j ^ k) z
  rw [relay_raise,relay_id,map_pow] at h
  exact h

end Spread

section
variable {A D : Type} [Field A] [Field D] {c d : Coords σ} (e : Lines A c D d)

/-- A sequence of integer scalar multiplications. -/
def scal (A : Type) [Field A] (c : Coords σ) (q : ℕ → ℕ) : Lines A c A c :=
  fun n => q n • .id _

lemma scal_mem (q : ℕ → ℕ) {U : Job p A c} {n r z} :
    z ∈ Job.pull (scal A c q) U n r ↔ q n • z ∈ U n r := by
  rw [Job.pull,Submodule.mem_comap,scal,Work.act_nat]

lemma scal_pull_le {U : Job p A c} {V : Job p D d} (h : U ≤ Job.pull e V)
    (q : ℕ → ℕ) :
    Job.pull (scal A c q) U ≤ Job.pull e (Job.pull (scal D d q) V) := by
  intro n r z hz
  rw [Job.pull,Submodule.mem_comap,scal_mem,← map_nsmul]
  exact h n r ((scal_mem q).mp hz)

variable [NumberField A] [NumberField D] {M N : Radix σ}

def digitMap (e : Lines A c D d) (p : Nat.Primes) (x : ℝ) :
    digits A c p x ⟶ digits D d p x :=
  CountCat.ofAdd _ _ (dMap A c D d p le_rfl e)

def Digitizes (p : Nat.Primes) (e : Lines A c D d) (u : spool A c M ⟶ spool D d N) : Prop :=
  ∀ x, u ≫ digit D d N p x = digit A c M p x ≫ digitMap e p x

lemma digitizes_launch {q} (hq : ∀ᶠ n in σ.f, q n * M n ≤ N n) :
    Digitizes p (scal A c q) (launch A c M N q) := launch_digit A c hq p
end

namespace Spread
variable {K L} (s : Spread K L) (c : Coords σ) (p : Nat.Primes) (M : Radix σ)

instance (x : ℝ) : IsIso (digitMap (s.fwLines c) p x) :=
  inferInstanceAs (IsIso (s.toCopies c (pRadix σ p x)))

instance (x : ℝ) : IsIso (digitMap (s.bwLines c) p x) :=
  inferInstanceAs (IsIso (s.fromCopies c (pRadix σ p x)))

lemma digitizes_toCopies : Digitizes p (s.fwLines c) (s.toCopies c M) := s.digit_to c M p
lemma digitizes_fromCopies : Digitizes p (s.bwLines c) (s.fromCopies c M) := s.digit_from c M p

end BSD.H.Model.Spread

end OAI.NumberTheory.BirchSwinnertonDyer
