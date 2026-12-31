module

public import OAI.GroupTheory.Langlands.GC.Tate.Absolute
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Reduction to a prime torsion test

On a profinite group, summing over a finite quotient shows every class has
finite order. For divisible coefficients, saturation at `p`
reduces to cocycles in the `p`-torsion: use a `p`-th root of the primitive.
Decompose such a cocycle along a basis. For a cocycle in a single cyclic
summand, we can enlarge this cyclic group to higher `p`-power order, so
it suffices to test for vanishing after such a change of coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Tate

open Function

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]

section Torsion
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [AddCommGroup A] in
private theorem period (f : G × G → A) (h : IsLocallyConstant f) :
    ∃ N : OpenNormalSubgroup G, ∀ x y : G × G, y.1 ∈ N → y.2 ∈ N → f (x * y) = f x := by
  have hopen : IsOpen {z : (G × G) × (G × G) | f (z.1 * z.2) = f z.1} :=
    ((h.comp_continuous continuous_mul).comp₂ (h.comp_continuous continuous_fst)
      Prod.mk) {p | p.1 = p.2}
  obtain ⟨s, t, -, ht, h₁, h₂, hs⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := 1)) hopen
      (by rintro ⟨x, y⟩ ⟨-, rfl : y = 1⟩; exact congrArg f (mul_one x))
  obtain ⟨u, v, hu, hv, hu1, hv1, huv⟩ := isOpen_prod_iff.mp ht 1 1 (h₂ rfl)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hu.inter hv) ⟨hu1, hv1⟩
  exact ⟨N, fun x y hy1 hy2 =>
    @hs (x, y) ⟨h₁ (Set.mem_univ x), huv ⟨(hN hy1).1, (hN hy2).2⟩⟩⟩

private theorem factor (c : G → G → A)
    (lc : IsLocallyConstant (uncurry c)) (hc : Cocycle c) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q)
      (_ : DiscreteTopology Q) (π : G →ₜ* Q) (a : Q → Q → A),
      Cocycle a ∧ ∀ x y, c x y = a (π x) (π y) := by
  obtain ⟨N, h⟩ := period _ lc
  let Q := G ⧸ N.toSubgroup
  let π : G →ₜ* Q := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let t : Q → G := Quotient.out
  have ht (q) : π (t q) = q := Quotient.out_eq q
  let a (x y) := c (t x) (t y)
  have ha (x y) : c x y = a (π x) (π y) := by
    let z := (t (π x), t (π y))
    have H := h z (z⁻¹ * (x, y))
      (QuotientGroup.eq.mp (ht _)) (QuotientGroup.eq.mp (ht _))
    rw [mul_inv_cancel_left] at H
    exact H
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, π, a, ?_, ha⟩
  intro x y z
  simpa only [ha, map_mul, ht] using hc (t x) (t y) (t z)

/-- Every class has finite order, by summing on a finite quotient. -/
private theorem torsion (c : G → G → A)
    (lc : IsLocallyConstant (uncurry c)) (hc : Cocycle c) :
    ∃ n : ℕ, 0 < n ∧ Boundary (fun x y => n • c x y) := by
  obtain ⟨Q, _, _, _, _, π, a, ha, heq⟩ := factor c lc hc
  let := Fintype.ofFinite Q
  let b (x) := ∑ y, a x y
  refine ⟨Fintype.card Q, Fintype.card_pos, b ∘ π, ?_, ?_⟩
  · exact fun s => (isOpen_discrete (b ⁻¹' s)).preimage π.continuous
  intro x y
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun z _ => ha (π x) (π y) z)
  have hm : ∑ z, a (π x) (π y * z) = ∑ z, a (π x) z :=
    Equiv.sum_comp (Equiv.mulLeft (π y)) _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, hm] at h
  beta_reduce
  rw [comp_apply, comp_apply, comp_apply, map_mul, heq, add_comm (b _)]
  exact h.symm

end Torsion

/-- Evaluation of a cyclic coefficient at a torsion point. -/
private def zmap (n : ℕ) (x : A) (hx : n • x = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom _ x, by simpa⟩

private theorem zmap_one (n : ℕ) (x : A) (hx : n • x = 0) : zmap n x hx 1 = x := by
  rw [← Int.cast_one, zmap, ZMod.lift_coe]
  simp

/-- The coefficient inclusion (for prime `p`). -/
@[no_expose] def raise (p d : ℕ) : ZMod p →+ ZMod (p ^ (d + 1)) :=
  zmap p (p ^ d • (1 : ZMod (p ^ (d + 1)))) (by
    rw [← mul_smul, ← pow_succ']
    exact ZModModule.char_nsmul_eq_zero _ _)

theorem raise_one (p d : ℕ) : raise p d 1 = (p ^ d : ℕ) • 1 := zmap_one ..

/-- Test cocycles with prime-order coefficients and allow a higher cyclic
coefficient when taking the boundary. -/
def PrimeTest (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q]
    (π : G →ₜ* Q) (a : Q → Q → ZMod p), Cocycle a → a 1 1 = 0 →
    ∃ d : ℕ, Boundary (fun x y => raise p d (a (π x) (π y)))

variable {B : Type} [AddCommGroup B] {c d : G → G → A}

omit [TopologicalSpace G] in
private theorem Cocycle.map (hc : Cocycle c) (f : A →+ B) :
    Cocycle (fun x y => f (c x y)) := by
  intro x y z
  simpa only [map_add] using congrArg f (hc x y z)

private theorem Boundary.map (hc : Boundary c) (f : A →+ B) :
    Boundary (fun x y => f (c x y)) := by
  obtain ⟨b, hb, h⟩ := hc
  exact ⟨_, hb.comp f, fun x y => by
    simpa only [comp_apply, map_add] using congrArg f (h x y)⟩

private theorem Boundary.const (x : A) : Boundary (fun (_ _ : G) => x) :=
  ⟨fun _ => x, IsLocallyConstant.const _, fun _ _ => rfl⟩

private theorem Boundary.add (hc : Boundary c) (hd : Boundary d) :
    Boundary (fun x y => c x y + d x y) := by
  obtain ⟨b, hb, h⟩ := hc
  obtain ⟨e, he, h'⟩ := hd
  refine ⟨fun x => b x + e x, hb.add he, ?_⟩
  intro x y
  beta_reduce
  rw [add_add_add_comm, h, h', add_add_add_comm]

private theorem Boundary.congr (hc : Boundary c) (h : ∀ x y, c x y = d x y) :
    Boundary d :=
  (funext fun x => funext (h x) : c = d) ▸ hc

private theorem Boundary.sum {I : Type} (s : Finset I) (c : I → G → G → A)
    (hc : ∀ i, Boundary (c i)) : Boundary (fun x y => ∑ i ∈ s, c i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Boundary.const (G := G) (0 : A)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hc i).add ih

private theorem extend (hA : Divisible A) (p : ℕ) [NeZero p] (k : ℕ)
    (f : ZMod p →+ A) : ∃ g : ZMod (p ^ (k + 1)) →+ A, ∀ z, g (raise p k z) = f z := by
  obtain ⟨x, hx⟩ := hA (p ^ k) (NeZero.ne _) (f 1)
  let g := zmap (p ^ (k + 1)) x (by
    rw [pow_succ', mul_smul, hx, ← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero])
  have h : g (raise p k 1) = f 1 := by
    rw [raise_one, map_nsmul, zmap_one, hx]
  refine ⟨g, fun z => ?_⟩
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  rw [← zsmul_one, map_zsmul, map_zsmul, map_zsmul, h]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

private theorem cyclic (H : PrimeTest G) (hA : Divisible A) (p : ℕ) [Fact p.Prime]
    (b : G → G → ZMod p) (lc : IsLocallyConstant (uncurry b)) (hb : Cocycle b)
    (f : ZMod p →+ A) : Boundary (fun x y => f (b x y)) := by
  obtain ⟨Q, _, _, _, _, π, a, ha, heq⟩ := factor b lc hb
  let c (x y) := a x y - a 1 1
  have h : Cocycle c := by
    intro x y z
    unfold c
    rw [sub_add_sub_comm, sub_add_sub_comm (a y z), ha]
  obtain ⟨k, hk⟩ := H p Q π c h (sub_self _)
  obtain ⟨g, hg⟩ := extend hA p k f
  refine ((hk.map g).add (Boundary.const (f (a 1 1)))).congr (fun x y => ?_)
  rw [hg, heq, ← map_add]
  unfold c
  rw [sub_add_cancel]

private theorem elementary (H : PrimeTest G) (hA : Divisible A) (p : ℕ) [Fact p.Prime]
    (b : G → G → B) (lc : IsLocallyConstant (uncurry b)) (hb : Cocycle b)
    (ht : ∀ x : B, p • x = 0) (f : B →+ A) : Boundary (fun x y => f (b x y)) := by
  classical
  -- Choose a basis of the elementary abelian group. Finitely many coordinates suffice.
  have := AddCommGroup.zmodModule ht
  let e := Module.Basis.ofVectorSpace (ZMod p) B
  let s := lc.range_finite.toFinset.biUnion (fun z => (e.repr z).support)
  refine (Boundary.sum s (fun i x y => f (e.repr (b x y) i • e i)) ?_).congr ?_
  · intro i
    let g : ZMod p →+ B := ⟨⟨(· • e i), zero_smul _ _⟩, fun _ _ => add_smul _ _ _⟩
    exact cyclic H hA p (fun x y => e.coord i (b x y)) (lc.comp (e.coord i))
      (hb.map (e.coord i).toAddMonoidHom) (f.comp g)
  · intro x y
    have incl : (e.repr (b x y)).support ⊆ s :=
      fun i hi => Finset.mem_biUnion.mpr ⟨_, (Set.Finite.mem_toFinset _).mpr
        ⟨(x, y), rfl⟩, hi⟩
    rw [← map_sum, ← Finset.sum_subset incl]
    · exact congrArg f (e.linearCombination_repr _)
    · exact fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]

private theorem torsion_cocycle (H : PrimeTest G) (hA : Divisible A) (p : ℕ) [Fact p.Prime]
    (lc : IsLocallyConstant (uncurry c)) (hc : Cocycle c)
    (ht : ∀ x y, p • c x y = 0) : Boundary c := by
  let M : AddSubgroup A := (nsmulAddMonoidHom p).ker
  let b (x y) : M := ⟨c x y, ht x y⟩
  exact elementary H hA p b
    ((IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
      ((IsLocallyConstant.iff_eventually_eq _).mp lc x).mono fun _ h => Subtype.ext h)
    (fun x y z => Subtype.ext (hc x y z)) (fun x => Subtype.ext x.property) M.subtype

private theorem saturate (H : PrimeTest G) (hA : Divisible A) (p : ℕ) [Fact p.Prime]
    (lc : IsLocallyConstant (uncurry c)) (hc : Cocycle c)
    (hp : Boundary (fun x y => p • c x y)) : Boundary c := by
  obtain ⟨b, hb, hb'⟩ := hp
  -- Subtract the boundary of a p-th root to obtain a cocycle in the p-torsion.
  choose g hg using hA p (NeZero.ne _)
  let t := g ∘ b
  have ht : IsLocallyConstant t := hb.comp _
  let d (x y) := t x + t y - t (x * y)
  have hd : Cocycle d := by
    intro x y z
    unfold d
    rw [mul_assoc]
    abel
  have ld : IsLocallyConstant (uncurry d) :=
    ((ht.comp_continuous continuous_fst).add
      (ht.comp_continuous continuous_snd)).sub (ht.comp_continuous continuous_mul)
  have h : Boundary (fun x y => c x y - d x y) := by
    refine torsion_cocycle H hA p (lc.sub ld) ?_ ?_
    · intro x y z
      beta_reduce
      rw [sub_add_sub_comm, sub_add_sub_comm (c y z), hc, hd]
    · intro x y
      change p • (c x y - (g (b x) + g (b y) - g (b _))) = 0
      rw [smul_sub, smul_sub, smul_add, hg, hg, hg, hb']
      abel
  have db : Boundary d := ⟨t, ht, fun _ _ => (sub_add_cancel _ _).symm⟩
  exact (h.add db).congr (fun _ _ => sub_add_cancel _ _)

theorem PrimeTest.vanishes (H : PrimeTest G) : Vanishes G := by
  intro A _ hA c lc hc
  obtain ⟨n, hn, hb⟩ := torsion c lc hc
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n = 1
    · exact hb.congr (by simp [hn'])
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hn'
    have : Fact p.Prime := ⟨hp⟩
    have hk := Nat.pos_of_mul_pos_left hn
    apply ih k (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk) hk
    refine saturate H hA p (lc.comp (k • ·)) (hc.map (nsmulAddMonoidHom k)) ?_
    exact hb.congr (fun _ _ => mul_smul _ _ _)

end OAI.GroupTheory.Langlands.GC.Tate
