module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Read

/-!
# Compatibility with the Jump polynomial lattice
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

variable {p : Nat.Primes} {I : Type}

/-- Translate a disc, accounting also for orientation of the marker. -/
def discBall (u : Bool) (d : Jump.Disc p) : Ball (Cp p) :=
  ⟨⟨xor u d.rev, d.c, d.integral⟩, d.r, d.nn⟩

namespace Grove

open Classical Jump.Mass

private def numbering (n : I → ℕ) (r : I → Bool) : Jump.Numbering I (Box n) :=
  ⟨n, Equiv.piCongrRight (fun i => if r i then Fin.revPerm else Equiv.refl _)⟩

private theorem pow_eq (n : I → ℕ) (r : I → Bool) (j : Box n) (i : I) :
    (numbering n r).pow j i = if r i then n i - (j i).val else (j i).val := by
  change ((if r i then Fin.revPerm else Equiv.refl _) (j i)).val = _
  cases r i <;> simp

private def forward (d : Jump.Disc p) : Jump.Disc p where
  rev := false
  c := d.c
  r := d.r
  e := 0
  integral := d.integral
  nn := d.nn
  forward _ := rfl
  backward h := by cases h

private theorem region (d : Jump.Disc p) (r : Bool) :
    (forward d).region = (discBall r d).disc p := by
  ext z
  simp [Jump.Disc.region, forward, Jump.Disc.num, Jump.Disc.den, discBall, Ball.disc]
  exact Iff.rfl

variable [Fintype I]

private theorem match_box (k : ℕ) (a : I → Marker.Ori) (r : I → Bool)
    {n : I → ℕ} (hn : ∀ i, (n i : ℝ) = (k : ℝ) * (a i).aperture)
    (g : Jump.Gauss p I) (y : ArrayPoly p n) :
    buildBox (expIdx (numbering n r).idx) y ∈ g.lat k ↔
    y ∈ testLat n (fun i => discBall (r i) (g.disc i)) (k * g.price a) := by
  let d (i : I) := g.disc i
  let c i := (d i).c
  let N := numbering n r
  let B i := discBall (r i) (d i)
  let r' i := (B i).center.rev
  let g' : Jump.Gauss p I := ⟨fun i => forward (d i), g.price a⟩
  let N' := numbering n r'
  have hc (i) : (d i).Near (c i) := by simp [Jump.Disc.Near, c]
  refine Iff.trans ?_ (Iff.trans (b := g'.Feasible a k N' c y) ?_ ?_ :
    g.Feasible a k N c y ↔ _)
  · rw [Jump.GA.feasible_iff N g c (show N.Exact a k from hn) hc]
    change (∀ z ∈ _, _ ≤ valp p (MvPolynomial.eval z _)) ↔ _
    simp [buildBox, MvPolynomial.eval_monomial, Finsupp.prod_fintype,
      expIdx_apply, Jump.Numbering.pow, N, Jump.GA.V]
  · have hp : g'.price a = g.price a := by simp [Jump.Gauss.price, g', forward]
    let e : Box n ≃ Box n := N.idx.trans N'.idx.symm
    have eo (j : Box n) (i : I) : N.oriented g.rev j i = N'.oriented g'.rev j i := by
      simp only [Jump.Numbering.oriented, Jump.Gauss.rev, N, N', g', forward, r', B, d, discBall, pow_eq]
      change (if (g.disc i).rev then n i - _ else _) = _
      cases r i <;> cases (g.disc i).rev <;> simp
      omega
    refine e.forall_congr fun j => ?_
    have he : N'.idx (e j) = N.idx j := N'.idx.apply_symm_apply _
    have hpow (i : I) : N'.pow (e j) i = N.pow j i := by
      rw [Jump.Numbering.pow, he]; rfl
    simp only [hp, Matrix.mulVec, dotProduct, Jump.Numbering.read, Matrix.of_apply,
      Jump.Gauss.weight, hpow, eo]
    exact Iff.rfl
  · rw [Jump.GA.feasible_iff N' g' c (show N'.Exact a k from hn)
      (fun i => hc i), mem_testLat]
    refine forall_congr' fun z => imp_congr ?_ ?_
    · change (∀ i, z i ∈ (forward (d i)).region) ↔ _
      refine forall_congr' fun i => ?_
      rw [region _ (r i)]
    · have v (i : I) (j : Box n) :
          (vec (r' i) (z i)).1 ^ (j i).val * (vec (r' i) (z i)).2 ^ (n i - (j i).val)
          = z i ^ N'.pow j i := by
        rw [pow_eq]
        cases r' i <;> simp [vec]
      change _ ↔ (k * g.price a : ℝ) ≤ -- coerced
        valp p (eval (fun i => vec (r' i) (z i)) y)
      simp only [eval, v]
      exact Iff.rfl

end Grove

open Grove Jump.Mass

/-- Identify the polynomial lattices for the same tests in both conventions.
The Jump dehomogenized disc can differ from the chart disc (notably the
ball about zero of radius bigger than 1); both read the same homogeneous
coefficient inequalities in shifted coordinates after accounting for
degree times denominator valuation in the price. -/
theorem bridge (p : Nat.Primes) [Fintype I] (k : ℕ) (a : I → Marker.Ori)
    {n : I → ℕ} (hn : ∀ i, (n i : ℝ) = (k : ℝ) * (a i).aperture) :
    ∃ f : MvPolynomial I (Cp p) →ₗ[Cp p] ArrayPoly p n,
    Set.BijOn f (Jump.cube p a k) (ballLat p n 0) ∧
    ∀ x ∈ Jump.cube p a k,
      (∀ d, x ∈ Jump.tailLat p a d k ↔ f x ∈ ballLat p n (k * d)) ∧
      (∀ g : Jump.Gauss p I, x ∈ g.lat k ↔ f x ∈ testLat n
        (fun i => discBall (a i).rev (g.disc i)) (k * g.price a)) := by
  classical
  let r i := (a i).rev
  let idx := expIdx (numbering n r).idx
  have hi : Indexing a k idx :=
    indexing_expIdx _ (fun i => by rw [← hn i, Nat.floor_natCast]; rfl)
  refine ⟨readBox p idx, ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩, ?_⟩
  · exact mem_ballLat_zero.mpr (fun j => hx.2 (idx j))
  · rw [← hi.build_read hx, ← hi.build_read hy, e]
  · exact ⟨_, hi.build_mem (mem_ballLat_zero.mp hy), hi.read_build y⟩
  · intro x hx
    refine ⟨fun d => ?_, fun g => ?_⟩
    · rw [mem_ballLat]; exact hi.read_floor hx _
    · exact (iff_of_eq (congrArg (· ∈ g.lat k) (hi.build_read hx).symm)).trans
        (match_box _ _ _ hn g _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
