module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Act

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

open IsUltrametricDist

variable {E : Type} [NormedAddCommGroup E]

open PadicInt in
private lemma anti [NormedSpace ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
    (f : C(ℤ_[p], E)) : ∃ F : C(ℤ_[p], E), F 0 = 0 ∧ ∀ x, F (x+1) - F x = f x := by
  let := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
  let : IsBoundedSMul ℤ_[p] E := .of_norm_smul_le fun a x =>
    norm_smul_le (a : ℚ_[p]) x
  let a : ℕ → E | 0 => 0 | n+1 => (fwdDiff 1)^[n] f 0
  have ha : Tendsto a atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp (fwdDiff_tendsto_zero f)
  let F : C(ℤ_[p], E) := mahlerSeries a
  refine ⟨F, fwdDiff_mahlerSeries (p:=p) ha 0, ?_⟩
  let g : C(ℤ_[p], E) := ⟨fun x => F (x+1) - F x, by fun_prop⟩
  suffices g = f from DFunLike.congr_fun this
  apply (mahlerEquiv E).injective
  ext n
  rw [mahlerEquiv_apply, mahlerEquiv_apply]
  change (fwdDiff 1)^[n] (fwdDiff 1 F) 0 = a (n+1)
  exact fwdDiff_mahlerSeries (p:=p) ha (n+1)

lemma cyc_ind {P : Gp p → Prop} (closed : IsClosed {g | P g})
    (one : P 1) (step : ∀ g, P g → P (g * gamma p))
    (hstep : ∀ g k, k ∈ H' p → P g → P (g*k)) (g) : P g := by
  refine closure_minimal ?_ closed (cyc_dense p g)
  rintro _ ⟨n, k, hk, rfl⟩
  apply hstep _ _ hk
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ]; exact step _ ih

namespace Act

variable (A : Act (Gp p) E)

def Fixed (x : E) : Prop := ∀ g ∈ H' p, A.a g x = x

private lemma orbit {x : E} (hx : A.Fixed x) :
    ∃ f : C(ℤ_[p], E), ∀ g, f (cycExp p g) = A.a g x := by
  choose s hs using cycExp_surjective p
  let f y := A.a (s y) x
  have hf (g) : f (cycExp p g) = A.a g x := by
    dsimp [f]
    set k := g⁻¹ * s (cycExp p g)
    have h : s (cycExp p g) = g * k := by simp [k]
    have e := hs (cycExp p g)
    rw [h, cycExp_mul, add_eq_left, cycExp_zero_iff] at e
    rw [h, A.mul, hx k e]
  refine ⟨⟨f, ?_⟩, hf⟩
  have c := continuous_cycExp p
  rw [(c.isClosedMap.isQuotientMap c (cycExp_surjective p)).continuous_iff]
  simp only [Function.comp_def,hf]
  fun_prop

/-- Characterization of a continuous cocycle inflated from the
cyclotomic quotient, taking the value x on gamma. -/
structure Infl (x : E) (f : C(Gp p,E)) : Prop where
  cross : A.Cross f
  low (g) : g ∈ H' p → f g = 0
  val : f (gamma p) = x

variable {A}

lemma Infl.step {x} {f} (h : A.Infl x f) (g) :
    f (g * gamma p) = f g + A.a g x := by rw [h.cross, h.val]

lemma Infl.flat {x} {f} (h : A.Infl x f) (g k) (hk : k ∈ H' p) :
    f (g*k) = f g := by rw [h.cross, h.low k hk, map_zero, add_zero]

lemma Infl.unique {x} {f d} (h : A.Infl x f) (h' : A.Infl x d) :
    f = d := by
  apply ContinuousMap.ext
  apply cyc_ind (isClosed_eq f.continuous d.continuous)
  · rw [h.low _ (H' p).one_mem, h'.low _ (H' p).one_mem]
  · intro g ih
    rw [h.step, h'.step, ih]
  · intro g k hk ih
    rw [h.flat g k hk, h'.flat g k hk, ih]

lemma Infl.fixed {x} {f} (h : A.Infl x f) : A.Fixed x := by
  intro k hk
  set g := gamma p
  have hp : g⁻¹ * k * g ∈ H' p := Subgroup.Normal.conj_mem' inferInstance k hk g
  have e := h.flat g _ hp
  rw [← mul_assoc, mul_inv_cancel_left, h.step, h.low k hk, h.val, zero_add] at e
  exact e

lemma Fixed.infl_delta {x} (hx : A.Fixed x) :
    A.Infl (A.a (gamma p) x - x) (A.δ x) :=
  ⟨A.cross_delta x, fun g hg => sub_eq_zero.mpr (hx g hg), rfl⟩

lemma Infl.add {x y} {f d} (h : A.Infl x f) (h' : A.Infl y d) :
    A.Infl (x+y) (f+d) where
  cross g k := by
    simp only [ContinuousMap.add_apply, map_add, h.cross g k, h'.cross g k]
    abel
  low g hg := by simp [h.low g hg, h'.low g hg]
  val := by simp [h.val,h'.val]

lemma Infl.map {F : Type} [NormedAddCommGroup F] {D : Act (Gp p) F}
    {x} {f} (h : A.Infl x f) (l : E →+ F)
    (comm : ∀ g x, l (A.a g x) = D.a g (l x))
    (d : C(Gp p,F)) (hd : ∀ g, d g = l (f g)) :
    D.Infl (l x) d where
  cross g k := by rw [hd,hd,hd,h.cross,map_add,comm]
  low g hg := by rw [hd,h.low g hg,map_zero]
  val := by rw [hd,h.val]

/-- A norm assumption we make only for estimates. -/
def Tight (A : Act (Gp p) E) : Prop := ∀ g x, ‖A.a g x‖ ≤ ‖x‖

lemma Infl.bound [IsUltrametricDist E] {x} {f} (h : A.Infl x f)
    (ht : A.Tight) : ‖f‖ ≤ ‖x‖ := by
  rw [f.norm_le (norm_nonneg _)]
  apply cyc_ind (isClosed_le (by fun_prop) continuous_const)
  · simp [h.low _ (H' p).one_mem]
  · intro g ih
    rw [h.step]
    exact (norm_add_le_max ..).trans (max_le ih (ht g x))
  · intro g k hk ih
    rwa [h.flat g k hk]

lemma Fixed.exists_infl [IsUltrametricDist E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] {x} (hx : A.Fixed x) :
    ∃ f, A.Infl x f := by
  obtain ⟨o, ho⟩ := A.orbit hx
  obtain ⟨F, hz, hF⟩ := anti o
  let f : C(Gp p,E) := ⟨fun g => F (cycExp p g), by fun_prop⟩
  have step (g) : f (g * gamma p) = f g + A.a g x := by
    change F _ = F _ + _
    rw [cycExp_mul, cycExp_gamma, add_comm (F _), ← sub_eq_iff_eq_add, hF, ho]
  have flat (g k) (hk : k ∈ H' p) : f (g*k) = f g := by
    change F _ = F _
    rw [cycExp_mul, (cycExp_zero_iff p k).mpr hk, add_zero]
  have one : f 1 = 0 := by change F _ = _; rw [cycExp_one,hz]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro g
    apply cyc_ind (isClosed_eq (by fun_prop) (by fun_prop))
    · rw [mul_one, one, map_zero, add_zero]
    · intro k ih
      rw [← mul_assoc, step, step, ih, A.mul, map_add, add_assoc]
    · intro k r hr ih
      rw [← mul_assoc, flat _ r hr, flat _ r hr, ih]
  · intro k hk
    simpa [one] using flat 1 k hk
  · simpa [one, A.one] using step 1

end Act

lemma cap_add {F : Type*} [SeminormedAddCommGroup F] [IsUltrametricDist F]
    {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (norm_add_le_max ..).trans (max_le hx hy)

lemma cap_sub {F : Type*} [SeminormedAddCommGroup F] [IsUltrametricDist F]
    {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact cap_add hx ((norm_neg _).trans_le hy)

namespace Act

variable {A : Act (Gp p) E} [IsUltrametricDist E] {J : Band} {b : ℝ}

lemma norm_delta (ht : A.Tight) (x) : ‖A.δ x‖ ≤ ‖x‖ :=
  ((A.δ x).norm_le (norm_nonneg _)).mpr fun g => cap_sub (ht g x) le_rfl

lemma compact_low : CompactSpace (H' p) := isCompact_iff_compactSpace.mp
  (IsClosed.isCompact (inferInstance : IsClosed (H' p : Set (Gp p))))

/-- Every cocycle with soft coefficients is inflated plus a coboundary;
even the coboundary primitive has a norm estimate. -/
lemma Soft.split [CompleteSpace E] (S : (A.sub (H' p)).Soft J b)
    {f : C(Gp p,E)} (hf : A.Cross f) (η : ℝ) (hη : 1 < η) :
    ∃ y x, A.Infl x (f - A.δ y) ∧ ‖y‖ ≤ b * η * ‖f‖ := by
  have : CompactSpace (H' p) := compact_low
  let d : C(H' p,E) := ⟨fun g => f g, by fun_prop⟩
  obtain ⟨y, hy, ny⟩ := S.solve le_rfl η hη d (fun g k => hf g k)
  have hd : ‖d‖ ≤ ‖f‖ := (d.norm_le (norm_nonneg _)).mpr fun g => f.norm_coe_le_norm g
  refine ⟨y, _, ⟨A.cross_sub hf (A.cross_delta y), ?_, rfl⟩, ?_⟩
  · intro g hg
    exact sub_eq_zero.mpr (DFunLike.congr_fun hy.symm ⟨g,hg⟩)
  · exact ny.trans (mul_le_mul_of_nonneg_left hd
      (mul_nonneg S.nonneg (zero_lt_one.trans hη).le))

end Act

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
