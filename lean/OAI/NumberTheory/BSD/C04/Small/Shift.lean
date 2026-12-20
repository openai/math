module

public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs

/-!
## The projective translation action on a unary theta series

For positive degree `n`, consider all the translations by `n`-torsion
(with a phase correction). The commutator pairing is perfect. This
gives a resolution identity which we'll use to get quantitative
spanning in the local metrics. We also track Galois transport, which
respects the operators up to roots of unity of order dividing `2*n`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.UnaryShift

open RankCircuits RankCircuits.EC ShaFiniteness Module

variable {n : ℕ} (E : Geo)

local notation "S" => Sects E 1 n
local notation "lift" => raiseS E 1 n

private lemma lifted (f : S) : E.T.Sec n 0 (lift f) := by
  simpa using mem_Sects.mp f.property

def shiftTop (t : Grid n) : S →ₗ[ℂ] (Z → ℂ) where
  toFun f x := lift f (x + t.up) / phase t.up x ^ n
  map_add' _ _ := by ext; simp [add_div]
  map_smul' _ _ := by ext; simp [mul_div_assoc]

lemma shiftTop_alt (t : Grid n) (f : S) (x : Z) :
    lift f (x + t.up) * phase ((n : ℤ) • t.up) x *
      phase (-((n : ℤ) • t.up)) x ^ 2 = shiftTop E t f x := by
  change _ = lift f (x + t.up) / phase t.up x ^ n
  rw [Bichar.neg_left, natCast_zsmul, Bichar.nsmul_left]
  mon_eq

lemma shiftTop_sec (t : Grid n) (f : S) :
    E.T.Sec (1 ^ 2 * n : ℕ) 0 (shiftTop E t f) := by
  rw [one_pow, one_mul]
  refine (((lifted E f).translate t.up).relabel (by simp [Grid.val_killed])).congr fun x => ?_
  rw [zero_add, zero_sub, shiftTop_alt]

def shiftLin (t : Grid n) : S →ₗ[ℂ] S :=
  ((lowerS E 1 n).comp (shiftTop E t)).codRestrict _
    fun f => Sects_lowerS (shiftTop_sec E t f)

lemma raisedLin (t : Grid n) (f : S) (x : Z) :
    lift (shiftLin E t f) x = lift f (x + t.up) / phase t.up x ^ n :=
  congrFun (raiseS_lowerS (shiftTop_sec E t f)) x

lemma shiftLin_inj (t : Grid n) : Function.Injective (shiftLin E t) := by
  intro f g h
  refine Subtype.ext (raiseS_injective E 1 n (funext fun x => ?_))
  replace h := congrArg (fun a : S => lift a (x-t.up)) h
  rw [raisedLin, raisedLin, sub_add_cancel] at h
  exact (div_left_inj' (by simp)).mp h

def shift (t : Grid n) : S ≃ₗ[ℂ] S :=
  LinearEquiv.ofBijective (shiftLin E t)
    ⟨shiftLin_inj E t, (shiftLin E t).surjective_of_injective (shiftLin_inj E t)⟩

lemma raised (t : Grid n) (f : S) (x : Z) :
    lift (shift E t f) x = lift f (x + t.up) / phase t.up x ^ n :=
  raisedLin E t f x

lemma comm (s t : Grid n) (f : S) :
    shift E s (shift E t f) = Grid.chi n t s • shift E t (shift E s f) := by
  refine Subtype.ext (raiseS_injective E 1 n (funext fun x => ?_))
  simp only [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply, smul_eq_mul, raised]
  rw [Grid.chi_def, pow_mul, Bichar.add_right, Bichar.add_right, phase_swap t.up s.up,
    add_right_comm x s.up]
  mon_eq

lemma fee [NeZero n] (w : World) (t : Grid n) (f : S) (P : Pt) :
    feeS E 1 n w (shift E t f) P = feeS E 1 n w f (P + t) := by
  have ht : IsOfFinAddOrder (pr t.up) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_neZero _, by simp [Grid.val_killed]⟩
  conv_lhs => rw [← pr_up P]
  rw [show P + (t : Pt) = pr (P.up + t.up) by simp, feeS_pr, feeS_pr, raised,
      map_div₀, map_pow, World.v_phase, one_pow, div_one, one_pow, one_mul,
      E.weight_translate, E.weight_tors w _ _ ht, mul_one]
  rw [E.weight_relabel w (z := 0) (t := 0 + (n:ℤ) • t.up) (by simp [Grid.val_killed])]

lemma trace (t : Grid n) (f : S) (P : Pt) :
    ∃ c : ℂ, c ≠ 0 ∧ E.T.trace n 0 (lift (shift E t f)) P.up =
      fun z => c * E.T.trace n 0 (lift f) (P + t).up z := by
  let v := (n:ℤ) • t.up
  let l := P.up + t.up - (P + t).up
  have A := E.T.trace_mul n 0 (0 + (n:ℤ) • t.up) (-v)
    (fun x => lift f (x + t.up) * phase ((n:ℤ) • t.up) x) (fun x => phase (-v) x ^ 2) P.up
  rw [Theta.trace_translate, Theta.trace_phase_sq _ (by simp [v, Grid.val_killed])] at A
  simp only [v, shiftTop_alt, add_zero, zero_add, add_neg_cancel] at A
  refine ⟨mult l (P + t).up ^ (n:ℤ) * phase v P.up * phase (-v) P.up ^ 2, by simp, ?_⟩
  rw [show lift (shift E t f) = shiftTop E t f from funext (raised E t f), A]
  rw [show P.up + t.up = l + (P+t).up from (sub_add_cancel ..).symm,
      E.T.trace_period (lifted E f).per (by simp [l])]
  funext
  dsimp [v]
  ring

lemma sup [NeZero n] (w : World) (t : Grid n) (f : S) :
    supS E n w (shift E t f) = supS E n w f := by
  simp only [supS, fee]
  exact (Equiv.addRight _).surjective.iSup_comp _

lemma shifted_value (f : S) (t : Grid n) (P : Pt) :
    (shift E t f).val P =
      f.val (P+t) * E.T.lead (P.up + t.up) ^ n /
        phase t.up P.up ^ n / E.T.lead P.up ^ n := by
  rw [eq_div_iff (by simp)]
  simpa [raiseS_apply] using raised E t f P.up

lemma galois (g : AutC) (f : S) (hf : ∀ P, f.val (E.auto g P) = g (f.val P)) :
    ∃ j : Equiv.Perm (Grid n), ∀ t, ∃ z : ℂ, z ^ (n * 2) = 1 ∧
      ∀ P, g ((shift E t f).val P) = z * (shift E (j t) f).val (E.auto g P) := by
  let j : Equiv.Perm (Grid n) :=
    (E.auto g).toEquiv.subtypeEquiv fun P => by
      change P ∈ grid n ↔ E.auto g P ∈ grid n
      rw [mem_grid, mem_grid, ← map_nsmul, map_eq_zero_iff _ (E.auto g).injective]
  refine ⟨j, fun t => ?_⟩
  let M (P : Pt) : E.Match g :=
    ⟨(P.up, (E.auto g P).up), show E.auto g (pr P.up) = pr (E.auto g P).up by simp⟩
  have hn : E.point (n • M t) = 0 := by
    rw [map_nsmul]
    change n • pr t.up = 0
    rw [Grid.pr_up, Grid.val_killed]
  refine ⟨E.ratio (M t) ^ n, ?_, fun P => ?_⟩
  · rw [pow_mul, ← pow_mul _ n n, ← pow_two, ← E.ratio_nsmul]
    exact E.ratio_sq hn
  · have hpol : E.polar g (M P) (M t) ^ n =
        g (phase t.up P.up) ^ n / phase (j t).up (E.auto g P).up ^ n := by
      rw [← Bichar.nsmul_right]
      change E.cross _ _ = _
      rw [E.cross_period _ hn, map_nsmul, map_nsmul E.second,
          Bichar.nsmul_left, Bichar.nsmul_left, map_pow]; rfl
    have hsum : g (E.T.lead (P.up + t.up)) =
        E.ratio (M P + M t) * E.T.lead ((E.auto g P).up + (j t).up) :=
      E.lead_ratio (M P + M t)
    have hp : g (E.T.lead P.up) = E.ratio (M P) * E.T.lead (E.auto g P).up :=
      E.lead_ratio (M P)
    simp only [shifted_value, map_div₀, map_mul, map_pow]
    rw [hsum, E.ratio_add, hp, mul_pow, mul_pow, hpol, ← hf, map_add,
      show E.auto g t = (j t : Pt) from rfl]
    mon_eq

def trPair (s : Grid n) : End ℂ S →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ S).comp
    (LinearMap.llcomp ℂ S S S (shift E s).symm.toLinearMap)

variable [NeZero n]

private lemma dim : finrank ℂ S = n := by
  rw [finrank_Sects] <;> simp [Nat.pos_of_neZero n]

open Classical in
lemma ortho (s t : Grid n) :
    trPair E s (shift E t).toLinearMap = if t = s then (n : ℂ) else 0 := by
  let A : End ℂ S := (shift E s).symm.toLinearMap.comp (shift E t).toLinearMap
  change LinearMap.trace ℂ S A = _
  split
  · rename_i h
    rw [show A = LinearMap.id by simp [A, h], LinearMap.trace_id, dim]
  · rename_i ne
    by_contra nz
    apply ne
    apply sub_eq_zero.mp
    refine (Grid.perfect n).detect _ fun u => ?_
    rw [Bichar.sub_left, div_eq_one_iff_eq (by simp)]
    apply mul_right_cancel₀ nz
    have e : Grid.chi n t u • A = Grid.chi n s u • (shift E u).conj A := by
      apply LinearMap.ext
      intro x
      apply (shift E s).injective
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]
      rw [LinearEquiv.conj_apply]
      simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      rw [← comm, LinearEquiv.apply_symm_apply, comm E u t, LinearEquiv.apply_symm_apply]
    apply_fun LinearMap.trace ℂ S at e
    rwa [map_smul, map_smul, LinearMap.trace_conj'] at e

lemma expand (A : End ℂ S) :
    (n : ℂ) • A = ∑ t : Grid n, trPair E t A • (shift E t).toLinearMap := by
  classical
  let M : End ℂ S →ₗ[ℂ] (Grid n → ℂ) := LinearMap.pi (trPair E)
  have h (s : Grid n) (c : Grid n → ℂ) :
      M (∑ t, c t • (shift E t).toLinearMap) s = n * c s := by
    simp [M, ortho, mul_comm]
  have hi : Function.Injective M := by
    have dim' : finrank ℂ (End ℂ S) = finrank ℂ (Grid n → ℂ) := by
      simp [Module.End, finrank_linearMap, dim, Grid.card, sq]
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := End ℂ S) (V₂ := Grid n → ℂ) (f := M) dim').mpr ?_
    intro y
    refine ⟨∑ t, (y t / n) • (shift E t).toLinearMap, funext fun s => ?_⟩
    rw [h s (fun t => y t / n), mul_div_cancel₀ _ (by simp [NeZero.ne n])]
  apply hi
  funext s
  rw [h s (fun t => trPair E t A), map_smul]
  rfl

lemma resolve (P : Pt) (x f : S) :
    (n * f.val P) • x =
    ∑ t : Grid n, ((shift E t).symm x).val P • shift E t f := by
  let l : S →ₗ[ℂ] ℂ := (LinearMap.proj P).comp (S).subtype
  have h (t : Grid n) : trPair E t (l.smulRight x) = ((shift E t).symm x).val P := by
    change LinearMap.trace ℂ S ((shift E t).symm.toLinearMap.comp (l.smulRight x)) =
      l ((shift E t).symm x)
    rw [← LinearMap.trace_smulRight]
    congr 1
    ext
    simp
  rw [mul_smul]
  change ((n : ℂ) • l.smulRight x) f = _
  rw [expand, LinearMap.sum_apply]
  simp [h]

lemma span (f : S) (hf : f ≠ 0) :
    Submodule.span ℂ (Set.range fun t : Grid n => shift E t f) = ⊤ := by
  obtain ⟨P, hp⟩ : ∃ P, f.val P ≠ 0 := by
    by_contra! h
    exact hf (Subtype.ext (funext h))
  rw [eq_top_iff]
  intro x _
  rw [← Submodule.smul_mem_iff _ (show (n : ℂ) * f.val P ≠ 0 by simp [hp, NeZero.ne n]), resolve]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

end OAI.NumberTheory.BSD.AG.UnaryShift
