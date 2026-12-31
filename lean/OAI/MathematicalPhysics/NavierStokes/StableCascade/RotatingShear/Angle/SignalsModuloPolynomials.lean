module

public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol

/-!
# Signals modulo polynomials

`ModPoly` records what remains of a signal after discarding arbitrary
polynomial pieces (in the angular variable), via a bound on the remainder.
It suffices to achieve any slightly worse error, and polynomial degree may
depend on the desired error. Thus `ModPoly f 0` is just restricted analyticity
(`IsTate f`).

For integration we use saturation once: joint near-internality on
interval × unit ball and a `ModPoly` bound on every slice already give
uniform polynomial approximation, of the same degree for all slices.

For detecting non-polynomial terms in sufficiently regular signals we use
high derivatives: `ModPoly` implies all sufficiently high derivatives are
small, by interpolation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear.Angle

open Analysis.AsymptoticField Set
open scoped Topology FastCol

variable [Scale]

/-- Unit ball. -/
def disk : Set 𝓡 := {q | ‖q‖ ≤ 1}

theorem disk_zero : (0 : 𝓡) ∈ disk := by simp [disk]
theorem disk_one : (1 : 𝓡) ∈ disk := by simp [disk]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Error bound modulo polynomials on the unit ball. -/
def ModPoly (f : 𝓡 → X) (m : ℝ) : Prop :=
  ∀ ε > m, ∃ n, TateApprox n ε f

variable {f g : 𝓡 → X} {m l : ℝ} {n : ℕ}

namespace ModPoly

theorem mono (h : ModPoly f m) (le : m ≤ l) : ModPoly f l :=
  fun _ he => h _ (le.trans_lt he)

theorem nonneg (h : ModPoly f m) : 0 ≤ m := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨_, h'⟩ := h _ he
  exact h'.nonneg

theorem congr (h : ModPoly f m) (eqn : EqOn g f disk) : ModPoly g m := by
  intro ε he
  obtain ⟨n, p, hp, hf⟩ := h ε he
  exact ⟨n, p, hp, fun q hq => by rw [eqn hq]; exact hf q hq⟩

theorem of_approx (h : TateApprox n m f) : ModPoly f m :=
  fun _ he => ⟨_, h.mono le_rfl he.le⟩

theorem zero : ModPoly (fun _ => (0 : X)) 0 :=
  (PolyFn.const _).isTate

theorem of_bound (h : ∀ q ∈ disk, ‖f q‖ ≤ m) : ModPoly f m :=
  of_approx (n := 0) ⟨_, PolyFn.zero, fun q hq => by rw [sub_zero]; exact h q hq⟩

theorem add [IsUltrametricDist X] (hf : ModPoly f m) (hg : ModPoly g l) :
    ModPoly (fun q => f q + g q) (max m l) := by
  intro ε he
  obtain ⟨j, p, hp, fp⟩ := hf ε (max_lt_iff.mp he).1
  obtain ⟨k, r, hr, gr⟩ := hg ε (max_lt_iff.mp he).2
  exact ⟨max j k, _, (hp.mono (le_max_left ..)).add (hr.mono (le_max_right ..)), fun q hq => by
    rw [add_sub_add_comm]
    exact um_add (fp q hq) (gr q hq)⟩

omit [Scale] in
theorem margin {c ε : ℝ} (h : c * m < ε) :
    ∃ δ, m < δ ∧ c * δ < ε := by
  have : Filter.Eventually (fun δ => c * δ < ε) (𝓝[>] m) :=
    (continuous_const.mul continuous_id').continuousWithinAt.eventually (gt_mem_nhds h)
  obtain ⟨_, hs, hm⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨_, hm, hs⟩

theorem map (hf : ModPoly f m) (A : X →ₗ[𝓡] Y) (hl : 0 ≤ l) (h : ∀ x, ‖A x‖ ≤ l * ‖x‖) :
    ModPoly (fun q => A (f q)) (l * m) := by
  intro ε he
  obtain ⟨δ, hm, hd⟩ := margin he
  obtain ⟨j, p, hp, fp⟩ := hf δ hm
  refine ⟨_, _, hp.map A, fun q hq => ?_⟩
  rw [← map_sub]
  exact (h _).trans ((mul_le_mul_of_nonneg_left (fp q hq) hl).trans hd.le)

theorem smul (hf : ModPoly f m) (z : 𝓡) :
    ModPoly (fun q => z • f q) (‖z‖ * m) :=
  hf.map ⟨⟨(z • ·), smul_add z⟩, smul_comm z⟩ (norm_nonneg z) (fun x => (norm_smul z x).le)

theorem neg (hf : ModPoly f m) : ModPoly (fun q => -f q) m := by simpa using hf.smul (-1)

theorem sub [IsUltrametricDist X] (hf : ModPoly f m) (hg : ModPoly g l) :
    ModPoly (fun q => f q - g q) (max m l) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul_q (hf : ModPoly f m) : ModPoly (fun q => q • f q) m := by
  intro ε he
  obtain ⟨j, p, hp, fp⟩ := hf ε he
  exact ⟨_, _, hp.smul_x, fun q hq => by
    rw [← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans (fp q hq)⟩

end ModPoly

variable {X₀ : ℕ → Type} [Model X X₀]

namespace ModPoly

/-! ### Uniformity and integration -/

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
variable {S : Set T} [ModelVectorSpace X X₀]

-- Simultaneously realize countably many closed lower bounds at one slice.
private theorem diagonal (hs : KSet S) {F : ℕ → T → 𝓡 → X}
    (hn : ∀ k, NearlyInternalOn (fun p => F k p.1 p.2) (S ×ˢ disk))
    {r : ℝ} (h : ∀ n, ∃ t ∈ S, ∀ k ≤ n, ∃ q ∈ disk, Real.exp r ≤ ‖F k t q‖) :
    ∃ t ∈ S, ∀ k, ∃ q ∈ disk, Real.exp r ≤ ‖F k t q‖ := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨s, hs, rfl⟩ := hs
  choose G g using hn
  let P := fun (k : ℕ) (u : ∀ i, T₀ i) =>
    (Ev i, u i ∈ s i) ∧ ∃ v : RepresentativeSequence ℝ,
      v ≼ scalePower 0 ∧ ¬(fun i => G k i (u i, v i)) ≺ scalePower r
  have closed : ∀ k, NClosed (P k) := by
    unfold P
    ns_closed
  have fin : ∀ n, ∃ u, ∀ k ≤ n, P k u := by
    intro n
    obtain ⟨t, ht, h⟩ := h n
    obtain ⟨u, hu, ru⟩ := ht
    refine ⟨u, fun k hk => ⟨hu, ?_⟩⟩
    obtain ⟨q, hq, h⟩ := h k hk
    obtain ⟨v, rv⟩ := exists_represents q
    have e := g k ⟨⟨u, hu, ru⟩, hq⟩ (ru.prod rv)
    exact ⟨v, rv.norm_le_exp_iff.mp (by rw [Real.exp_zero]; exact hq),
      fun w => h.not_gt (e.norm_lt_exp_iff.mpr w)⟩
  obtain ⟨u, hu⟩ := saturation closed fin
  obtain ⟨t, ru⟩ := hs _ (hu 0).1
  have ht : t ∈ shadow s := ⟨u, (hu 0).1, ru⟩
  refine ⟨t, ht, fun k => ?_⟩
  obtain ⟨v, hv, h⟩ := (hu k).2
  obtain ⟨q, rv⟩ := poly_iff_represents (X := 𝓡) |>.mp hv.polyGrowth
  have hq : q ∈ disk := by
    change ‖q‖ ≤ 1
    simpa using rv.norm_le_exp_iff.mpr hv
  have e := g k ⟨ht, hq⟩ (ru.prod rv)
  exact ⟨q, hq, le_of_not_gt (fun w => h (e.norm_lt_exp_iff.mp w))⟩

private theorem poly_regular (h : PolyFn n f) : Regular f := by
  obtain ⟨c, rfl⟩ := h
  exact .sum fun i _ => .smul (.pow .id i) (.const _)

private def node (n : ℕ) (i : Fin n) : 𝓡 := i.val

private theorem node_ok (n : ℕ) : UnitNodes (node n) :=
  unitNodes_natCast.comp Fin.val_injective

private def remainder (n : ℕ) (f : 𝓡 → X) (q : 𝓡) : X :=
  f q - ∑ i, Tate.cardinal (node n) i q • f (node n i)

include X₀

private theorem remainder_iff : TateApprox n m f ↔ ∀ q ∈ disk, ‖remainder n f q‖ ≤ m := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  refine ⟨fun h q hq => h.interpolate (node_ok _) hq, fun h => ?_⟩
  exact ⟨_, Tate.poly_interp (node n) (f ∘ node n), h⟩

-- The bad approximability of one slice at some degree is witnessed by
-- a large interpolation remainder at that degree, hence also at all lower
-- degrees (at possibly different points). These remainders are NI, so if
-- bad slices exist to unbounded degree, we can use diagonalization.
private theorem uniform (hs : KSet S) {F : T → 𝓡 → X}
    (hn : NearlyInternalOn (fun p => F p.1 p.2) (S ×ˢ disk)) (hf : ∀ t ∈ S, ModPoly (F t) m)
    (hm : m < l) :
    ∃ n, ∀ t ∈ S, TateApprox n l (F t) := by
  have hrem (k : ℕ) : NearlyInternalOn (fun p => remainder k (F p.1) p.2) (S ×ˢ disk) :=
    hn.sub (.sum fun i _ => ((poly_regular (Tate.poly_cardinal _ i)).ni.after (.snd .id)).smul
      (hn.holdRight ((node_ok k).norm_le i)).liftLeft)
  by_contra! hi
  have el : Real.exp (Real.log l) = l := by
    obtain ⟨t, ht, _⟩ := hi 0
    exact Real.exp_log ((hf t ht).nonneg.trans_lt hm)
  obtain ⟨t, ht, bad⟩ := diagonal (F := fun k t => remainder k (F t)) hs hrem
    (r := Real.log l) (by
      intro n
      obtain ⟨t, ht, h⟩ := hi n
      refine ⟨t, ht, fun k hk => ?_⟩
      rw [el]
      by_contra! hh
      exact h ((remainder_iff.mpr (fun q hq => (hh q hq).le)).mono hk le_rfl))
  obtain ⟨δ, hd, hd'⟩ := exists_between hm
  obtain ⟨n, hn⟩ := hf t ht δ hd
  obtain ⟨q, hq, h⟩ := bad n
  rw [el] at h
  exact hd'.not_ge (h.trans (remainder_iff.mp hn q hq))

variable {a b : 𝓡}

/-- Modulo-polynomial bounds carry through integration of jointly
nearly-internal functions. -/
theorem ci {F : 𝓡 → 𝓡 → X} (hn : NearlyInternalOn (fun p => F p.1 p.2) (uIcc a b ×ˢ disk))
    (hf : ∀ t ∈ uIcc a b, ModPoly (F t) m) :
    ModPoly (fun q => intervalIntegral a b (fun t => F t q)) (‖b - a‖ * m) := by
  intro ε he
  obtain ⟨δ, hm, hd⟩ := margin he
  obtain ⟨n, h⟩ := uniform kSet_uIcc hn hf hm
  refine ⟨n, (remainder_iff.mpr (fun q hq => ?_)).mono le_rfl hd.le⟩
  have hf' (i : Fin n) := hn.holdRight ((node_ok n).norm_le i)
  have hg (i) (_ : i ∈ Finset.univ) :=
    (NearlyInternalOn.const (Tate.cardinal (node n) i q)).smul (hf' i)
  have k := norm_intervalIntegral_le ((hn.holdRight hq).sub (.sum hg))
    (fun t ht => remainder_iff.mp (h t ht) q hq)
  rw [intervalIntegral_sub (hn.holdRight hq) (.sum hg), intervalIntegral_sum hg] at k
  simp_rw [intervalIntegral_smul (hf' _)] at k
  exact k

end ModPoly

/-! ### High derivative criterion -/

local notation "D" => dirDerivWithin univ (1 : 𝓡)

/-- All derivatives bounded, variable and directions of norm at most `r`. -/
structure DiskBdd (f : 𝓡 → X) (r : ℝ) : Prop where
  reg : Regular f
  bdd : ∃ A, ∀ q, ‖q‖ ≤ r → JetBound {v | ‖v‖ ≤ r} f q A

variable [ModelVectorSpace X X₀] {r : ℝ}

namespace DiskBdd

omit [ModelVectorSpace X X₀] in
theorem const (x : X) : DiskBdd (fun _ => x) r :=
  ⟨.const _, _, fun _ _ => JetBound.const _⟩

theorem id : DiskBdd (fun q => q) r :=
  ⟨.id, r, fun _ hq => JetBound.id hq (fun _ hv => hv)⟩

theorem sub (hf : DiskBdd f r) (hg : DiskBdd g r) :
    DiskBdd (fun q => f q - g q) r := by
  obtain ⟨_, hf'⟩ := hf.bdd
  obtain ⟨_, hg'⟩ := hg.bdd
  exact ⟨hf.reg.sub hg.reg, _, fun q hq => (hf' q hq).sub (hg' q hq)⟩

theorem add (hf : DiskBdd f r) (hg : DiskBdd g r) :
    DiskBdd (fun q => f q + g q) r := by
  obtain ⟨_, hf'⟩ := hf.bdd
  obtain ⟨_, hg'⟩ := hg.bdd
  exact ⟨hf.reg.add hg.reg, _, fun q hq => (hf' q hq).add (hg' q hq)⟩

theorem smul {a : 𝓡 → 𝓡} (ha : DiskBdd a r) (hf : DiskBdd f r) :
    DiskBdd (fun q => a q • f q) r := by
  obtain ⟨_, ha'⟩ := ha.bdd
  obtain ⟨_, hf'⟩ := hf.bdd
  exact ⟨ha.reg.smul hf.reg, _, fun q hq => (ha' q hq).smul (hf' q hq)⟩

theorem mul {a b : 𝓡 → 𝓡} (ha : DiskBdd a r) (hb : DiskBdd b r) :
    DiskBdd (fun q => a q * b q) r := ha.smul hb

omit [ModelVectorSpace X X₀] in
theorem diff (hf : DiskBdd f 1) : DiskBdd (D f) 1 := by
  obtain ⟨_, hf'⟩ := hf.bdd
  exact ⟨hf.reg.gcd _, _, fun q hq => (hf' q hq).cd disk_one⟩

end DiskBdd

private theorem DiskBdd.poly (h : PolyFn n f) : DiskBdd f r := by
  induction n generalizing f with
  | zero => rw [h.eq_zero]; exact const _
  | succ n ih =>
    obtain ⟨a, g, hg, rfl⟩ := h.succ
    exact (id.smul (ih hg)).add (const a)

omit [ModelVectorSpace X X₀] in
private theorem diff_q (hf : Regular f) : D (fun q => q • f q) = fun q => f q + q • D f q := by
  funext q
  rw [RegularOn.id.gcdr.dirDerivWithin_smul hf.gcdr, dirDerivWithin_id_univ, one_smul]

include X₀ in
private theorem poly_diff (h : PolyFn (n + 1) f) : PolyFn n (D f) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a, g, hg, rfl⟩ := h.succ
    rw [hg.eq_zero]
    simp only [smul_zero, zero_add]
    rw [show D (fun _ => a) = (fun _ => 0) from funext fun _ => dirDerivWithin_const ..]
    exact .zero
  | succ n ih =>
    obtain ⟨a, g, hg, rfl⟩ := h.succ
    have rg := ModPoly.poly_regular hg
    have e : D (fun q => q • g q + a) = D (fun q => q • g q) :=
      funext fun _ => dirDerivWithin_add_const ..
    rw [e, diff_q rg]
    exact hg.add (ih hg).smul_x

-- If f is close to a polynomial, its derivative is close to the
-- polynomial's derivative: apply interpolation to their difference.
private theorem approx_diff (h : TateApprox n m f) (hf : DiskBdd f 1) :
    TateApprox (n - 1) m (D f) := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨D p, poly_diff (hp.mono (by omega)), fun q hq => ?_⟩
  have bp : DiskBdd p 1 := .poly hp
  have b := hf.sub bp
  obtain ⟨_, hb⟩ := b.bdd
  have e := b.reg.interp isOpen_univ (subset_univ _) (JetThick.box 1).step hb h q hq
  rw [← hf.reg.gcdr.dirDerivWithin_sub bp.reg.gcdr]
  exact (e.cd disk_one).norm

theorem ModPoly.diff (h : ModPoly f m) (hf : DiskBdd f 1) : ModPoly (D f) m := by
  intro ε he
  obtain ⟨_, hp⟩ := h ε he
  exact ⟨_, approx_diff hp hf⟩

/-- Derivative value at zero. -/
def moment (k : ℕ) (f : 𝓡 → X) : X :=
  cds univ (List.replicate k 1) f 0

theorem moment_zero (f : 𝓡 → X) : moment 0 f = f 0 := rfl

theorem moment_succ (f : 𝓡 → X) (k : ℕ) : moment (k + 1) f = moment k (D f) := by
  simp only [moment, List.replicate_add, cds_append]
  rfl

section
omit [ModelVectorSpace X X₀]

theorem moment_add (hf : Regular f) (hg : Regular g) (k : ℕ) :
    moment k (fun q => f q + g q) = moment k f + moment k g :=
  hf.gcdr.cds_add hg.gcdr _

theorem moment_sub (hf : Regular f) (hg : Regular g) (k : ℕ) :
    moment k (fun q => f q - g q) = moment k f - moment k g :=
  hf.gcdr.cds_sub hg.gcdr _

end

theorem moment_mul {f : 𝓡 → 𝓡} (hf : Regular f) (c : 𝓡) (k : ℕ) :
    moment k (fun q => c * f q) = c * moment k f :=
  hf.gcdr.cds_const_smul _ _

theorem moment_q {f : 𝓡 → 𝓡} (hf : Regular f) (k : ℕ) :
    moment (k + 1) (fun q => q * f q) = (k + 1) * moment k f := by
  have aux {f : 𝓡 → 𝓡} (hf : Regular f) : D (fun q => q * f q) = fun q => f q + q * D f q :=
    diff_q hf
  induction k generalizing f with
  | zero => rw [moment_succ, aux hf]; simp [moment_zero]
  | succ k ih =>
    have df := hf.gcd 1
    rw [moment_succ, aux hf, moment_add hf (.mul .id df), ih df, moment_succ f k]
    push_cast
    ring

/-- High derivative criterion. -/
theorem ModPoly.high (h₀ : ModPoly f m) (hf : DiskBdd f 1) (hm : m < l) :
    ∃ n, ∀ k ≥ n, ‖moment k f‖ ≤ l := by
  obtain ⟨n, h⟩ := h₀ _ hm
  clear h₀
  refine ⟨n, fun k hk => ?_⟩
  induction k generalizing n f with
  | zero =>
    have := Nat.eq_zero_of_le_zero hk
    subst n
    obtain ⟨p, hp, e⟩ := h
    rw [moment_zero]
    simpa [hp.eq_zero] using e 0 disk_zero
  | succ k ih =>
    rw [moment_succ]
    exact ih hf.diff _ (approx_diff h hf) (by omega)

/-- If the disk is even a little larger, the signal
is null modulo polynomials. -/
theorem DiskBdd.tate (hf : DiskBdd f r) (hr : 1 < r) : ModPoly f 0 := by
  obtain ⟨A, hA⟩ := hf.bdd
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨v, hv⟩ := exists_norm_col_eq hr₀
  have hz : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ hr₀)
  have o : IsOpen {q : 𝓡 | ‖q‖ < r} := isOpen_lt continuous_norm continuous_const
  have b := BDisc.of_cjet_line (x := 0) (v := v) o hf.reg.onSet
    (fun q hq => hA q (show ‖q‖ < r from hq).le) hv.le (fun t ht => by
      change ‖_‖ < _
      rw [zero_add, norm_smul, hv]
      exact mul_lt_of_lt_one_left hr₀ ht)
  have h : ‖v⁻¹‖ < 1 := by rw [norm_inv, hv]; exact inv_lt_one_of_one_lt₀ hr
  simpa [smul_eq_mul, mul_comm v⁻¹, hz] using! b.tate h

end StableCascade.RotatingShear.Angle

end

end OAI.MathematicalPhysics.NavierStokes
