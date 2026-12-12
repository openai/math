module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Implementation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Join
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.MaskPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonSector
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonTaper

/-!
# Finite comparisons for probes

Prove both comparison rules for a tariff realizing the supremum
of implementation rates. This is the vector version needed here of
`t:prules`, parts (3) and (4).
-/

/-! ## Comparing to finite read prices -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Bose

variable {R E κ ι : Type} [CommRing R]

/-- Span of a finite set carrying the value, plus implicit center. -/
private lemma read_span {X} (T : Bose R E X) {s : Finset Plane} {z : E → R}
    (h : ∀ v ∈ s, T.label.center.Has v z) :
    T.Read (Signal.C z) (Profile.span s).toPL := by
  classical
  let u := insert (0 : Plane) s
  let f (v : Plane) := Pair.pl ⟨v, 0⟩
  refine (Read.sup' (s := u) (Finset.insert_nonempty ..) (f := f) ?_).mono ?_
  · refine fun v hv => .tap (.has ?_)
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun _ _ e => congrArg z (e.2 rfl)
    · exact h v hv
  · intro P
    rw [PL.sup'_apply]
    have hv (v) (hv : v ∈ u) := Finset.le_sup' (f := fun v => f v P) hv
    refine (Cell.support_hull_le s).mpr ⟨?_, ?_⟩
    · simpa only [f, Pair.pl_apply, Pair.mk_apply, inner_zero_left, add_zero, zero_add]
        using hv _ (Finset.mem_insert_self ..)
    · intro v hv'
      simpa only [f, Pair.pl_apply, Pair.mk_apply, add_zero, zero_add]
        using hv _ (Finset.mem_insert_of_mem hv')

/-- After a finite read we have, in particular, a Bose read of
each genuine component on that profile. -/
private lemma read_lane [Finite ι] [Nonempty ι] (V : View Plane E)
    (z : E → κ → R) (s : ι → Finset Plane) (k : κ) :
    (Bose.empty R (V.read z s)).Read
      (Signal.C ((fun e => z e k) ∘ Shares.base)) (Profile.mask s).toPL := by
  let := Fintype.ofFinite ι
  have e : (fun e => z e k) ∘ Shares.base =
      ∑ i, fun l : Shares ι z => l.part i k := by
    funext l
    rw [Function.comp_apply, ← l.sum_part, finsum_eq_sum_of_fintype,
      Finset.sum_apply, Finset.sum_apply]
  rw [e, map_sum]
  refine .sum fun i _ => (read_span _ ?_).mono (Profile.mask_le s i)
  intro v hv _ _ h
  exact congrFun (V.has_read_part z s i v hv h.1) k

end Bose

namespace Probes.Tariff

variable [FiniteRead] [Mask.Law]
    {K E κ : Type} [Field K] [Finite E] [Nonempty E] [Finite κ]
    {T : View Plane E}

/-- Joint price bound, arguing as in the sector inequality:
over the read label extension, the price increases by at least
the baseline. -/
private lemma add_baseline_le_maskPrice
    {G α ι : Type} [AddCommGroup G] [Finite G] [Finite α] [Finite ι] [Nonempty ι]
    (J : ColdPrice K) {t : ℝ} (ht : 0 < t)
    {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0)
    (x : α → E → K) (z : E → G) (s : ι → Finset Plane) :
    J.pricing.maskPrice t T M x + J.baseline G s ≤
      J.pricing.maskPrice t (T.read z s) M (fun i => x i ∘ Shares.base) := by
  let := Fintype.ofFinite α
  have h := (T.maskBose M x).press_add_baseline_le z s J t
  rw [View.comap_maskBose] at h
  change _ ≤ ((T.read z s).maskBose M (fun i => x i ∘ Shares.base)).press _ _ at h
  rwa [J.pricing.press_maskBose ht _ hM, J.pricing.press_maskBose ht _ hM,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_right_comm, add_le_add_iff_right] at h

/-- A dominating finite read pays for the probe cost (vector version). -/
public theorem cost_le_readCost
    {q : ℕ} [Fact q.Prime] {D : Tariff q T} {J : ColdPrice (ZMod q)}
    (h : D.Realizes J)
    (z : E → κ → ZMod q) {f : PL} {F : Profile}
    (hf : IsProbe f) (hF : ∀ P, f P ≤ F P) :
    D.cost (singleBand z f) ≤ J.readCost T z F := by
  obtain ⟨ι, _, _, s, rfl⟩ := F.exists_mask
  rw [J.readCost_mask]
  have hg := Good.singleBand z hf
  apply (h _ hg).2
  rintro _ ⟨t, ht, α, _, M, x, himpl, rfl⟩
  have hM := himpl.neg hg
  rw [Price.maskCost, sub_right_comm, sub_le_sub_iff_right, le_sub_iff_add_le]
  refine (add_baseline_le_maskPrice J ht hM x z s).trans ?_
  -- After the read all masks are free.
  rw [← EReal.coe_le_coe_iff, J.pricing.coe_maskPrice ht _ hM]
  refine (Bose.normPress_le_base_of_read _ _ ht _ _ _ ?_).trans_eq
    ((Bose.Law.at_scale J.pricing ht).press_empty _)
  intro a
  obtain ⟨g, ⟨i, hi⟩, δ, hδ, he⟩ := himpl a
  obtain ⟨hx, rfl⟩ := Prod.mk.inj hi
  rw [← hx]
  exact ⟨_, Bose.read_lane T z s i, (hM a).trans_le ((Profile.mask s).nonneg 0), fun P =>
    (he P).trans ((sub_le_self _ hδ.le).trans (hF P))⟩

end Probes.Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Probe band filling a deficit; completion to exact copies -/

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E κ : Type}
    [Finite E] [Nonempty E] [Finite κ] {T : View Plane E}
    {J : ColdPrice (ZMod q)} {D : Tariff q T}
    {v : Plane} {f : PL} {δ A : ℝ}

/-- Covering with margin. The single probe band itself pays for copying. -/
private theorem le_of_cover (h : D.Realizes J)
    (hf : IsProbe f) (hδ : 0 < δ) (hA : 0 < A)
    (hc : FrobCover q (fun P => f P - δ) v A)
    (x : E → κ → ZMod q) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost (singleBand x f) := by
  let := Fintype.ofFinite κ
  let z (i) (e) := x e i
  obtain ⟨m, hlo, hhi⟩ := exists_mask f hδ
  have hcm := hc.mono hlo
  let M (_ : κ) := m
  have himpl : Implements (singleBand x f) M z := fun i =>
    ⟨f, singleBand_mem _ _ i, hhi⟩
  have hg := Good.singleBand x hf
  have hM := himpl.neg hg
  have htend : Tendsto (fun t : ℝ => Fintype.card κ * (A * q / t)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds.div_atTop (a := A * q) tendsto_id).const_mul (Fintype.card κ : ℝ)
  rw [sub_le_iff_le_add', ← add_zero (J.center T + _)]
  refine ge_of_tendsto (htend.const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  -- Extract all the actual copy legs from the mask reads.
  let g (V) := J.pricing.maskPrice t V M z
  have he : View.copy v x = View.join (fun i => View.copy v (z i)) :=
    View.ext fun _ _ _ => ⟨fun h i e => congrFun (h e) i,
      fun h e => funext fun i => h i e⟩
  calc
    J.center (T ⊔ View.copy v x)
        ≤ g (T ⊔ View.copy v x) := J.pricing.center_le_maskPrice ht _ hM z
    _ ≤ g T + ∑ _i : κ, (A * q / t) := by
      rw [he]
      refine View.price_join_le_add _ _ _ _ fun W _ i => ?_
      exact J.pricing.maskPrice_frob ht hM (W.read_maskBose M z i) hA hcm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine add_le_add_left (sub_le_iff_le_add'.mp ?_) _
      exact (h _ hg).1 (rate_mem J T ht himpl)

/-- Completion from a shell, for vector signals with common target and depth. -/
public theorem completion (h : D.Realizes J)
    {X} (hX : Good X)
    (x : E → κ → ZMod q) (v : Plane)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (D.depth X).Has ((D.depth X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost X +
      Nat.card κ * ∫ P in ρ ⁻¹' Set.Icc 1 q, max (⟪v, P⟫ - g P) 0 ∂radial := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  simp_rw [max_comm _ (0 : ℝ)]
  refine le_shell_of_le_probe hq hρ hp
    (fun _ hU => radial_lt_top (by rwa [compl_compl])) v hg0 hg ?_
  intro f h0 hz hb δ hδ A hA hc
  simp_rw [max_comm (0 : ℝ)]
  have hf : IsProbe f := ⟨h0, hb, hz⟩
  exact (le_of_cover h hf hδ hA hc x).trans
    ((D.mono (hX.union (Good.singleBand x hf)) Set.subset_union_right).trans
      (D.inc_band hX hf x hg hg0 hd))

/-! ## Both comparisons -/

/-- A tariff realizing the supremum of implementation rates gives
the required probe rules. -/
public theorem extend [FiniteRead] (D : Tariff q T) (h : D.Realizes J) :
    Nonempty (Rules J T) :=
  ⟨{ toTariff := D
     compare := fun x _ hf _ hF => cost_le_readCost h x hf hF
     complete := fun hX _ _ x _ hg hg0 hd v _ hρ hp =>
       completion h hX x v hg hg0 hd hρ hp }⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff
