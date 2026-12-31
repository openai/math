module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMapDefs
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Maps of regularized passages

`ModeMap` handles contacts geometrically in a general criterion
(`pass_push_of_arc`), leaving dynamics to be verified on the ordinary locus.
`Morphism` is for linear maps.

Notes:

* On ordinary physical states the map is `f`.
* On chart coordinates the map is `f ∘ R.adjust b c`.
* On regularized points it is `R.push S ρ b f`. Locally one can use
  `ModeMap.push_eq` (and `ModeMap.mem_chartDom`) to express this analytically
  on suitable plots. If `f` is linear and `ρ` is bijective the map of
  regularized points is in fact given by a linear formula on homogeneous
  coordinates (`slot` lemmas).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.RegSys

open Set Filter
open scoped Topology

variable {ι κ Z W : Type} {d e : ℕ}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {R : RegSys ι d Z} {S : RegSys κ e W}
variable {ρ : ι → κ} {a b : ℝ}

theorem adjust_none (R : RegSys ι d Z) (b : ℝ) : R.adjust b none = id := rfl

theorem adjust_of_sq_one (R : RegSys ι d Z) (hb : b ^ 2 = 1) (c : Option ι) :
    R.adjust b c = id := by
  cases c with
  | none => rfl
  | some i =>
    funext z
    simp only [adjust, hb, inv_one, one_smul]
    exact R.put_proj i z

/-- Criterion for the `ModeMap.put` condition. -/
theorem put_map_of_add {i : ι} {j : κ} {f : Z → W} {u : V d →L[ℝ] V e}
    (hproj : ∀ z, S.proj j (f z) = (a • u (R.q i z), b • u (R.p i z)))
    (hinj : ∀ z q p, f (z + R.inj i (q, p)) = f z + S.inj j (a • u q, b • u p))
    (z : Z) (q p : V d) :
    f (R.put i z (q, p)) = S.put j (f z) (a • u q, b • u p) := by
  have he : R.put i z (q, p) = z + R.inj i (q - R.q i z, p - R.p i z) := by
    unfold put rest RegSys.q RegSys.p
    vector
  rw [he, hinj, put, rest, hproj]
  vector

theorem put_map_of_linear {i : ι} {j : κ} {f : Z →L[ℝ] W} {u : V d →L[ℝ] V e}
    (hproj : ∀ z, S.proj j (f z) = (a • u (R.q i z), b • u (R.p i z)))
    (hinj : ∀ q p, f (R.inj i (q, p)) = S.inj j (a • u q, b • u p))
    (z : Z) (q p : V d) :
    f (R.put i z (q, p)) = S.put j (f z) (a • u q, b • u p) :=
  put_map_of_add hproj (fun z q p => by rw [map_add, hinj]) z q p

variable {c : Option ι} {x y : RegPoint ι Z} {z : Z} {h t : ℝ}

variable {i : ι}

theorem Valid.adjust_inv (hR : R.Valid) (hb : b ≠ 0) (c : Option ι) :
    Function.LeftInverse (R.adjust b⁻¹ c) (R.adjust b c) := by
  cases c with
  | none => exact fun _ => rfl
  | some i =>
    intro z
    have h := pow_ne_zero 2 hb
    simp only [adjust, p, q, hR.proj_put, hR.put_put, inv_pow, inv_inv, inv_smul_smul₀ h,
      smul_inv_smul₀ h]
    exact R.put_proj i z

theorem continuous_adjust (R : RegSys ι d Z) (b : ℝ) (c : Option ι) :
    Continuous (R.adjust b c) := by
  cases c with
  | none => exact continuous_id
  | some i =>
    have hp := (R.proj i).continuous
    exact (continuous_id.sub ((R.inj i).continuous.comp hp)).add
      ((R.inj i).continuous.comp
        ((hp.fst.const_smul (b ^ 2)).prodMk (hp.snd.const_smul (b ^ 2)⁻¹)))

theorem adjust_smul (R : RegSys ι d Z) (b : ℝ) (c : Option ι) (t : ℝ) (z : Z) :
    R.adjust b c (t • z) = t • R.adjust b c z := by
  cases c with
  | none => rfl
  | some i =>
    simp only [adjust, put, rest, p, q]
    vector

theorem adjust_zero (R : RegSys ι d Z) (b : ℝ) (c : Option ι) :
    R.adjust b c 0 = 0 := by simpa using R.adjust_smul b c 0 0

/-! ### Change of coordinates -/

private theorem Valid.chart_iff (hR : R.Valid) {z : Z} :
    z ∈ R.chartDom (some i) ↔ R.q i z ≠ 0 ∧ R.invert i z ∈ R.dom ∧
      ∀ j, j ≠ i → R.q j (R.invert i z) ≠ 0 := by
  simp only [hR.dom_invert, hR.q_invert]
  rfl

namespace ModeMap

variable {f : Z → W} (hf : R.ModeMap S ρ a b f)
include hf

private theorem norms (i : ι) (z : Z) :
    ‖S.q (ρ i) (f z)‖ = a * ‖R.q i z‖ ∧ ‖S.p (ρ i) (f z)‖ = |b| * ‖R.p i z‖ := by
  obtain ⟨u, hu, h⟩ := hf.put i
  have he := h z (R.proj i z).1 (R.proj i z).2
  rw [Prod.mk.eta, R.put_proj] at he
  rw [he]
  simp only [p, q, hf.target.proj_put, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hf.pos,
    true_and]

theorem norm_q (i : ι) (z : Z) : ‖S.q (ρ i) (f z)‖ = a * ‖R.q i z‖ := (hf.norms i z).1

theorem norm_p (i : ι) (z : Z) : ‖S.p (ρ i) (f z)‖ = |b| * ‖R.p i z‖ := (hf.norms i z).2

theorem q_ne_iff : S.q (ρ i) (f z) ≠ 0 ↔ R.q i z ≠ 0 := by
  rw [← norm_pos_iff, hf.norm_q, mul_pos_iff_of_pos_left hf.pos, norm_pos_iff]

theorem p_ne_iff : S.p (ρ i) (f z) ≠ 0 ↔ R.p i z ≠ 0 := by
  rw [← norm_pos_iff, hf.norm_p, mul_pos_iff_of_pos_left (abs_pos.mpr hf.ne), norm_pos_iff]

theorem norm_q_adjust (i : ι) (z : Z) :
    ‖S.q (ρ i) (f (R.adjust b (some i) z))‖ = a * b ^ 2 * ‖R.q i z‖ := by
  rw [hf.norm_q]
  simp only [adjust, q, hf.source.proj_put, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg b), mul_assoc]

private theorem q_adjust :
    S.q (ρ i) (f (R.adjust b (some i) z)) ≠ 0 ↔ R.q i z ≠ 0 := by
  rw [← norm_pos_iff, hf.norm_q_adjust,
    mul_pos_iff_of_pos_left (mul_pos hf.pos (sq_pos_of_ne_zero hf.ne)), norm_pos_iff]

private theorem p_adjust :
    S.p (ρ i) (f (R.adjust b (some i) z)) = 0 ↔ R.p i z = 0 := by
  have h : (b ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hf.ne)
  refine (not_iff_not.mp hf.p_ne_iff).trans ?_
  simp only [adjust, p, hf.source.proj_put, smul_eq_zero, h, false_or]

end ModeMap

private theorem invert_pair (hb : b ≠ 0)
    (u : V d →L[ℝ] V e) (hu : ∀ v, ‖u v‖ = ‖v‖) (q p : V d) :
    Kepler.invert (a • u (b ^ 2 • q), b • u ((b ^ 2)⁻¹ • p)) =
      (a • u (Kepler.invert (q, p)).1, b • u (Kepler.invert (q, p)).2) := by
  let i : V d →ₗᵢ[ℝ] V e := ⟨u.toLinearMap, hu⟩
  have hi : inner ℝ (u q) (u p) = inner ℝ q p := i.inner_map_map q p
  simp only [Kepler.invert, map_smul, norm_smul, hu, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_inv_rev]
  vector [hi, hb]

theorem ModeMap.invert_adjust {f : Z → W} (hf : R.ModeMap S ρ a b f) (i : ι) (z : Z) :
    S.invert (ρ i) (f (R.adjust b (some i) z)) = f (R.invert i z) := by
  obtain ⟨u, hu, h⟩ := hf.put i
  simp only [invert, adjust, h, hf.target.proj_put, hf.target.put_put]
  rw [invert_pair hf.ne u hu]
  rfl

theorem ModeMap.ordinary {f : Z → W} (hf : R.ModeMap S ρ a b f)
    (hz : z ∈ R.ordinary) (hclear : S.ClearFor ρ (f z)) :
    f z ∈ S.ordinary := by
  refine ⟨hclear.1, fun j => ?_⟩
  by_cases hj : j ∈ range ρ
  · obtain ⟨i, rfl⟩ := hj
    exact hf.q_ne_iff.mpr (hz.2 i)
  · exact hclear.2 j hj

variable [Fintype ι] [Fintype κ]

theorem push_ofOrd (R : RegSys ι d Z) (S : RegSys κ e W) (ρ : ι → κ) (b : ℝ)
    (f : Z → W)
    (hz : z ∈ R.ordinary) :
    R.push S ρ b f (R.ofOrd z) = S.ofOrd (f z) := by
  have h : ¬ ∃ i, (R.ofOrd z).Contact i :=
    fun ⟨_, hi⟩ => hi.2 (ordinary_ofOrd hz)
  rw [push, dite_eq_right h, read_ofOrd hz]

namespace ModeMap
section

variable {f : Z → W} (hf : R.ModeMap S ρ a b f)
include hf

theorem push_write (hz : z ∈ R.chartDom c) :
    R.push S ρ b f (R.write c z) =
      S.write (c.map ρ) (f (R.adjust b c z)) := by
  cases c with
  | none => exact push_ofOrd _ _ _ _ _ hz
  | some i =>
    by_cases hp : R.p i z = 0
    · have hc : ∃ j, (R.write (some i) z).Contact j :=
        ⟨i, (hf.source.contact_write_iff hz).mpr hp⟩
      have he := Option.some.inj (has_write_of_zero hp hc.choose_spec.1)
      rw [push, dite_eq_left hc, he, hf.source.read_write hz]
      rfl
    · rw [Option.map_some, R.write_some_ne i z hp,
        push_ofOrd _ _ _ _ _ (hf.source.ordinary_invert hz hp),
        S.write_some_ne _ _ (mt hf.p_adjust.mp hp), hf.invert_adjust]

theorem push_eq (hx : R.Good h x) (hc : x.Has c) :
    R.push S ρ b f x =
      S.write (c.map ρ) (f (R.adjust b c (x.read c))) := by
  rw [← hf.push_write (hx.mem hf.source hc), hx.write_read hf.source hc]

omit [Fintype κ] in
theorem chartDom (hz : z ∈ R.chartDom c)
    (hclear : S.ClearFor ρ (f (R.phys (R.write c z)))) :
    f (R.adjust b c z) ∈ S.chartDom (c.map ρ) := by
  cases c with
  | none =>
    rw [write_none, phys_ofOrd hz] at hclear
    exact hf.ordinary hz hclear
  | some i =>
    rw [hf.source.phys_write hz] at hclear
    rw [hf.source.chart_iff] at hz
    rw [Option.map_some, hf.target.chart_iff, hf.q_adjust, hf.invert_adjust]
    refine ⟨hz.1, hclear.1, fun j hj => ?_⟩
    by_cases h : j ∈ range ρ
    · obtain ⟨k, rfl⟩ := h
      exact hf.q_ne_iff.mpr (hz.2.2 k (fun e => hj (congrArg _ e)))
    · exact hclear.2 j h

private theorem K_zero_iff (hp : R.p i z = 0) (h h' : ℝ) :
    S.K (some (ρ i)) h' (f (R.adjust b (some i) z)) = 0 ↔ R.K (some i) h z = 0 := by
  rw [K_eq_of_zero hp, K_eq_of_zero (hf.p_adjust.mpr hp), hf.norm_q_adjust, hf.k,
    mul_div_assoc, ← mul_sub]
  exact mul_eq_zero_iff_left (mul_ne_zero hf.pos.ne' (pow_ne_zero _ hf.ne))

variable (hx : R.Good h x) (hclear : S.ClearFor ρ (f (R.phys x)))
include hx hclear

omit [Fintype κ] in
theorem mem_chartDom (hc : x.Has c) :
    f (R.adjust b c (x.read c)) ∈ S.chartDom (c.map ρ) := by
  refine hf.chartDom (hx.mem hf.source hc) ?_
  rwa [hx.write_read hf.source hc]

theorem read_push (hc : x.Has c) :
    (R.push S ρ b f x).read (c.map ρ) =
      f (R.adjust b c (x.read c)) := by
  rw [hf.push_eq hx hc, hf.target.read_write (hf.mem_chartDom hx hclear hc)]

theorem phys_push :
    S.phys (R.push S ρ b f x) = f (R.phys x) := by
  obtain ⟨c, hc⟩ := hx.exists_has hf.source
  rw [hf.push_eq hx hc]
  have hm := hf.mem_chartDom hx hclear hc
  cases c with
  | none =>
    rw [R.phys_of_ordinary hc]
    exact phys_ofOrd hm
  | some i =>
    rw [Option.map_some] at hm ⊢
    rw [hf.target.phys_write hm, hf.invert_adjust, hx.phys_of_has hf.source hc]

theorem has_push :
    (R.push S ρ b f x).Has (c.map ρ) ↔ x.Has c := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases hx.ordinary_or_contact hf.source with ho | ⟨i, hi⟩
    · cases c with
      | none => exact ho
      | some j =>
        have hm : f (x.read none) ∈ S.ordinary := hf.mem_chartDom hx hclear ho
        rw [hf.push_eq hx ho, Option.map_some, Option.map_none, write_none, adjust_none,
          id_eq, has_ofOrd hm, hf.p_ne_iff] at hc
        rw [← hx.ofOrd_read hf.source ho, has_ofOrd (hx.mem_ordinary hf.source ho)]
        exact hc
    · rw [hf.push_eq hx hi.1, Option.map_some] at hc
      have he := has_write_of_zero (hf.p_adjust.mpr (hx.p_zero hf.source hi)) hc
      have he' : c = some i := Option.map_injective hf.inj he
      rw [he']
      exact hi.1
  · rw [hf.push_eq hx hc]
    exact hf.target.has_write (hf.mem_chartDom hx hclear hc)

theorem ordinary_push :
    (R.push S ρ b f x).Ordinary ↔ x.Ordinary :=
  hf.has_push (c := none) hx hclear

theorem good_push {h' : ℝ} (he : x.Ordinary → S.H (f (R.phys x)) = h') :
    S.Good h' (R.push S ρ b f x) := by
  rcases hx.ordinary_or_contact hf.source with ho | ⟨i, hi⟩
  · rw [hf.push_eq hx ho]
    apply (hf.target.good_ofOrd_iff (hf.mem_chartDom hx hclear ho)).mpr
    rw [R.phys_of_ordinary ho] at he
    exact he ho
  · rw [hf.push_eq hx hi.1]
    exact good_write (hf.mem_chartDom hx hclear hi.1)
      ((hf.K_zero_iff (hx.p_zero hf.source hi) h h').mpr (hx.zero hf.source hi.1))

end

section

variable {f : Z →L[ℝ] W} (hf : R.ModeMap S ρ a b f) (hsurj : Function.Surjective ρ)
include hf hsurj

/-! ### Linear action in homogeneous coordinates -/

private theorem prodRest_adjust (i : ι) (z : Z) :
    S.prodRest (ρ i) (S.base (ρ i) (f (R.adjust b (some i) z))) =
      a ^ (Fintype.card ι - 1) * R.prodRest i (R.base i z) := by
  classical
  simp only [prodRest, ← hf.source.q_invert, ← hf.target.q_invert, hf.invert_adjust]
  symm
  rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i), ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_equiv (Equiv.ofBijective ρ ⟨hf.inj, hsurj⟩)
    (fun j => ?_) (fun j _ => (hf.norm_q j _).symm)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact not_congr hf.inj.eq_iff.symm

private theorem slot_self (i : ι) (z : Z) :
    S.write (some (ρ i)) (f (R.adjust b (some i) z)) (some (ρ i)) =
      weightFactor a b (some i) •
        ((R.write (some i) z (some i)).1,
          f (R.adjust b (some i) (R.write (some i) z (some i)).2)) := by
  simp only [hf.source.write_self, hf.target.write_self, hf.prodRest_adjust hsurj,
    hf.norm_q_adjust, weightFactor, adjust_smul]
  vector

private theorem slot_ofOrd (z : Z) (c : Option ι) :
    S.ofOrd (f z) (c.map ρ) =
      weightFactor a b c •
        ((R.ofOrd z c).1, f (R.adjust b c (R.ofOrd z c).2)) := by
  cases c with
  | none =>
    have he : ∏ j, ‖S.q j (f z)‖ = a ^ (Fintype.card ι) * ∏ i, ‖R.q i z‖ := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_equiv (Equiv.ofBijective ρ ⟨hf.inj, hsurj⟩) _ _
        (fun i => (hf.norm_q i z).symm)).symm
    simp only [Option.map_none, ofOrd_none, he, weightFactor, adjust_none, id_eq]
    vector
  | some i =>
    rw [Option.map_some]
    by_cases hp : R.p i z = 0
    · have hp' : S.p (ρ i) (f z) = 0 := (not_iff_not.mp hf.p_ne_iff).mpr hp
      simp [ofOrd_some, hp, hp', adjust_zero]
    · have he := hf.slot_self hsurj i (R.invert i z)
      rwa [hf.source.write_invert hp, S.write_some_ne _ _
        (mt hf.p_adjust.mp (hf.source.p_invert_ne hp)), hf.invert_adjust,
        hf.source.invert_invert hp] at he

theorem write_slot (c : Option ι) (z : Z) (c' : Option ι) :
    S.write (c.map ρ) (f (R.adjust b c z)) (c'.map ρ) =
      weightFactor a b c' •
        ((R.write c z c').1, f (R.adjust b c' (R.write c z c').2)) := by
  cases c with
  | none => exact hf.slot_ofOrd hsurj z c'
  | some i =>
    rw [Option.map_some]
    by_cases hp : R.p i z = 0
    · by_cases he : c' = some i
      · rw [he]
        exact hf.slot_self hsurj i z
      · have he' : c'.map ρ ≠ some (ρ i) := (Option.map_injective hf.inj).ne he
        rw [R.write_some_zero i z hp, S.write_some_zero _ _ (hf.p_adjust.mpr hp)]
        simp [he, he', adjust_zero, Prod.mk_zero_zero]
    · rw [R.write_some_ne i z hp, S.write_some_ne _ _ (mt hf.p_adjust.mp hp),
        hf.invert_adjust, hf.slot_ofOrd hsurj]

theorem push_slot (hx : R.Good h x) (c : Option ι) :
    R.push S ρ b f x (c.map ρ) =
      weightFactor a b c • ((x c).1, f (R.adjust b c (x c).2)) := by
  obtain ⟨d, z, hz, _, rfl⟩ := hx
  rw [hf.push_write hz, hf.write_slot hsurj]

end
end ModeMap

theorem weightFactor_of_sq_one (hb : b ^ 2 = 1) (c : Option ι) :
    weightFactor 1 b c = 1 := by
  cases c <;> simp [weightFactor, hb]

/-- Mapping an arc into the target system. Allows time dependence (e.g. to adjoin
an external trajectory). It suffices to verify dynamics on the ordinary locus.
The constant `c` is the scaling of time. -/
theorem pass_push_of_arc {h' c : ℝ} {I : Set ℝ} {p : ℝ → RegPoint ι Z}
    {f : ℝ → Z → W} {s : ℝ}
    (hp : R.Arc h p I) (hI : I.OrdConnected)
    (hf : ∀ u ∈ I, R.ModeMap S ρ a b (f u))
    (hcont : ContinuousOn (fun z : ℝ × Z => f z.1 z.2) {z | z.1 ∈ I})
    (hc : c ≠ 0)
    (hclear : ∀ u ∈ I, S.ClearFor ρ (f u (R.phys (p u))))
    (he : ∀ u ∈ I, (p u).Ordinary → S.H (f u ((p u).read none)) = h')
    (hd : ∀ u ∈ I, (p u).Ordinary →
      HasDerivWithinAt (fun v => f v ((p v).read none))
        (c • S.vec (f u ((p u).read none))) I u)
    (hs : s ∈ I) (ht : t ∈ I) :
    S.Pass h' (R.push S ρ b (f s) (p s)) (R.push S ρ b (f t) (p t)) (c * (t - s)) := by
  let g u := R.push S ρ b (f u) (p u)
  have ho u (hu : u ∈ I) : (g u).Ordinary ↔ (p u).Ordinary :=
    (hf u hu).ordinary_push (hp.good hu) (hclear u hu)
  rw [mul_sub]
  refine pass_of_reparam hI (f := g) (T := fun u => c * u)
    (continuous_const.mul continuous_id').continuousOn (fun _ _ _ _ => mul_left_cancel₀ hc)
    ?_ ?_ ?_ ?_ hs ht
  · intro u hu
    obtain ⟨i, hi⟩ := (hp.good hu).exists_has (hf u hu).source
    let z v := R.adjust b i ((p v).read i)
    have hz : ContinuousWithinAt z I u := (R.continuous_adjust b i).continuousAt.tendsto.comp
      ((RegPoint.analyticAt_read hi).continuousAt.tendsto.comp (hp.continuous u hu))
    have hw : ContinuousWithinAt (fun v => f v (z v)) I u :=
      (hcont (u, z u) hu).tendsto.comp
        ((continuousWithinAt_id.prodMk hz).tendsto_nhdsWithin (fun _ hv => hv))
    have hm := (hf u hu).mem_chartDom (hp.good hu) (hclear u hu) hi
    have hk : ContinuousWithinAt (fun v => S.write (i.map ρ) (f v (z v))) I u :=
      ((hf u hu).target.analyticAt_write hm).continuousAt.tendsto.comp hw.tendsto
    refine hk.congr_of_eventuallyEq ?_ ((hf u hu).push_eq (hp.good hu) hi)
    filter_upwards [self_mem_nhdsWithin,
      hp.continuous u hu ((RegPoint.isOpen_has i).mem_nhds hi)] with v hv hi
    exact (hf v hv).push_eq (hp.good hv) hi
  · intro u hu
    refine (hf u hu).good_push (hp.good hu) (hclear u hu) (fun hu' => ?_)
    rw [R.phys_of_ordinary hu']
    exact he u hu hu'
  · intro u hu
    filter_upwards [hp.isolated hu, self_mem_nhdsWithin] with v hi hv hne
    exact (ho v hv).mpr (hi hne)
  · intro u hu hu'
    have hr v (hv : v ∈ I) (hv' : (p v).Ordinary) :
        (g v).read none = f v ((p v).read none) :=
      (hf v hv).read_push (hp.good hv) (hclear v hv) hv'
    rw [ho u hu] at hu'
    refine ⟨c, hc, ?_, ?_⟩
    · simpa only [mul_one] using ((hasDerivAt_id' u).const_mul c).hasDerivWithinAt (s := I)
    · rw [hr u hu hu']
      refine (hd u hu hu').congr_of_eventuallyEq ?_ (hr u hu hu')
      filter_upwards [self_mem_nhdsWithin,
        hp.continuous u hu (RegPoint.isOpen_ordinary.mem_nhds hu')] with v hv hv'
      exact hr v hv hv'

namespace Morphism

variable {f : Z →L[ℝ] W} (hf : R.Morphism S ρ a b f)
include hf

theorem ordinary (hz : z ∈ R.ordinary) : f z ∈ S.ordinary :=
  hf.toModeMap.ordinary hz (hf.clear _ hz.1)

theorem chartDom (hz : z ∈ R.chartDom c) :
    f (R.adjust b c z) ∈ S.chartDom (c.map ρ) := by
  refine hf.toModeMap.chartDom hz (hf.clear _ ?_)
  cases c with
  | none =>
    rw [write_none, phys_ofOrd hz]
    exact hz.1
  | some i =>
    rw [hf.source.phys_write hz, hf.source.dom_invert]
    exact hz.2.1

section
variable (hx : R.Good h x)
include hx

private theorem clear_phys : S.ClearFor ρ (f (R.phys x)) :=
  hf.clear _ (hx.mem_dom hf.source)

private theorem energy_read (ho : x.Ordinary) : S.H (f (x.read none)) = b ^ 2 * h := by
  rw [hf.energy _ (hx.mem_ordinary hf.source ho), hx.energy hf.source ho]

theorem phys_push :
    S.phys (R.push S ρ b f x) = f (R.phys x) :=
  hf.toModeMap.phys_push hx (hf.clear_phys hx)

theorem good_push :
    S.Good (b ^ 2 * h) (R.push S ρ b f x) := by
  refine hf.toModeMap.good_push hx (hf.clear_phys hx) (fun ho => ?_)
  rw [R.phys_of_ordinary ho]
  exact hf.energy_read hx ho

theorem has_push :
    (R.push S ρ b f x).Has (c.map ρ) ↔ x.Has c :=
  hf.toModeMap.has_push hx (hf.clear_phys hx)

theorem ordinary_push :
    (R.push S ρ b f x).Ordinary ↔ x.Ordinary :=
  hf.has_push (c := none) hx

theorem read_push (hc : x.Has c) :
    (R.push S ρ b f x).read (c.map ρ) =
      f (R.adjust b c (x.read c)) :=
  hf.toModeMap.read_push hx (hf.clear_phys hx) hc

end

theorem pass (hp : R.Pass h x y t) :
    S.Pass (b ^ 2 * h) (R.push S ρ b f x) (R.push S ρ b f y) (a / b * t) := by
  obtain ⟨p, hp, rfl, rfl⟩ := hp
  conv => rhs; rhs; rw [← sub_zero t]
  refine pass_push_of_arc hp ordConnected_uIcc (fun _ _ => hf.toModeMap)
    (f.continuous.comp continuous_snd).continuousOn (div_ne_zero hf.pos.ne' hf.ne)
    (fun _ hu => hf.clear_phys (hp.good hu)) (fun _ hu => hf.energy_read (hp.good hu))
    ?_ left_mem_uIcc right_mem_uIcc
  intro u hu ho
  rw [← hf.vec _ ((hp.good hu).mem_ordinary hf.source ho)]
  exact f.hasFDerivAt.comp_hasDerivWithinAt _ (hp.deriv hu ho)

theorem passOrd {z' : Z} (hp : R.PassOrd z z' t) :
    S.PassOrd (f z) (f z') (a / b * t) := by
  refine ⟨hf.ordinary hp.left_mem, hf.ordinary hp.right_mem, ?_⟩
  have h := hf.pass hp.pass
  rw [push_ofOrd _ _ _ _ _ hp.left_mem, push_ofOrd _ _ _ _ _ hp.right_mem] at h
  rwa [hf.energy _ hp.left_mem]

theorem eq_of_push_eq (hinj : Function.Injective f) {k : ℝ}
    (hx : R.Good h x) (hy : R.Good k y)
    (he : R.push S ρ b f x = R.push S ρ b f y) : x = y := by
  obtain ⟨c, hc⟩ := hx.exists_has hf.source
  have hc' := (hf.has_push hy).mp (he ▸ (hf.has_push hx).mpr hc)
  rw [← hx.write_read hf.source hc, ← hy.write_read hf.source hc']
  refine congrArg _ ((hf.source.adjust_inv hf.ne c).injective (hinj ?_))
  rw [← hf.read_push hx hc, ← hf.read_push hy hc', he]

/-! ### Converse: lifting -/

theorem ordinary_iff (hdom : ∀ z, f z ∈ S.dom → z ∈ R.dom) :
    f z ∈ S.ordinary ↔ z ∈ R.ordinary :=
  ⟨fun h => ⟨hdom z h.1, fun i => hf.toModeMap.q_ne_iff.mp (h.2 (ρ i))⟩, hf.ordinary⟩

theorem chartDom_iff (hdom : ∀ z, f z ∈ S.dom → z ∈ R.dom) :
    f (R.adjust b c z) ∈ S.chartDom (c.map ρ) ↔ z ∈ R.chartDom c := by
  refine ⟨?_, hf.chartDom⟩
  cases c with
  | none => exact (hf.ordinary_iff hdom).mp
  | some i =>
    rw [Option.map_some, hf.source.chart_iff, hf.target.chart_iff, hf.toModeMap.q_adjust,
      hf.toModeMap.invert_adjust]
    exact fun h => ⟨h.1, hdom _ h.2.1,
      fun j hj => hf.toModeMap.q_ne_iff.mp (h.2.2 (ρ j) (hf.inj.ne hj))⟩


private theorem exists_preimage (hsurj : Function.Surjective ρ)
    (hdom : ∀ z, f z ∈ S.dom → z ∈ R.dom)
    {p : RegPoint κ W} (hp : S.Good (b ^ 2 * h) p)
    (hr : ∀ c : Option ι, p.Has (c.map ρ) → p.read (c.map ρ) ∈ range f) :
    ∃ x, R.Good h x ∧ R.push S ρ b f x = p := by
  rcases hp.ordinary_or_contact hf.target with ho | ⟨j, hj⟩
  · obtain ⟨z, he⟩ := hr none ho
    rw [Option.map_none] at he
    have hz := (hf.ordinary_iff hdom).mp (he ▸ hp.mem_ordinary hf.target ho)
    refine ⟨R.ofOrd z, (hf.source.good_ofOrd_iff hz).mpr ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hf.ne)
      rw [← hf.energy _ hz, he, hp.energy hf.target ho]
    · rw [push_ofOrd _ _ _ _ _ hz, he, hp.ofOrd_read hf.target ho]
  · obtain ⟨i, rfl⟩ := hsurj j
    have hsur : Function.Surjective (R.adjust b (some i)) := by
      have hinv := hf.source.adjust_inv (inv_ne_zero hf.ne) (some i)
      rw [inv_inv] at hinv
      exact fun z => ⟨_, hinv z⟩
    obtain ⟨w, he⟩ := hr (some i) hj.1
    obtain ⟨z, rfl⟩ := hsur w
    rw [Option.map_some] at he
    have hz : z ∈ R.chartDom (some i) :=
      (hf.chartDom_iff hdom).mp (he ▸ hp.mem hf.target hj.1)
    have hz0 := hf.toModeMap.p_adjust.mp (he ▸ hp.p_zero hf.target hj)
    refine ⟨_, good_write hz ((hf.toModeMap.K_zero_iff hz0 h (b ^ 2 * h)).mp ?_), ?_⟩
    · rw [he]
      exact hp.zero hf.target hj.1
    · rw [hf.toModeMap.push_write hz, Option.map_some, he, hp.write_read hf.target hj.1]

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ W]
variable (hsurj : Function.Surjective ρ) (hinj : Function.Injective f)
variable (hdom : ∀ z, f z ∈ S.dom → z ∈ R.dom)
include hsurj hinj hdom

omit hinj [FiniteDimensional ℝ Z] in
private theorem limit_image {l : Filter ℝ} {g : ℝ → RegPoint κ W} {p : RegPoint κ W}
    (hp : S.Good (b ^ 2 * h) p) (hg : Tendsto g l (𝓝 p))
    (ho : ∃ᶠ t in l, ∃ x, R.Good h x ∧ R.push S ρ b f x = g t) :
    ∃ x, R.Good h x ∧ R.push S ρ b f x = p := by
  refine hf.exists_preimage hsurj hdom hp (fun c hc => ?_)
  have hclosed : IsClosed (range f) := f.toLinearMap.range.closed_of_finiteDimensional
  refine hclosed.mem_of_frequently_of_tendsto ?_
    ((RegPoint.analyticAt_read hc).continuousAt.tendsto.comp hg)
  refine (ho.and_eventually (hg.eventually ((RegPoint.isOpen_has _).eventually_mem hc))).mono ?_
  rintro t ⟨⟨x, hx, he⟩, hc⟩
  rw [← he] at hc
  rw [Function.comp_apply, ← he, hf.read_push hx ((hf.has_push hx).mp hc)]
  exact mem_range_self _

/-- Lifting a passage across an embedding. If the contact labels correspond
exactly and membership in `dom` is reflected, any passage from an image point
(at the right energy) comes from a passage in the source. -/
theorem lift_pass (hx : R.Good h x) {p : RegPoint κ W}
    (hp : S.Pass (b ^ 2 * h) (R.push S ρ b f x) p (a / b * t)) :
    ∃ y, R.Pass h x y t ∧ R.push S ρ b f y = p := by
  let α := a / b
  have hα : α ≠ 0 := div_ne_zero hf.pos.ne' hf.ne
  change S.Pass _ _ _ (α * t) at hp
  obtain ⟨g, hg, h0, rfl⟩ := hp
  -- At times when a lift exists, it necessarily projects to g.
  have eqn {s y} (hs : s ∈ uIcc 0 (α * t)) (hy : R.Pass h x y (s / α)) :
      R.push S ρ b f y = g s := by
    have H := hf.pass hy
    change S.Pass _ _ _ (α * (s / α)) at H
    rw [mul_div_cancel₀ _ hα, ← h0, ← sub_zero s] at H
    exact H.unique (hg.pass ordConnected_uIcc left_mem_uIcc hs) hf.target
  suffices α * t / α ∈ R.times h x by
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_, eqn right_mem_uIcc hy⟩
    rwa [mul_div_cancel_left₀ _ hα] at hy
  have hc (s : ℝ) : ContinuousAt (fun u => u / α) s := continuousAt_id.div_const α
  refine propagate (a := 0) ordConnected_uIcc (P := fun s => s / α ∈ R.times h x) left_mem_uIcc
    (by simpa only [zero_div, zero_mem_times]) ?_ ?_ right_mem_uIcc
  · intro s hs hfreq
    -- At a limit time get a point y upstairs, by closedness.
    obtain ⟨y, hy, he⟩ := hf.limit_image hsurj hdom (hg.good hs) (hg.continuous s hs)
      ((hfreq.and_eventually self_mem_nhdsWithin).mono (by
        rintro u ⟨⟨w, hw⟩, hu⟩
        exact ⟨w, hw.good_right, eqn hu hw⟩))
    -- Go a short time from y to meet a known lift.
    have ht : ∀ᶠ u in 𝓝[uIcc 0 (α * t)] s, u / α - s / α ∈ R.times h y :=
      ((hc s).sub continuousAt_const).continuousWithinAt
        ((hf.source.isOpen_times _ _).mem_nhds
          (by simpa only [Pi.sub_apply, sub_self, zero_mem_times]))
    obtain ⟨u, ⟨w, hw⟩, ⟨v, hv⟩, hu⟩ :=
      (hfreq.and_eventually (ht.and self_mem_nhdsWithin)).exists
    have H := hf.pass hv
    change S.Pass _ _ _ (α * _) at H
    rw [← sub_div, mul_div_cancel₀ _ hα, he] at H
    have hve := H.unique (hg.pass ordConnected_uIcc hs hu) hf.target
    rw [hf.eq_of_push_eq hinj hv.good_right hw.good_right (hve.trans (eqn hu hw).symm)] at hv
    have hxy := hw.trans hv.symm hf.source
    rw [neg_sub, add_sub_cancel] at hxy
    exact hxy.mem_times
  · exact fun s _ h => (hc s).continuousWithinAt ((hf.source.isOpen_times _ _).mem_nhds h)

theorem pass_iff (hx : R.Good h x) (hy : R.Good h y) :
    S.Pass (b ^ 2 * h) (R.push S ρ b f x) (R.push S ρ b f y) (a / b * t) ↔
      R.Pass h x y t := by
  refine ⟨fun hp => ?_, hf.pass⟩
  obtain ⟨z, hz, he⟩ := hf.lift_pass hsurj hinj hdom hx hp
  exact (hf.eq_of_push_eq hinj hz.good_right hy he) ▸ hz

theorem lift_passOrd {w : W} (hp : S.PassOrd (f z) w (a / b * t)) :
    ∃ z', R.PassOrd z z' t ∧ f z' = w := by
  have hz := (hf.ordinary_iff hdom).mp hp.left_mem
  have h := hp.pass
  rw [hf.energy _ hz, ← push_ofOrd R S ρ b _ hz] at h
  obtain ⟨x, hx, he⟩ := hf.lift_pass hsurj hinj hdom (good_ofOrd hz) h
  have ho := (hf.ordinary_push hx.good_right).mp (he ▸ ordinary_ofOrd hp.right_mem)
  have hpa := hx.passOrd hf.source (ordinary_ofOrd hz) ho
  rw [read_ofOrd hz] at hpa
  refine ⟨_, hpa, ?_⟩
  have hr : (R.push S ρ b f x).read none = f (x.read none) := hf.read_push hx.good_right ho
  rw [← hr, he, read_ofOrd hp.right_mem]

theorem passOrd_iff {z' : Z} :
    S.PassOrd (f z) (f z') (a / b * t) ↔ R.PassOrd z z' t := by
  refine ⟨fun hp => ?_, hf.passOrd⟩
  obtain ⟨w, hw, he⟩ := hf.lift_passOrd hsurj hinj hdom hp
  exact hinj he ▸ hw

end Morphism

end OAI.MathematicalPhysics.NewtonianGravity.RegSys
