module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Tracks
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Frame and box loss

The argument specializing external products to diagonal lines
is adapted to this setting from Coord.FrameProof.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand

open AG Curve

variable (E : Curve) {ι : Type} [Fintype ι] (d : ι → ℕ)

def allowance (r : RP) (c : ℝ) := E.clip r (Real.exp c)

lemma allowance_pos (r : RP) (c : ℝ) : 0 < allowance E r c :=
  E.clip_pos _ (Real.exp_pos _)

lemma allowance_mono (r : RP) : Monotone (allowance E r) :=
  (E.clip_mono _).comp Real.exp_monotone

lemma allowance_add (r : RP) (a b : ℝ) :
    allowance E r (a+b) = allowance E r a * allowance E r b := by
  simp [allowance, Real.exp_add, clip_mul]

lemma allowance_nsmul (r : RP) (n : ℕ) (a : ℝ) :
    allowance E r (n*a) = allowance E r a ^ n := by
  simp [allowance, Real.exp_nat_mul, clip_pow]

lemma allowance_sum (r : RP) {α : Type*} (s : Finset α) (c : α → ℝ) :
    allowance E r (∑ i ∈ s, c i) = ∏ i ∈ s, allowance E r (c i) := by
  simp [allowance, Real.exp_sum, clip_prod]

variable [WidthRank]

lemma sheet_finite : Module.Finite KB (sheet E d).sects := by
  have h := WidthRank.finite E (.none (A := KB)) pureE (board d)
  rw [sheet_line] at h
  exact h

lemma sheet_dim (hd : ∀ i, 0 < d i) :
    Module.finrank KB (sheet E d).sects = ∏ i, d i := by
  have hp : (board d).PosDef := HMat.posDef_diag.mpr (fun i => Nat.cast_pos.mpr (hd i))
  have h := WidthRank.finrank E (.none (A := KB)) (board_std d)
    (board d).on_univ (hp.posDefOn _)
  have ed : ((board d).restr Finset.univ).det = (board d).det :=
    (board d).det_select (Equiv.subtypeUnivEquiv Finset.mem_univ)
  rw [sheet_line, ed, board, HMat.det_diag] at h
  apply (Nat.cast_injective (R := ℝ))
  exact h.trans (by simp)

variable [BandBasis] [BandAPI]

def rate : ℝ := (BandAPI.bound E).choose

def price := ∑ i, rate E * Real.sqrt (d i)

omit [BandBasis] [WidthRank] in
lemma rate_pos : 0 < rate E := (BandAPI.bound E).choose_spec.1

omit [BandBasis] [WidthRank] in
lemma price_nonneg : 0 ≤ price E d :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (rate_pos E).le (Real.sqrt_nonneg _)

variable [DecidableEq ι]

structure Equipped : Prop where
  basis : (boxFrame E d).Basis
  spans : (boxFrame E d).For (sheet E d)
  field {F} : (boxFrame E d).Over F
  loss {r} (v : Abs r) :
    (boxFrame E d).Loss v (sheet E d) (allowance E r (price E d))

lemma equipped (hd : ∀ i, 0 < d i) : Equipped E d := by
  have := sheet_finite E d
  have h {r} (v : Abs r) := Frame.external_good
    (F := fun i => E.bandFrame (d i)) (M := sheet E d)
    (L := fun i => d i • E.theta KB) rfl (fun i => E.theta_canonical.nsmul _)
    (fun i => E.bandFrame_for (hd i)) (fun i => E.bandFrame_basis (d i))
    (by simp [sheet_dim E d hd])
    (fun i => ((BandAPI.bound E).choose_spec.2 (d i) r v).loss
      (allowance_pos E r _).le)
  obtain ⟨hb,hf,_⟩ := h (Classical.ofNonempty : Abs none)
  refine ⟨hb,hf, Frame.external_over (fun _ => bandFrame_over ..) hb, fun v => ?_⟩
  rw [price, allowance_sum]
  exact (h v).2.2

variable {E d} {s : (Box E ι).Fn}

lemma make_mem (hd : ∀ i, 0 < d i) (v) :
    make E d v ∈ (sheet E d).sects :=
  (equipped E d hd).spans.synth_mem v

lemma make_surj (hd : ∀ i, 0 < d i) (hs : s ∈ (sheet E d).sects) :
    ∃ v, make E d v = s :=
  ⟨_, (equipped E d hd).spans.synth_coord hs⟩

lemma make_inj (hd : ∀ i, 0 < d i) : Function.Injective (make E d) :=
  Function.LeftInverse.injective (equipped E d hd).basis

variable [CubeLaw] [Unary] [JetDivision]

lemma Spins.low_any [JetRowThm]
    {x : ι → Path E} {S : Finset ι} {p : ι → Site E} {D}
    (h : Spins x S p D) (hd : ∀ i, 0 < d i) (hD : ∀ i, d i ≤ D)
    (hs : s ∈ (sheet E d).sects) (hne : s ≠ 0) :
    Low (rd x s) (∑ i, (d i : ℝ)) := by
  obtain ⟨v,rfl⟩ := make_surj hd hs
  obtain ⟨j,hj⟩ := stamp_exists hne p
  refine (h.low hD hj).mono ?_
  rw [mass]
  exact_mod_cast (Finset.sum_le_sum (fun i _ => skip_le_degree (p i) (j i))).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S))

omit [DecidableEq ι] [BandBasis] [BandAPI] [WidthRank] in
lemma sheet_unit (hd : ∀ i, 1 < d i) (x : ι → Path E) :
    ∃ s ∈ (sheet E d).sects, IsUnit (rd x s) := by
  have pick (i) : ∃ s ∈ (d i • E.theta KB).sects, IsUnit (readPath (x i) s) := by
    obtain ⟨s, hs⟩ := (Line.HasDiv.nsmul_theta (d i)).eval_surjective
      (fun _ : Unit => red (x i)) (fun _ _ _ => Subsingleton.elim ..) (by simpa using hd i) 1
    exact ⟨_, s.property, readPath_unit s.property ((congrFun hs ()).trans_ne one_ne_zero)⟩
  choose s hs hu using pick
  refine ⟨_, Line.prod_mem _ _ (fun i _ => Line.comap_mem _ (coord E i) (hs i)), ?_⟩
  rw [map_prod]
  exact IsUnit.prod_iff.mpr (fun i _ => hu i)

/-- Evaluation on site tuples. -/
abbrev spot (x : ι → Site E) : (Box E ι).Fn →ₐ[KB] KB :=
  Space.Fn.eval (R := LR.self KB) (fun i => (x i).toProj)

omit [DecidableEq ι] [BandBasis] [BandAPI] [WidthRank] in
lemma sheet_singleton {I : Type} [Fintype I] [DecidableEq I]
    (hd : ∀ i, Fintype.card I < d i)
    (p : I → ι → Site E) (hp : Function.Injective p) (j : I) :
    ∃ s ∈ (sheet E d).sects, ∀ k, spot (p k) s = if k = j then 1 else 0 := by
  classical
  have pick (i) : ∃ s ∈ (d i • E.theta KB).sects,
      ∀ k, @s (LR.self KB) (p k i).toProj = if p k i = p j i then 1 else 0 := by
    let f k := p k i
    obtain ⟨s,hs⟩ := (Line.HasDiv.nsmul_theta (d i)).eval_surjective
      (fun x : Set.range f => x.val) Subtype.val_injective
      (by exact_mod_cast (Fintype.card_range_le f).trans_lt (hd i))
      (fun x => if x.val = p j i then 1 else 0)
    exact ⟨_, s.property, fun k => congrFun hs ⟨_,k,rfl⟩⟩
  choose s hs hu using pick
  refine ⟨_, Line.prod_mem _ _ (fun i _ => Line.comap_mem _ (coord E i) (hs i)), fun k => ?_⟩
  rw [map_prod]
  change ∏ i, s i (R := LR.self KB) (p k i).toProj = _
  simp_rw [hu]
  simp [Fintype.prod_ite_zero, ← funext_iff, hp.eq_iff]

lemma sheet_wake (hd : ∀ i, 1 < d i) (p : ι → Site E) :
    ∃ j, spot p ((boxFrame E d).sec j) ≠ 0 := by
  obtain ⟨s,hs,hs'⟩ := sheet_singleton
    (d := d) (by simpa) (fun _ : Unit => p) (fun _ _ _ => Subsingleton.elim ..) ()
  obtain ⟨v,rfl⟩ := make_surj (fun i => (hd i).trans' (by decide)) hs
  by_contra! h
  simpa [make, Frame.synth_apply, h] using hs' ()

end OAI.NumberTheory.BSD.RADCOM.Sand
