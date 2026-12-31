module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stripes
public import OAI.NumberTheory.Langlands.LocalExactBL
public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactFG

/-!
# Sampling stripes

Sampling commutes with the join of the continuous ramp of stripes:
the join is uniformly approximable by finite joins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac Topology
open EBT CForm Filter

variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
  {A : FB C}

/-- The realization of a bounded lattice in CForm. -/
def spot (x : BL A) : CForm (gen C A) :=
  Finish.mk x.toForm

lemma spot_base : spot (BL.base A) = Finish.mk (LForm.base A) := by
  rw [spot, BL.toForm_base]

lemma spot_le {x y : BL A} : spot x ≤ spot y ↔ x ≤ y := by
  rw [spot, spot, Finish.mk_le, BL.toForm_le]

lemma spot_sup (x y : BL A) : spot (x ⊔ y) = spot x ⊔ spot y := by
  rw [spot, spot, spot, Finish.sup_mk, BL.toForm_sup]

lemma spot_move (x : BL A) (t : ℝ) : spot (x.move t) = eshift (spot x) t := by
  rw [spot, spot, Finish.eshift_mk, LForm.ebt_eshift, BL.toForm_move]

lemma spot_eq (x : BL A) :
    spot x = Finish.mk ((LForm.baseChart A).put x) := by
  simp [spot, LForm.baseChart, LForm.Chart.put]

lemma spot_interval {x y : BL A} {z}
    (l : spot x ≤ z) (r : z ≤ spot y) : ∃ w : BL A, spot w = z := by
  simp only [spot_eq] at *
  exact (LForm.baseChart A).put_interval z x y l r

/-- One chip as a bounded lattice. Width t. -/
def swatch (w : Sb (gen C A)) (t : ℝ) : BL A :=
  (BL.ofSb (genRed t w)).move t

lemma spot_swatch (w : Sb (gen C A)) {t : ℝ} (ht : 0 ≤ t) :
    spot (swatch w t) = chip (spot (BL.base A)) w t := by
  rw [spot_base, chip_base w ht]
  rfl

variable {u : ℝ → Sb (gen C A)} {t : ℝ} {x : BL A}

lemma stripes (ht : 0 ≤ t) (hu : AntitoneOn u (Set.Icc 0 1))
    (h : ∀ y, x ≤ y ↔ ∀ s ∈ zones, swatch (u s) (s*t) ≤ y) :
    Stripes u t (Finish.mk (LForm.base A)) (spot x) := by
  rw [← spot_base]
  have chipEq (s) (hs : s ∈ zones) := spot_swatch (u s) (mul_nonneg hs.1.le ht)
  have low (s) (hs : s ∈ zones) :=
    (chipEq s hs).symm.le.trans (spot_le.mpr ((h x).mp le_rfl s hs))
  refine ⟨ht, hu, fun y ↦ ⟨fun k s hs => (low s hs).trans k, fun ky => ?_⟩⟩
  have ly (s) (hs : s ∈ zones) :=
    (chipEq s hs).le.trans (le_inf (low s hs) (ky s hs))
  obtain ⟨z,hz⟩ := spot_interval (ly 1 ⟨one_pos, le_rfl⟩) inf_le_left
  have xz : x ≤ z := (h z).mpr fun s hs => spot_le.mp ((ly s hs).trans hz.ge)
  exact (spot_le.mpr xz).trans (hz.le.trans inf_le_right)

private lemma below {w w' : Sb (gen C A)} (h : w ≤ w') {s r d : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hd : 0 ≤ d) (he : s ≤ r+d) :
    swatch w s ≤ (swatch w' r).move d := by
  rw [← spot_le, spot_move, spot_swatch _ hs, spot_swatch _ hr,
    ← chip_eshift, chip_le]
  refine ⟨?_, restrict_le_of _ w'.incl_monic (by simpa using h) ?_⟩
  · exact le_trans ((eshift_zero _).ge.trans (eshift_mono le_rfl hd)) (le_chip ..)
  · apply le_trans _ ((chip_le ..).mp le_rfl).2
    apply mono_restrict
    rw [eshift_add, add_comm]
    exact eshift_mono le_rfl he

lemma swatch_zero (w : Sb (gen C A)) : swatch w 0 = BL.base A := by
  apply le_antisymm
  · rw [← spot_le, spot_swatch _ le_rfl, chip_le, eshift_zero]
    exact ⟨le_rfl, le_rfl⟩
  · rw [← spot_le, spot_swatch _ le_rfl]
    exact le_chip ..

private lemma cover (ht : 0 ≤ t) (anti : AntitoneOn u (Set.Icc 0 1))
    (P : BL A → Prop)
    (join : ∀ x y, P x → P y → P (x ⊔ y))
    (layer : ∀ s ∈ Set.Icc 0 1, P (swatch (u s) (s*t)))
    {d : ℝ} (hd : 0 < d) :
    ∃ z, P z ∧ ∀ s ∈ zones, swatch (u s) (s*t) ≤ z.move (d*t) := by
  suffices ∀ n : ℕ, ∃ z, P z ∧ ∀ s ∈ zones, s ≤ n*d → swatch (u s) (s*t) ≤ z.move (d*t) by
    obtain ⟨n,hn⟩ := Archimedean.arch (1:ℝ) hd
    obtain ⟨z,hz,g⟩ := this n
    rw [nsmul_eq_mul] at hn
    exact ⟨z,hz,fun s hs => g s hs (hs.2.trans hn)⟩
  intro n
  induction n with
  | zero =>
    push_cast
    rw [zero_mul]
    exact ⟨_, layer 0 ⟨le_rfl, zero_le_one⟩, fun s hs le => (hs.1.not_ge le).elim⟩
  | succ n ih =>
    obtain ⟨z,hz,g⟩ := ih
    rcases le_total 1 ((n:ℝ)*d) with lt|le
    · exact ⟨z,hz,fun s hs _ => g s hs (hs.2.trans lt)⟩
    have pn : 0 ≤ (n:ℝ)*d := by positivity
    refine ⟨_,join _ _ hz (layer _ ⟨pn,le⟩), fun s hs ks => ?_⟩
    rcases le_total s (n*d) with l|r
    · exact (g s hs l).trans (BL.move_mono le_sup_left le_rfl)
    · apply le_trans _ (BL.move_mono le_sup_right le_rfl)
      rw [Nat.cast_succ, add_mul, one_mul] at ks
      exact below (anti ⟨pn,le⟩ (Set.Ioc_subset_Icc_self hs) r)
        (mul_nonneg hs.1.le ht) (mul_nonneg pn ht)
        (mul_nonneg hd.le ht) (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right ks ht)

variable {F : AF C D} (h : F.LocalExact)

lemma sample_swatch (w : Sb (gen C A)) (ht : 0 ≤ t) :
    h.bl (swatch w t) = swatch (h.gcut w) t := by
  rw [swatch, swatch, h.bl_move, h.bl_ofSb ht, h.genRed_gcut]

lemma Stripes.sample (b : Stripes u t (Finish.mk (LForm.base A)) (spot x)) :
    Stripes (fun s => h.gcut (u s)) t (Finish.mk (LForm.base (h.fb A))) (spot (h.bl x)) := by
  apply stripes b.height (fun _ hs _ ht k => h.gcut_mono (b.anti hs ht k))
  rw [← spot_base] at b
  have low (s) (hs : s ∈ zones) : swatch (u s) (s*t) ≤ x := by
    rw [← spot_le, spot_swatch _ (mul_nonneg hs.1.le b.height)]
    exact b.layer s hs
  intro y
  refine ⟨fun k s hs => ?_, fun ky => ?_⟩
  · rw [← sample_swatch h _ (mul_nonneg hs.1.le b.height)]
    exact (h.mono (low s hs)).trans k

  have layer (s) (hs : s ∈ Set.Icc 0 1) : h.bl (swatch (u s) (s*t)) ≤ y := by
    rw [sample_swatch h _ (mul_nonneg hs.1 b.height)]
    rcases eq_or_lt_of_le hs.1 with e | e
    · rw [← e, zero_mul, swatch_zero]
      apply le_trans _ (ky 1 ⟨one_pos, le_rfl⟩)
      rw [one_mul, ← spot_le, spot_swatch _ b.height]
      exact le_chip ..
    exact ky s ⟨e,hs.2⟩
  have co : Continuous fun d => eshift (spot y) (d*t) := by fun_prop
  have lim : Tendsto (fun d => eshift (spot y) (d*t)) (𝓝[>] 0) (𝓝 (spot y)) := by
    simpa using (co.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
  apply spot_le.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with d hd
  obtain ⟨z,hz,g⟩ := cover b.height b.anti (fun z => h.bl z ≤ y)
    (by simpa [h.bl_sup] using (fun _ _ => And.intro)) layer hd
  rw [← spot_move, spot_le]
  apply le_trans _ (BL.move_mono hz le_rfl)
  rw [← h.bl_move]
  apply h.mono
  rw [← spot_le, b.test]
  intro s hs
  rw [← spot_swatch _ (mul_nonneg hs.1.le b.height), spot_le]
  exact g s hs

variable {B : FB C} {i : Mor B A}

lemma spot_injective : Function.Injective (spot (A := A)) :=
  fun _ _ e => le_antisymm (spot_le.mp e.le) (spot_le.mp e.ge)

private lemma spot_pull (hi : i.StrictMono) (k : x ≤ (BL.base A).move t) :
    spot (BF.pull ((bd C).map i) ((BL.base B).move t) x) =
      restrict hi.gen (spot x) := by
  rw [spot, spot, BL.toForm_pull, bmapGen_bd, LForm.pull_of_mono _ _ _ hi.gen,
    restrict_mk, inf_of_le_right]
  have g := LForm.restrict_mono hi.gen (BL.toForm_le.mpr k)
  dsimp only at g
  rw [BL.toForm_move, BL.toForm_base, ← LForm.shift_restrict, LForm.restrict_base hi] at g
  rwa [BL.toForm_move, BL.toForm_base]

/-- Sampling commutes with strict restriction of bounded lattices:
such restriction is again bounded, compatible with sampling there. -/
lemma sample_restriction (x : BL A) (hi : i.StrictMono) :
    ∃ y : BL B, spot y = restrict hi.gen (spot x) ∧
      spot (h.bl y) = restrict (h.strictMono hi).gen (spot (h.bl x)) := by
  obtain ⟨t,k⟩ := BL.exists_le_move x (BL.base _)
  refine ⟨_, spot_pull hi k, ?_⟩
  rw [h.bl_pull, h.bl_move, h.bl_base, h.bmap_bd]
  apply spot_pull (h.strictMono hi)
  simpa only [h.bl_move, h.bl_base] using h.mono k

lemma sample_contains (hi : i.StrictMono)
    {w : Sb (gen C A)} (e : w ≤ ((gen C).map i).range) :
    h.gcut w ≤ ((gen D).map (h.fb.map i)).range :=
  (h.gcut_mono e).trans (h.gcut_range hi).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
