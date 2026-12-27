module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TestCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PaletteClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalProbe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Track

open P2 Refinement SharedCat Log

open Realization
open scoped ENNReal ERankMetric

variable (R : Realization) (c : Nat.Primes)

abbrev LengthCat (R : Realization) := LengthInf.Fin R.sat.RAb

abbrev billRaw (n : ℕ) := pick R c n ⋙ R.evalMod (c.val ^ n)

lemma billRaw_finite (n) (X) : elen ((billRaw R c n).obj X) ≠ ∞ :=
  R.probe_evalMod.finite _

abbrev gold (n : ℕ) := R.toTest (c.val ^ n) (billRaw R c n) (billRaw_finite R c n)

/-- Evaluate to ordinary (not normalized) entropy. -/
abbrev bill (n : ℕ) : Raw (Silk R c) ⥤ LengthCat R := gold R c n ⋙ R.testFin _

@[instance_reducible]
def golds : SensorSystem (Silk R c) (fun n : ℕ+ => R.TestCat (c.val ^ n.val)) where
  len _ := (Length.std _).ofReal
  eval n := gold R c n
  additive _ := by infer_instance

variable {X Y : Raw (Silk R c)}

theorem bill_ext {f g : X ⟶ Y} (h : ∀ n, (bill R c n).map f = (bill R c n).map g) : f = g := by
  refine pick_ext R c fun n => (R.evalMod _).map_injective ?_
  exact congrArg (LengthInf.incl _).map (h n)

theorem bill_iso {f : X ⟶ Y} (h : ∀ n, IsIso ((bill R c n).map f)) : IsIso f := by
  refine pick_iso R c _ fun n => ?_
  have : IsIso ((R.evalMod _).map ((pick R c n).map f)) :=
    (LengthInf.incl _).map_isIso ((bill R c n).map f)
  exact isIso_of_reflects_iso _ (R.evalMod _)

theorem golds_ext {f g : X ⟶ Y}
    (h : ∀ n, ((golds R c).eval n).map f = ((golds R c).eval n).map g) : f = g := by
  apply pick_ext R c
  intro m
  let n : ℕ+ := ⟨m+1,Nat.succ_pos _⟩
  have e : m ≤ n.val := m.le_succ
  refine (pick_sent R c f e).unique (pick_sent R c g e) ((R.evalMod _).map_injective ?_)
  exact congrArg (R.testIn _).map (h n)

private def assay (n : ℕ) :
    Raw.Frame (bob R c n).f (Raw.unit (Silk R c)) :=
  Raw.Frame.restrict (bob R c n).f (Raw.evaluateFrame _)

private theorem unit_length (n : ℕ+) :
    len (((golds R c).eval n).obj (standard _ 1)) = 1 := by
  have e : elen ((billRaw R c n).obj (standard _ 1)) =
      ENNReal.ofReal (testLog (c.val ^ n.val)) := by
    rw [testLog_eq (one_lt_pow₀ c.prop.one_lt n.pos.ne')]
    exact (elen_iso (assay R c n).unitIso).trans (R.entropy_Wmod _)
  rw [test_len]
  change (elen ((billRaw R c n).obj _)).toReal / _ = _
  rw [e,ENNReal.toReal_ofReal (testLog_pos _).le,div_self (testLog_pos _).ne']

private theorem golds_regular : (golds R c).Regular := by
  refine (golds R c).regular_of_joint (fun _ =>
    (Length.std _).faithful_ofReal Length.faithful) (fun f h =>
      golds_ext R c fun n => (h n).trans (Functor.map_zero _ _ _).symm) ?_
  change ⨆ n, ENNReal.ofReal (len _) = _
  simp [unit_length]

private abbrev silkRank := (golds_regular R c).rank

private theorem bill_dist (n : ℕ+) (x y : Silk R c) :
    edist ((bob R c n).f x) ((bob R c n).f y) =
      ((golds R c).len n).rk (((golds R c).eval n).map (Raw.scalar _ (x-y))) *
      ENNReal.ofReal (testLog (c.val ^ n.val)) := by
  let g := ((golds R c).eval n).map (Raw.scalar _ (x-y))
  rw [edist_end_eq_erk,← map_sub]
  calc
    _ = erk g.hom := ((assay R c n).rk_scalar (LengthInf.std _) (x-y)).symm
    _ = _ := by rw [R.test_erk g, ENNReal.ofReal_mul (rk_nonneg _)]; rfl

private theorem silk_bound (x y : Silk R c) (t : ℝ≥0∞) :
    ENNReal.ofReal ((silkRank R c).scalar (x-y)) ≤ t ↔
      ∀ n : ℕ+, edist ((bob R c n).f x) ((bob R c n).f y) ≤
        t * ENNReal.ofReal (testLog (c.val ^ n.val)) := by
  change ENNReal.ofReal ((silkRank R c).raw (Raw.scalar _ (x-y))) ≤ t ↔ _
  rw [← (golds_regular R c).measures, SensorSystem.size, iSup_le_iff]
  refine forall_congr' fun n => ?_
  rw [bill_dist, ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr (testLog_pos _)).ne' ENNReal.ofReal_ne_top]

open Filter Topology

private theorem silk_bound_all (x y : Silk R c) {t : ℝ≥0∞}
    (h : ENNReal.ofReal ((silkRank R c).scalar (x-y)) ≤ t) (n : ℕ) :
    edist ((bob R c n).f x) ((bob R c n).f y) ≤
      t * ENNReal.ofReal (testLog (c.val ^ (n+1))) := by
  let hnm := Nat.le_succ n
  have e (z : Silk R c) :
      R.red (pow_dvd_pow c.val hnm) ((bob R c (n+1)).f z) = (bob R c n).f z :=
    z.property hnm
  rw [← e, ← e y]
  apply (red_lip R _ _ _).trans
  rw [ENNReal.coe_one,one_mul]
  exact (silk_bound R c x y t).mp h ⟨n+1,Nat.succ_pos _⟩

private theorem coord_limit (s : ℕ → Silk R c) (x : Silk R c)
    (h : Tendsto (fun j => (silkRank R c).scalar (s j - x)) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun j => (bob R c n).f (s j)) atTop (𝓝 ((bob R c n).f x)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
    (fun j => silk_bound_all R c _ _ le_rfl n)
  simpa only [ENNReal.ofReal_zero,zero_mul] using
    (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h)
      (Or.inr (ENNReal.ofReal_ne_top (r := testLog (c.val ^ (n+1))))))

private theorem silk_limit (s : ℕ → Silk R c) (q : ℝ≥0∞) (hq : q < 1)
    (h : ∀ j, ENNReal.ofReal ((silkRank R c).scalar (s (j+1) - s j)) ≤ q ^ j) :
    ∃ x, Tendsto (fun j => (silkRank R c).scalar (s j - x)) atTop (𝓝 0) := by
  have cy (n : ℕ) : CauchySeq (fun j => (bob R c n).f (s j)) := by
    refine cauchySeq_of_edist_le_geometric q (ENNReal.ofReal (testLog (c.val ^ (n+1))))
      hq ENNReal.ofReal_ne_top fun j => ?_
    rw [edist_comm,mul_comm]
    exact silk_bound_all R c _ _ (h j) n
  choose y hy using fun n => cauchySeq_tendsto_of_complete (cy n)
  have ok {m n : ℕ} (l : m ≤ n) : R.red (pow_dvd_pow c.val l) (y n) = y m := by
    apply tendsto_nhds_unique _ (hy m)
    apply (((red_lip R (pow_dvd_pow c.val l)).continuous.tendsto _).comp (hy n)).congr
    exact fun j => (s j).property l
  let x : Silk R c := ⟨y,@ok⟩
  refine ⟨x,?_⟩
  have rate (j) : ENNReal.ofReal ((silkRank R c).scalar (s j - x)) ≤ q ^ j / (1-q) := by
    refine (silk_bound R c _ _ _).mpr fun n => ?_
    rw [mul_comm,mul_div_assoc']
    refine edist_le_of_edist_le_geometric_of_tendsto _ _ ?_ (hy n) j
    intro i
    rw [edist_comm,mul_comm]
    exact (silk_bound R c _ _ _).mp (h i) n
  have lim : Tendsto (fun j => ENNReal.ofReal ((silkRank R c).scalar (s j - x))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) rate
    simpa only [ENNReal.zero_div] using
      (ENNReal.Tendsto.div_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
        (Or.inr (tsub_pos_of_lt hq).ne'))
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (Rank.scalar_nonneg _ _),
    ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem silk_complete : Complete (Plot.any _) (silkRank R c) := by
  intro I b x _ h
  have lim i : ∃ y, Tendsto (fun j => (silkRank R c).scalar (x (i,j) - y)) atTop (𝓝 0) := by
    have p := Bound.scale_pos (b.T i)
    refine silk_limit R c _ (ENNReal.ofReal (Real.exp (-Bound.scale (b.T i))))
      (by simpa using p) (fun j => (ENNReal.ofReal_le_ofReal (h i j)).trans_eq ?_)
    rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  choose y hy using lim
  exact ⟨y,trivial,hy⟩

variable {R c} [R.World] {p : Nat.Primes} {z : ℝ} (M : Refinement R z c p)

theorem golds_sound : ∃ r, (golds R c).Sound (Plot.any _) (richer M) r :=
  ⟨silkRank R c, {
    len_eq := fun _ _ => rfl
    unit := unit_length R c
    measures := (golds_regular R c).measures
    complete := silk_complete R c
    closed := fun {s} _ x w hw h => (rich_mem M).mpr fun n =>
      (M.palettePlus_rankClosed n s).mem_of_tendsto (coord_limit R c w x h n)
        (.of_forall fun j => (rich_mem M).mp (hw j) n)
  }⟩

/-- Isomorphism reflection in the richer VP families. -/
theorem bill_iso_family {ι : Type} {b : Budget ι} {s : ι → Set (Axis z)}
    {A B : VP (Plot.any _) b (fun i => richer M (s i))} (f : A ⟶ B)
    (h : ∀ i n, IsIso ((bill R c n).map (f.raw i))) : IsIso f := by
  have hi i : IsIso (f.raw i) := bill_iso R c (h i)
  have hv i : MatrixClosed (richer M (s i)) := MatrixClosed.iInf fun n =>
    .comap (M.palettePlus_closed n _) _
  refine ⟨⟨fun i => inv (f.raw i), fun i =>
    (hv i).inv_over (A.over i) (B.over i) _ (f.over i), VP.good_any _⟩, ?_, ?_⟩
  · ext i : 1; exact IsIso.hom_inv_id (f.raw i)
  · ext i : 1; exact IsIso.inv_hom_id (f.raw i)

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
