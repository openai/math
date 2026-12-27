module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol
open BSD.P3.Vol.ShrinkRank (rk)
open scoped ENNReal

namespace BSD.Depth
noncomputable section

namespace Shape
variable (S : Shape) (s : ℝ)

theorem finite_short : Set.Finite {x | |(S.d x : ℝ)| < s} := by
  refine Set.Finite.subset (s := {x | (S.d x).natAbs ≤ ⌈s⌉₊}) (S.finite _) ?_
  intro x hx
  refine (Nat.cast_le (α := ℝ)).mp ?_
  change |(S.d x : ℝ)| < s at hx
  simpa using le_trans hx.le (Nat.le_ceil s)

def shortSet : Finset S.ι :=
  (S.finite_short s).toFinset

@[simp] theorem mem_shortSet (x : S.ι) :
    x ∈ S.shortSet s ↔ |(S.d x : ℝ)| < s := Set.Finite.mem_toFinset _

end Shape

variable {C : Type*} [Category C] [Preadditive C] [HasTower C]

namespace DSeq
variable (X : DSeq C)

/-- Cut off at absolute depth strictly less than `s`. -/
def tCut (s : ℝ) : X.tower ⟶ X.tower :=
  X.tTrunc (X.shortSet s)

@[reassoc]
theorem tCut_tπ (s : ℝ) (x : X.ι) :
    X.tCut s ≫ X.tπ x = if |(X.d x : ℝ)| < s then X.tπ x else 0 := by
  classical
  simp [tCut,tTrunc_tπ]

@[simp] theorem tCut_zero : X.tCut 0 = 0 :=
  X.tower_ext (fun x => by simp [tCut_tπ])

@[reassoc (attr := simp)]
theorem tCut_comp (s t : ℝ) : X.tCut s ≫ X.tCut t = X.tCut (min s t) := by
  refine X.tower_ext (fun x => ?_)
  by_cases h : |(X.d x : ℝ)| < t
  · simp [tCut_tπ,h]
  · simp [tCut_tπ,h]

@[reassoc]
theorem tCut_rProj [Linear ℝ C] (p : X.ι → ℝ) (s : ℝ) (x : X.ι) :
    X.tCut s ≫ X.rProj p x = if |(X.d x : ℝ)| < s then X.rProj p x else 0 := by
  rw [rProj,Linear.comp_smul,tCut_tπ]
  split <;> simp

theorem tCut_nonpos {s : ℝ} (hs : s ≤ 0) : X.tCut s = 0 :=
  X.tower_ext (fun x => by rw [tCut_tπ,_root_.ite_eq_right ((hs.trans (abs_nonneg _)).not_gt)]; simp)

/-- Keep absolute depth plus absolute output lane below `|t|^4`. -/
def depthDeck (n : ℝ) : RankDeck X.tower where
  cut t := X.tCut (|t|^4 - |n|)
  zero := X.tCut_nonpos (by simp)

variable [CostCat C]

@[simp] theorem ocost_tCut [TowerCost C] (s : ℝ) : ocost (X.tCut s) 0 = 0 :=
  X.ocost_trunc _

theorem rk_tCut [ShrinkRank C] (r : C → ℝ≥0∞) (hr : ∀ A : C, rk (𝟙 A) ≤ r A)
    (s : ℝ) : rk (X.tCut s) ≤ radiusRank r X s := by
  refine (ShrinkRank.sum_le ..).trans ?_
  unfold radiusRank
  refine le_trans ?_ (ENNReal.sum_le_tsum (s := X.shortSet s))
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Shape.mem_shortSet] at hx
  rw [_root_.ite_eq_left hx.le]
  exact (ShrinkRank.comp_left ..).trans (by
    rw [← Category.comp_id (X.tπ x)]
    exact (ShrinkRank.comp_right ..).trans (hr _))

end DSeq

variable {ι : Type*} {u n w : ι → ℝ} {r : C → ℝ≥0∞}

theorem PolyRank.light [CostCat C] [ShrinkRank C] {X : ι → DSeq C}
    (h : PolyRank r u X) (hr : ∀ A : C, rk (𝟙 A) ≤ r A) :
    LightCuts u (fun i => (X i).depthDeck (n i)) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P.comp (Growth.id + Growth.id^4), fun i t =>
    ((X i).rk_tCut r hr _).trans <| (radiusRank_mono _ _ (sub_le_self _ (abs_nonneg _))).trans <|
      (hP i _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (P.mono ?_))⟩
  rw [Growth.add_apply,Growth.pow_apply,Growth.id_apply,max_eq_right (by positivity)]
  gcongr <;> simp

/-! ## Absolute depth pairs -/

namespace DeckShell

def radius (d : ℕ × ℕ) : ℝ := √√((d.1 : ℝ) + d.2)
def grade (d : ℕ × ℕ) : ℕ := ⌊radius d⌋₊

lemma radius_sq (d : ℕ × ℕ) : radius d ^ 2 = √((d.1 : ℝ) + d.2) :=
  Real.sq_sqrt (by positivity)
lemma radius_fourth (d : ℕ × ℕ) : radius d ^ 4 = d.1 + d.2 := by
  rw [show 4 = 2*2 from rfl,pow_mul,radius_sq,Real.sq_sqrt (by positivity)]

lemma grade_le (d : ℕ × ℕ) : (grade d : ℝ) ≤ radius d :=
  Nat.floor_le (Real.sqrt_nonneg _)
lemma depth_le (d : ℕ × ℕ) : (d.1 : ℝ) + d.2 ≤ (grade d + 1) ^ 4 := by
  rw [← radius_fourth]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.lt_floor_add_one _).le _

private def grading (u : ι → ℝ) : Grading u (fun _ => ℕ × ℕ) :=
  ((Grading.nat u).prod (Grading.nat u)).regrade (fun _ => grade) (by
    apply Moderate.of_le' (f := fun x => (grade x.2 + 1)^4)
    · growth_bound
    · intro x
      rw [abs_of_nonneg (by positivity)]
      simpa using depth_le x.2)

lemma precision {t n : ℝ} {d : ℕ × ℕ} (h : |t|^4 ≤ d.2 + |n|) :
    |t| ≤ radius d + (1 + |n|) := by
  have h1 : |n| ≤ (1 + |n|)^4 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by simp) (by decide))
  refine le_of_pow_le_pow_left₀ (by decide) (by unfold radius; positivity)
    (h.trans <| (add_le_add (b := radius d ^ 4) ?_ h1).trans ?_)
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (radius_fourth d).symm.le
  · apply sub_nonneg.mp
    have hr : 0 ≤ radius d := Real.sqrt_nonneg _
    ring_nf
    positivity

end DeckShell
open DeckShell

section
variable {X Y : DSeq C}

/-- Keep one pair of absolute depths. -/
def Mat.deckShell (F : Mat X Y) (d : ℕ × ℕ) : Mat X Y :=
  Mat.of (fun y x => if ((X.d x).natAbs, (Y.d y).natAbs) = d then F y x else 0)

variable [CostCat C] [Linear ℝ C] {F : Mat X Y} {d : ℕ × ℕ} {p : X.ι → ℝ} {q : Y.ι → ℝ} {f : X.tower ⟶ Y.tower}

lemma Emits.shell_miss (hf : Emits (F.deckShell d) p q f)
    (y : Y.ι) (hy : |(Y.d y : ℝ)| ≠ d.2) :
    f ≫ Y.rProj q y = 0 := by
  have h (x : X.ι) : ((X.d x).natAbs, (Y.d y).natAbs) ≠ d := by
    rintro rfl; simp at hy
  have e := hf y
  simpa [Mat.deckShell,h] using e.tsum_eq.symm

lemma Emits.shell_cut (hf : Emits (F.deckShell d) p q f) (s : ℝ) :
    f ≫ Y.tCut s = if (d.2 : ℝ) < s then f else 0 := by
  apply Y.tower_ext' q
  intro y
  rw [Category.assoc,DSeq.tCut_rProj]
  by_cases hy : |(Y.d y : ℝ)| = d.2
  · rw [hy]
    split <;> simp
  · split <;> split <;> simp [hf.shell_miss _ hy]

lemma Emits.shell_rank [ShrinkRank C] (hf : Emits (F.deckShell d) p q f)
    (hr : ∀ A : C, rk (𝟙 A) ≤ r A) : rk f ≤ radiusRank r Y (d.2 + 1) := by
  simpa [hf.shell_cut] using (ShrinkRank.comp_right f _).trans (Y.rk_tCut _ hr (d.2 + 1))

end

variable [CostCat C] {X Y : ι → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
  {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ} {c : ι → ℝ}

namespace DecayWt

omit [HasTower C] in
lemma deckShell (h : PDecay u F p q c w) (d : ι → ℕ × ℕ) :
    PDecay u (fun i => (F i).deckShell (d i)) p q (fun i => c i / 2)
      (fun i => w i - c i / 2 * radius (d i) ^ 2) := by
  refine ⟨h.source,h.target,h.rate.div (.const ..) (fun _ => by norm_num),?_⟩
  apply WSys.Good.glue (fun e => (e.dx.natAbs,e.dy.natAbs) = d e.i)
  · refine ((h.entries.reindex Subtype.val).of_le ?_).congr (fun e => (_root_.ite_eq_left e.property).symm)
    rintro ⟨e,he⟩
    have hi : radius (d e.i) ^ 2 ≤ √|(e.dx : ℝ)| + √|(e.dy : ℝ)| := by
      rw [radius_sq,← he]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [add_sq,Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt (abs_nonneg _)]
      simp
      positivity
    linarith only [mul_le_mul_of_nonneg_left hi (h.rate.pos e.i).le]
  · exact WSys.Good.zero.congr (fun e => (_root_.ite_eq_right e.property).symm)

variable [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]

lemma shell_sum (h : PDecay u F p q c w) (i : ι) :
    HasSum (fun d => ((F i).deckShell d).emit (p i) (q i)) ((F i).emit (p i) (q i)) := by
  let z (x : (X i).ι × (Y i).ι) := (((X i).d x.1).natAbs, ((Y i).d x.2).natAbs)
  apply ((Equiv.sigmaFiberEquiv z).hasSum_iff.mpr (h.emit_sum i)).sigma
  intro d
  apply (hasSum_subtype_iff_indicator (s := {x | z x = d})
    (f := fun x => (X i).rProj (p i) x.1 ≫ F i x.2 x.1 ≫ (Y i).rIn (q i) x.2)).mpr
  refine ((h.deckShell fun _ => d).emit_sum i).congr_fun (fun x => ?_)
  simp [Set.indicator, Mat.deckShell,z]
  split <;> simp

lemma shell_weight (h : PDecay u F p q c w) (hc : Poly u (fun i => (c i)⁻¹)) (d : ι → ℕ × ℕ) :
    Weight u (fun i => w i - 2 * radius (d i))
      (fun i => ((F i).deckShell (d i)).emit (p i) (q i)) := by
  refine (h.deckShell d).emit.weight.of_le_add ((Poly.const _ 2).mul hc) (fun i => ?_)
  have := h.rate.pos i
  field_simp
  linarith [sq_nonneg (c i * radius (d i) - 2)]

variable [ShrinkRank C]

lemma shell_gain (h : PDecay (fun i => |u i| + |n i|) F p q c w)
    (hr : ∀ A : C, rk (𝟙 A) ≤ r A)
    (hy : ThinSeq r u n Y)
    (hc : Poly (fun i => |u i| + |n i|) (fun i => (c i)⁻¹))
    (d : ι → ℕ × ℕ) :
    Weight (fun i => |u i| + ell (grade (d i)))
      (fun i => w i - 2 * radius (d i) - 3 * |n i|)
      (fun i => ((F i).deckShell (d i)).emit (p i) (q i)) := by
  let v i := |u i| + ell (grade (d i))
  let f i := ((F i).deckShell (d i)).emit (p i) (q i)
  have hd : Poly v (fun i => ell ((d i).2 + 1)) := by
    have : Moderate v (fun i => (d i).2) := by
      refine Moderate.of_le' (f := fun i => (grade (d i) + 1)^4) (by unfold v; growth_bound) ?_
      intro i
      rw [abs_of_nonneg (by positivity)]
      exact (le_add_of_nonneg_left (by positivity)).trans (depth_le _)
    growth_bound
  obtain ⟨Q,hQ⟩ := hd
  obtain ⟨P,hP⟩ := (hy.mono (.refl _) (m := fun i => 3 * n i) (by growth_bound)).tiny
  have hp : Poly (fun i => |v i| + |3*n i|) (fun i => |u i| + |n i|) := by
    refine (Poly.refl _).of_le' (fun i => ?_)
    unfold v
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (a := |u i| + ell (grade (d i))) (by positivity),abs_mul]
    norm_num
    linarith [ell_nonneg (grade (d i)), abs_nonneg (n i)]
  have hh : Weight v (fun i => w i - 2 * radius (d i) - |3*n i|) f := by
    refine Weight.rank_gain ((h.shell_weight hc d).mono hp)
      (r := fun i => rk (f i)) (fun i t _ => ShrinkRank.shrink _ _)
      (P.comp (Growth.id + Q)) (fun i k hk hi => ?_)
    refine (((h.deckShell d).emits i).shell_rank hr).trans
      (hP i _ _ (by positivity) (zero_le_one.trans hk) (lt_of_le_of_lt (P.mono ?_) hi))
    rw [Growth.add_apply,Growth.id_apply,max_eq_right (by linarith [abs_nonneg (v i)])]
    have hv : |u i| ≤ |v i| := (le_add_of_nonneg_right (ell_nonneg _)).trans (le_abs_self _)
    linarith only [hv, (le_abs_self _).trans <| (hQ i).trans (Q.mono
      (le_add_of_nonneg_right (zero_le_one.trans hk)))]
  simpa [abs_mul] using hh

lemma shell_strong (h : PDecay (fun i => |u i| + |n i|) F p q c w)
    (hr : ∀ A : C, rk (𝟙 A) ≤ r A)
    (hy : ThinSeq r u n Y)
    (hc : Poly (fun i => |u i| + |n i|) (fun i => (c i)⁻¹))
    (d : ι → ℕ × ℕ) :
    Strong (fun i => |u i| + ell (grade (d i)))
      (fun i => w i - 2 * |n i| - grade (d i))
      (fun i => (Y i).depthDeck (n i))
      (fun i => ((F i).deckShell (d i)).emit (p i) (q i)) where
  light := (hy.small.light hr).mono (by growth_bound)
  tails := by
    simp only [RankDeck.tail,DSeq.depthDeck,Preadditive.comp_sub,Category.comp_id,
      fun i => ((h.deckShell d).emits i).shell_cut]
    let b (x : ι × ℝ) := ((d x.1).2 : ℝ) < |x.2|^4 - |n x.1|
    apply ScaledWeight.cases b
    · refine ScaledWeight.zero.congr (fun x => ?_)
      rw [_root_.ite_eq_left x.property, sub_self]
    · refine (((h.shell_gain hr hy hc d).reindex (fun x : {x // ¬ b x} => x.val.1)).of_le_add
        (Poly.const _ 1) ?_).congr ?_
      · rintro ⟨⟨i,t⟩,ht⟩
        unfold b at ht
        linarith only [grade_le (d i), precision (sub_le_iff_le_add.mp (not_lt.mp ht))]
      · intro x
        rw [_root_.ite_eq_right x.property, sub_zero]

/-- Thin targets turn square-root decay into strong estimates,
gaining lane decay. -/
theorem strong_emit_two {v : ι → ℝ}
    (h : PDecay v F p q c w)
    (hr : ∀ A : C, rk (𝟙 A) ≤ r A)
    (hy : ThinSeq r u n Y)
    (hv : Poly (fun i => |u i| + |n i|) v)
    (hc : Poly v (fun i => (c i)⁻¹)) :
    Strong u (fun i => w i - 2 * |n i|) (fun i => (Y i).depthDeck (n i))
      (fun i => (F i).emit (p i) (q i)) := by
  let f i d := ((F i).deckShell d).emit (p i) (q i)
  refine (Strong.sumSeries (f := f) (DeckShell.grading u) (hy.small.light hr) ?_).2.congr
    (fun i => (h.shell_sum i).tsum_eq)
  let a : (Σ _ : ι, ℕ × ℕ) → ι := Sigma.fst
  exact ((h.mono hv).reindex a).shell_strong hr (hy.reindex a) ((hc.mono hv).comp a) Sigma.snd

/-- No thinness gain, just a polynomial prefix rank. -/
theorem strong_emit_base
    (h : PDecay u F p q c w)
    (hr : ∀ A : C, rk (𝟙 A) ≤ r A)
    (hy : PolyRank r u Y)
    (hc : Poly u (fun i => (c i)⁻¹)) :
    Strong u w (fun i => (Y i).depthDeck 0) (fun i => (F i).emit (p i) (q i)) := by
  simpa using h.strong_emit_two hr (hy.thin (.const _ 0)) (by growth_bound) hc

end DecayWt
end
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
