module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Flag operations in screens

The operations `X.run` (cylinder/gate) and `X.play` (display static flag)
are induced by exact rank-scaled maps, hence preserve algebra and law (up
to scaling in the static case if the screen is empty). The operation
`Beam.flag` preserves scalar transformations and order; it preserves
addition under an exactness condition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

section
variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

/-- Closed cuts of the sum by intersection (companion to `Score.gt_add`). -/
theorem Score.ge_add_iInf_rat (F G : Score L) (t : ℝ) :
    (F + G).ge t = ⨅ q : ℚ, F.ge q ⊔ G.ge (t - q) := by
  have h := F.realizes_fst G
  have k := F.realizes_snd G
  rw [← (h.add k).cut_ge]
  have e : {x : ℝ × ℝ | t ≤ x.1 + x.2} =
      ⋂ q : ℚ, ({x | (q : ℝ) ≤ x.1} ∪ {x | t - q ≤ x.2}) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx q
      by_cases h : (q : ℝ) ≤ x.1
      · exact .inl h
      · exact .inr (by linarith)
    · intro hx
      by_contra! hl
      obtain ⟨q, ha, hb⟩ := exists_rat_btwn (show x.1 < t - x.2 by linarith)
      rcases hx q with h | h <;> linarith
  rw [e, Grid.cut_iInter _ (fun _ => (h.event_ge _).union (k.event_ge _))]
  refine iInf_congr fun q => ?_
  rw [Grid.cut_union _ (h.event_ge _) (k.event_ge _), h.cut_ge, k.cut_ge]

/-- A rank-Lipschitz projection passes through addition if it preserves
rectangles and their duals. -/
theorem RankLip.mapScore_add (f : RankLip L M) (F G : Score L)
    (hi : ∀ s t, f (F.ge s ⊓ G.ge t) = f (F.ge s) ⊓ f (G.ge t))
    (hs : ∀ s t, f (F.ge s ⊔ G.ge t) = f (F.ge s) ⊔ f (G.ge t)) :
    f.mapScore (F + G) = f.mapScore F + f.mapScore G := by
  apply le_antisymm
  · intro t
    rw [ge_mapScore, Score.ge_add_iInf_rat, Score.ge_add_iInf_rat]
    refine le_iInf fun q => ?_
    rw [ge_mapScore, ge_mapScore, ← hs]
    exact f.monotone (iInf_le _ q)
  · apply Score.le_iff_gt.mpr
    intro t
    rw [gt_mapScore, Score.gt_add, Score.gt_add]
    refine iSup₂_le fun p hp => ?_
    rw [ge_mapScore, ge_mapScore, ← hi]
    exact f.monotone (le_iSup₂_of_le p hp le_rfl)

end

namespace GaloisReciprocity

variable {A B : Alphabet}

namespace Rack

variable (R : Rack) (f : Port A B) (F G : R.Flag A)

theorem run_mono : Monotone (R.run f : R.Flag A → _) :=
  fun _ _ h => (R.pushHom f).mapScore_mono h

@[simp] theorem gt_run (t : ℝ) : (R.run f F).gt t = R.push f (F.gt t) :=
  (R.pushHom f).gt_mapScore F t

@[simp] theorem run_constant (t : ℝ) :
    R.run f (Score2.constant t : R.Flag A) = Score2.constant t :=
  Score2.toScore_injective ((R.pushHom f).mapScore_constant t)

@[simp] theorem run_zero : R.run f (0 : R.Flag A) = 0 := R.run_constant f 0

@[simp] theorem run_ind (x : R.Cut A) :
    R.run f (Score2.ind x) = Score2.ind (R.push f x) :=
  Score2.toScore_injective ((R.pushHom f).mapScore_ind x)

theorem run_inRange {F : R.Flag A} {a b : ℝ} (h : F.InRange a b) :
    (R.run f F).InRange a b :=
  h.mapScore (R.pushHom f)

theorem run_bounded {F : R.Flag A} (h : F.Bounded) : (R.run f F).Bounded :=
  h.mapScore (R.pushHom f)

@[simp] theorem run_scale (t : ℝ) :
    R.run f (F.scale t) = (R.run f F).scale t :=
  Score2.toScore_injective ((R.pushHom f).mapScore_scale F t)

@[simp] theorem run_addConst (t : ℝ) :
    R.run f (F.addConst t) = (R.run f F).addConst t :=
  Score2.toScore_injective ((R.pushHom f).mapScore_addConst F t)

@[simp] theorem run_add : R.run f (F + G) = R.run f F + R.run f G :=
  Score2.toScore_injective ((R.pushHom f).mapScore_add F G)

@[simp] theorem run_sup : R.run f (F ⊔ G) = R.run f F ⊔ R.run f G :=
  Score2.toScore_injective ((R.pushHom f).mapScore_sup F G)

@[simp] theorem run_inf : R.run f (F ⊓ G) = R.run f F ⊓ R.run f G :=
  Score2.toScore_injective ((R.pushHom f).mapScore_inf F G)

@[simp] theorem law_run :
    (R.run f F).law = F.law := by
  simpa only [pushHom_scale, ENNReal.ofReal_one, one_smul] using! (R.pushHom f).law_mapScore F

@[simp] theorem mean_run :
    (R.run f F).mean = F.mean := by
  simpa only [pushHom_scale, one_mul] using! (R.pushHom f).mean_mapScore F

@[simp] theorem pairLaw_run :
    (R.run f F).pairLaw (R.run f G) = F.pairLaw G := by
  simpa only [pushHom_scale, ENNReal.ofReal_one, one_smul] using! (R.pushHom f).pairLaw_mapScore F G

@[simp] theorem pair_run :
    (R.run f F).pair (R.run f G) = F.pair G := by
  simpa only [pushHom_scale, one_mul] using! (R.pushHom f).pair_mapScore F G

@[simp] theorem d1_run :
    (R.run f F).d1 (R.run f G) = F.d1 G := by
  simpa only [pushHom_scale, one_mul] using! (R.pushHom f).d1_mapScore F G

@[simp] theorem dist_run :
    dist (R.run f F) (R.run f G) = dist F G := by
  simpa only [pushHom_scale, Real.sqrt_one, one_mul] using! (R.pushHom f).d2_mapScore F G

@[simp] theorem run_le_run : R.run f F ≤ R.run f G ↔ F ≤ G :=
  (R.pushHom f).mapScore_le_mapScore_iff _ _ zero_lt_one

theorem isometry_run : Isometry (R.run f) := Isometry.of_dist_eq (R.dist_run f)

theorem run_injective : Function.Injective (R.run f) := (R.isometry_run f).injective

theorem trivial_flag (h : R.rank = 0) : F = 0 := by
  ext t
  exact (R.trivial_cut h _).trans (R.trivial_cut h _).symm

end Rack

namespace Screen

variable {S : Static} (X : Screen S) (F G : S.Flag A)

theorem play_mono : Monotone (X.play : S.Flag A → _) :=
  fun _ _ h => (X.stHom A).mapScore_mono h

@[simp] theorem gt_play (t : ℝ) : (X.play F).gt t = X.st (F.gt t) :=
  (X.stHom A).gt_mapScore F t

@[simp] theorem play_constant (t : ℝ) :
    X.play (Score2.constant t : S.Flag A) = Score2.constant t :=
  Score2.toScore_injective ((X.stHom A).mapScore_constant t)

@[simp] theorem play_zero : X.play (0 : S.Flag A) = 0 := X.play_constant 0

@[simp] theorem play_ind (x : S.Cut A) :
    X.play (Score2.ind x) = Score2.ind (X.st x) :=
  Score2.toScore_injective ((X.stHom A).mapScore_ind x)

theorem play_inRange {F : S.Flag A} {a b : ℝ} (h : F.InRange a b) :
    (X.play F).InRange a b :=
  h.mapScore (X.stHom A)

theorem play_bounded {F : S.Flag A} (h : F.Bounded) : (X.play F).Bounded :=
  h.mapScore (X.stHom A)

@[simp] theorem play_scale (t : ℝ) :
    X.play (F.scale t) = (X.play F).scale t :=
  Score2.toScore_injective ((X.stHom A).mapScore_scale F t)

@[simp] theorem play_addConst (t : ℝ) :
    X.play (F.addConst t) = (X.play F).addConst t :=
  Score2.toScore_injective ((X.stHom A).mapScore_addConst F t)

@[simp] theorem play_add : X.play (F + G) = X.play F + X.play G :=
  Score2.toScore_injective ((X.stHom A).mapScore_add F G)

@[simp] theorem play_sup : X.play (F ⊔ G) = X.play F ⊔ X.play G :=
  Score2.toScore_injective ((X.stHom A).mapScore_sup F G)

@[simp] theorem play_inf : X.play (F ⊓ G) = X.play F ⊓ X.play G :=
  Score2.toScore_injective ((X.stHom A).mapScore_inf F G)

@[simp] theorem law_play :
    (X.play F).law = ENNReal.ofReal X.rank • F.law :=
  (X.stHom A).law_mapScore F

@[simp] theorem mean_play :
    (X.play F).mean = X.rank * F.mean :=
  (X.stHom A).mean_mapScore F

@[simp] theorem pairLaw_play :
    (X.play F).pairLaw (X.play G) = ENNReal.ofReal X.rank • F.pairLaw G :=
  (X.stHom A).pairLaw_mapScore F G

@[simp] theorem pair_play :
    (X.play F).pair (X.play G) = X.rank * F.pair G :=
  (X.stHom A).pair_mapScore F G

@[simp] theorem d1_play :
    (X.play F).d1 (X.play G) = X.rank * F.d1 G :=
  (X.stHom A).d1_mapScore F G

@[simp] theorem dist_play :
    dist (X.play F) (X.play G) = X.rank * dist F G := by
  have h : Real.sqrt X.rank = X.rank := by rcases X.rank_spec with h|h <;> simp [h]
  rw [← h]
  exact (X.stHom A).d2_mapScore F G

end Screen

namespace Beam

variable {S : Static} {X Y : Screen S} (b : Beam X Y) (F G : X.Flag A)

@[simp] theorem gt_flag (t : ℝ) : (b.flag F).gt t = b.cut (F.gt t) :=
  (b.lip A).gt_mapScore F t

theorem flag_mono : Monotone (b.flag : X.Flag A → _) :=
  fun _ _ h t => b.monotone (h t)

@[simp] theorem flag_constant (t : ℝ) :
    b.flag (Score2.constant t : X.Flag A) = Score2.constant t := by
  ext
  simp only [ge_flag, Score2.toScore_constant, Score.ge_constant]
  split <;> simp

@[simp] theorem flag_zero : b.flag (0 : X.Flag A) = 0 := b.flag_constant 0

@[simp] theorem flag_ind (x : X.Cut A) : b.flag (Score2.ind x) = Score2.ind (b.cut x) := by
  ext
  simp only [ge_flag, Score2.toScore_ind, Score.ge_ind]
  split_ifs <;> simp

theorem flag_inRange {F : X.Flag A} {a c : ℝ} (h : F.InRange a c) :
    (b.flag F).InRange a c := by
  change Score2.constant a ≤ _ ∧ b.flag F ≤ Score2.constant c
  rw [← b.flag_constant, ← b.flag_constant c]
  exact ⟨b.flag_mono h.1, b.flag_mono h.2⟩

theorem flag_bounded {F : X.Flag A} (h : F.Bounded) : (b.flag F).Bounded := by
  obtain ⟨a, c, h⟩ := h
  exact ⟨a, c, b.flag_inRange h⟩

@[simp] theorem flag_addConst (t : ℝ) :
    b.flag (F.addConst t) = (b.flag F).addConst t := by
  ext
  simp

@[simp] theorem flag_scale (t : ℝ) : b.flag (F.scale t) = (b.flag F).scale t := by
  ext
  simp only [ge_flag, Score2.toScore_scale]
  rcases le_or_gt t 0 with h|h
  · simp only [Score.scale_neg_or_zero _ h]
    exact congrArg (fun z : Y.Flag A => z.ge _) b.flag_zero
  · simp [Score.ge_scale _ h]

@[simp] theorem flag_inf_constant (t : ℝ) :
    b.flag (F ⊓ Score2.constant t) = b.flag F ⊓ Score2.constant t := by
  ext
  simp only [ge_flag, Score2.toScore_inf, Score2.toScore_constant, Score.ge_inf,
    Score.ge_constant]
  split <;> simp

@[simp] theorem flag_sup_constant (t : ℝ) :
    b.flag (F ⊔ Score2.constant t) = b.flag F ⊔ Score2.constant t := by
  ext
  simp only [ge_flag, Score2.toScore_sup, Score2.toScore_constant, Score.ge_sup,
    Score.ge_constant]
  split <;> simp

theorem flag_add
    (hi : ∀ s t, b.cut (F.ge s ⊓ G.ge t) = b.cut (F.ge s) ⊓ b.cut (G.ge t))
    (hs : ∀ s t, b.cut (F.ge s ⊔ G.ge t) = b.cut (F.ge s) ⊔ b.cut (G.ge t)) :
    b.flag (F + G) = b.flag F + b.flag G :=
  Score2.toScore_injective ((b.lip A).mapScore_add F G hi hs)

theorem flag_add_play {C} {f : Port A C} {g : Port B C} (h : f.Apart g)
    (F : X.Flag A) (D : S.Flag B) :
    b.flag (X.run f F + X.run g (X.play D)) =
      Y.run f (b.flag F) + Y.run g (Y.play D) := by
  rw [flag_add, flag_run, flag_run, flag_play]
  · intro s t
    rw [Rack.ge_run, Rack.ge_run, Screen.ge_play, b.cut_box h, cut_push, cut_push, cut_st]
  · intro s t
    rw [Rack.ge_run, Rack.ge_run, Screen.ge_play, b.cut_hull h, cut_push, cut_push, cut_st]

namespace Exact

variable {b} (h : b.Exact)

include h

theorem flag_inf (F G : X.Flag A) : b.flag (F ⊓ G) = b.flag F ⊓ b.flag G :=
  Score2.ext (funext fun _ => h.inf ..)

theorem flag_sup (F G : X.Flag A) : b.flag (F ⊔ G) = b.flag F ⊔ b.flag G :=
  Score2.ext (funext fun _ => h.sup ..)

theorem flag_add (F G : X.Flag A) : b.flag (F + G) = b.flag F + b.flag G :=
  b.flag_add _ _ (fun _ _ => h.inf ..) (fun _ _ => h.sup ..)

end Exact

end Beam

end OAI.NumberTheory.Langlands.GaloisReciprocity
