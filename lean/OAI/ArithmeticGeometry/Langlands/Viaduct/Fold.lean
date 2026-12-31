module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Comparison
import OAI.ArithmeticGeometry.Langlands.Viaduct.Dusk
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.ArithmeticGeometry.Langlands.Viaduct.Projection
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Projection vocabulary, means and duality

* Wrappers for Riser to certify the meaning of projection.
* `Single` → `Mean` (mean one-sided bound → projection in mean).
* Transporting projection formulas across orientation.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set _root_.Filter

section

variable {D E : Type} [CompleteLattice D] [Ranked D] [CutOK D]
    [CompleteLattice E] [Ranked E] [CutOK E]

def maximizers (i : RankHom D E) (F : Score E) (t : ℝ) : Set D :=
  {x | ∀ y : D, F.pair (.ind (i y)) - t * rk y ≤ F.pair (.ind (i x)) - t * rk x}

structure ProjectionSound (i : RankHom D E) (F : Score E) : Prop where
  l2 : (bearing i F).L2
  mean : (bearing i F).mean = F.mean
  bounded : F.Bounded → (bearing i F).Bounded
  range {a b : ℝ} : F.InRange a b → (bearing i F).InRange a b
  greatest (t : ℝ) : IsGreatest (maximizers i F t) ((bearing i F).ge t)
  least (t : ℝ) : IsLeast (maximizers i F t) ((bearing i F).gt t)
  gap (G : Score D) : G.L2 → let P := bearing i F
    F.pair (i.mapScore G) - G.pair G / 2 ≤ P.pair P / 2 - P.d2 G ^ 2 / 2
  attained : let P := bearing i F
    F.pair (i.mapScore P) = P.pair P
  obtuse (G : Score D) : G.L2 → let P := bearing i F
    F.d2 (i.mapScore P) ^ 2 + P.d2 G ^ 2 ≤ F.d2 (i.mapScore G) ^ 2
  contraction (G : Score E) : G.L2 → (bearing i F).d2 (bearing i G) ≤ F.d2 G

theorem projectionSound (i : RankHom D E) (hi : i.scale = 1) (F : Score E) (h : F.L2) :
    ProjectionSound i F where
  l2 := Bearing.l2 i hi h
  mean := Bearing.mean i h.l1
  bounded := Bearing.bounded i hi
  range := Bearing.inRange i hi
  greatest t := ⟨Bearing.opt i h.l1 t, fun _ => Bearing.greatest i h.l1⟩
  least t := ⟨Bearing.opt_gt i h.l1 t, fun _ => Bearing.least i h.l1⟩
  gap G hG := by
    dsimp only
    rw [Score.d2_sq (Bearing.l2 i hi h) hG]
    linarith only [Bearing.major i hi h hG]
  attained := Bearing.square i hi h
  obtuse _ hG := Bearing.obtuse i hi h hG
  contraction _ := Bearing.d2 i hi h

theorem tensorSound {N : Type} [CompleteLattice N] [Ranked N] [CutOK N]
    (P : IndepPair D E N) {F : Score D} {G : Score E} (hf : F.Bounded) (hg : G.Bounded) :
    (P.tensor F G).Bounded ∧ ∀ t, (P.tensor F G).gt t =
      ⨆ a, ⨆ b, ⨆ (_ : t < a + b), P.rect (F.ge a) (G.ge b) :=
  ⟨hf.tensor P hg, P.gt_tensor F G⟩

end

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type} {Ω : Type} [TopologicalSpace Ω]
variable [C.Complete] [H.Complete] [L.Complete] {J : Joint H L Ω}

section

variable [MeasurableSpace Ω]

private theorem dominate {D : Type} [PartialOrder D] {f g : D → ℝ} {z : D} (h : f ≤ g)
    (hf : f z = g z) (hg : IsGreatest {y | ∀ x, g x ≤ g y} z) :
    IsGreatest {y | ∀ x, f x ≤ f y} z :=
  ⟨fun x => (h x).trans ((hg.1 x).trans hf.ge),
   fun y hy => hg.2 fun x => (hg.1 x).trans (hf.ge.trans ((hy z).trans (h y)))⟩

theorem Joint.Mean.test {i : C.Emb H} {j : C.Emb L} {v : Measure Ω}
    [IsProbabilityMeasure v] (h : J.Mean i j v) (a : J.Agree i j) :
    J.Test i v := by
  intro X F t hF ht y
  have d := (h F hF t).1 y
  simp only [a.pair_ind_right, integral_const, probReal_univ, one_smul, j.rk_app] at d
  exact sub_nonpos.mp (d.trans (sub_nonpos.mpr (ht _)))

theorem Joint.Single.mean {i : C.Emb H} {j : C.Emb L} {v : Measure Ω}
    [IsProbabilityMeasure v] (s : J.Single i j v) (a : J.Agree i j) :
    J.Mean i j v := by
  intro X F hF t
  let P := proj i F
  let Q := (j.rankHom X).mapScore P
  have hP : P.L2 := Bearing.l2 _ rfl hF.l2
  have hQ : Q.L2 := hP.mapScore _
  apply dominate
    (f := fun y => (∫ ω, J.pair ω F (.ind y) ∂v) - t * rk y)
    (g := fun y => Q.pair (.ind y) - t * rk y)
  · exact fun y => sub_le_sub (s _ _ hF (Score.bounded_ind y)) le_rfl
  · congr 1
    simp only [a.pair_ind_right, integral_const, probReal_univ, one_smul]
    calc
      _ = P.pair (.ind (P.ge t)) :=
        Bearing.sharp_cut (i.rankHom X) hF.l2.l1 (Bearing.opt _ hF.l2.l1 t)
      _ = Q.pair ((j.rankHom X).mapScore (.ind (P.ge t))) := by
        dsimp only [Q]
        rw [RankHom.pair_mapScore, show (j.rankHom X).scale = 1 from rfl, one_mul]
      _ = _ := by rw [RankHom.mapScore_ind]; rfl
  · have hg := (projectionSound (.id _) rfl Q hQ).greatest t
    have e := Bearing.retract (.id _) rfl hQ.l1
    rw [RankHom.id_mapScore] at e
    rw [e] at hg
    exact hg

end

private theorem pinched {x y z w : ℝ} (h : x + z ^ 2 ≤ y) (k : y + w ^ 2 ≤ x) : z = 0 := by
  nlinarith [sq_nonneg z, sq_nonneg w]

private theorem dusk_proj (i : C.Emb H) {F : Score (H.pred X)} (h : F.L2) :
    proj i.op (dusk F) = dusk (proj i F) := by
  unfold proj
  have hd := (l2_dusk _).mpr h
  obtain ⟨G, e⟩ := surj_dusk C X (bearing (i.op.rankHom X.op) (dusk F))
  have hG : G.L2 := by
    rw [← l2_dusk, e]
    exact Bearing.l2 _ rfl hd
  have hP := Bearing.l2 (i.rankHom X) rfl h
  have h₁ := Bearing.obtuse (i.rankHom X) rfl h hG
  have h₂ := Bearing.obtuse (i.op.rankHom X.op) rfl hd ((l2_dusk _).mpr hP)
  rw [← e, dusk_image, dusk_image, d2_dusk, d2_dusk, d2_dusk] at h₂
  rw [← e, ← Score.eq_of_d2_eq_zero hG hP (pinched h₂ h₁)]

omit [Tensor W] in
private theorem op_surj : Function.Surjective (fun X : W => X.op) :=
  fun X => ⟨X.unop, rfl⟩

theorem Additive.op [C.Independent] [H.Independent] {i : C.Emb H}
    (h : Additive i) : Additive i.op := by
  intro X Y
  obtain ⟨X, rfl⟩ := op_surj X
  obtain ⟨Y, rfl⟩ := op_surj Y
  intro F G hF hG
  obtain ⟨F, rfl⟩ := surj_dusk H X F
  obtain ⟨G, rfl⟩ := surj_dusk H Y G
  rw [bounded_dusk] at hF hG
  rw [dusk_proj _ hF.l2, dusk_proj _ hG.l2]
  exact (congrArg (proj i.op) (dusk_tensor F G)).trans <|
    (dusk_proj i (hF.tensor (H.pair X Y) hG).l2).trans <|
      (congrArg dusk (h hF hG)).trans (dusk_tensor _ _).symm

namespace Joint

variable {i : C.Emb H} {j : C.Emb L}

theorem Pointwise.op [Group K] {a : C.RightAct K} {g : Ω → K}
    (h : J.Pointwise i j a g) : J.op.Pointwise i.op j.op (opAct a) g := by
  intro ω X
  obtain ⟨X, rfl⟩ := op_surj X
  intro F hF
  obtain ⟨F, rfl⟩ := surj_dusk H X F
  rw [l2_dusk] at hF
  change proj (J.right ω).op (((J.left ω).op.rankHom X.op).mapScore (dusk F)) =
    ((j.comp (a.act (g ω)⁻¹)).op.rankHom X.op).mapScore (proj i.op (dusk F))
  rw [dusk_image, dusk_proj _ (hF.mapScore _), dusk_proj _ hF, dusk_image, h ω _ hF]
  rfl

variable [MeasurableSpace Ω] {v : Measure Ω}

theorem Single.op (h : J.Single i j v) : J.op.Single i.op j.op v := by
  intro X
  obtain ⟨X, rfl⟩ := op_surj X
  intro F G hF hG
  obtain ⟨F, rfl⟩ := surj_dusk H X F
  obtain ⟨G, rfl⟩ := surj_dusk L X G
  rw [bounded_dusk] at hF hG
  rw [dusk_proj _ hF.l2, dusk_image, pair_dusk]
  simpa only [pair_op] using h F G hF hG

theorem commutes_op : J.op.Commutes i.op j.op v ↔ J.Commutes i j v := by
  constructor
  · intro h X F G hF hG
    have h' := h ((bounded_dusk F).mpr hF) ((bounded_dusk G).mpr hG)
    rw [dusk_proj _ hF.l2, dusk_proj _ hG.l2, pair_dusk] at h'
    simpa only [pair_op] using h'
  · intro h X
    obtain ⟨X, rfl⟩ := op_surj X
    intro F G hF hG
    obtain ⟨F, rfl⟩ := surj_dusk H X F
    obtain ⟨G, rfl⟩ := surj_dusk L X G
    rw [bounded_dusk] at hF hG
    rw [dusk_proj _ hF.l2, dusk_proj _ hG.l2, pair_dusk]
    simpa only [pair_op] using h hF hG

end Joint
end OAI.ArithmeticGeometry.Langlands.Viaduct
