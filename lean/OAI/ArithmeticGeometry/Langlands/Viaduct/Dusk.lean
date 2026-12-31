module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Head
public import OAI.NumberTheory.Langlands.Score.ScoreDual
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score2Dual
import OAI.NumberTheory.Langlands.Score.ScoreDualAdd

/-!
# Opposite joint, position and scores

To cover both orientations in P5 bridge.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set _root_.Filter

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type} {Ω : Type} [TopologicalSpace Ω]

variable (H) (X)

theorem dusk_rk (x : H.pred X) :
    rk (H.toOp _ x) = rk (OrderDual.toDual x) := by
  rw [H.rk_toOp, rk_toDual, Ranked.dualOffset_eq]
  simp

def duskRank : RankHom (H.pred X)ᵒᵈ (H.op.pred X.op) where
  toBoundedLatticeHom := BoundedLatticeHom.id _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (dusk_rk H X x).trans (one_mul _).symm

def dawnRank : RankHom (H.op.pred X.op) (H.pred X)ᵒᵈ where
  toBoundedLatticeHom := BoundedLatticeHom.id _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (dusk_rk H X x).symm.trans (one_mul _).symm

variable {H X}

section
variable [H.Complete]

/-- Take the dual of this score and view on opposite wire. -/
def dusk (F : Score (H.pred X)) : Score (H.op.pred X.op) :=
  (duskRank H X).mapScore F.dual

theorem surj_dusk (H : WireSys W) [H.Complete] (X : W) :
    Function.Surjective (@dusk W _ H X _) := by
  intro G
  let F := (dawnRank H X).mapScore G
  refine ⟨F.dual, ?_⟩
  erw [dusk, Score2.dual_undual']
  exact Score.ext rfl

variable (F G : Score (H.pred X))

@[simp]
theorem pair_dusk : (dusk F).pair (dusk G) = F.pair G := by
  rw [dusk, dusk, RankHom.pair_mapScore, Score.pair_dual]
  exact one_mul _

@[simp]
theorem d2_dusk : (dusk F).d2 (dusk G) = F.d2 G := by
  rw [dusk, dusk, RankHom.d2_mapScore, Score.d2_dual]
  simp [duskRank]

@[simp]
theorem l2_dusk : (dusk F).L2 ↔ F.L2 := by
  rw [dusk, RankHom.l2_mapScore_iff _ (by exact zero_lt_one), Score.dual_l2]

theorem dusk_le : dusk F ≤ dusk G ↔ G ≤ F := by
  rw [dusk, dusk, RankHom.mapScore_le_mapScore_iff, Score.dual_le_dual]
  exact zero_lt_one

theorem dusk_constant (t : ℝ) :
    dusk (.constant t : Score (H.pred X)) = .constant (-t) := by
  rw [dusk, Score.dual_constant, RankHom.mapScore_constant]

@[simp]
theorem bounded_dusk : (dusk F).Bounded ↔ F.Bounded := by
  constructor
  · rintro ⟨a, b, hb, ht⟩
    refine ⟨-b, -a, (dusk_le ..).mp ?_, (dusk_le ..).mp ?_⟩ <;>
      rwa [dusk_constant, neg_neg]
  · rintro ⟨a, b, h⟩
    exact ⟨_, _, h.dual.mapScore _⟩

theorem dusk_image [L.Complete] (e : H.Emb L) :
    (e.op.rankHom X.op).mapScore (dusk F) = dusk ((e.rankHom X).mapScore F) := by
  refine Score.ext (funext fun t => ?_)
  simp only [dusk, RankHom.ge_mapScore, Score.ge_dual, RankHom.gt_mapScore]
  rfl

theorem dusk_tensor [H.Independent] {Y : W} (G : Score (H.pred Y)) :
    (H.op.pair X.op Y.op).tensor (dusk F) (dusk G) = dusk ((H.pair X Y).tensor F G) := by
  rw [IndepPair.tensor, IndepPair.tensor]
  simp only [dusk, Score.dual_add, RankHom.mapScore_add]
  refine congrArg₂ _ (Score.ext (funext fun t => ?_)) (Score.ext (funext fun t => ?_)) <;>
    simp only [RankHom.ge_mapScore, Score.ge_dual, RankHom.gt_mapScore]
  · rfl
  · exact (H.toOp_lcyl _ _).symm
end

variable (J : Joint H L Ω)

@[simp]
theorem Joint.pair_op [H.Complete] [L.Complete] (ω : Ω) (F : Score (H.pred X))
    (G : Score (L.pred X)) :
    J.op.pair ω (dusk F) (dusk G) = J.pair ω F G := by
  simp only [pair, op, dusk_image]
  exact pair_dusk ..

variable [Group K]

variable [TopologicalSpace K] [MeasurableSpace K]
  [IsTopologicalGroup K] [BorelSpace K]

theorem Pose.op {J : Joint H L Ω} {c : C.Emb M} {i : M.Emb H} {j : M.Emb L}
    {a : M.RightAct K} {g : Ω → K} (p : Pose J c i j a g) :
    Pose J.op c.op i.op j.op (opAct a) g := by
  refine ⟨?_, fun k X x => p.fixed (X := X.unop) k x,
    p.continuous, fun ω X x => p.shift (X := X.unop) ω x⟩
  obtain ⟨X, q, hq⟩ := p.gauge
  let f (s : Set K) := M.toOp X (q.cell sᶜ)
  have mass {s} (hs : MeasurableSet s) :
      q.measure s = ENNReal.ofReal (rk (f s) - rk (⊥ : M.op.pred X.op)) := by
    have h := rk_sup_add_rk_inf (q.cell s) (q.cell sᶜ)
    rw [← q.cell_union hs hs.compl, ← q.cell_inter hs hs.compl] at h
    rw [q.measure_apply hs]
    simp [f] at *
    congr 1
    linarith
  let r := Meter.ofCell f q.measure (by simp [f]) (by simp [f])
    (fun hs ht => by dsimp only [f]; rw [compl_inter, q.cell_union hs.compl ht.compl]; rfl)
    (fun hs ht => by dsimp only [f]; rw [compl_union, q.cell_inter hs.compl ht.compl]; rfl) mass
  refine ⟨X.op, r, by simpa using hq.pos, ?_⟩
  intro k s hs
  rw [Meter.cell_ofCell hs, Meter.cell_ofCell ((continuous_mul_const _).measurable hs)]
  dsimp only [opAct, f]
  rw [WireSys.Emb.op_apply, hq.cell k hs.compl, preimage_compl]

end OAI.ArithmeticGeometry.Langlands.Viaduct
