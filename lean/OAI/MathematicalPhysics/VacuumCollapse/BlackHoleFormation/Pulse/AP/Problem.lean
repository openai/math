module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxLemmas

/-! Basic weakening lemmas for AP rectangles. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem

set_option autoImplicit false

public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P : Problem} {k j : ℕ∞ω} {B C : Box} {s : Pt → State} {δ ε : ℝ}

theorem Fenced.out (h : P.Fenced B s) : P.Out B s :=
  fun p hp htop => (h.top p hp htop).le

theorem Solves.of_le (h : P.Solves k B s) (hle : j ≤ k) : P.Solves j B s where
  equiv := h.equiv
  cd p hp := (h.cd p hp).of_le hle
  onSet := h.onSet

theorem SolvesAt.move {p : Pt} (h : P.SolvesAt B s p)
    (hlo : C.lo = B.lo) (hbot : C.bot = B.bot) : P.SolvesAt C s p where
  full := h.full
  left he := h.left (he.trans hlo)
  bot he := h.bot (he.trans (congrFun hbot _))

theorem Solves.mono (h : P.Solves k B s)
    (hlo : C.lo = B.lo) (hbot : C.bot = B.bot) (hset : C.set ⊆ B.set) : P.Solves k C s where
  equiv := h.equiv
  cd p hp := h.cd p (hset hp)
  onSet p hp := (h.onSet p (hset hp)).move hlo hbot

theorem Corner.of_le (h : P.Corner k B) (hle : j ≤ k) : P.Corner j B :=
  h.imp fun _ hs x hx => (hs x hx).mono fun _ hq => ⟨hq.1.of_le hle, hq.2⟩

theorem Corner.mono (h : P.Corner k B)
    (hlo : C.lo = B.lo) (hbot : C.bot = B.bot) (hset : C.set ⊆ B.set) : P.Corner k C := by
  refine h.imp fun _ hs x hx => ?_
  have hb : x ∈ B.corner := ⟨⟨hset hx.1.1, hx.1.2.trans hlo⟩, hset hx.2.1,
    hx.2.2.trans (congrFun hbot _)⟩
  refine (hs x hb).mono fun p hq => ⟨hq.1, fun hc => (hq.2 ?_).move hlo hbot⟩
  exact ⟨hlo.ge.trans hc.1, (congrFun hbot _).ge.trans hc.2.1, hc.2.2⟩

theorem Works.of_le (h : P.Works k B δ) (hle : j ≤ k) : P.Works j B δ :=
  { h with corner := fun hb => (h.corner hb).of_le hle }

theorem Works.mono (h : P.Works k B δ)
    (hlo : C.lo = B.lo) (hbot : C.bot = B.bot) (hset : C.set ⊆ B.set)
    (hle : ε ≤ δ) : P.Works k C ε where
  inv := h.inv
  lapse p hp := h.lapse p (hset hp)
  spin := h.spin
  equiv := h.equiv
  scri hc p hp := h.scri (hbot.symm.trans hc) p ⟨hset hp.1, hp.2.trans (congrFun hbot _)⟩
  corner hc := (h.corner (hbot.symm.trans hc)).mono hlo hbot hset
  thick hc p hp hw := by
    rw [hbot] at hw hc
    exact (h.thick hc p (hset hp) (hw.trans hle)).move hlo hbot

theorem Solves.shrink (h : P.Solves k (B.grow δ) s) (hle : ε ≤ δ) :
    P.Solves k (B.grow ε) s :=
  h.mono rfl rfl (B.grow_mono hle)

theorem Solves.ungrow (h : P.Solves k (B.grow δ) s) (hδ : 0 ≤ δ) :
    P.Solves k B s :=
  h.mono rfl rfl (B.subset_grow hδ)

theorem Works.shrink (h : P.Works k (B.grow δ) δ) (hle : ε ≤ δ) :
    P.Works k (B.grow ε) ε :=
  h.mono rfl rfl (B.grow_mono hle) hle

theorem Works.ungrow (h : P.Works k (B.grow δ) δ) (hδ : 0 ≤ δ) :
    P.Works k B δ :=
  h.mono rfl rfl (B.subset_grow hδ) le_rfl

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n m : ℕ} {K : Set Y}
  {z : Filter ι} {Q : ι → Y → Problem} {R : Y → Problem} {u : Y → Pt → State}

theorem Converges.of_le (h : Converges n z K B Q R) (hle : m ≤ n) :
    Converges m z K B Q R where
  e y hy := (h.e y hy).mono fun _ hy => hy.of_le (Nat.cast_le.mpr hle)
  l y hy := (h.l y hy).mono fun _ hy => hy.of_le (Nat.cast_le.mpr hle)
  left y hy := (h.left y hy).mono fun _ hy => hy.of_le (Nat.cast_le.mpr hle)
  bot y hy := (h.bot y hy).mono fun _ hy => hy.of_le (Nat.cast_le.mpr hle)

theorem Reference.of_le (h : Reference n K B R u) (hle : m ≤ n) :
    Reference m K B R u where
  cd x hx := (h.cd x hx).of_le (Nat.cast_le.mpr hle)
  fence := h.fence
  margin := h.margin.imp fun _ hd => ⟨hd.1, hd.2.mono fun _ hy =>
    ⟨hy.1.of_le (Nat.cast_le.mpr hle), hy.2.1.of_le (Nat.cast_le.mpr hle), hy.2.2⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
