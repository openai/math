module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Image
public import OAI.NumberTheory.BSD.C11.A.Bridge.Pi

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L M L' M' : Type*} [RankLat L] [RankLat M] [RankLat L'] [RankLat M']
variable {i : L → M} {g : Grading L} {D : Degree L} {H : Degree M}

/-- Associated graded degree followed by adding cellwise shifts. -/
abbrev Degree.gShift (D : Degree L) (hg : D.GradingRegular g) (s : g.I → ℝ) :
    Degree g.Gr :=
  .pi fun j => (D.cell hg j).shift (s j)

lemma Degree.gShift_zero (D : Degree L) (hg : D.GradingRegular g) :
    D.gShift hg 0 = D.graded hg := by
  refine congrArg Degree.pi (funext fun j =>
    Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_))
  simpa using (D.cell hg j).d_shift hx 0

namespace C11

def Bridge.cost (D : Degree L) (β c : ℝ) (g : Grading L) (s : g.I → ℝ) : ℝ :=
  c + (1-β) * ∑ j, total (g.Cell j) *
    ((D.cellMean g j + s j)^2 - (D.cellMean g j)^2)

lemma Bridge.cost_zero (D : Degree L) (β c : ℝ) (g : Grading L) :
    Bridge.cost D β c g 0 = c := by simp [cost]

lemma Matches.imageRegular (ha : Matches i D H) (hi : Embed 1 i)
    (hg : D.GradingRegular g) :
    H.GradingRegular (g.image hi.toPush) :=
  fun j => ⟨(ha _ (hg j).1).1,(ha _ (hg j).2).1⟩

lemma Matches.cell (ha : Matches i D H) (hi : Embed 1 i)
    (hg : D.GradingRegular g) (j : g.I) :
    Matches (g.partImage hi.toPush j) (D.cell hg j)
      (H.cell (ha.imageRegular hi hg) j) := by
  intro x hx
  obtain ⟨hy,hy'⟩ := ha x.1 hx
  have hy'' : H.reg (g.partImage hi.toPush j x) := hy
  refine ⟨hy,?_⟩
  rw [H.d_cell hy'', D.d_cell hx]
  exact congrArg₂ (· - ·) hy' (ha _ (hg j).1).2

lemma Matches.grade (ha : Matches i D H) (hi : Embed 1 i)
    (hg : D.GradingRegular g) (s : g.I → ℝ) :
    Matches (g.pieces hi.toPush) (D.gShift hg s)
      (H.gShift (ha.imageRegular hi hg) s) :=
  Matches.pi (fun j =>
    (ha.cell hi hg j).shifted (g.partImage_embed hi j) (s j))

lemma Matches.transfer {D' : Degree L'} {H' : Degree M'}
    {f : L → L'} {j : M → M'} {i' : L' → M'}
    (ha : Matches i D H)
    (hf : D.FullEmbedding D' f) (hj : Escort j H H')
    (sq : ∀ x, D.reg x → j (i x) = i' (f x)) : Matches i' D' H' := by
  intro y hy
  obtain ⟨x,rfl⟩ := hf.surj hy
  have hx := (hf.reg _).mp hy
  rw [hf.d, ← sq _ hx]
  exact (ha.trans hj.agree) _ hx

class BridgeGrade : Prop where
  grade {A B : Type 1} [RankLat A] [RankLat B]
    {D : Degree A} {H : Degree B} {β c : ℝ} {i : A → B}
    (hb : Bridge i D.reg D H β c) (hi : Embed 1 i)
    (ha : Matches i D H) (hβ : 0 < β)
    {g : Grading A} (hg : D.GradingRegular g) (s : g.I → ℝ) :
    Bridge (g.pieces hi.toPush) (D.gShift hg s).reg
      (D.gShift hg s) (H.gShift (ha.imageRegular hi hg) s) β
      (Bridge.cost D β c g s)
  transfer {A B A' B' : Type 1}
    [RankLat A] [RankLat B] [RankLat A'] [RankLat B']
    {D : Degree A} {H : Degree B} {D' : Degree A'} {H' : Degree B'}
    {β c : ℝ}
    {i : A → B} {i' : A' → B'} {f : A → A'} {j : B → B'}
    (hb : Bridge i D.reg D H β c) (hi : Embed 1 i) (hi' : Embed 1 i')
    (hβ : 0 < β)
    (hf : D.FullEmbedding D' f) (hj : Escort j H H')
    (sq : ∀ x, D.reg x → j (i x) = i' (f x)) :
    Bridge i' D'.reg D' H' β c

lemma BridgeGrade.grade_unshifted [BridgeGrade]
    {A B : Type 1} [RankLat A] [RankLat B]
    {D : Degree A} {H : Degree B} {β c : ℝ} {i : A → B}
    (hb : Bridge i D.reg D H β c) (hi : Embed 1 i)
    (ha : Matches i D H) (hβ : 0 < β)
    {g : Grading A} (hg : D.GradingRegular g) :
    Bridge (g.pieces hi.toPush) (D.graded hg).reg
      (D.graded hg) (H.graded (ha.imageRegular hi hg)) β c := by
  have e := BridgeGrade.grade hb hi ha hβ hg 0
  rw [Bridge.cost_zero] at e
  rw [← D.gShift_zero, ← H.gShift_zero]
  exact e

end C11
end OAI.NumberTheory.BSD
