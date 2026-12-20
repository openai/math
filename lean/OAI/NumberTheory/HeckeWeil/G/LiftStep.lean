module
public import OAI.NumberTheory.HeckeWeil.G.Scene
public import OAI.NumberTheory.HeckeWeil.G.Recode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Lifting steps of whole stages to arrows on scenes -/

open _root_.OAI.NumberTheory.HeckeWeil.G.Frame Web

variable {F G H : Frame}

namespace Flips

variable {r : Recode F G} (f : Flips r) (s : Recode G H)

def push : Flips (r.trans s) where
  gate n A := s.map (f.gate n A)
  sq n A := by rw [← s.map_seq, f.sq, s.map_id]; rfl
  natural n _ _ g := by
    exact (s.map_seq _ _).symm.trans
      ((congrArg s.map (f.natural n g)).trans (s.map_seq _ _))
  zip n A B := by
    simp only [Recode.trans, ← seq_seq, ← s.zip_par]
    rw [seq_seq, ← s.map_seq, f.zip, s.map_seq, ← seq_seq]

lemma map_part (n A B) :
    s.map (f.part n A B) = (f.push s).part n A B := by
  simp only [part, push, Recode.trans]
  chase_gate

end Flips

namespace Scene

variable {P : Type} {ν : P → ℝ} (S : Scene ν F) {t : Stage ν}
  (a : Step S.st t)

variable (f : Flips (S.r.trans a.r))

/-- Next scene after a step, with prescribed flips. -/
@[implicit_reducible] def liftWith : Scene ν F :=
  ⟨t, S.r.trans a.r, f⟩

variable {W : Web S.st.F} {D : Web t.F} [CompleteCat W]

def liftLink (e : CEmb W D a.r) : Link S (S.liftWith a f) W D where
  pt x := e.pt x
  zero A := e.zero _
  center hx := e.center hx
  metric hx hy := e.dist hx hy
  act g hx := e.act _ hx
  ten hx hy := by
    rw [e.act _ (hx.ten hy), e.ten hx hy]
    exact (act_seq ..).symm

def liftArrowWith : Arrow S (S.liftWith a f) where
  gen := S.liftLink a f a.gen
  loc v := S.liftLink a f (a.loc v)
  solar v hx := a.solar v hx
  height hx := a.height hx

lemma lift_sync_link (e : CEmb W D a.r) {n}
    (h : f.gate n = (S.f.push a.r).gate n) : (S.liftLink a f e).Sync n where
  gate hx := by
    apply (e.act _ hx).trans
    congr 1
    exact (congrFun h _).symm
  part hx := by
    apply (e.act _ hx).trans
    congr 1
    apply (S.f.map_part _ _ _ _).trans
    simp [Flips.part, liftWith, h]

lemma lift_sync_with {n}
    (h : f.gate n = (S.f.push a.r).gate n) : (S.liftArrowWith a f).Sync n :=
  ⟨S.lift_sync_link _ _ _ h, fun _ => S.lift_sync_link _ _ _ h⟩

/-- Next scene with transported flips. -/
@[implicit_reducible] def lift : Scene ν F :=
  S.liftWith a (S.f.push a.r)

def liftArrow : Arrow S (S.lift a) :=
  S.liftArrowWith a _

lemma lift_sync (n) : (S.liftArrow a).Sync n :=
  S.lift_sync_with _ _ rfl

end OAI.NumberTheory.HeckeWeil.G.Scene
