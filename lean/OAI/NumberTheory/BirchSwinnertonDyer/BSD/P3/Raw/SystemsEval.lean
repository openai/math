module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationEval

/-!
# Evaluation for child stations

Each star reading respects tags: listening gives a valid label,
so the resulting emission respects tags by `Sheet.emit_maps`.
Hence each child inherits the reading. Thus define evaluation
from child-wired ambient cochains to the child complex as for actual:
evaluation on each face and its projection to stars is computed
by listening to the corresponding label, emitting through child wires
into the untwisted star sections, and taking the sector part.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

variable {C : P4.Context}
    {n m : Node} {j : ℕ}

namespace Station

variable (X : Station n)

theorem emit_maps (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    (D.wTagObj (X.ambient.X j)).Maps (D.tag a X.A) ((incl C).map (X.emit D a u)) :=
  D.emit_maps a (X.label_listen a.val.root_mem hu)

/-- Emit via child wires. The formula on generators is
`Sheet.emit_child` at `X.label_listen a.val.root_mem hu`. -/
abbrev emitC (c : Child) (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    (D.WC c).obj (X.ambient.X j) ⟶ ((D.venueC c n).V a).obj X.A :=
  (X.emit_maps D a u hu).child c

abbrev readC (c : Child) (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    (D.WC c).obj (X.ambient.X j) ⟶ (X.systemC c D).obj a :=
  X.emitC c D a u hu ≫ (X.transport.split (D.venueC c n) a).π

theorem read_relates (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    (D.wTagObj (X.ambient.X j)).Relates ((X.systemTag D).app a)
      ((incl C).map (X.read D a u hu))
      (fun c => X.readC c D a u hu) :=
  (X.emit_maps D a u hu).relates.compMap (X.split_π_relates D a)

theorem reading_maps (D : Sheet C) :
    ReadMaps D.wTag (X.systemTag D) (X.reading D) :=
  fun a _ u hu => (X.read_relates D a u hu).maps

abbrev readingC (c : Child) (D : Sheet C) : Reading (D.WC c) X.ambient (X.systemC c D) :=
  (X.reading_maps D).child c

theorem readingC_read (c : Child) (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    (X.readingC c D).read a u hu = X.readC c D a u hu :=
  (X.read_relates D a u hu).child c

/-- Evaluation using child wires to the child station complex. -/
def evalC (c : Child) (D : Sheet C) (J) :
    (D.CWC c).obj X.ambient ⟶ X.complexC c D J :=
  (X.readingC c D).eval (X.foldC c D) J

theorem eval_relates (D : Sheet C) (J) :
    (D.cwTag X.ambient).Relates (X.complexTag D J)
      (((castOut C).mapHomologicalComplex _).map (X.eval D J))
      (fun c => X.evalC c D J) :=
  (X.facesTag D).faces_test (-1) J ((X.reading_maps D).eval_π (X.foldTag D) J)

variable (c : Child) (D : Sheet C)

@[reassoc]
theorem eval_πC (J) (s : Faces J) (h : s.val.card = j+1) :
    (X.evalC c D J).f j ≫ faceCochain.π (-1) J (X.facesC c D) j s =
      (X.readingC c D).face (X.foldC c D) s.val (FaceRead.vertices s.val h)
        (FaceRead.mem _ _) :=
  (X.readingC c D).eval_π _ _ _ h

@[reassoc]
theorem eval_projC (J) (s : Faces J) (h : s.val.card = j+1)
    (a : Wheel C n) (ha : s.val ⊆ a.val.face) :
    (X.evalC c D J).f j ≫ faceCochain.π (-1) J (X.facesC c D) j s ≫ X.projC c D a ha =
      Pro.const.map (X.readC c D a (FaceRead.vertices s.val h)
        (fun k => ha (FaceRead.mem _ _ k))) := by
  rw [X.eval_πC_assoc _ _ _ _ h, ← X.readingC_read]
  exact (X.readingC c D).face_proj (X.foldC c D) _ _ _ a ha

@[reassoc]
theorem eval_omitC {I J} (h : I ⊆ J) :
    X.evalC c D J ≫ X.omitC c D h = X.evalC c D I :=
  (X.readingC c D).eval_res (X.foldC c D) h

section

variable (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face)

/-- Emission already lands in the sector. -/
@[reassoc]
theorem read_ιC :
    X.readC c D a u hu ≫ (X.transport.split (D.venueC c n) a).ι = X.emitC c D a u hu :=
  ((X.read_relates D a u hu).compMap (X.split_ι_relates D a)).uniqueMap
    (X.emit_maps D a u hu).relates (X.read_ι D a u hu) c

/-- Recipe: listen on an input cochain `x`, yielding a label-dependent
element; take its finite witness `g m` (available by `Sheet.label_test`),
tap `m` and act by `g`. -/
theorem gen_emitC (x : X.ambient.X j) {M : FAb} (m : M.obj)
    {g : Paint → (M ⟶ X.A)} (hg : n.Label a.val.face g)
    (h : ∀ p, (g p).hom m = X.listen a.val.face a.val.root u p x) :
    EW.gen (D.WC c) x ≫ X.emitC c D a u hu =
      EW.gen (D.WC c) m ≫ (D.tap_maps a M).child c ≫ (D.venueC c n).act a g := by
  have e : (D.act_maps a hg).child c = (D.venueC c n).act a g :=
    ((D.venueTag n).act_relates a hg).child c
  rw [← e]
  exact D.emit_child a (X.label_listen a.val.root_mem hu) x m hg h c

end

end Station

@[reassoc]
theorem Route.eval_naturalC {X : Station n} {Y : Station m}
    (r : Route X Y) (c : Child) (D : Sheet C) (J) :
    X.evalC c D J ≫ r.complexMapC c D J =
      (D.CWC c).map r.ambient ≫ Y.evalC c D J :=
  ((X.eval_relates D J).compMap (r.complexMap_relates D J)).uniqueMap
    ((D.cwTag_map r.ambient).compMap (Y.eval_relates D J)) (r.eval_natural D J) c

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
    {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
    (s : Seat n ι) (c : Child) (D : Sheet C) (r : Dial ι T)

abbrev evalC (J) : r.ambient ⋙ D.CWC c ⟶ s.complexC c D r J where
  app N := (s.station r N).evalC c D J
  naturality _ _ f := ((s.coeff r f).eval_naturalC c D J).symm

theorem eval_omitC {I J} (h : I ⊆ J) :
    s.evalC c D r J ≫ s.omitC c D r h = s.evalC c D r I :=
  NatTrans.ext (funext fun N => (s.station r N).eval_omitC c D h)

end Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
