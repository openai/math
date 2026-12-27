module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ceramic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StarPilot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Support

/-!
# Backing choice at steps and plates

The piecewise choice, under an opaque for kernel performance.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Splitter
open _root_.CategoryTheory CategoryTheory Limits
open Wide Log

variable {C : Context} (D : Backdrop C) (Y : Primary)

structure Tune where
  val : Packet → Raw C.R.A
  morning (s : Scene) (hs : Here C s.face) (I : Slab) :
    val (.step s I) = ((D.ribbon_valid hs).calm Y).step I.bottom I.hi
  evening (A : Plate) (ha : Here C A.face) : val (.cell A) = ceramic D Y A ha
  night (p : Packet) : (¬ Here C p.face) → IsZero (val p)
  call (s : Scene) (I : Slab) (c : ℝ) {a}
      (ha : ((D.deed Y s c).wide C).High a) :
    (payQ C).obj (((D.deed Y s c).wide C).E a) ⟶ (payQ C).obj (val (.step s I))
  rule (s : Scene) (hs : Here C s.face) (I : Slab) (c : ℝ) {a}
      (ha : ((D.deed Y s c).wide C).High a) :
    call s I c ha ≫ (eqToIso (congrArg (payQ C).obj (morning s hs I))).hom =
      (((D.ribbon_valid hs).pilot Y).read I.bottom_hi).atE c ha


open scoped ZeroObject

noncomputable opaque opus : Tune D Y := by
  classical
  let v (p : Packet) : Raw C.R.A :=
    if h : Here C p.face then
      match p with
      | .step s I => ((D.ribbon_valid h).calm Y).step I.bottom I.hi
      | .cell A => ceramic D Y A h
    else 0
  have morn (s : Scene) (hs : Here C s.face) (I : Slab) :
      v (.step s I) = ((D.ribbon_valid hs).calm Y).step I.bottom I.hi := by simp [v,hs]
  refine ⟨v,morn,fun A ha => by simp [v,ha],
    fun p hp => by simpa [v,hp] using isZero_zero (Raw C.R.A),
    fun s I c _ ha =>
      if hs : Here C s.face then
        (((D.ribbon_valid hs).pilot Y).read I.bottom_hi).atE c ha ≫
        (eqToIso (congrArg (payQ C).obj (morn s hs I))).inv
      else 0, ?_⟩
  intro s hs I c a ha
  rw [dite_eq_left hs,Category.assoc,Iso.inv_hom_id,Category.comp_id]

private theorem support {R : Type} [Ring R] {X : Raw R} (h : IsZero X) (s : Subring R) :
    X.over s := by
  suffices (𝟙 X : X ⟶ X).over s from this
  rw [h.eq_of_src (𝟙 X) 0]
  intro i j
  exact s.zero_mem


theorem support_step (s I) :
    ((opus D Y).val (.step s I)).over (C.inBlock (D.foot s.face)) := by
  by_cases hs : Here C s.face
  · rw [(opus D Y).morning s hs I]
    exact (D.ribbon_valid hs).step_over Y I.bottom I.hi
  exact support ((opus D Y).night (.step s I) hs) _

theorem support_packet (p : Packet) :
    ((opus D Y).val p).over (C.inBlock (C.halo (D.foot p.face))) := by
  cases p with
  | step s I =>
    intro i j
    exact C.inBlock_mono (C.subset_halo _) (support_step D Y s I i j)
  | cell A =>
    by_cases ha : Here C A.face
    · rw [(opus D Y).evening A ha]
      exact ceramic_over D Y A ha
    exact support ((opus D Y).night (.cell A) ha) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Splitter
