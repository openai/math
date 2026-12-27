module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Joist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV

/-!
Mayer–Vietoris for the span diagram, and detection for loop shapes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Joist

open BSD.Plate.Dia Function

section eval

variable {C : Type*} [Category* C]
variable (T : Theory C) (F : fork.Obj ⥤ C)

abbrev diff :=
  (T.pull (F.map fork.plus)).coprod (-(T.pull (F.map fork.minus)))

theorem deg_tgt (i) : (run F).deg (fork.tgt i) = 0 := rfl
theorem deg_src : (run F).deg fork.src = 1 := rfl

def into : ((run F).eval T).Hom (diff T F).Fiber := by
  refine .mkZero
    { toFun := fun x =>
        (((run F).get T x fork.pos, (run F).get T x fork.neg), (run F).get T x fork.src)
      map_zero' := rfl, map_add' := fun _ _ => rfl } (.of_part ?_) ?_
  · intro i x
    ext <;> simp [pos, neg, diff, deg_tgt, deg_src] <;> rfl
  · intro x
    ext <;> simp [pos, neg, diff, get_d, deg_tgt, deg_src, δ_tgt, δ_src, sub_eq_add_neg]

    · rfl
    · rfl
    · exact add_comm _ _

theorem into_qi : (into T F).QI := by
  refine DG.Hom.qi_of_bijective _ (bijective_iff_has_inverse.mpr ⟨fun y =>
    (run F).pack T (fun | .src => y.2 | .tgt true => y.1.1 | .tgt false => y.1.2),
    ?_, fun y => rfl⟩)
  intro x
  apply eval_ext; rintro (_ | i)
  · rfl
  · cases i <;> rfl

theorem into_peek : (into T F).composeLeft ((peek F).eval T) = (diff T F).fiberIn := by
  ext <;> simp [into, Hom.get_eval, peek_src, peek_tgt, pos, neg]

  · rfl
  · rfl
  · exact T.pull_id _ _

theorem send_qi {X : C} (η : F ⟶ fork.cst X)
    (h : DG.Bicart (T.pull (η.app fork.pos)) (T.pull (η.app fork.neg))
      (T.pull (F.map fork.plus)) (T.pull (F.map fork.minus))) :
    ((send η).eval T).QI := by
  apply (into_qi T F).comp_left_iff.mp
  convert! h.triangle.liftQI using 1
  ext <;> simp [into, Hom.get_eval, pos, neg, send_src, send_tgt] <;> rfl


theorem peek_ne {i : ℤ}
    (hp : (T.obj (F.obj fork.pos)).H.Vanishes i)
    (hn : (T.obj (F.obj fork.neg)).H.Vanishes i)
    {x} (hx : (T.obj (F.obj fork.src)).H.Deg i x) (hx' : x ≠ 0) :
    (peek F).ev T x ≠ 0 := by
  intro h
  have h' : (diff T F).fiberIn.H x = 0 := by
    rw [← into_peek, DG.Hom.H_composeLeft]
    change (into T F).H ((peek F).ev T x) = 0
    rw [h,map_zero]
  obtain ⟨y,rfl⟩ := ((diff T F).fiber_les.right x).mp h'
  have hh := (hp.prod hn).of_injective _ (DG.bijective_HProd _ _).1
  apply hx'
  rw [← hx, DG.Hom.part_apply, sub_zero, hh.part, map_zero]

end eval


variable {F : fork.Obj ⥤ QP ℚ} {X : QP ℚ}

/-- Mayer–Vietoris on complex points for the augmented span. -/
def MV (η : F ⟶ fork.cst X) : Prop :=
  Sing.MV ((F.map fork.plus).pt archQ) ((F.map fork.minus).pt archQ)
    ((η.app fork.pos).pt archQ) ((η.app fork.neg).pt archQ)

theorem MV.send_bijective {η : F ⟶ fork.cst X} (h : MV η) :
    Bijective (send η).BQ :=
  send_qi ((Sing ℚ).pre (QP.ptFunctor archQ)) F η (Sing.MV.co h ℚ)

theorem peek_bq_ne {i : ℤ}
    (hp : (F.obj fork.pos).BQ.Vanishes i)
    (hn : (F.obj fork.neg).BQ.Vanishes i)
    {x} (hx : (F.obj fork.src).BQ.Deg i x) (hx' : x ≠ 0) :
    (peek F).BQ x ≠ 0 :=
  peek_ne ((Sing ℚ).pre (QP.ptFunctor archQ)) F hp hn hx hx'

theorem peek_toss {Y : QP ℚ} (f : X ⟶ Y) {i} (h : Y.BQ.Vanishes i)
    {x} (hx : (run (loop f f)).BQ.Deg i x) :
    (peek (loop f f)).BQ ((tossIn f).BQ x) = x := by
  have hy : (land (loop f f) ()).BQ x = 0 := h ((land (loop f f) ()).BQ.deg₀ hx)
  have e := congrArg Hom.BQ (spring_id f)
  rw [Hom.BQ_id, Hom.BQ_add, Hom.BQ_rez, Hom.BQ_post, Hom.BQ_seq] at e
  refine Eq.trans ?_ (DFunLike.congr_fun e x)
  symm
  change (peek (loop f f)).BQ ((tossIn f).BQ x) +
    (send (settle f)).BQ ((land (loop f f) ()).BQ x) = _
  rw [hy,map_zero,add_zero]


open AlgebraicGeometry _root_.Topology Topology Set

abbrev piece (η : F ⟶ fork.cst X) (i : fork.Obj) : Set (X.pt archQ) :=
  range ((η.app i).pt archQ)

structure Cover (η : F ⟶ fork.cst X) : Prop where
  opens (i) : IsOpenImmersion (η.app i).hom.scheme.left
  meet : piece η fork.pos ∩ piece η fork.neg ⊆ piece η fork.src
  join : piece η fork.pos ∪ piece η fork.neg = univ

namespace Cover

variable {η : F ⟶ fork.cst X}

theorem mv (h : Cover η) : MV η := by
  have z (i) : IsOpenEmbedding ((η.app i).pt archQ) :=
    letI := h.opens i
    (η.app i).hom.isOpenEmbedding_app archQ
  have c {i j} (f : i ⟶ j) :
      (η.app j).pt archQ ∘ (F.map f).pt archQ = (η.app i).pt archQ :=
    congrArg (fun a : F.obj i ⟶ X => ⇑(a.pt archQ)) ((η.naturality f).trans (Category.comp_id _))
  have e {i j} (f : i ⟶ j) : IsEmbedding ((F.map f).pt archQ) :=
    .of_comp ((F.map f).pt archQ).hom.continuous (z j).continuous (by
      rw [c]; exact (z i).isEmbedding)
  refine .of_cover (e _) (e _) (z _).isEmbedding (z _).isEmbedding
    (congrFun ((c fork.plus).trans (c fork.minus).symm)) ?_ ?_
  · intro x hx
    obtain ⟨y,hy⟩ := h.meet ⟨hx,⟨x,rfl⟩⟩
    exact ⟨y,(z _).injective ((congrFun (c fork.minus) y).trans hy)⟩
  · rw [(z _).isOpen_range.interior_eq, (z _).isOpen_range.interior_eq]
    exact h.join


theorem pb (h : Cover η) {G : fork.Obj ⥤ QP ℚ} {Y : QP ℚ}
    {θ : G ⟶ fork.cst Y} (p : Y ⟶ X)
    (sq : ∀ i, ∃ f : G.obj i ⟶ F.obj i, QP.PB f (θ.app i) (η.app i) p) : Cover θ := by
  choose f e using sq
  have s (i) : piece θ i = (p.pt archQ) ⁻¹' piece η i := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(f i).pt archQ z,congrArg (fun w => w.app archQ z) (e i).w⟩
    · rintro ⟨x,hx⟩
      obtain ⟨z,-,hz⟩ := (e i).lift x y hx
      exact ⟨z,hz⟩
  constructor
  · exact fun i => (e i).prop @IsOpenImmersion (h.opens i)
  · rw [s,s,s,← preimage_inter]
    exact preimage_mono h.meet
  · rw [s,s,← preimage_union,h.join,preimage_univ]

end Cover
end Joist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
