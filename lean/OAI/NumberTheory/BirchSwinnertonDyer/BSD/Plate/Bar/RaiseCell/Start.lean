module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Environment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero

/-!
Starting the induction with a pair of distinct endpoints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Dia
open Common AlgebraicGeometry

variable {k : Type} [Field k]

section Apart
open CategoryTheory.Limits

lemma apart_aux {P X : Scheme.{0}}
    (u : P ⟶ Spec (.of k)) [IsIso u] (v : X ⟶ Spec (.of k))
    (a z : P ⟶ X) (ea : a ≫ v = u) (ez : z ≫ v = u)
    (x y : P) (h : a x = z y) :
    a = z := by
  obtain ⟨b,-⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  have e : pullback.fst a z = pullback.snd a z :=
    (cancel_mono u).mp (by rw [← ea, pullback.condition_assoc, ez, ea])
  have : Surjective (pullback.fst a z ≫ u) :=
    ⟨fun _ => ⟨b, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (pullback.fst a z ≫ u)
  apply (cancel_epi (inv u)).mp
  apply (cancel_epi (pullback.fst a z ≫ u)).mp
  simp [pullback.condition, ← e]

variable {X : QP k} {a z : QP.trivial k ⟶ X}

lemma apart (h : a ≠ z) (x y : (QP.trivial k).space.scheme.left) :
    a.hom.scheme.left x ≠ z.hom.scheme.left y := by
  intro e
  exact h (QP.hom_ext ((Sch.toOver k).map_injective (Over.OverMorphism.ext
    (apart_aux (QP.trivial k).space.scheme.hom _ _ _ (Over.w _) (Over.w _) x y e))))

lemma empty (h : a ≠ z) :
    IsEmpty (Sch.fiberProd z.hom a.hom).scheme.left :=
  ⟨fun t => apart h _ _ congr(($((Sch.fiberSquare z.hom a.hom).scheme.w.symm)) t)⟩

lemma smooth_empty (h : a ≠ z) : QP.FiberSmooth z a := by
  have := empty h
  unfold QP.FiberSmooth
  infer_instance

end Apart

variable {X : QP k} (S : Reader (QP.trivial k) X)

@[instance_reducible] def initial (h : S.a ≠ S.z) : Env S.a S.z where
  reader := S
  start := rfl
  stop := rfl
  foot := QP.fiberProd S.z S.a (smooth_empty h)
  i := QP.fiberFst _
  pb := QP.fiberSquare (smooth_empty h)

variable (h : S.a ≠ S.z) (d : ℕ)

/-- The geometric cube, obtained by reading in the initial environment. -/
@[instance_reducible] def table := (sheet (d+1)).map (initial S h).read

def markInit : of (initial S h).foot ⟶ᵈ S.W d :=
  (mark (spans d)).map (initial S h).read

def view : ConeView (markInit S h d) (table S h d) :=
  (cap d).map (initial S h).read

lemma isEmpty_pt (e : k →+* ℂ) :
    IsEmpty ((initial S h).foot.pt e) :=
  ⟨fun x => (empty h).false ((initial S h).foot.space.support x)⟩

lemma view_bijective (e : k →+* ℂ) (M : Type) [AddCommGroup M] :
    Function.Bijective (((view S h d).ι.pt e).B M) := by
  apply (((view S h d).map _).les _).rotate.rotate.bijective_iff.mpr
  have := isEmpty_pt S h e
  change ∀ x : Sing.Betti ((initial S h).foot.pt e) M, x = 0
  exact fun _ => Subsingleton.elim _ _

def Env.cech {a z : QP.trivial k ⟶ X} (F : Env a z) {D : Dia Hat}
    (s : Stencil (d+1) D) :
    Bits.Cech d (D.map F.read) a z where
  bit := s.bit
  degree := s.degree
  signed i j := (s.sign i j).1
  zero i j := (s.sign i j).2
  coord i l := F.slot _ ((s.thread i).seq l)
  tuple i _ _ f y := by
    refine ⟨?_, ?_, fun l hl => ?_⟩ <;> dsimp only
    · erw [(s.thread i).head, F.slot_tip]; rfl
    · erw [(s.thread i).foot, F.slot_first]; rfl
    · rw [(s.thread i).mesh l hl]
  fill i _ _ f p hp := by
    obtain ⟨v,hv⟩ := (s.thread i).lift _ hp.2.2
    obtain ⟨y,-,hy⟩ := F.fill _ () v
      (by rw [← (s.thread i).foot, hv, hp.2.1])
      (by rw [← (s.thread i).head, hv, hp.1])
    refine ⟨y, fun l => (hy _).trans (hv l), fun y' hy' => F.ext _ rfl (fun j => ?_)⟩
    obtain ⟨l,rfl⟩ := (s.thread i).surj j
    exact (hy' l).trans ((hy _).trans (hv l)).symm
  compat i := (s.compat i).map fun a h l =>
    (F.map_slot ..).trans (congrArg (F.slot _) (h l))

def cech : Bits.Cech d (table S h d) S.a S.z :=
  Env.cech d (initial S h) (stencil _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
