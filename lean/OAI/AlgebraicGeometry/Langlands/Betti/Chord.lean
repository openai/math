module

public import OAI.AlgebraicGeometry.Langlands.Betti.Duet
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Cohom
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.MV

/-! Mayer–Vietoris on smooth forms complexes (also filtered). -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory Form

variable {X A B C : Type}
  [TopologicalSpace X] [PlotSpace X] [TopologicalSpace A] [PlotSpace A]
  [TopologicalSpace B] [PlotSpace B] [TopologicalSpace C] [PlotSpace C]

namespace Form

private def tint (r : ℕ) : Form X →ₗ[ℂ] Form X :=
  paint (fun p _ => if r ≤ p then 1 else 0)

private lemma tint_mem (r) (a : Form X) : tint r a ∈ fil X r :=
  paint_mem_band (band_univ a) (fun _ _ _ => by simp)

def sift (r i : ℕ) (a : Form X) : (filCx X r).cx.X i :=
  ofForm (proj i (tint r a)) (proj_mem_grade ..) (proj_mem_fil (tint_mem ..) i)

lemma sift_val (r i) (x : (filCx X r).cx.X i) : sift r i (val x) = x := by
  have : tint r (val x) = (1 : ℂ) • val x :=
    paint_eq_of_mem_band (val_fil x) (fun _ _ h => ite_eq_left h)
  apply val_injective
  rw [sift,val_ofForm,this,one_smul, proj_eq (val_grade x)]

lemma pull_sift (r i : ℕ) {f : A → X} (h : Holo f) (a : Form X) :
    (pullFilCx h r).f.f i (sift r i a) = sift r i (pull h a) := by
  apply val_injective
  rw [val_pullFilCx,sift,sift,val_ofForm,val_ofForm,pull_proj,tint,pull_paint]
  rfl

lemma sift_sub (r i : ℕ) (a b : Form X) : sift r i (a-b) = sift r i a - sift r i b := by
  apply val_injective
  simp [sift]

public lemma void [IsEmpty X] (r i) : Subsingleton ((filCx X r).cx.X i) :=
  ⟨fun _ _ => val_injective (eq_of_agree isEmptyElim)⟩

end Form

public lemma Duet.mv [Nice X]
    {a : A → X} {b : B → X} {c : C → A} {d : C → B}
    (s : Duet a b c d) (r : ℕ) :
    Cx.MV (pullFilCx s.left.holo r).f (pullFilCx s.right.holo r).f
      (pullFilCx s.fst.holo r).f (pullFilCx s.snd.holo r).f := by
  intro i
  let u := (pullFilCx s.fst.holo r).f.f i
  let v := (pullFilCx s.snd.holo r).f.f i
  refine ⟨fun _ _ e => val_injective (s.sep (congrArg (val ∘ Prod.fst) e)
    (congrArg (val ∘ Prod.snd) e)), fun (x,y) => ?_, fun z => ?_⟩
  · change u x - v y = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h
      obtain ⟨z,l,k⟩ := s.glue (congrArg val h)
      refine ⟨sift r i z,Prod.ext ((pull_sift ..).trans ?_) ((pull_sift ..).trans ?_)⟩
      · exact (congrArg (sift r i) l).trans (sift_val ..)
      · exact (congrArg (sift r i) k).trans (sift_val ..)
    · rintro ⟨z,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact val_injective (s.square _)
  · obtain ⟨x,y,e⟩ := s.split (val z)
    refine ⟨(sift r i x,sift r i y),?_⟩
    change u (sift r i x) - v (sift r i y) = z
    unfold u v
    rw [pull_sift,pull_sift,← sift_sub]
    exact (congrArg (sift r i) e).trans (sift_val ..)

end OAI.AlgebraicGeometry.Langlands.Betti
