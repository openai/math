module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Wide
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Sample
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Cohom
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PicDiv

/-!
Concentration and rank in families. In particular existence
of relative evaluation for path and surface bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable {F : Type} [Field F]
variable [Fintype I] [Fintype J]
variable {d d' : ℤ}

namespace Degree

variable {φ : KB →+* F} {L L' : Line (M.base φ)}

lemma zero : Degree φ 0 0 :=
  let := Curve.aux.smooth_map φ
  ⟨_,Line.HasDiv.zero⟩

section

variable [CubeLaw]

lemma add (h : Degree φ L d) (k : Degree φ L' d') :
    Degree φ (L+L') (d+d') := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.add k⟩

lemma sub (h : Degree φ L d) (k : Degree φ L' d') :
    Degree φ (L-L') (d-d') := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.sub k⟩

lemma sum_zero {α : Type*} (s : Finset α) (L : α → Line (M.base φ))
    (h : ∀ i, Degree φ (L i) 0) :
    Degree φ (∑ i ∈ s, L i) 0 := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma pull_step (h : Degree φ L d) (y : pt F ⟶ M.base φ) (n : ℤ) :
    Degree φ (L.pull (n • 𝟙 _ + (toPt _ ≫ y))) (d*n^2) := by
  let := Curve.aux.smooth_map φ
  obtain ⟨b,rfl⟩ := (Curve.aux.points F).surjective y
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.pull_step n b⟩

lemma step_shifted (b : Γ) (n : ℤ) (y : pt F ⟶ M.base φ) :
    Degree φ (shifted (stepM b n) y) (n^2) := by
  let := Curve.aux.smooth_map φ
  have ht : Degree φ (theta.base φ) 1 := ⟨_,Line.HasDiv.theta⟩
  rw [shifted, stepM, add_comm (tor b), Hom.base_add, comp_translate, add_assoc,
    ← one_mul (n^2)]
  let t : pt F ⟶ M.base φ := (tor (X := pt KB) b).base φ
  exact (ht.pull_step (t+y) n : _)

lemma step_diff (b : Γ) (n : ℤ) (y : pt F ⟶ M.base φ) :
    Degree φ (shifted (stepM b n) y - (theta.pull (stepM b n)).base φ) 0 := by
  rw [← shifted_zero]
  simpa only [sub_self] using (step_shifted b n y).sub (step_shifted b n 0)

end

variable [UnaryRR]

lemma pos (h : Degree φ L d) (hd : 0 < d) :
    L.Acyclic ∧ Module.finrank F (L.H 0) = d.toNat := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,h⟩ := h
  exact ⟨h.acyclic hd,h.finrank_H_pos hd⟩

lemma neg (h : Degree φ L d) (hd : d < 0) :
    L.Concentrated 1 ∧ Module.finrank F (L.H 1) = (-d).toNat := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,h⟩ := h
  exact ⟨h.concentrated_one hd,h.finrank_H_neg hd⟩

end Degree

lemma proj_M [Curve.ThetaPositive] {S : Type} [CommRing S] (φ : KB →+* S) :
    (M.base φ).Projective :=
  inferInstanceAs (Curve.aux.X S).Projective

lemma proj_surf [Curve.ThetaPositive] [Cohigher] {S : Type} [CommRing S] (φ : KB →+* S) :
    (surf.base φ).Projective :=
  inferInstanceAs (Space.pi (fun _ : Fin 2 => Curve.aux.X S)).Projective

namespace IsTwist

variable [CubeLaw] {L : Line M} (h : IsTwist L d)
variable (a : I → Γ) (w : I → ℤ)
include h

lemma degree (φ : KB →+* F) : Degree φ (L.base φ) d := by
  let := Curve.aux.smooth_map φ
  exact ⟨_,h.hasDiv.choose_spec.base φ⟩

lemma degree_family (q : FiberPt (mp I) F) :
    Degree q.φ (q.fiber (family (path a w) L)) d := by
  rw [fiber_family, ← add_zero d]
  refine (h.degree _).add (Degree.sum_zero _ _ fun i => ?_)
  rw [path_axis]
  exact .step_diff ..

variable [UnaryRR]

lemma relative_pos (hd : 0 < d) :
    (family (path a w) L).Relative 0 d.toNat :=
  fun _ => (h.degree_family ..).pos hd

lemma relative_neg (hd : d < 0) :
    (family (path a w) L).Relative 1 (-d).toNat :=
  fun _ => (h.degree_family ..).neg hd

lemma hasRel [Curve.ThetaPositive] [Cohigher] (hd : 0 < d) :
    HasRel (family (path a w) L) d.toNat :=
  Line.Relative.hasRel proj_M (h.relative_pos a w hd)

end IsTwist

namespace IsMat

variable [Curve.RR] {L : Line surf} {B} (h : IsMat L B)
include h

lemma relative_indefinite (hn : B.det < 0) :
    (family (𝟙 _) L).Relative 1 (-B.det).toNat :=
  fun _ => (h.wide_family _).indefinite hn

lemma relative_pos (hp : BinPos B) :
    (family (𝟙 _) L).Relative 0 B.det.toNat :=
  fun _ => (h.wide_family _).pos hp

lemma hasRel [Curve.ThetaPositive] [Cohigher] (hp : BinPos B) :
    HasRel (family (𝟙 _) L) B.det.toNat :=
  Line.Relative.hasRel proj_surf (h.relative_pos hp)

end IsMat
end OAI.NumberTheory.BSD.RADCOM.C11EC
