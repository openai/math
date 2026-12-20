module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.ChartDense
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Divide
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid

/-!
# Dividing out a list of elliptic walls

When the defining homomorphisms split and split in pairs, vanishing on each
wall separately implies divisibility by the product of their theta sections.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
  {Y : Space A} [Space.Group Y]

namespace Walls

/-- A section of p along which q vanishes. -/
@[expose] def Split (p q : Y ⟶ E.X A) : Prop :=
  ∃ i : E.X A ⟶ Y, i ≫ p = 𝟙 _ ∧ i ≫ q = 0

variable {p q : Y ⟶ E.X A}

theorem lift (hp : p.Additive) (hq : q.Additive) (h : Split p q)
    {R} (x : Y R) (hx : q x = 0) :
    ∃ S, ∃ y : Y S, ∃ g : S →ₐ[A] R, IsLocalHom g ∧ Y.mapOne g y = x ∧
      IsRegular (p y).z ∧ q y = 0 := by
  obtain ⟨i,hip,hiq⟩ := h
  obtain ⟨S,f,g,P,hg,he,hP,hz⟩ := reg_lift (p x)
  let x' := x - i (p x)
  refine ⟨_, Y.mapOne f x' + i P, g, hg, ?_, ?_, ?_⟩
  · rw [mapOne_add, ← mapOne_comp, he, mapOne_id, ← i.natural_one, hP]
    exact sub_add_cancel ..
  · unfold x'
    rw [hp.map_add, p.natural_one, hp.map_sub, ← comp_apply i p, ← comp_apply i p,
      hip, id_apply, id_apply, sub_self, mapOne_zero, zero_add]
    exact isRegular_iff_mem_nonZeroDivisors.mpr hz
  · unfold x'
    rw [hq.map_add, q.natural_one, hq.map_sub, ← comp_apply i q, ← comp_apply i q, hiq, hx]
    simp

theorem cartier (hp : p.Additive) (h : Split p 0) : Y.Cartier (p.comap (E.sz A)) := by
  intro R x
  obtain ⟨S,y,g,hg,he,hz,_⟩ := lift hp Hom.Additive.zero h x rfl
  exact ⟨S,y,g,hg,he,hz⟩

theorem divide [Y.Admissible] (w : List (Y ⟶ E.X A))
    (h : ∀ p ∈ w, p.Additive ∧ Split p 0) (hp : w.Pairwise Split)
    {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects)
    (hz : ∀ p ∈ w, ∀ R (x : Y R), p x = 0 → s x = 0) :
    ∃ t ∈ (L - (w.map ((E.theta A).pull)).sum).sects,
      (w.map (fun p => p.comap (E.sz A))).prod * t = s := by
  induction w generalizing L s with
  | nil => exact ⟨s, by simpa, by simp⟩
  | cons p w ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at h hz hp
    obtain ⟨u,hu,he⟩ := (cartier h.1.1 h.1.2).divide_line
      (Line.comap_mem _ p (E.sz_mem A)) hs (fun x hx => hz.1 _ x ((Proj.z_eq_zero _).mp hx))
    obtain ⟨t,ht,e⟩ := ih h.2 hp.2 hu (by
      intro q hq R x hx
      obtain ⟨S,y,g,_,rfl,hr,hy⟩ := lift h.1.1 (h.2 q hq).1 (hp.1 q hq) x hx
      have hz' := hz.2 q hq S y hy
      rw [← he, Fn.mul_apply] at hz'
      have huy : u y = 0 := hr.1 (hz'.trans (mul_zero _).symm)
      rw [Line.map_sect_one _ hu, huy, map_zero, mul_zero])
    exact ⟨t, by simpa [sub_add_eq_sub_sub] using ht, by simp [mul_assoc, e, he]⟩

end Walls
end OAI.NumberTheory.BSD.RADCOM.Curve
