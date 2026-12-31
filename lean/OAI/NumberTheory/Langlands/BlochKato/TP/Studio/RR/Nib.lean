module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Exposure
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tracepen

/-!
# Lifting a negative-stage arrow at one cavity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble
variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  [Clear E A] [Clear E F]
variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  [IsOrderedAddMonoid P] [Flowing P]
variable {t u t' u' : Weight}
  {W V : Box P → Pebble E A} {W' V' : Box P → Pebble E F}
  {e : Chair} {test : P → P → Prop} {a b : ℝ}
  (g : Dip t W u V e test a b) (g' : Dip t' W' u' V' e test a b)
  {B C D : Box P} {f : A → F}

omit [IsOrderedAddMonoid P] [Flowing P] [Banks P] in
theorem Rect.inks_mono (h : Rect t W) : Monotone (inks W) := h.mono

namespace Dip

def nib (_ : Dip t W u V e test a b) (_ : Dip t' W' u' V' e test a b)
    (f : A → F) (D) (x : A) (y : F) :=
  ∃ T, ∃ v ∈ (V T).sub,
    v - x ∈ (cavity W e D).den ∧ f v - y ∈ (cavity W' e D).den

variable {x : A} {y : F}

omit [Flowing P] [IsOrderedAddMonoid P] in
theorem nib_mono (le : C ≤ D) (h : g.nib g' f C x y) : g.nib g' f D x y := by
  obtain ⟨T,v,m,l,r⟩ := h
  exact ⟨T,v,m,cavity_mono le l,cavity_mono le r⟩

include g in
theorem nib_rep (m : Mild2 t e D B) (hx : x ∈ (W B).sub) :
    ∃ T, Out e T B ∧ ∃ v ∈ (V T).sub, v - x ∈ (cavity W e D).den := by
  obtain ⟨T,beat,out⟩ := (g.low m.low).heart B
  obtain ⟨v,s,h⟩ := g.snapshot m.low beat.wide out hx
  exact ⟨T,out,v,s,by rw [← Lens.ker,LinearMap.mem_ker,map_sub,h,sub_self]⟩

variable (hf : Draws (inks V) (inks V') f)
include g g' hf

private theorem cavity_map (low : Low t e D) (hx : x ∈ (V B).sub)
    (h : x ∈ (cavity W e D).den) :
    f x ∈ (cavity W' e D).den :=
  g'.film_cavity (hf.lens g.rwV.inks_mono.directed_le hx (g.film_mem low hx h))

theorem nib_total (m : Mild2 t e D B) (m' : Mild2 t' e D B) (hx : x ∈ (W B).sub) :
    ∃ y ∈ (W' B).sub, g.nib g' f D x y := by
  obtain ⟨T,out,v,s,h⟩ := g.nib_rep m hx
  have turns k (hk : k ∈ e.list) i : f v ∈ (cavity W' e (turn D B k i)).den := by
    apply cavity_map g g' hf (m.turn_low k i) s
    have l := cavity_mono (m.turn_le hk i) h
    simpa using add_mem l (turn_dead hk i hx)
  obtain ⟨y,n,r⟩ := g'.rwW.recover m' out
    ((sub_le.mpr (g'.sub T)) ((hf T).mem s)) turns
  exact ⟨y,n,T,v,s,h,r⟩

theorem nib_unique (low : Low t e D) (m : Mild2 t' e D B)
    {y z} (sy : y ∈ (W' B).sub) (sz : z ∈ (W' B).sub)
    (h : g.nib g' f D x y) (j : g.nib g' f D x z) : y = z := by
  obtain ⟨T,v,s,a,b⟩ := h
  obtain ⟨U,w,t,c,d⟩ := j
  have s' := g.rwV.inks_mono (le_sup_left (b := U)) s
  have t' := g.rwV.inks_mono (le_sup_right (a := T)) t
  have diff := cavity_map g g' hf low (sub_mem s' t') (by simpa using sub_mem a c)
  rw [(hf _).sub s' t'] at diff
  rw [← Lens.ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at b d diff
  exact g'.rwW.cavity_inj m sy sz (b.symm.trans (diff.trans d))

end Dip
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
