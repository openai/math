module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Nib
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.PenRelation

/-!
# Lifting and uniqueness through negative layers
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

namespace Dip

private theorem both (t t' : Weight) (e : Chair) (B : Box P) :
    ∃ D, Mild2 t e D B ∧ Mild2 t' e D B := by
  obtain ⟨C,m⟩ := get_mild2 t e B
  obtain ⟨D,m'⟩ := get_mild2 t' e B
  exact ⟨C ⊓ D,m.lower inf_le_left,m'.lower inf_le_right⟩

theorem pen (hf : Draws (inks V) (inks V') f) :
    PenRelation (inks W) (inks W') (fun x y => ∀ D, g.nib g' f D x y) where
  add {x y a b} h k D := by
    obtain ⟨T,v,s,l,r⟩ := h D
    obtain ⟨U,w,t,l',r'⟩ := k D
    have s' := g.rwV.inks_mono (le_sup_left (b := U)) s
    have t' := g.rwV.inks_mono (le_sup_right (a := T)) t
    exact ⟨T ⊔ U,v+w,add_mem s' t',
      by rw [add_sub_add_comm]; exact add_mem l l',
      by rw [(hf _).add s' t',add_sub_add_comm]; exact add_mem r r'⟩
  smul r {_ _} h D := by
    obtain ⟨T,v,s,m,n⟩ := h D
    exact ⟨T,r • v,(V T).sub.smul_mem r s,
      by rw [← smul_sub]; exact Submodule.smul_mem _ _ m,
      by rw [(hf T).smul r s, ← smul_sub]; exact Submodule.smul_mem _ _ n⟩
  total {B _} hx := by
    obtain ⟨D,m,m'⟩ := both t t' e B
    obtain ⟨y,s,h⟩ := g.nib_total g' hf m m' hx
    refine ⟨y,s,fun C => ?_⟩
    obtain ⟨z,n,k⟩ := g.nib_total g' hf (m.lower (inf_le_left (b := C)))
      (m'.lower inf_le_left) hx
    rw [g.nib_unique g' hf m.low m' s n h (g.nib_mono g' inf_le_left k)]
    exact g.nib_mono g' inf_le_right k
  unique {B C _ _ _} s n h k := by
    obtain ⟨D,m,m'⟩ := both t t' e (B ⊔ C)
    exact g.nib_unique g' hf m.low m'
      (g'.rwW.inks_mono le_sup_left s) (g'.rwW.inks_mono le_sup_right n) (h D) (k D)

include g g'

theorem full (hf : Draws (inks V) (inks V') f) :
    ∃ k, Draws (inks W) (inks W') k ∧ Same (inks V) k f := by
  have p := g.pen g' hf
  obtain ⟨k,hk,r⟩ := p.glue
  refine ⟨k,hk,fun B x m => ?_⟩
  have hx := (sub_le.mpr (g.sub B)) m
  exact p.unique ((hk B).mem hx) ((sub_le.mpr (g'.sub B)) ((hf B).mem m))
    (r B x hx) (fun _ => ⟨B,x,m,by simp⟩)

theorem faithful (hf : Draws (inks W) (inks W') f)
    {k} (hk : Draws (inks W) (inks W') k)
    (eq : Same (inks V) f k) : Same (inks W) f k := by
  intro B x hx
  obtain ⟨D,m,m'⟩ := both t t' e B
  obtain ⟨T,_,v,s,h⟩ := g.nib_rep m hx
  let pr := (cavity W' e D).proj
  have factor {i} (hi : Draws (inks W) (inks W') i) : pr (i v) = pr (i x) := by
    have a := g.rwW.inks_mono (le_sup_left (b := B)) ((sub_le.mpr (g.sub T)) s)
    have b := g.rwW.inks_mono (le_sup_right (a := T)) hx
    have c : i (v-x) ∈ (cavity W' e D).den :=
      hi.lens g.rwW.inks_mono.directed_le (sub_mem a b) h
    rwa [← Lens.ker,LinearMap.mem_ker,(hi _).sub a b,map_sub,sub_eq_zero] at c
  apply g'.rwW.cavity_inj m' ((hf B).mem hx) ((hk B).mem hx)
  exact (factor hf).symm.trans ((congrArg pr (eq T s)).trans (factor hk))

end Dip
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
