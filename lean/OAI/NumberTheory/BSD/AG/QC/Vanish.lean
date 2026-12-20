module
public import OAI.NumberTheory.BSD.AG.QC.Trace
public import OAI.NumberTheory.BSD.AG.Coh.VB

/-!
# Descent of vanishing under a finite locally free map of invertible degree
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space} [QCS Y] {f : AG.Hom X Y}

theorem VB.IsPush.H {W : VB Y} {V : VB X} {ε : W.pull f ⟶ᵥ V}
    (h : VB.IsPush f W ε) (hf : f.IsAff) (n : ℕ) :
    Function.Bijective (fun x => ε.H n (W.Hpull f n x)) := by
  have e : ⇑((VB.shOfPull f ε).H n) = fun x => ε.H n (W.Hpull f n x) :=
    funext (Sh.Map.comp_H ε.sh (W.shPull f))
  rw [← e]
  exact h.sh.bijective_H hf V.sh_qc n

namespace Hom.FLF

variable {d : ℕ} (hf : f.FLF d) (hu : IsUnit (d : O Y))
include hf hu

theorem injective_Hpull (V : VB Y) (i : ℕ) : Function.Injective (V.Hpull f i) := by
  obtain ⟨W, ε, h, j, r, e⟩ := hf.retract hu V
  intro x y he
  apply (VB.H_retract j r e i).injective
  apply (h.H hf.isAff i).1
  dsimp only
  rw [j.Hpull_H, j.Hpull_H, he]

theorem vanish_vb (V : VB Y) (i : ℕ) (h : Subsingleton ((V.pull f).H i)) :
    Subsingleton (V.H i) :=
  (hf.injective_Hpull hu V i).subsingleton

theorem vanish (L : Line Y) (i : ℕ) (h : Subsingleton ((L.pull f).H i)) :
    Subsingleton (L.H i) :=
  hf.vanish_vb hu L.vb i h

end Hom.FLF
end OAI.NumberTheory.BSD.AG
