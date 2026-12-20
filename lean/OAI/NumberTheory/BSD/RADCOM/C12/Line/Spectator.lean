module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
public import OAI.NumberTheory.BSD.RADCOM.C12.EndClosed
public import OAI.NumberTheory.BSD.RADCOM.C12.TensorDescend
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Amp
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrContTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible

/-!
# Amplification on endomorphisms

* Acts and Compat are closed properties (pass to joint labels).
* They descend from padding by a spectator.
* On such a pad they hold for an integral spectator endomorphism.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

theorem commute_of_pad {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
    [C.Rectangle] [C.ProductLength] {A B : C.Ob} {f g : C.Arr}
    (hf : f :ₒ A ⟶ A) (hg : g :ₒ A ⟶ A) (pos : 0 < B.rk)
    (h : f * B.id ⊚ g * B.id = g * B.id ⊚ f * B.id) :
    f ⊚ g = g ⊚ f := by
  rwₒ [← comp_mul_id, ← comp_mul_id] at h
  have := dist_eq_zero.mpr h
  rwₒ [dist_mul_right] at this
  simpa [pos.ne'] using this

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
open CategoryTheory Sheet Arr

variable {W : Coh} [W.Strict]
  {X Y Z : AG.Space KB} {F : W.LineAction X}
  {γ : AG.Line Y → AG.Line Z → W.C.Arr}
  {A B : W.G.Ob} {N : W.C.Ob} {p : W.G.Arr}

omit [W.Strict] in
theorem Over.on (o : F.Over A) (l m s) :
    W.η.arr (F.map l m s) :ₒ A ⟶ A := by
  simpa only [o l, o m] using W.η.arr_on (F.map_on l m s)

theorem Product.eta_on {u : X ⟶ Y} {v : X ⟶ Z}
    {G : W.LineAction Y} {H : W.LineAction Z}
    (h : F.Product u v G H γ) (o : F.Over (A*B)) (a : G.Over A) (b : H.Over B) (l m) :
    W.η.arr (γ l m) :ₒ A*B ⟶ A*B := by
  have := W.η.arr_on (h.on l m)
  rwa [W.η.ob_mulT, a l, b m, o _] at this

private theorem spectator_comm (i : W.Integral N N p) {g : W.C.Arr}
    (hg : W.η.arr g :ₒ A ⟶ A) :
    W.η.arr (g * N.id) ⊚ A.id * p = A.id * p ⊚ W.η.arr (g * N.id) := by
  have := i.on
  rwₒ [W.η.arr_mul, W.η.arr_idT, ← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp,
    id_comp, comp_id]

theorem spectator_acts (ex : F.Ex) (o : F.Over A) (i : W.Integral N N p) :
    (F.amp N).Acts (A.id * p) where
  integral l := by
    rw [← o l]
    exact (W.integral_id (ex.bundle l)).mul i
  comm l m s _ := spectator_comm i (o.on l m s)

theorem spectator_compat (ex : F.Ex) (o : F.Over A)
    (t : ∀ l m, W.η.arr (γ l m) :ₒ A ⟶ A) (i : W.Integral N N p) :
    (F.amp N).Compat (fun l m => γ l m * N.id) (A.id * p) :=
  ⟨spectator_acts ex o i, fun l m => spectator_comm i (t l m)⟩

variable [W.Metric]

open EndClosed

theorem closed_integral (M : W.C.Ob) : EndClosed (W.Integral M M) :=
  ⟨W.isClosed_integral .., fun i j _ => i.sub j, fun i j => i.comp j⟩

theorem closed_acts (F : W.LineAction X) : EndClosed F.Acts := by
  suffices EndClosed (fun f => (∀ l, W.Integral (F.obj l) (F.obj l) f) ∧
    ∀ l m : AG.Line X, ∀ s ∈ (m-l).sects, W.η.arr (F.map l m s) ⊚ f = f ⊚ W.η.arr (F.map l m s)) from
    this.congr fun _ => ⟨fun h => ⟨h.1, fun l m s => h.2 l m s⟩, fun h =>
      ⟨h.integral, fun _ _ _ => h.comm _ _⟩⟩
  exact EndClosed.and (all fun _ => closed_integral _)
    (all fun _ => all fun _ => all fun _ => all fun _ => comm _)

theorem closed_compat (F : W.LineAction X) (γ : AG.Line Y → AG.Line Z → W.C.Arr) :
    EndClosed (F.Compat γ) :=
  ((closed_acts F).and (all fun l => all fun m => comm (W.η.arr (γ l m)))).congr
    fun _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.acts,h.comm⟩⟩

variable [TensorPressureTheory] [W.TiltCompat]

theorem acts_descend (ex : F.Ex) (o : F.Over A) (n : W.Bundle N) (e : W.η.ob N = B)
    (pos : 0 < B.rk) (hp : p :ₒ A ⟶ A) (h : (F.amp N).Acts (p * B.id)) : F.Acts p := by
  subst B
  constructor
  · intro l
    rw [← W.integral_mul_id_iff (ex.bundle l) (ex.bundle l) n pos (by rwa [o l])]
    exact h.integral l
  · intro l m s hs
    apply commute_of_pad (o.on ..) hp pos
    have := h.comm l m hs
    rwₒ [amp_map, W.η.arr_mul, W.η.arr_idT] at this
    exact this

theorem compat_descend (ex : F.Ex) (o : F.Over A) (t : ∀ l m, W.η.arr (γ l m) :ₒ A ⟶ A)
    (n : W.Bundle N) (e : W.η.ob N = B) (pos : 0 < B.rk) (hp : p :ₒ A ⟶ A)
    (h : (F.amp N).Compat (fun l m => γ l m * N.id) (p * B.id)) : F.Compat γ p := by
  refine ⟨acts_descend ex o n e pos hp h.acts, fun l m => commute_of_pad (t l m) hp pos ?_⟩
  have := h.comm l m
  rwₒ [W.η.arr_mul, W.η.arr_idT, e] at this
  exact this

end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
