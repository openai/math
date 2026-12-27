module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail

/-!
# Derived operations

Duality, inversion, cutoff on markers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


open BSD.Bound

namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

variable (S) [S.Standard]

lemma weave_at (hk : k.WF) (hx : S.Valid x) (hy : S.Valid y)
    (w : ∀ i, WW.Weave (x i) (y i)) :
    S.Works k 0 (fun i => .weave (w i)) :=
  (S.weave hx hy w).of_glob hk

variable {S}

lemma Works.mate {d : T} (hf : S.Works k d f)
    (hx : S.Valid (fun i => (x i).dual)) (hy : S.Valid (fun i => (y i).dual))
    (hc : S.Works .glob 0 (fun i => .coev (x i)))
    (he : S.Works .glob 0 (fun i => .ev (y i))) :
    S.Works k d (fun i => (f i).mate) := by
  unfold WOp.mate
  have h₁ := (hc.of_glob hf.wf).left hy
  have h₂ := (hf.left hy).right hx
  have h₃ := (he.of_glob hf.wf).right hx
  exact ((S.weave_at hf.wf hy h₁.src _).comp <| h₁.comp <|
    (S.weave_at hf.wf h₁.tgt h₂.src _).comp <| h₂.comp <|
    h₃.comp (S.weave_at hf.wf h₃.tgt hx _)).relax (by simp)


open scoped _root_.Matrix in
lemma WorksCoeff.transpose {F : ∀ i, Matrix (y i).ι (x i).ι ℤ}
    (hf : S.WorksCoeff x y F)
    (hx : S.Valid (fun i => (x i).dual)) (hy : S.Valid (fun i => (y i).dual))
    (hc : S.Works .glob 0 (fun i => .coev (x i)))
    (he : S.Works .glob 0 (fun i => .ev (y i))) :
    S.WorksCoeff (fun i => (y i).dual) (fun i => (x i).dual) (fun i => (F i)ᵀ) :=
  (hf.mate hx hy hc he).coeff (by simp)

variable (S)
variable (a : Letter) (j : I) (c d : α → ℝ)

section
variable [S.Basic]
variable (hl : Lin b.u c) (hx : S.Valid (fun i => .ins a j (c i)))
    (hy : S.Valid (fun i => .ins a.dual j (c i)))
include hl hx hy

lemma ev_ins : S.Works .glob 0 (fun i => .ev (.ins a j (c i))) :=
  let u := WW.atom a ()
  Basic.geo (u.dual * u) 1 j hl u.evCoeff.geo (S.valid_mul hy hx) (S.valid_one hx)

lemma coev_ins : S.Works .glob 0 (fun i => .coev (.ins a j (c i))) :=
  let u := WW.atom a ()
  Basic.geo 1 (u * u.dual) j hl u.coevCoeff.geo (S.valid_one hx) (S.valid_mul hx hy)

end


section
variable {S}
omit [S.Standard]

lemma Works.isIso (hf : S.Works k 0 f)
    {g : ∀ i, WOp (y i) (x i)}
    (hg : S.Works k 0 g)
    (he : ∀ i p l, (k.key i).Labels l → (g i).mat p l * (f i).mat p l = 1)
    (he' : ∀ i p l, (k.key i).Labels l → (f i).mat p l * (g i).mat p l = 1) :
    IsIso (S.eval0 (k.cuts D) f) :=
  ⟨_, hf.eval0_inv hg he, hg.eval0_inv hf he'⟩

lemma Has.res_eval0 (hf : S.Has ps 0 f)
    (hx : S.Slot qs x) (hy : S.Slot qs y) (h : S.Restr ps qs) :
    hx.res h ≫ S.eval0 qs f = S.eval0 ps f ≫ hy.res h := by
  unfold eval0
  rw [← hf.eval_descend hx hy h, Sat.res_descend_nat]

lemma Has.evalX0_qslot (hf : S.Has [] 0 f)
    (hx : S.Slot qs x) (hy : S.Slot qs y) :
    QSlot.map qs (S.evalX0 f) = S.eval0 qs f := by
  unfold eval0
  rw [← hf.evalX_qslot hx hy, Sat.nat_qslot]

end


variable [S.Ports]
variable (s : Cut (Ctrl b.u ℝ))
variable (hh : ∀ i, a.Before (c i) (d i))
variable (hc : S.Valid (fun i => .ins a j (c i)))
variable (hd : S.Valid (fun i => .ins a j (d i)))
variable (h : Poly b.u (fun i => s.val i / Real.exp (min (c i) (d i))))
variable {w : α → Wrd I} (hw : S.Valid w)
include hh hc hd h hw

lemma isIso_cutoff_right_arch :
    IsIso (QSlot.map ((Gate.arch j s).cuts D) (S.evalX0
      (fun i => (WOp.cutoff a j (c i) (d i)).right (w i)))) := by
  have f := (Ports.cutoff a j c d hh hc hd).right hw
  have f' := f.of_glob (Gate.wf_arch j s)
  have aux (t : α → ℝ) (ht : ∀ i, min (c i) (d i) ≤ t i) :
      Poly b.u (fun i => s.val i / Real.exp (t i)) :=
    h.of_le fun i => by
      simp only [abs_div, Real.abs_exp]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _) (Real.exp_le_exp.mpr (ht i))
  have u := Ports.bettiOut a j d s hd (fun _ => aux d (fun _ => min_le_right ..))
  have v := Ports.bettiIn a j c s hc (fun _ => aux c (fun _ => min_le_left ..))
  rw [f.has.evalX0_qslot f'.has.src f'.has.tgt]
  have mat (i : α) (p : Nat.Primes) (l : I → GQ) :
      (((WAtom.bettiOut (.ins a j (d i)) j (s.atIndex i)).op.comp
          (WAtom.bettiIn (.ins a j (c i)) j (s.atIndex i)).op).right (w i)).mat p l = 1 := by
    rw [WOp.mat_right, WOp.mat_comp]
    simp [← map_mul (a.coeff.act p)]
  apply f'.isIso ((u.comp0 v).right hw) <;> intros <;> rw [mat] <;> simp


end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
