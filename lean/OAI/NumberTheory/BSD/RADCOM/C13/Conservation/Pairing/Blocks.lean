module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.System
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# Potential splitting as cut rank times reference degree

Compare `OAI.NumberTheory.BSD.RADCOM.C06.Euler.Rank`, proof of `blocks`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Eul Sheet

namespace Reference
variable {T : Tower} {W : Coh} [W.Linear KB]
variable {H : Pen T W.C} {u : Finset ℕ} {Q : HMat ℕ} (r : Reference H u Q)
include r

theorem support : H.supp = u := r.supp.trans (Finset.empty_union _)
theorem zero_mem : 0 ∈ H.dom := r.mem (mixedDom.mem_empty_left.mpr .zero)
theorem deg_zero [W.Metric] : W.d (H.obj 0) = 0 := by
  simpa using (r.semi r.zero_mem).eq

variable [W.Metric] [W.TensorCompat]

theorem deg_clip {Y : Tests T W.N} (h : Y.Good)
    {S} (hs : Batch S) {K} (p : Pen.Product K H (Y.c S)) {y} (hy : y ∈ K.dom) :
    W.d (K.obj (clip u y)) = 0 := by
  rw [p.dom] at hy
  have hw := (Pen.onSet_of_mem_hull_boxDom r.toDomain
    (Flag.test_sound h hs).domain p.disjoint hy).2
  rw [← r.support, clip_union (Finset.union_comm H.supp (Y.c S).supp ▸ hy.1.on) p.disjoint.symm,
    ← zero_add (y.onSet _), p.obj r.zero_mem hw, W.d_mul (r.bun r.zero_mem),
    r.deg_zero,(Y.neutral ..).eq]
  ring

end Reference


namespace Flag.Product

variable {T : Tower} {W : Coh} [W.Strict] [W.Linear KB] [W.Metric] [W.TensorCompat]
variable [T.Laws] [RuleService]

open OAI.NumberTheory.HeckeWeil.AR in
theorem eval_right {A B C : Flag T W} {K : Pen T W.C}
    {m n u : Finset ℕ} (p : B.Product A K) (k : Match B C)
    (g : Spare K n u) (r : C.Reads m u)
    {x y} (hx : x ∈ A.dom) (hy : y ∈ K.dom) (hc : W.d (K.obj (clip u y)) = 0) :
    C.potential u (x+y) = len (A.X x) * W.d (K.obj y) := by
  have d := p.disjoint
  rw [g.supp] at d
  have c := clip_eq (p.left.sound.width hx).on (d.mono_right Finset.subset_union_right)
  rw [k.eval r (p.mem hx hy),clip_add,c,p.deg hx hy,p.deg hx (g.clip_mem hy),hc,
    g.rank_clip p.right hy]
  · ring
  · rw [clip_add,c]
    exact p.mem hx (g.clip_mem hy)

variable {A B : Flag T W} {H : Pen T W.C} {u : Finset ℕ} {Q : HMat ℕ}
variable (p : B.Product A H) (r : Reference H u Q)
include p r

omit [RuleService] [W.Strict] [T.Laws] in
theorem gleam : Gleam B.F A.supp u := by
  simpa using (Gleam.of_reference r).right p.toProduct p.left.sound p.right


variable [Pen.Laws] [ExpansionService] [EnergyService]
variable {Y : Tests T W.N} (h : Y.Good)
include h

theorem blocks :
    Blocks A.supp H.supp (B.sys Y u) (A.sub.extSys Y.g Ob.rk) (H.extSys Y.c W.d) := by
  intro S U hs hu hd x y hx hy
  have hf : Fresh B.F.supp (S ∪ U) := p.supp ▸ hs.union hu hd
  have hs' := hs.mono Finset.subset_union_left
  have hu' := hu.mono Finset.subset_union_right

  -- Left and right extended factors
  have a := p.left.product_test h hs'
  have sh := h.valid_c.supp hu.batch
  have sh' := h.valid_c.supp hs.batch
  have g := test_sound h hu.batch
  have prod := p.right.product_bundle g (sh ▸ hu'.disjoint)
  have c := p.right.prod_bundle g prod.disjoint
  have d : Disjoint (A.prod (Y.c S)).F.supp (H.prod (Y.c U)).supp := by
    rw [a.supp,prod.supp,sh',sh, Finset.disjoint_union_left,
      Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨p.disjoint, hu.disjoint.mono_left Finset.subset_union_left⟩,
      (hs.disjoint.mono_left Finset.subset_union_right).symm, hd⟩

  -- Compare the two products
  have l := p.both.product_test h hf
  have v := a.both.product c d
  have k := l.middle_match p (h.valid_c.product hs.batch hu.batch hd) v a prod g

  -- Reduce to widths in the product domain
  have read := p.both.reads_test (p.gleam r) h hf

  refine a.both.sound.cone.split c.cone read.shell.pins.ink
    (h.tuned_g.ext_shell p.left.sub.sound_true hs').pins.ink
    (h.tuned_d.ext_shell p.right.fine.sound_true hu').pins.ink ?_ x y
    (by rwa [a.supp,sh']) (by rwa [prod.supp,sh])

  intro x y hx hy
  have spare := ((Gleam.of_reference r).left prod p.right g).toSpare
  rw [v.eval_right k.symm spare read hx hy (r.deg_clip h hu.batch prod hy),
    p.left.rank_test h hs' hx,h.tuned_d.ext_eval p.right.fine.sound_true hu' hy]

end Flag.Product
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
