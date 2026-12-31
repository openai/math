module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalPushShear
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampPush

/-!
# Projection of exact motions at fixed evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Stream
open Arith BLine Filter

variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes} {F : GField}
  {X : B.R.Bundle} {s : Stream p (B.prime p) X} {m : Marking B}
  {e : (B.prime p).Eval} {ι : F →+* Cp p} {r : Request F}
  {q : Target F X} {a b : Scope}

variable {Z : B.R.Bundle} (hz : 0 < Z.rank) (f : Mor X.obj Z.obj)

theorem Shines.push_steady (h : s.Shines m e ι r q a) :
    (s.push Z f).Steady e hz ι r a := by
  intro y y' d t hy hy' hc ht hv
  have he := h.steady hy hy' hc ht hv
  exact le_antisymm (e.push_grow_mono _ _ (X.row h.pos) (Z.row hz) f ht.1 he.le)
    (e.push_grow_mono _ _ (X.row h.pos) (Z.row hz) f ht.1 he.ge)

theorem Shines.push_signed (h : s.Shines m e ι r q a)
    (hm : m.JointAt p) {S U} {c : Cue p}
    (hU : Study.Domain S U) (hc : c.Good S U a) :
    Jensen.SignedOn e.system U (m p e S U) .pos ((s.push Z f).play e hz c) := by
  have h1 := ((hm e hU).markOn (h.visible hU hc)).signed .pos
  have row := (X.row h.pos).bdl_same (Z.row hz)
  have z := h1.sum row (Jensen.SignedOn.const (BT.shift 0 0))
  have sh := z.sup (z.act (.shear row f))
  have pair : Jensen.SignedOn _ U (m p e S U) .pos
      (fun i => e.system.sum row (s.play e h.pos c i) ((s.push Z f).play e hz c i)) :=
    sh.congr hU.isOpen (fun i hi => (e.push_shear _ _ (X.row h.pos) (Z.row hz) f
      (s.win (c.y i) (c.t i)) (hc.height hi).1).symm)
  exact pair.of_sum.2

variable [Full B.R] [HaveCanSpec] [EvalRank] [WithLine] [Rack.NatTransferWorks.{0,0}]

include hz in
theorem Shines.project (h : s.Shines m e ι r q b)
    (hm : m.CanopyAt p) (hw : Widen r ι a b)
    {u : Target F Z} (hu : u.Good)
    (hp : let v := B.prime p; ∀ k g {t : ℝ}, 0 ≤ t → ∀ i ∈ Set.Ioc (0:ℝ) 1,
      ((v.reduce 0 t).map f).push (v.canSpec.sp 0 t X (q.level k g i)) =
        v.canSpec.sp 0 t Z (u.level k g i)) :
    (s.push Z f).Shines m e ι r u a := by
  refine shines hm hw (h.push_steady hz f) (h.push_signed hz f hm.joint) hu ?_
  intro k g y t ht
  have he := Meets.hit h.meets h.good ht
  have hw' := (h.good.ramp k g).push_win (hu.ramp k g) f ht.mem.1
    (fun i hi => hp k g (mul_nonneg hi.1.le ht.mem.1) i hi)
  unfold LayerRamp.pt LayerRamp.lat
  rw [← hw']
  exact le_antisymm (e.push_grow_mono _ _ (X.row h.pos) (Z.row hz) f ht.mem.1 he.le)
    (e.push_grow_mono _ _ (X.row h.pos) (Z.row hz) f ht.mem.1 he.ge)

end Stream

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
