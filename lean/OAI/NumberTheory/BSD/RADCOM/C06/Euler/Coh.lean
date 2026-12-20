module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens

/-!
# EP for Coh, and tuning tests from the neutral category

* EP rank/degree spec. Generic-rank EP definitionally equals EP for `W.r`.
* Product splitting rank/degree.
* `Tests.g` good.
* `Tests.c` tuned for rank and degree.
* General criterion `Tests.Good.tuned_c`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
variable {T : OAI.NumberTheory.BSD.RADCOM.Tower} {W : Coh}

lemma Coh.additiveOn_r (W : Coh) : Pen.AdditiveOn (fun _ => True) W.r :=
  ⟨Pen.kClosed_true, fun hs _ _ _ => W.r_shortExact hs⟩

lemma Coh.additiveOn_d (W : Coh) : Pen.AdditiveOn (fun _ => True) W.d :=
  ⟨Pen.kClosed_true, fun hs _ _ _ => W.d_shortExact hs⟩

namespace Pen
variable {F G H : Pen T W.C} {u : HMat ℕ}

lemma ep_rank_eta (F : Pen T W.C) : (F.push W.η).ep Ob.rk = F.ep W.r := rfl

variable [T.Laws]

namespace Ex
variable (h : F.Ex)
include h

lemma shell_r : (F.ep W.r).Shell F.supp :=
  h.shell_ep (fun _ _ => trivial) W.additiveOn_r

lemma shell_d : (F.ep W.d).Shell F.supp :=
  h.shell_ep (fun _ _ => trivial) W.additiveOn_d

lemma ep_r_eq (hu : u ∈ F.dom) : F.ep W.r u = W.r (F.obj u) :=
  h.ep_eq (fun _ _ => trivial) W.additiveOn_r hu

lemma ep_d_eq (hu : u ∈ F.dom) : F.ep W.d u = W.d (F.obj u) :=
  h.ep_eq (fun _ _ => trivial) W.additiveOn_d hu

lemma sunny_r (hu : u ∈ F.dom) : (F.ep W.r).Sunny u :=
  h.sunny_ep (fun _ _ => trivial) W.additiveOn_r hu fun _ _ _ => W.r_nonneg _

end Ex

namespace Joint
variable [W.C.Linear KB] (j : H.Joint F G) (hf : F.Fine) (hg : G.Fine) (hh : H.Fine)
include j hf hg hh

lemma ep_split_r :
    ∀ u v : HMat ℕ, u.On F.supp → v.On G.supp →
    H.ep W.r (u+v) = F.ep W.r u * G.ep W.r v := by
  refine hf.cone.split hg.cone hh.shell_r.pins.ink hf.shell_r.pins.ink
    hg.shell_r.pins.ink ?_
  intro u v hu hv
  rw [hh.ep_r_eq (j.mem hu hv), hf.ep_r_eq hu, hg.ep_r_eq hv, j.obj hu hv, W.r_mul]

lemma ep_split_d (hb : F.All W.Bundle ∨ G.All W.Bundle) :
    ∀ u v : HMat ℕ, u.On F.supp → v.On G.supp →
    H.ep W.d (u+v) = F.ep W.r u * G.ep W.d v + F.ep W.d u * G.ep W.r v := by
  have hi := hh.shell_d.pins.ink
  refine hf.cone.eq_on₂ hg.cone hi.shift hi.lshift
    (fun _ => .add (hf.shell_r.pins.ink.mul (.const _)) (hf.shell_d.pins.ink.mul (.const _)))
    (fun _ => .add (.mul (.const _) hg.shell_d.pins.ink) (.mul (.const _) hg.shell_r.pins.ink)) ?_
  intro u v hu hv
  rw [hh.ep_d_eq (j.mem hu hv), hf.ep_r_eq hu, hg.ep_r_eq hv,
    hf.ep_d_eq hu, hg.ep_d_eq hv, j.obj hu hv]
  exact hb.elim (fun h => W.d_mul (h hu) _) (fun h => W.d_mul' _ (h hv))

end Joint
end Pen

namespace Tests
variable {Y : Tests T W.N} {S : Finset Edge} {u : HMat ℕ}

lemma g_J (Y : Tests T W.N) : Y.g.J = Y.J := by
  rw [g_eq_push, J_pushT]

lemma c_ep_r (Y : Tests T W.N) : Y.c.ep W.r = Y.J := Y.g_J

lemma neutral (Y : Tests T W.N) (S : Finset Edge) (u : HMat ℕ) :
    W.Neutral ((Y.c S).obj u) :=
  W.neutral_widen _

variable [W.Linear KB] [W.Metric] [W.TensorCompat]

lemma Valid.valid_c (h : Y.Valid) : Y.c.Valid :=
  h.pushT W.NIncl

lemma Good.good_g [W.Strict] (h : Y.Good) : Y.g.Good := by
  rw [g_eq_push]
  exact h.pushT _

variable [T.Laws]

lemma Valid.r_c (h : Y.Valid) (hs : Batch S) (hu : u ∈ (Y.c S).dom) :
    W.r ((Y.c S).obj u) = Y.J S u := by
  rw [← c_ep_r]
  exact ((h.valid_c.fine hs).ep_r_eq hu).symm

lemma Valid.ep_d_c (h : Y.Valid) (hs : Batch S) : (Y.c S).ep W.d = 0 :=
  (h.valid_c.fine hs).sound_true.eq_zero_ep W.additiveOn_d fun _ _ => (Y.neutral ..).eq

namespace Good
variable (h : Y.Good)
include h

lemma tuned_g [W.Strict] : Y.g.Tuned Y.J (fun _ => True) Ob.rk :=
  g_J Y ▸ h.good_g.tuned

/-- General tuning criterion: additive invariant on a kernel-closed class,
stable and scaling by rank under tensor with neutrals. -/
lemma tuned_c {P : W.C.Ob → Prop} {ν : W.C.Ob → ℝ} (hν : Pen.AdditiveOn P ν)
    (hc : ∀ ⦃A B⦄, P A → W.Neutral B → P (A*B))
    (hs : ∀ ⦃A B⦄, P A → W.Neutral B → ν (A*B) = ν A * W.r B) :
    Y.c.Tuned Y.J P ν where
  toValid := h.valid_c
  test := h.test
  toAdditiveOn := hν
  flat _ _ _ := (Y.neutral ..).bundle.flat
  pure hb X :=
    (h.valid_c.fine hb).ex.tensR_of_flat_tgt
      (fun _ _ => (Y.neutral ..).bundle.flat) X
  closed ha _ _ := hc ha (Y.neutral ..)
  scale ha hb hu := by rw [hs ha (Y.neutral ..), h.r_c hb hu]

lemma tuned_r : Y.c.Tuned Y.J (fun _ => True) W.r :=
  h.tuned_c W.additiveOn_r (fun _ _ _ _ => trivial) (fun _ _ _ _ => W.r_mul ..)

lemma tuned_d : Y.c.Tuned Y.J (fun _ => True) W.d :=
  h.tuned_c W.additiveOn_d (fun _ _ _ _ => trivial)
    (fun _ _ _ hn => by rw [W.d_mul' _ hn.bundle, hn.eq, mul_zero, zero_add])

end Good
end Tests
end OAI.NumberTheory.BSD.RADCOM
