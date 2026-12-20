module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Remote

/-!
# Poses

Generic-sheet formulation for laws of the reset. We can use any
target generic sheet, with a map D from G that transports the fixed
parameters to that sheet.

Thus Remote defines a Pose using constant D. We will show how an
arbitrary Remote can be transferred to an equivalent Pose at a
roundtrip, and how the latter (with neutral lifting) makes a Reset
where parameters are pinned.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet

set_option maxHeartbeats 60000

variable {T : Tower} {N G H : Sheet}
variable [N.Tensor] (η : N.Map G) (D : G.Map H)

structure Pose (T : Tower) (r : Recipe) (U : N.Ob) where
  pen (v : Voter T N r) : Pen T H
  supp (v) : (pen v).supp = v.pen.supp
  dom (v) : (pen v).dom = v.pen.dom
  obj (v d) : (pen v).obj d = D.ob (η.ob (v.pen.obj d * U))

variable {η D} {r : Recipe} {U : N.Ob}

namespace Pose

def Lifts {B : Sheet} (S : Pose η D T r U) (η' : B.Map H) (J : N.Map B) : Prop :=
  ∀ v d d' s,
    ∃ a, (a :ₒ J.ob (v.pen.obj d * U) ⟶ J.ob (v.pen.obj d' * U)) ∧
      η'.arr a = (S.pen v).map d d' s

variable [G.Tensor] [G.Rectangle] [G.Linear KB]

def Natural (S : Pose η D T r U) (v w : Voter T N r) (f : HMat ℕ → G.Arr) : Prop :=
  (S.pen v).Hom (S.pen w) (fun d => D.arr (f d * (η.ob U).id))

variable [H.Tensor] [H.Ab] [H.Length] [H.Linear KB] [D.PP]

def Owns (S : Pose η D T r U) (Y : Tests T G) (v : Voter T N r)
    (c : Coupon T G) (p : Price) : Prop :=
  ((c.spect (η.ob U)).push D).Accepts (Y.push D) r.x (S.pen v) p

variable {I : Sheet} [I.Tensor] [I.Ab] [I.Length] [I.Linear KB] {E : G.Map I} [E.PP]

structure Same (S : Pose η D T r U) (S' : Pose η E T r U) (Y : Tests T G) : Prop where
  fine (v) : (S.pen v).Fine ↔ (S'.pen v).Fine
  natural {v w : Voter T N r} {f} : (v.pen.push η).Hom (w.pen.push η) f →
    (S.Natural v w f ↔ S'.Natural v w f)
  owns {v : Voter T N r} {c : Coupon T G} {p} :
    (S.pen v).Fine → c.Loose η v → (S.Owns Y v c p ↔ S'.Owns Y v c p)

variable {S : Pose η D T r U} {S' : Pose η E T r U} {Y : Tests T G}

lemma Same.symm (h : S.Same S' Y) : S'.Same S Y where
  fine v := (h.fine v).symm
  natural hf := (h.natural hf).symm
  owns hv hc := (h.owns ((h.fine _).mpr hv) hc).symm

variable {J : Sheet} [J.Tensor] [J.Ab] [J.Length] [J.Linear KB] {E' : G.Map J} [E'.PP]
  {S'' : Pose η E' T r U}

lemma Same.trans (h : S.Same S' Y) (h' : S'.Same S'' Y) : S.Same S'' Y where
  fine v := (h.fine v).trans (h'.fine v)
  natural hf := (h.natural hf).trans (h'.natural hf)
  owns hv hc := (h.owns hv hc).trans (h'.owns ((h.fine _).mp hv) hc)

end Pose

section
variable {u : Ultrafilter ℕ} [UPTheory] [N.Length] [N.Ab] [G.Length]
  [η.Total] [η.PP] [η.LengthPreserving]

def Remote.pose (R : Remote η u T r U) : Pose η (UP.diag u G) T r U :=
  ⟨R.g, R.supp, R.dom, R.obj⟩

lemma Remote.lifts (R : Remote η u T r U) :
    R.pose.Lifts (UP.map u (fun _ => η)) (UP.diag u N) := R.lift
end

variable [H.Tensor] {I : Sheet} [I.Tensor]

/-- From D to E, map L splitting strictly at constant object pairs. -/
structure Cross (D : G.Map H) (E : G.Map I) (L : H.Map I)
    [D.PP] [E.PP] [L.PP] [L.Sym] : Prop where
  ob (X) : L.ob (D.ob X) = E.ob X
  arr (f) : L.arr (D.arr f) = E.arr f
  cut (A) : L.cut (D.cut A) = E.cut A
  split (X Y) : L.split (D.ob X) (D.ob Y) = (L.ob (D.ob X) * L.ob (D.ob Y)).id

namespace Cross

variable {E : G.Map I} {L : H.Map I} [D.PP] [E.PP] [L.PP] [L.Sym]
  (h : Cross D E L)

def push (S : Pose η D T r U) (h : Cross D E L) : Pose η E T r U where
  pen v := (S.pen v).push L
  supp := S.supp
  dom := S.dom
  obj v d := (congrArg L.ob (S.obj v d)).trans (h.ob _)

include h

lemma pen (F : Pen T G) : (F.push D).push L = F.push E := by
  unfold Pen.push
  congr 1
  · exact funext fun _ => h.ob _
  · exact funext fun _ => funext fun _ => funext fun _ => h.arr _

lemma tests (Y : Tests T G) : (Y.push D).push L = Y.push E :=
  funext fun _ => h.pen _

lemma coupon (c : Coupon T G) : (c.push D).push L = c.push E := by
  unfold Coupon.push
  congr 1
  · exact h.pen _
  · exact funext fun _ => h.cut _

end Cross

end OAI.NumberTheory.BSD.RADCOM.Rot
