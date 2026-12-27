module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Photo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn

/-!
# Coherence of sensor transactions

The elementary equations as in OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence. When the
final words differ the equations are expressed by `Mirror`: for
a pure equation of words see `Mirror.eq_cast` in MirrorTransport.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

variable {x : Wrd I} {y : Wrd J}

/-- Compatibility with the base matrix. -/
theorem grow_base {e} (h : S.B.Sub e B) (v : Pt S.mat) :
    (S.grow e h 1).pt (S.basePt v) =
      (S.withB B).basePt ((S.fplus.grow e h).pt v) := by
    apply Mirror.eq
    exact ((S.photo_base v).grow h).mirror
      ((S.withB B).photo_base _) rfl rfl (fun _ => rfl)

theorem grow_unit {e} (h : S.B.Sub e B) :
    (S.grow e h 1).pt S.unitPt = (S.withB B).unitPt := by
    unfold unitPt
    rw [grow_base, S.fplus.grow_unit]

theorem grow_self {e} (h : S.B.Sub e S.B) (v : Pt (S.X x)) :
    S.Mirror ((S.grow e h x).pt v) v (.refl _) := by
    obtain ⟨_,t,a,p⟩ := S.photo v
    have e := S.fplus.grow_self h
    exact (p.grow h).mirror p rfl (e t) (fun i => e (a i))

theorem grow_trans {e f g} (h : S.B.Sub e B) (k : B.Sub f C) (l : S.B.Sub g C)
    (v : Pt (S.X x)) :
    (S.withB C).Mirror
      (((S.withB B).grow f k (x.reaxis e)).pt ((S.grow e h x).pt v))
      ((S.grow g l x).pt v)
      (.refl _) := by
    obtain ⟨_,t,a,p⟩ := S.photo v
    have e := S.fplus.grow_trans h k l
    exact ((p.grow h).grow k).mirror (p.grow l) rfl (e t) (fun i => e (a i))

theorem red_self (v : Pt (S.X x)) :
    (S.red le_rfl x).pt v = v := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    have e := (R.refine p).redTxn_refl (m := S.n) S.B
    apply Mirror.eq
    exact (pv.red le_rfl).mirror pv rfl (e t) (fun i => e (a i))

theorem red_trans {m n} (h : m ≤ S.n) (l : n ≤ m) (v : Pt (S.X x)) :
    ((S.withN m).red l x).pt ((S.red h x).pt v) = (S.red (l.trans h) x).pt v := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    have e := (R.refine p).redTxn_trans S.B h l
    apply Mirror.eq
    exact ((pv.red h).red l).mirror (pv.red (l.trans h)) rfl (e t) (fun i => e (a i))

theorem red_unit {n} (l : n ≤ S.n) :
    (S.red l 1).pt S.unitPt = (S.withN n).unitPt := by
    unfold unitPt
    rw [red_base_impl]
    exact congrArg (S.withN n).basePt (((R.refine p).redBase l).unit S.B)

theorem red_grow {n} (l : n ≤ S.n) {e} (h : S.B.Sub e B) (v : Pt (S.X x)) :
    ((S.withB B).red l (x.reaxis e)).pt ((S.grow e h x).pt v) =
      ((S.withN n).grow e h x).pt ((S.red l x).pt v) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    have e := ((R.refine p).redBase l).grow h
    apply Mirror.eq
    exact ((pv.grow h).red l).mirror ((pv.red l).grow (S := S.withN n) h) rfl
      (e t) (fun i => e (a i))

variable {N : Type} [Finite N] [LinearOrder N] {D : AxBlock (Refinement.Axis 0) N}

section
variable {e : I ↪ K} {f : J ↪ K} (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s)

theorem square_base (v : Pt S.mat) (w : Pt (S.withB B).mat) :
    (S.square e f h k hd).pt (S.basePt v) ((S.withB B).basePt w) =
      (S.withB C).basePt ((S.fplus.stack e f h k hd).pt v w) := by
    apply Mirror.eq
    exact ((S.photo_base v).square h k hd ((S.withB B).photo_base w)).mirror
      ((S.withB C).photo_base _) (add_zero _) rfl (fun _ => rfl)

theorem stack_square (v : Pt (S.X 1)) (w : Pt ((S.withB B).X 1)) :
    (S.withB C).Mirror ((S.stack e f h k hd 1 1).pt v w)
      ((S.square e f h k hd).pt v w) (Equiv.prodPUnit _) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    exact (pv.stack h k hd pw).mirror (pv.square h k hd pw) rfl rfl (fun _ => rfl)


theorem stack_base (v : Pt S.mat) (w : Pt (S.withB B).mat) :
    (S.withB C).Mirror
      ((S.stack e f h k hd 1 1).pt (S.basePt v) ((S.withB B).basePt w))
      ((S.withB C).basePt ((S.fplus.stack e f h k hd).pt v w)) (Equiv.prodPUnit _) := by
  rw [← square_base]
  apply stack_square

variable (v : Pt (S.X x)) (w : Pt ((S.withB B).X y))

theorem stack_comm :
    (S.withB C).Mirror ((S.stack e f h k hd x y).pt v w)
      (((S.withB B).stack f e k h hd.symm y x).pt w v) (Equiv.prodComm _ _) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    have e := S.fplus.stack_comm h k hd
    exact (pv.stack h k hd pw).mirror (pw.stack k h hd.symm pv) (add_comm ..)
      (e t s) (fun i => e (a i.1) (b i.2))

theorem unit_stack :
    (S.withB C).Mirror ((S.stack e f h k hd 1 y).pt S.unitPt w)
      (((S.withB B).grow f k y).pt w) (Equiv.punitProd _) := by
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    have e := S.fplus.unit_stack h k hd
    exact ((S.photo_base _).stack h k hd pw).mirror (pw.grow k) (zero_add _)
      (e s) (fun i => e (b i.2))

theorem stack_unit :
    (S.withB C).Mirror ((S.stack e f h k hd x 1).pt v (S.withB B).unitPt)
      ((S.grow e h x).pt v) (Equiv.prodPUnit _) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    have e := S.fplus.stack_unit h k hd
    exact (pv.stack h k hd ((S.withB B).photo_base _)).mirror (pv.grow h) (add_zero _)
      (e t) (fun i => e (a i.1))

theorem grow_stack {g e' f'} (l : C.Sub g D) (h' : S.B.Sub e' D) (k' : B.Sub f' D) :
    (S.withB D).Mirror
      (((S.withB C).grow g l _).pt ((S.stack e f h k hd x y).pt v w))
      ((S.stack e' f' h' k' hd x y).pt v w) (.refl _) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    have e x y := S.fplus.grow_stack h k hd x y l h' k'
    exact ((pv.stack h k hd pw).grow l).mirror (pv.stack h' k' hd pw) rfl
      (e t s) (fun i => e (a i.1) (b i.2))

theorem stack_grow_left {e' g} (h' : D.Sub e' C) (hd' : Disjoint D.s B.s)
    (l : S.B.Sub g D) :
    (S.withB C).Mirror
      (((S.withB D).stack e' f h' k hd' _ y).pt ((S.grow g l x).pt v) w)
      ((S.stack e f h k hd x y).pt v w) (.refl _) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    have e x y := S.fplus.stack_grow_left h k hd x y h' hd' l
    exact ((pv.grow l).stack h' k hd' pw).mirror (pv.stack h k hd pw) rfl
      (e t s) (fun i => e (a i.1) (b i.2))

theorem stack_grow_right {f' g} (k' : D.Sub f' C) (hd' : Disjoint S.B.s D.s)
    (l : B.Sub g D) :
    (S.withB C).Mirror
      ((S.stack e f' h k' hd' x _).pt v (((S.withB B).grow g l y).pt w))
      ((S.stack e f h k hd x y).pt v w) (.refl _) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    have e x y := S.fplus.stack_grow_right h k hd x y k' hd' l
    exact (pv.stack h k' hd' (pw.grow l)).mirror (pv.stack h k hd pw) rfl
      (e t s) (fun i => e (a i.1) (b i.2))

theorem red_stack {n} (l : n ≤ S.n) :
    ((S.withB C).red l _).pt ((S.stack e f h k hd x y).pt v w) =
      ((S.withN n).stack e f h k hd x y).pt
        ((S.red l x).pt v) (((S.withB B).red l y).pt w) := by
    obtain ⟨_,t,a,pv⟩ := S.photo v
    obtain ⟨_,s,b,pw⟩ := (S.withB B).photo w
    have e := ((R.refine p).redBase l).stack h k hd
    apply Mirror.eq
    exact ((pv.stack h k hd pw).red l).mirror
      ((pv.red l).stack (S := S.withN n) h k hd (pw.red l)) rfl
      (e t s) (fun i => e (a i.1) (b i.2))

end

variable {I' J' : Type} [Finite I'] [LinearOrder I'] [Finite J'] [LinearOrder J']

theorem stack_assoc {z : Wrd K}
    {AB : AxBlock (Refinement.Axis 0) I'} {BC : AxBlock (Refinement.Axis 0) J'}
    {e f g j e' f' g' j'}
    (h₁ : S.B.Sub e AB) (h₂ : B.Sub f AB) (h₃ : Disjoint S.B.s B.s)
    (k₁ : AB.Sub g D) (k₂ : C.Sub j D) (k₃ : Disjoint AB.s C.s)
    (l₁ : B.Sub e' BC) (l₂ : C.Sub f' BC) (l₃ : Disjoint B.s C.s)
    (m₁ : S.B.Sub g' D) (m₂ : BC.Sub j' D) (m₃ : Disjoint S.B.s BC.s)
    (u : Pt (S.X x)) (v : Pt ((S.withB B).X y)) (w : Pt ((S.withB C).X z)) :
    (S.withB D).Mirror
      (((S.withB AB).stack g j k₁ k₂ k₃ _ z).pt ((S.stack e f h₁ h₂ h₃ x y).pt u v) w)
      ((S.stack g' j' m₁ m₂ m₃ x _).pt u (((S.withB B).stack e' f' l₁ l₂ l₃ y z).pt v w))
      (Equiv.prodAssoc _ _ _) := by
    obtain ⟨_,r,a,pu⟩ := S.photo u
    obtain ⟨_,s,b,pv⟩ := (S.withB B).photo v
    obtain ⟨_,t,c,pw⟩ := (S.withB C).photo w
    have e := S.fplus.stack_assoc h₁ h₂ h₃ k₁ k₂ k₃ l₁ l₂ l₃ m₁ m₂ m₃
    exact ((pu.stack h₁ h₂ h₃ pv).stack k₁ k₂ k₃ pw).mirror
      (pu.stack m₁ m₂ m₃ (pv.stack l₁ l₂ l₃ pw)) (add_assoc ..)
      (e r s t) (fun i => e (a i.1.1) (b i.1.2) (c i.2))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
