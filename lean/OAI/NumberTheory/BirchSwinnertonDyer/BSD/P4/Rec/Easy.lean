module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Row

/-! # Costs for frames -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


variable [T.Law] [T.RankComplete]
variable {X Y Z : I → RCat T r}

structure EasyFrameAt (u : I → ℝ) (s : ∀ i, SumFrame (X i) (Y i) (Z i)) : Prop where
  fst : ChargeAt u 0 (fun i => (s i).fst)
  snd : ChargeAt u 0 (fun i => (s i).snd)
  inl : ChargeAt u 0 (fun i => (s i).inl)
  inr : ChargeAt u 0 (fun i => (s i).inr)

structure IntFrame {x y z : RCat T r} (s : SumFrame x y z) : Prop where
  left : x.Integral
  right : y.Integral
  pt : z.Integral
  fst : s.fst.Integral
  snd : s.snd.Integral
  inl : s.inl.Integral
  inr : s.inr.Integral

omit [IntegralCat C] in
structure RowFrame {x y z : RCat T r} (s : SumFrame x y z) : Prop where
  fst : s.fst.mat.RowCoord
  snd : s.snd.mat.RowCoord
  inl : s.inl.mat.RowCoord
  inr : s.inr.mat.RowCoord

abbrev EasyFrame {X Y Z : ℤ → RCat T r} (s : ∀ i, SumFrame (X i) (Y i) (Z i)) :=
  EasyFrameAt intParam s

structure EasySlots (s : Slots (RCat T r)) : Prop where
  sum : EasyFrame (fun i => (s.sum i).fixed)

structure IntSlots (s : Slots (RCat T r)) : Prop where
  sum (i : ℤ) : IntFrame (s.sum i).fixed

omit [IntegralCat C] in
structure RowSlots (s : Slots (RCat T r)) : Prop where
  sum (i : ℤ) : RowFrame (s.sum i).fixed

namespace EasyFrameAt

variable {s : ∀ i, SumFrame (X i) (Y i) (Z i)} (h : EasyFrameAt u s)
include h
lemma left : EasyAt u X := h.fst.target
lemma right : EasyAt u Y := h.snd.target
lemma pt : EasyAt u Z := h.fst.source

lemma potent (i : I) : (s i).Potent where
  fst := h.fst.potent i
  snd := h.snd.potent i
  inl := h.inl.potent i
  inr := h.inr.potent i

lemma reindex (e : J → I) (p : Poly v fun j => u (e j)) :
    EasyFrameAt v (fun j => s (e j)) where
  fst := h.fst.reindex e p
  snd := h.snd.reindex e p
  inl := h.inl.reindex e p
  inr := h.inr.reindex e p

variable {W : I → RCat T r} {a : ℝ} [T.integral.RankComplete]

lemma lift {f : ∀ i, W i ⟶ X i} {g : ∀ i, W i ⟶ Y i}
    (p : ChargeAt u a f) (q : ChargeAt u a g) :
    ChargeAt u a (fun i => (s i).bin.lift (f i) (g i)) :=
  (p.then0 h.inl).add (q.then0 h.inr)

lemma desc {f : ∀ i, X i ⟶ W i} {g : ∀ i, Y i ⟶ W i}
    (p : ChargeAt u a f) (q : ChargeAt u a g) :
    ChargeAt u a (fun i => (s i).bin.desc (f i) (g i)) :=
  (h.fst.start0 p).add (h.snd.start0 q)

variable {X' Y' Z' : I → RCat T r} {t : ∀ i, SumFrame (X' i) (Y' i) (Z' i)}

lemma mat {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Y i ⟶ X' i}
    {l : ∀ i, X i ⟶ Y' i} {r' : ∀ i, Y i ⟶ Y' i}
    (k : EasyFrameAt u t) (pf : ChargeAt u a f) (pg : ChargeAt u a g)
    (pl : ChargeAt u a l) (pr : ChargeAt u a r') :
    ChargeAt u a (fun i => (s i).bin.mat (t i).bin (f i) (g i) (l i) (r' i)) :=
  k.lift (h.desc pf pg) (h.desc pl pr)

lemma map {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Y i ⟶ Y' i}
    (k : EasyFrameAt u t) (p : ChargeAt u a f) (q : ChargeAt u a g) :
    ChargeAt u a (fun i => (s i).bin.map (t i).bin (f i) (g i)) :=
  h.mat k p (.zero h.right k.left) (.zero h.left k.right) q

end EasyFrameAt

lemma ChargeAt.cast (h : EasyAt u X) (e : ∀ i, X i = Y i) :
    ChargeAt u 0 (fun i => eqToHom (e i)) := by
  obtain rfl : X = Y := funext e
  exact .id h

namespace EasySlots

variable {A B D : Slots (RCat T r)} {a : ℝ}
variable (h : EasySlots A)
include h

lemma lane : Easy A.lane := h.sum.right
lemma term : Easy A.term := h.sum.pt

lemma fst : ChargedLo 0 (fun i => (A.sum i).fst) := h.sum.fst
lemma snd : ChargedLo 0 (fun i => (A.sum i).snd) := h.sum.snd
lemma inl : ChargedLo 0 (fun i => (A.sum i).inl) := h.sum.inl
lemma inr : ChargedLo 0 (fun i => (A.sum i).inr) := h.sum.inr

lemma tap (b : Rest) : ChargedLo 0 (A.tap b) := by
  cases b
  · exact h.fst
  · exact h.snd

lemma feed (b : Rest) : ChargedLo 0 (A.feed b) := by
  cases b
  · exact h.inl
  · exact h.inr

variable [T.integral.RankComplete]

open P3.Paired

lemma echo : ChargedLo 0 (echo A.sum) :=
  (ChargeAt.cast h.lane _).then0 (h.inl.plus 1)

lemma πecho : ChargedLo 0 (πecho A.sum) :=
  (h.fst.plus 1).then0 (ChargeAt.cast ((h.fst.plus 1).target) _)

lemma d0 : ChargedLo 0 A.d0 :=
  (h.snd.then0 h.echo).congr fun i => (A.d0_eq i).symm

omit h in
lemma bin_dia {E : Type*} [Category E] [Preadditive E] (L M : Slots E)
    (f : ∀ i, L.lane i ⟶ M.lane i) (i) :
    (L.sum i).fixed.bin.map (M.sum i).fixed.bin (f _) (f _) = L.dia M f i := rfl

lemma dia (k : EasySlots B) {f : ∀ i, A.lane i ⟶ B.lane i} (hf : ChargedLo a f) :
    ChargedLo a (A.dia B f) :=
  (h.sum.map k.sum (hf.minus 1) hf).congr fun i => (bin_dia A B f i)

lemma seat (k : EasySlots B) (m : EasySlots D) (L : Layers A B D)
    (p : EasyFrame L.lane) : EasyFrame L.seat where
  fst := m.dia h p.fst
  snd := m.dia k p.snd
  inl := h.dia m p.inl
  inr := k.dia m p.inr

lemma of_feed {W : ℤ → RCat T r} {f : ∀ i, A.term i ⟶ W i}
    (p : ∀ b, ChargedLo a (fun i => A.feed b i ≫ f i)) :
    ChargedLo a f :=
  (h.sum.desc (p .echo) (p .new)).congr fun i => A.input_feed i (f i)

end EasySlots

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
