module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt

/-!
# Coherence of integral operations with transactions

Test the desired comparison on vectors at every sonde. By the
matrix tests through growth or stacking, two operations are compatible
if their matrices on a common zone match (also after further regular
restriction), with fee inequality.

Use also when fees match (then deduce equality using `Pt.eq_of_le`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
open scoped Kronecker

variable {R : Realization} [R.World]
variable {α β I J K : Type}
variable [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α} {b : Budget β}
variable {A : α → AxBlock ℝ I} {B : β → AxBlock ℝ J}
variable {T U V : Type}
variable [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D : Dial a I T} {S : Station R A D} {ps : List (Cut T)}


section

variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)} {d : T}

/-- Zone covering the slot and fitting every key. -/
structure Sonde.Zoned (s : Sonde R a A) (D : Dial a I T) (ps : List (Cut T))
    (f : ∀ i, WOp (x i) (y i)) (z : WZone I) : Prop where
  wf : z.WFAt s.p
  restr : s.sense.Restr (z.scuts s.p) (s.cuts D ps)
  fits : ∀ k ∈ (f s.i).keys, z.Fits k

lemma Sonde.zoned_gate (s : Sonde R a A) (D : Dial a I T)
    {k : Gate a I} (hk : k.WF) (hf : (f s.i).Single (k.key s.i)) :
    s.Zoned D (k.cuts D) f (k.key s.i).zone where
  wf := by
    rw [WKey.wfAt_zone]
    cases k with
    | glob | arch => simp
    | edge => simpa using hk.key s.i
  restr := by rw [WKey.scuts_zone, Sonde.cuts_gate]; simp
  fits := hf.fits (WZone.fits_zone _)

namespace Station

lemma Works.zoned {k : Gate a I} (hf : S.Works k d f) (s : Sonde R a A) :
    s.Zoned D (k.cuts D) f (k.key s.i).zone :=
  s.zoned_gate D hf.wf (hf.single s.i)

lemma Has.test_cost (hf : S.Has ps d f) (s : Sonde R a A) :
    STw.ofTT s.p (f s.i).cost ≤ (s.tw D).lin d :=
  Txn.fee_iff.mp (s.fee (hf.cost s.i))

lemma Has.test_pt (hf : S.Has ps d f) (s : Sonde R a A) (v : Pt (S.slot x ps)) :
    (hf.tgt.test s).pt ((S.eval ps d f).pt v) =
      (((f s.i).eval s.sense (s.cuts D ps)).relax (hf.test_cost s)).pt
        ((hf.src.test s).pt v) :=
  Pt.eq_of_common ((hf.rel s).pt v) (Sat.pt_relax ..) ((s.tw D).add v.deg d)

end Station

end


omit [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V] in
private lemma lin_square
    {N : Type} [AddCommGroup N] [PartialOrder N] [IsOrderedAddMonoid N]
    {f : TMap T U} {g : TMap V N} {s : TMap T V} {t : TMap U N}
    (h : ∀ x, t (f x) = g (s x)) {d e} (le : f.lin d ≤ e) :
    g.lin (s.lin d) ≤ t.lin e := by
  have eq : f.trans t = s.trans g := TMap.ext h
  rw [← TMap.trans_lin, ← eq, TMap.trans_lin]
  exact t.lin.monotone' le


namespace Station
section Grow

variable {E : Dial b J U} {H : Station R B E} {qs : List (Cut U)}
variable {x y : α → Wrd I} {d : T} {d' : U}

variable (r : β → α) (e : I ↪ J) (h : ∀ i, (A (r i)).Sub e (B i))
variable {L : Obj (House R a A) ⥤ Obj (House R b B)} [Vec.Push L] {τ : TMap T U}

def Slot.Grows (sx : S.Slot ps x) (bx : H.Slot qs (fun i => (x (r i)).reaxis e))
    (X : Txn L τ (S.slot x ps) (H.slot (fun i => (x (r i)).reaxis e) qs)) : Prop :=
  ∀ t : Sonde R b B,
    let s : Sonde R a A := t.atIndex (r t.i)
    let G := s.sense.grow e ((h t.i).map phy) (x (r t.i))
    ∃ dx : G.Descends (s.cuts D ps) (t.cuts E qs), sx.scan.Push bx.scan X s t (G.qslot dx)

variable {r e h}
variable {X : Txn L τ (S.slot x ps) (H.slot (fun i => (x (r i)).reaxis e) qs)}
    {Y : Txn L τ (S.slot y ps) (H.slot (fun i => (y (r i)).reaxis e) qs)}
variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp ((x (r i)).reaxis e) ((y (r i)).reaxis e)}

-- Growth coherence
lemma Has.pt_grow_le (hf : S.Has ps d f) (hg : H.Has qs d' g)
    (px : hf.src.Grows r e h hg.src X) (py : hf.tgt.Grows r e h hg.tgt Y)
    (zones : ∀ t : Sonde R b B, ∃ z, (t.atIndex (r t.i) : Sonde R a A).Zoned D ps f z ∧
      t.Zoned E qs g (z.reaxis e) ∧
      ∀ l, (z.reaxis e).Labels l →
        (g t.i).testMat t.p t.n l = (f (r t.i)).testMat t.p t.n (l ∘ e))
    (le : τ.lin d ≤ d') (v : Pt (S.slot x ps)) :
    Y.pt ((S.eval ps d f).pt v) ≤ (H.eval qs d' g).pt (X.pt v) := by
  refine hg.tgt.scan.le_pt ((τ.add v.deg d).le.trans (add_le_add_right le _)) ?_
  intro t
  obtain ⟨dx,hx⟩ := px t
  obtain ⟨dy,hy⟩ := py t
  obtain ⟨z,hz,hz',hm⟩ := zones t
  rw [hy.pt, hg.test_pt, hx.pt, hf.test_pt]
  exact (t.atIndex (r t.i) : Sonde R a A).sense.pt_eval_grow_le e _
    (hf.src.regSense _) dx dy hz.wf hz.restr hz'.restr
    (hf.admits _).ready (hg.admits _).ready hz.fits hz'.fits hm _ _
    (lin_square hx.degree le) _

end Grow

section Stack

variable {M : α → AxBlock ℝ J} {N : α → AxBlock ℝ K}
variable {E : Dial a J U} {F : Dial a K V} {H : Station R M E} {G : Station R N F}
variable {qs : List (Cut U)} {ms : List (Cut V)}

variable (e : I ↪ K) (j : J ↪ K) (h : ∀ i, (A i).Sub e (N i)) (k : ∀ i, (M i).Sub j (N i))
    (hd : ∀ i, Disjoint (A i).s (M i).s)
variable {μ : BiAdd (Obj (House R a A)) (Obj (House R a M)) (Obj (House R a N))}
    [Vec.Prod μ] {τ : TMap₂ T U V}

abbrev stackWord (x : α → Wrd I) (y : α → Wrd J) : α → Wrd K :=
  fun i => (x i).reaxis e * (y i).reaxis j

def Slot.Stacks {x : α → Wrd I} {y : α → Wrd J}
    (sx : S.Slot ps x) (hy : H.Slot qs y) (gz : G.Slot ms (stackWord e j x y))
    (X : Stack μ τ (S.slot x ps) (H.slot y qs) (G.slot (stackWord e j x y) ms)) : Prop :=
  ∀ t : Sonde R a N,
    let s : Sonde R a A := t.atIndex t.i
    let s' : Sonde R a M := t.atIndex t.i
    let P := s.sense.stack e j ((h t.i).map phy) ((k t.i).map phy)
      (AxBlock.disjoint_map phy (hd t.i)) (x t.i) (y t.i)
    ∃ dx : P.Descends (s.cuts D ps) (s'.cuts E qs) (t.cuts F ms),
      sx.scan.Stacks hy.scan gz.scan X s s' t (P.qslot dx)

variable {e j h k hd} {d' : V}


lemma Has.pt_stack_left_le {x y : α → Wrd I} {w : α → Wrd J} {d : T}
    {X : Stack μ τ (S.slot x ps) (H.slot w qs) (G.slot (stackWord e j x w) ms)}
    {Y : Stack μ τ (S.slot y ps) (H.slot w qs) (G.slot (stackWord e j y w) ms)}
    {f : ∀ i, WOp (x i) (y i)}
    {g : ∀ i, WOp (stackWord e j x w i) (stackWord e j y w i)}
    (hf : S.Has ps d f) (hw : H.Slot qs w) (hg : G.Has ms d' g)
    (px : hf.src.Stacks e j h k hd hw hg.src X)
    (py : hf.tgt.Stacks e j h k hd hw hg.tgt Y)
    (zones : ∀ t : Sonde R a N, ∃ z, (t.atIndex t.i : Sonde R a A).Zoned D ps f z ∧
      t.Zoned F ms g (z.reaxis e) ∧
      ∀ l, (z.reaxis e).Labels l →
        (g t.i).testMat t.p t.n l = (f t.i).testMat t.p t.n (l ∘ e) ⊗ₖ 1)
    (le : τ.lin₁ d ≤ d') (v : Pt (S.slot x ps)) (u : Pt (H.slot w qs)) :
    Y.pt ((S.eval ps d f).pt v) u ≤ (G.eval ms d' g).pt (X.pt v u) := by
  refine hg.tgt.scan.le_pt ((τ.add₁ v.deg d u.deg).le.trans (add_le_add_right le _)) ?_
  intro t
  obtain ⟨dx,hx⟩ := px t
  obtain ⟨dy,hy⟩ := py t
  obtain ⟨z,hz,hz',hm⟩ := zones t
  rw [hy.pt, hg.test_pt, hx.pt, hf.test_pt]
  let s := (t.atIndex t.i : Sonde R a A)
  let s' := (t.atIndex t.i : Sonde R a M)
  exact s.sense.pt_eval_stack_left_le e j _ _ _
    (hf.src.regSense _) (hw.regSense _) dx dy hz.wf hz.restr hz'.restr
    (hf.admits _).ready (hg.admits _).ready hz.fits hz'.fits hm _ _
    (lin_square (f := τ.right 0)
      (g := (LegTwist.joinMap s.sense.ref e j).right (s'.tw E 0))
      (fun d => hx.degree d 0) le) _ _

lemma Has.pt_stack_right_le {x y : α → Wrd J} {w : α → Wrd I} {d : U}
    {X : Stack μ τ (S.slot w ps) (H.slot x qs) (G.slot (stackWord e j w x) ms)}
    {Y : Stack μ τ (S.slot w ps) (H.slot y qs) (G.slot (stackWord e j w y) ms)}
    {f : ∀ i, WOp (x i) (y i)}
    {g : ∀ i, WOp (stackWord e j w x i) (stackWord e j w y i)}
    (hf : H.Has qs d f) (hw : S.Slot ps w) (hg : G.Has ms d' g)
    (px : hw.Stacks e j h k hd hf.src hg.src X)
    (py : hw.Stacks e j h k hd hf.tgt hg.tgt Y)
    (zones : ∀ t : Sonde R a N, ∃ z, (t.atIndex t.i : Sonde R a M).Zoned E qs f z ∧
      t.Zoned F ms g (z.reaxis j) ∧
      ∀ l, (z.reaxis j).Labels l →
        (g t.i).testMat t.p t.n l =
          (1 : Matrix _ _ (ZMod (t.p.val ^ t.n))) ⊗ₖ (f t.i).testMat t.p t.n (l ∘ j))
    (le : τ.lin₂ d ≤ d') (v : Pt (H.slot x qs)) (u : Pt (S.slot w ps)) :
    Y.pt u ((H.eval qs d f).pt v) ≤ (G.eval ms d' g).pt (X.pt u v) := by
  refine hg.tgt.scan.le_pt ((τ.add₂ u.deg v.deg d).le.trans (add_le_add_right le _)) ?_
  intro t
  obtain ⟨dx,hx⟩ := px t
  obtain ⟨dy,hy⟩ := py t
  obtain ⟨z,hz,hz',hm⟩ := zones t
  rw [hy.pt, hg.test_pt, hx.pt, hf.test_pt]
  let s := (t.atIndex t.i : Sonde R a A)
  exact s.sense.pt_eval_stack_right_le e j _ _ _
    (hf.src.regSense _) (hw.regSense _) dx dy hz.wf hz.restr hz'.restr
    (hf.admits _).ready (hg.admits _).ready hz.fits hz'.fits hm _ _
    (lin_square (f := τ.left 0)
      (g := (LegTwist.joinMap s.sense.ref e j).left (s.tw D 0))
      (hx.degree 0) le) _ _

end Stack
end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
