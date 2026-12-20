module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Frame
public import OAI.NumberTheory.RankCircuits.Rich.Box
public import OAI.NumberTheory.RankCircuits.Rich.TupleMint
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Sums

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt

variable {A : Arena topS} [A.BoxStock]

theorem stocked_oven (V : A.Obj) : Oven V where
  token {I} _ f lf := by
    obtain ⟨b,hb,bd⟩ := bounded (by legal) lf
    obtain ⟨m⟩ := Arena.minted_box (fun _ : fixed Unit => V) (fun _ => b) (by legal) (by legal)
      (fun _ => hb)
    let k := m.get (std ())
    obtain ⟨_,⟨w,rfl⟩,w_ok⟩ := m.lift (fun _ : I => std ()) (fun i => ⟨f i,bd i⟩)
      (by is_internal) (by rich)
    obtain ⟨_,⟨j,rfl⟩,j_ok⟩ := m.lift (fun _ : m.T ×ᵢ m.T => std ())
      (fun p => ⟨_,(k (ifst p)).2.seg (k (isnd p)).2 (1/2)⟩)
      (by is_internal) (by unfold k; rich)
    refine ⟨m.T,fun x => (k x).1,★(fun x y => j (x,y)),w,?_,fun x y => ?_,
      fun i => congrArg Subtype.val (congrFun w_ok.symm i)⟩
    · have : Richly k := m.rich _ _ (by is_internal) (by is_internal)
      rich
    rw [show (★(fun x y => j (x,y)) : m.T ⟶ᵢ m.T ⟶ᵢ m.T) x y = j (ipair x y) by standardize; rfl]
    simpa using congrArg Subtype.val (congrFun j_ok.symm (ipair x y))

namespace Stove

omit [A.BoxStock] in
@[local rich] private theorem bill_twoway {V : A.Obj} {I : Obj.{0}} [Compact I]
    {J : Obj.{3}} {x : J → Peg I → V.Pt} (h : Richly x) :
    TwoWay (fun j => bill (x j)) := by
  unfold bill wireBill pairBill
  rich

open Classical in
theorem stocked_forge (V : A.Obj) : Forge V where
  solve {I P} _ _ f lf := by
    let g (a : P) (p : Peg I) := f a (ifst p) (spot p).j
    have lg : Legal g := by unfold g; legal
    obtain ⟨b,pos,bd⟩ := bounded (x:=fun t : P ×ᵢ Peg I => g (ifst t) (isnd t))
      (by legal) (by legal)
    have bg (a p) : (g a p).box b := by simpa using bd (ipair a p)
    let table := {x : Peg I → {y : V.Pt // y.box b} // Legal x}
    let showAt (a) (x : table) p := if hot p then (x.1 p).1 else g a p
    obtain ⟨x,lx,m⟩ := ((Arena.minted_box (fun _ : P => V) (fun _ => b)
        (by legal) (by legal) (fun _ => pos)).tuples (fun _ => Peg I) (by legal)
        (by rich)).stocked.min
      (fun a x => bill (showAt a x)) (by unfold showAt; rich)
    have l : Legal (fun a => showAt a (x a)) := by unfold showAt; legal
    refine ⟨_,l,fun a => ⟨⟨?_,fun p h => ?_⟩,fun {y} hy => ?_⟩⟩
    · legal
    · exact ite_eq_right h
    · rw [add_zero]
      have ly := hy.legal
      let z : table := ⟨fun p => ⟨_,(y p).clip_box pos⟩,by legal⟩
      refine le_trans (m _ z) ?_
      have e : showAt a z = fun p => (y p).clip b := by
        funext p
        unfold showAt; split
        · rfl
        next h =>
          rw [hy.fixed p h]
          exact (bg a p).clip.symm
      rw [e]
      exact bill_mono ly (by legal) (fun _ _ => d_clip ..)
