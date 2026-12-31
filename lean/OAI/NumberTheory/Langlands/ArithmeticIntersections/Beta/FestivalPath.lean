module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Summit

/-! # Paths on the wings -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands

open Jensen Persistence Arith

variable [GenericKit.{0}] [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
  {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p} {D : Chamber a}
  {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
  [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]

open LForm in
lemma Speed.iced [LMS.CompletionTheory.{0}]
    {W : Wings D.box (FB.system N)} {A : Row (FB N)} {x : C p → ℝ → FB.system N A}
    {M o} (h : Speed a M o x) {ε} (hw : Width a ε (fun z => x z M)) (hr : ∀ v, D.r v < ε)
    (hm : MarkOn (FB.system N) D.box.trunk W.gens (fun z => x z M)) :
    W.Iced D.center_mem (fun i => A.asCell (x (D.location i) (D.height i))) :=
  ⟨_, cellMarkOn_of_signed (fun σ => ((h.mark hm).signed σ).asCell),
   (h.link D hr hw).map (φ := A.asCell) (by
    change UniformContinuous (fun x => A.asCell x)
    simp only [← place_baseCoord]
    exact (baseCoord A).lip_place.uniformContinuous)⟩

variable [HaveSun] {B : Base} [B.R.Full] {T : PlaceTower} {P : Portable B T}
  [Digit.API] [EvalRank] {e : (B.prime p).Eval} {s : Mixed.Spindle B.R}
  {q : Reel.Shelf p (BF N)} {G : Festival q} {r : RowFun B.R.B (FB N)}
  {f : e.system.Embedding ((FB.system N).pull r)}

lemma Leg.iced {A} (l : Leg P a A) (h : P.Correct)
    (g : G.OpenFor s P.marking e f)
    (hd : (Study.line (C p)).Domain D.box.trunk)
    {M} (tall : a.peak ≤ M) (fast : l.s.Fast) {ε} (hw : l.s.Still ε)
    (hr : ∀ v, D.r v < ε)
    {U : BLine (C p) → Set (BLine (C p))}
    (mU : ∀ v ∈ D.box.bd, v ∈ U v) (oU : ∀ v ∈ D.box.bd, IsOpen (U v)) :
    (G.wings mU oU).Iced D.center_mem (fun i =>
      (r.row A).asCell (f ((B.prime p).sections.rep
        (l.line (D.location i) (D.height i / M)) e))) := by
  obtain ⟨x,hs,w,iEq,y,mem,eq⟩ := l.trail h e hd tall fast hw
  simp only [iEq]
  let t : e.system A → FB.system N (r.row A) := fun z => f z
  have i : Isometry t := f.isometry A
  refine Speed.iced (A := r.row A) (hs.map t 1 (fun _ _ => by rw [i.dist_eq, one_mul]))
    (fun _ hz _ hu d => congrArg t (w _ hz _ hu d)) hr ?_
  apply (((G.wings mU oU).on.markOn (g.embed mem)).act (r.rowIso l.gate)).congr
    D.box.isOpen_trunk
  intro z hz
  exact (f.map_act l.gate _).symm.trans (congrArg t (eq z hz))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
