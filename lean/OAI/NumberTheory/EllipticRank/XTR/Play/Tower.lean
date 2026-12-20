module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Move
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Lift
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Slice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
namespace Deck
variable {L : ℝˢ} {c : Cable E (peak G) D (peak H) L}
variable {d : Deck E} {e : Deck D}

private def ident (G : Scale) : Curve G := ⟨fun t => t,fun _ _ e => e,fun _ e => e,by legal⟩

omit [Deep G] in
private theorem bend_ident (X : E.Ray) : X.bend (ident G) = X := by
  pilot E; intro w; stage (X w) (X w); intros; rfl

/-- Recover squared distances from energies on wired sums. -/
theorem Wed.expense_sums (w : d.Wed c e)
    (h : ∀ t u, ∃ U, c.Wire (d.tok t + d.tok u) U) :
    d.Expense e L := by
  apply w.expense
  intro t u
  obtain ⟨U,x⟩ := h t (twin u)
  obtain ⟨U',x'⟩ := h (twin t) u
  have z : c.Twin d.bay _ _ U U' := ⟨(d.duo t).add (d.duo u).symm,x,x'⟩
  have cost := z.energy (f:=ident G) (g:=ident H) rfl (fun _ h => h)
  rw [bend_ident,bend_ident] at cost
  have val := ((w.duo t).add (w.duo u).symm z (.refl _)).symm.energy x.dst.mild
  xrtrop only [cost,c.budget,val,(d.duo u).beam.d2 (d.duo t).beam.fst,
    (e.duo u).beam.d2 (e.duo t).beam.fst,(d.duo t).fst.mild,(d.duo u).fst.mild]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {O : C.Obj} {P : Recipient B} {I : NSA.Obj.{0}}

/-- Cable into actual via `Carries`. -/
private theorem vertical [Testable I] [Nonempty I]
    (v : Carries O P) (st : Stack O V) (big : ¬ledgerD.Tiny V.dim.val)
    (fi : Fits I) (f : Fits Ω)
    (X : I → (room Ω pos).Ray) (l : Legal X) (box : ∀ i, (X i).ZBox maxRad) :
    ∃ (W : B.Obj) (ok : W.Sub → Prop) (wt : 0 < W.dim)
      (m : Ladder V (peak G) W (peak H) (Q 0)) (Y : I → (room Ω wt).Ray),
      P W ok ∧ Legal Y ∧ (∀ i, (Y i).ZBox maxRad) ∧
      (∀ i w t, ok ((Y i w).cut t)) ∧
      ∀ i, (m.cable Ω pos wt).Wire (X i) (Y i) := by
  obtain ⟨W,ok,Z,p,wt,lz,b,safe,trans⟩ := v _ st big _ (fi.prod f).cloud
    maxRad (by xtrop +cash) (by xtrop +cash)
    (fun t => X (ifst t) (isnd t)) (by legal) (fun t => box ..)
  have : Nonempty (I ×ᵢ Ω) := ⟨ipair (Classical.ofNonempty) (Classical.ofNonempty)⟩
  obtain ⟨m,step⟩ := Ladder.of_transfer (p:=peak G) (q:=peak H)
    (by rtrop) (by rtrop) (by trop) (trans polish (by trop) (by trop))
  let Y (i : I) : (room Ω wt).Ray := ⟨fun w => Z (ipair i w), by legal⟩
  have c (i) : (Y i).ZBox maxRad := fun _ => b _
  refine ⟨W,ok,wt,m,Y,p,by unfold Y; legal,c,fun _ _ _ => safe ..,fun i =>
    ⟨(box i).whole (by xtrop +cash) (by xrtrop +cash),
      (c i).whole (by xtrop +cash) (by xrtrop +cash),?_⟩⟩
  intro t w
  have := step (ipair i w) t
  rw [show ifst (ipair i w) = i by simp,show isnd (ipair i w) = w by simp] at this
  exact this

/-- Move vertically, also lifting pair sums; mirrors since Ladder wires
pull back under sample permutations. -/
theorem carry (v : Carries O P) (st : Stack O V) (big : ¬ledgerD.Tiny V.dim.val)
    (f : Fits Ω) {d : Deck (room Ω pos)} (box : d.Box pathRad) (p : d.Plays) :
    ∃ (W : B.Obj) (ok : W.Sub → Prop) (wt : 0 < W.dim) (e : Deck (room Ω wt)),
      P W ok ∧ e.Box maxRad ∧ e.Plays ∧ e.Safe (fun _ => ok) ∧
      d.Expense e (Q 0) ∧ ∀ g, d.Mirror e g g := by
  classical
  let X (i : Bit ×ᵢ Tok ×ᵢ Tok) : (room Ω pos).Ray :=
    if ifst i = plus then d.tok (ifst (isnd i))
    else d.tok (ifst (isnd i)) + d.tok (isnd (isnd i))
  have xb (i) : (X i).ZBox maxRad := by
    unfold X; split
    · exact (box _).mono (by xtrop +cash)
    · exact ((box _).add (box _)).mono (by xtrop +cash)
  have : Nonempty (Bit ×ᵢ Tok ×ᵢ Tok) := by
    let t := ipair (readName ∅) plus
    exact ⟨ipair plus (ipair t t)⟩
  obtain ⟨W,ok,wt,m,Y,recip,l,b,safe,step⟩ := vertical v st big
    (fits_bit.prod (fits_tok.prod fits_tok)) f X (by unfold X; legal) xb
  have wire t : (m.cable Ω pos wt).Wire (d.tok t) (Y (ipair plus (ipair t t))) := by
    simpa [X] using step (ipair plus (ipair t t))
  obtain ⟨e,eq,w⟩ := send (Y:=fun t => Y (ipair plus (ipair t t))) (by legal) wire
  refine ⟨W,ok,wt,e,recip,?_,w.plays p,?_,w.expense_sums ?_,?_⟩
  · intro t; rw [eq]; exact b _
  · intro t z i; rw [eq]; exact safe ..
  · intro t u
    exact ⟨Y (ipair minus (ipair t u)),by simpa [X] using step (ipair minus (ipair t u))⟩
  · intro g t u h
    exact ((w.duo u).eq (m.pull (w t) g) h.symm).symm

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
