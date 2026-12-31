module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Manifest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Keel

/-!
# Sensor test for an axis

The evaluations (meter readings) detect `StrongSeq` and provide
receipt checking at positive corners. This does not require a coherent
action on all sensor tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Limits DG Carousel DG.Brand DG.seq LatticeModifications.Cache
open DGCat.Obj (comp_assoc)

variable {Y Z : DGCat.{0}} {I M : Type} [Stable Y] [Stable Z]

/-- A tester family detecting strong sequences. -/
structure Beacon (P : Price Y.triCat) (Q : Price Z.triCat) (m : I → Enh Y Z) : Prop where
  bounded : ∀ t, P.MapBounded Q (m t).h
  detects (X : Diag seq Y) : (∀ t, Q.StrongSeq ((m t).comp X)) → P.StrongSeq X
  zero (x : Y.Obj) : (∀ t, IsZero ((m t).ob x)) → IsZero x

/-- Testing a claim against the meter. -/
def Clears (m : I → Enh Y Z) (l : Row M Y.Obj) : Prop :=
  ∀ {r : Row M Y.Obj} {u}, Fits u r.src l.src →
    (∀ t, PaySrc (r.map (m t).h) (l.map (m t).h) (push (m t) u)) →
    PaySrc r l u

variable {P : Price Y.triCat} {Q : Price Z.triCat} {m : I → Enh Y Z}

lemma Beacon.isNull (b : Beacon P Q m)
    (c : P.DirectComplete) (d : Q.DirectComplete)
    {X : Diag seq Y} (h : P.FiniteProfile X)
    (n : ∀ t, IsNull ((m t).comp X)) : IsNull X := by
  obtain ⟨V,u,e⟩ := h.exists_conv c
  exact (e.isColim c).zero_iff.mp (b.zero _ fun t =>
    ((e.comp (b.bounded t)).isColim d).zero_iff.mpr (n t))

variable {R J : DGCat.{0}} [Stable J] {U : Price J.triCat}
    {s : Keel R J M} {a : Enh R J} {q : R.Obj} {k : Row M J.Obj}
    {f : Enh R Y} {l : Row M Y.Obj} {u : Brand Y.Obj}

namespace Beacon

variable (b : Beacon P Q m)
    (c : P.DirectComplete) (d : Q.DirectComplete) (ej : U.DirectComplete)
    (sail : s.Sails a q k U)

include b c d in
lemma verify {K : DGCat.{0}} {S : Diag seq R → Prop} {j : Enh R K}
    (check : ∀ t, ∃ g, Nonempty ((m t).comp f ≅ g) ∧ ReadyRaw Q S j g ∧
      ∀ W, S W → Q.StrongSeq (g.comp W)) :
    ReadyRaw P S j f := by
  have fin W (w : S W) : P.FiniteProfile (f.comp W) := by
    refine (b.detects _ fun t => ?_).finite
    obtain ⟨_,⟨e⟩,_,u⟩ := check t
    rw [← comp_assoc]
    exact (Price.stable_strongSeq d).via_iso ((W.pre Z).h.mapIso e.symm) (u W w)
  refine ⟨fin,fun W w n => b.isNull c d (fin W w) (fun t => ?_)⟩
  obtain ⟨_,⟨e⟩,u,_⟩ := check t
  rw [← comp_assoc]
  exact stable_isNull.via_iso ((W.pre Z).h.mapIso e.symm) (u.2 W w n)

include b c d ej sail in
lemma ready (matchAt : ∀ t : I, ∃ scan : Enh J Z, U.MapBounded Q scan.h ∧
      Nonempty ((m t).comp f ≅ scan.comp a)) :
    ReadyRaw P s.S s.j f :=
  b.verify c d fun t => by
    obtain ⟨_,x,e⟩ := matchAt t
    have h := (sail.plays.post x).ready sail.route.admits d
    rw [comp_assoc, sail.comp] at h
    exact ⟨_,e,h,fun W w => by rw [comp_assoc]; exact (sail.strong W w).comp ej x⟩

include b c d ej sail in
/-- To check an axis, for each meter independently compare readings with
a detector (`scan`) on the joint kernel. At the positive claim, under
the source-word prediction, check the mask receipt. -/
theorem axis (hu : Fits u (f.ob q) l.src) (clear : Clears m l)
    (matchAt : ∀ t : I, ∃ scan : Enh J Z, ∃ v, U.MapBounded Q scan.h ∧
      Fits v ((m t).comp f) (scan.comp a) ∧
      PaySrc (k.map scan.h) (l.map (m t).h)
        ((vertex q v)⁻¹ * push (m t) u)) :
    Axis P s.S s.j s.κ q f l u where
  ready := b.ready c d ej sail (fun t => by
    obtain ⟨scan,_,x,g,_⟩ := matchAt t
    exact ⟨_,x,⟨g.iso⟩⟩)
  paid {g} fill {w} e := by
    refine clear ?_ fun t => ?_
    · change Fits _ (g.ob s.κ.src) _
      rw [sail.src]
      exact (e.vertex q).trans hu
    obtain ⟨scan,v,x,z,p⟩ := matchAt t
    obtain ⟨r,h,y⟩ := sail.route.compare_any
      ((fill.post (b.bounded t)).realizes d) ((sail.plays.post x).realizes d)
      (u := post (m t) w * v)
      (by rw [comp_assoc, comp_assoc, sail.comp]; exact (e.post (m t)).trans z)
    have l := PaySrc.move s.κ h
    rw [row_h, row_h, sail.row, sail.src, ← vertex_pre, y, map_mul, vertex_post] at l
    have o := l.trans p
    rw [mul_assoc, mul_inv_cancel_left, ← map_mul] at o
    exact o

end Beacon
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
