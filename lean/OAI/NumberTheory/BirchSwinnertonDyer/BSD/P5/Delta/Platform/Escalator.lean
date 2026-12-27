module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Refrain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived

/-!
# Cutoff changes and coefficient endomorphisms

Dispatches on any platform; at a cutoff increase put also a
rational inverse. The inverse is by page (redundant pin) descent
as in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Refrain.lean`, here to an arbitrary scene.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting} {X : Scene s} {P : Platform s} {i j c d : ℝ}


namespace Platform

abbrev paint (P : Platform s) (i j c d : ℝ) (a : s.J) : WOp (P.ink i c) (P.ink j d) :=
  (WAtom.coeff _ _ a.matrix).op

abbrev dye (P : Platform s) (i j c d : ℝ) := P.paint i j c d (𝟙 _)

private abbrev nib (s : Setting) (c) := Wrd.ins (.plus s.Y) () c


private abbrev point (P : Platform s) (i : ℝ) : P.W.Pose := ⟨P.a i,[],by simp⟩

private lemma esc (h : P.Has X.face) (m : i ∈ X.face)
    (a : s.J) (v : Wrd.Unary (nib s c) (nib s d) a.matrix) :
    P.Dispatch X (P.paint i i c d a) 0 0 := by
  refine ⟨h,m,?_,P.quoted_zero,by simp [rate]⟩
  have f : P.W.station.Has [] 0 (fun _ => P.paint i i c d a) :=
    ((P.point i).beam_works v).has
  exact f.res ((X.safe h).solid _) ((X.safe h).solid _) (P.W.station.restr (by simp))

lemma write (h : P.Has X.face) (m : i ∈ X.face) (c) (a : s.J) :
    P.Dispatch X (P.paint i i c c a) 0 0 :=
  esc h m a (Wrd.Unary.primary a c)

lemma climb (h : P.Has X.face) (m : i ∈ X.face) (l : c ≤ d) :
    P.Dispatch X (P.dye i i c d) 0 0 :=
  esc h m _ (Wrd.Unary.cutoff l)


section

open QSlot CatCenter

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Preadditive C] [Limits.HasCokernels C]
  {F G : T ⥤ C} {ps qs : List (Cut T)}
  (x : QSlot.Restr F ps qs) (y : QSlot.Restr G ps qs)

private lemma side_n (n : ℕ) :
    side x x ((n : CatCenter _).app (QSlot F ps)) = (n : CatCenter _).app _ := by
  rw [app_natCast,app_natCast,← side_id x]
  exact map_nsmul (AddMonoidHom.mk' (side x x) (side_add x x)) _ _

include x y in
private lemma side_inv {n : ℕ} (f : F ⟶ G)
    (h : Invertible n (map ps f)) : Invertible n (map qs f) := by
  obtain ⟨g,l,r⟩ := h
  rw [← side_map x y f]
  exact ⟨side y x g,by rw [← side_comp,l,side_n],by rw [← side_comp,r,side_n]⟩

end


private lemma slot_inv (h : P.Has X.face) (m : i ∈ X.face) (l : c ≤ d) :
    ∃ n : ℕ, 0 < n ∧ CatCenter.Invertible n
      (P.W.station.eval0 (P.cuts X) (fun _ => P.dye i i c d)) := by
  have k : P.Restr [P.pin i X.depth] (P.cuts X) :=
    Station.restr_singleton.mpr ((X.safe h).kills _ m)
  have x := (X.safe h).solid (P.ink i c)
  have y := (X.safe h).solid (P.ink i d)
  have w : P.W.station.Has [] 0 (fun _ => P.dye i i c d) :=
    ((P.point i).beam_works (show Wrd.Unary (nib s c) (nib s d) 1 from .cutoff l)).has
  rw [← w.evalX0_qslot x y]
  exact ⟨_,pow_pos s.p.prop.pos _,side_inv (x.restr k) (y.restr k) _
    ((P.point i).page_cut (P.num X.depth) s.p (a := .plus s.Y) l P.i)⟩


private lemma atsec {I T C : Type*} [Finite I] [Preorder T] [AddCommGroup T]
    [IsOrderedAddMonoid T] [Category* C] [Abelian C] {x y : Sh I T C}
    (f : Sat x y 0) {n : ℕ} (h : CatCenter.Invertible n f.nat) (a) :
    CatCenter.Invertible n (f.Γ.app a a (add_zero _).le) :=
  (h.map (CatCenter.pairs_natCast (sectionsFunctor I T C) _)).map
    (CatCenter.pairs_natCast ((evaluation T C).obj a) _)

variable (h : P.Has X.face) (l : c ≤ d)
  (A : Blank X (.lead i c)) (B : Blank X (.lead i d))

private lemma brought (m : i ∈ X.face) :
    ∃ n : ℕ, 0 < n ∧ CatCenter.Invertible n (climb h m l).bring := by
  obtain ⟨n,p,v⟩ := slot_inv h m l
  rw [(climb h m l).bring_of_paid (add_zero _).le]
  exact ⟨_,p,atsec _ v P.d⟩

abbrev climbed : A.raw ⟶ B.raw :=
  (climb h A.mem l).mail A B


theorem climbed_back :
    ∃ f, s.cash.map (climbed h l A B) ≫ f = 𝟙 _ ∧ f ≫ s.cash.map (climbed h l A B) = 𝟙 _
      ∧ (P.Confined X.face → s.QOver X.face f) := by
  obtain ⟨n,p,g,L,R⟩ := brought h l A.mem
  let k := (win (B.medal h)).peer (win (A.medal h)) g
  have L' : climbed h l A B ≫ k = n • 𝟙 _ := by
    unfold k climbed Dispatch.mail
    rw [← Viewer.peer_comp,L,CatCenter.app_natCast,Viewer.peer_nsmul]
    exact congrArg (n • ·) (Viewer.peer_id _)
  have R' : k ≫ climbed h l A B = n • 𝟙 _ := by
    unfold k climbed Dispatch.mail
    rw [← Viewer.peer_comp,R,CatCenter.app_natCast,Viewer.peer_nsmul]
    exact congrArg (n • ·) (Viewer.peer_id _)
  have np : (n : ℚ) ≠ 0 := (Nat.cast_pos.mpr p).ne'
  refine ⟨(n : ℚ)⁻¹ • s.cash.map k, ?_, ?_, ?_⟩
  · rw [Linear.comp_smul, ← Functor.map_comp,L',Functor.map_nsmul,s.cash.map_id,
      ← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ np]
  · rw [Linear.smul_comp, ← Functor.map_comp,R',Functor.map_nsmul,s.cash.map_id,
      ← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ np]
  · intro e i j
    have ok : s.Over X.face k := peer_over e _ _ _
    exact (s.R.aqSupport _).smul_mem (ok.q i j) (n : ℚ)⁻¹

end Platform
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
