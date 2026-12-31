module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Budget

/-!
# Exhibit from displayed stalls
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall Peak
open _root_.CategoryTheory DG Wedge

set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {G : Graph}
  {V : Venue (orthant σ)}

abbrev snapBadge (V : Venue (orthant σ)) (x : G.Rep V.C.Obj)
    (z : σ → ℂ) (pay : V.C.Obj → ℂ) : Badge G where
  toPicture := snap V x
  price := V.P.price z
  pay := pay

variable {b : Budget Q}

lemma Booth.Shown.seen (g : b.Good) {X : Booth Q} (u : X.Valid b.n)
    {A : Ac.{0}} {v : Sight A} {p y} (s : X.Shown G p v y) :
    (p b.s).Seen b.z b.k v (snapBadge X.bare y b.z (X.fee b.s)) := by
  cases s with
  | here t h => exact g.seen u h

variable [OfficeLaw] [BookLaw]

lemma Stall.Certified.value (g : b.Good) {X : Stall Q V} (u : X.Certified b.n)
    {H : Graph} {x : G.Rep V.C.Obj} {y : H.Rep X.bare.C.Obj} {a a'}
    (d : (snap X.bare y).Sends (snap V x) X.discount a' a)
    (s) :
    (snapBadge V x b.z (X.wage b.s)).value a s =
      (snapBadge X.bare y b.z (X.fee b.s)).value a' s := by
  rw [Badge.value_sends (X:=snapBadge X.bare y b.z (X.fee b.s))
    (Y:=snapBadge V x b.z (X.wage b.s)) (g.wage u) d
    (shows u.passport u.toValid.bench u.wide g.spot) (u.collect g.eligible), one_smul]

variable [StripeLaw] [RoofLaw] [MarkerLaw]

lemma Display.TrueAt.exhibit
    {I : Type*} [Nonempty I] {V : I → Venue (orthant σ)} {x : ∀ i, G.Rep (V i).C.Obj}
    {D : Display Q V} (g : b.Good) (h : D.TrueAt x b.n) :
    Exhibit b.k D.v (fun i => snapBadge (V i) (x i) b.z ((D.suite i).wage b.s)) := by
  obtain ⟨H,p,y,d,e⟩ := h.advert
  have w := Pattern.exhibit (fun i => (d i).seen g (h.certified i).toValid)
  apply w.via _ one_pos
  intro a
  obtain ⟨a',f⟩ := e a
  refine ⟨a',fun i s => ?_⟩
  rw [one_smul]
  exact ((h.certified i).value g (f i) s).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
