module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Toe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Glimmer

/-!
# Harnessing addresses for a year comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable {δ : ℝ} {t : Tour c u}


abbrev Echo.pack {X Y} (k : Echo u X Y) : Pack a o g := ⟨X,Y,k.cover⟩

abbrev Echo.receive [CertLaw] {X : a.br.Spool} {Y : o.br.Spool}
    (p : Palm u.helm X.1 Y.1) : Echo u X Y :=
  ⟨p,_,(u.flight.exists_cert p rfl rfl).choose_spec⟩

namespace Tour

set_option backward.isDefEq.respectTransparency.types false in
inductive Harness (t : Tour c u) :
    c.D.Addressing a → c.D.Addressing o → Type where
  | base (yr) (hp) : Harness t ⟨⟨none,yr⟩,hp⟩ ⟨⟨none,t.jy.echo yr⟩,hp⟩
  | extra (yr xl) {X Y} (k : Echo u X Y) (hp) :
      Harness t ⟨⟨some ⟨xl,X⟩,yr⟩,hp⟩ ⟨⟨some ⟨t.jx.echo xl,Y⟩,t.jy.echo yr⟩,hp⟩

variable [Fuel]

omit [GeneralizedBooleanAlgebra M] in
lemma harnessable (t : Tour c u) (v : c.D.Addressing a) :
    ∃ w, Nonempty (t.Harness v w) := by
  rcases v with ⟨⟨_|⟨x,X⟩,y⟩,p⟩
  · exact ⟨_,⟨.base ..⟩⟩
  obtain ⟨_,k⟩ := Echo.exists_right u X
  exact ⟨_,⟨.extra y x k.some p⟩⟩

abbrev rear (v : c.D.Addressing a) : Bill.Cell a y.F := ⟨v.1.main,tUnit _⟩

namespace Harness

@[instance_reducible]
def load : ∀ {v w}, t.Harness v w → Echo u v.1.V w.1.V
  | _,_,.base .. => .unit _
  | _,_,.extra _ _ k _ => k

@[instance_reducible]
def pair (W : u.Awake (x.F ∪ y.F) (joint r)) :
    ∀ {v w}, t.Harness v w → PairCell W v.cell w.cell
  | _,_,.base .. => .pair _ (.unit _)
  | _,_,.extra _ _ k _ => .pair _ k

@[instance_reducible]
def hitch :
    ∀ {v w}, t.Harness v w → PairCell t.wy.top (rear v) (rear w)
  | _,_,.base ..
  | _,_,.extra .. => .pair _ (.unit _)

@[instance_reducible]
def haul : ∀ {v w}, t.Harness v w → ∀ {i j}, PairCell t.wx.low i j →
    PairCell t.wx.top (v.1.toe i) (w.1.toe j)
  | _,_,.base ..,_,_,.pair _ k => .pair _ k
  | _,_,.extra _ _ l _,_,_,.pair _ k => .pair _ (k.mul l)

end Harness

namespace Good

variable [Db.Law] (h : t.Good δ) {v w} (k : t.Harness v w)

abbrev weight :
    Echo u (h.left.static v) (h.right.static w) :=
  Echo.receive (k.hitch.listen t.ay.antenna (c.yline c.y₀))

abbrev mark : Marker a o g x.F y.F :=
  ⟨v.1.left.map (·.y),v.1.main,k.load.pack,(h.weight k).pack⟩

lemma narrow_mark : ‖(h.mark k).displacement‖ < δ := by
  have g := h.narrow v
  cases k <;> exact g

abbrev legS := (h.mark k).S t.ax.antenna t.wx t.k t.wy
abbrev legT := (h.mark k).T t.wx t.k

abbrev cap := (h.mark k).little t.wx

lemma cap_left : (h.cap k).a = v.1.send := by cases k <;> rfl
lemma cap_right : (h.cap k).o = w.1.send := by cases k <;> rfl

lemma T_left : (h.legT k).a = h.left.designT v :=
  congrArg (fun f => (h.left.fast v).comp (DGCat.Obj.comp f t.left.deflate)) (h.cap_left k)

lemma T_right : (h.legT k).o = h.right.designT w :=
  congrArg (fun f => (h.right.fast w).comp (DGCat.Obj.comp f t.right.deflate)) (h.cap_right k)

abbrev tow := (h.mark k).L t.wy
abbrev torch := (h.mark k).G t.ax.antenna t.wx t.k

lemma tow_left : (h.tow k).a = v.1.carry := by cases k <;> rfl
lemma tow_right : (h.tow k).o = w.1.carry := by cases k <;> rfl

lemma torch_left : (h.torch k).a = t.left.lantern v.1 := by cases k <;> rfl
lemma torch_right : (h.torch k).o = t.right.lantern w.1 := by cases k <;> rfl

lemma S_left : (h.legS k).a = t.left.designS v.1 := by
  rw [Camp.designS,← h.tow_left k,← h.torch_left k]
  simp only [legS, Marker.S, Hall.Leg.comp, Hall.Leg.raise, tow, torch]
  rfl
lemma S_right : (h.legS k).o = t.right.designS w.1 := by
  rw [Camp.designS,← h.tow_right k,← h.torch_right k]
  simp only [legS, Marker.S, Hall.Leg.comp, Hall.Leg.raise, tow, torch]
  rfl

end Good
end Tour
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
