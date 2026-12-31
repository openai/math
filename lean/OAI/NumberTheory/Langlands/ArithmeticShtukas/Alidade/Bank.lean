module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Glint

/-!
# Reading invariant under rotation and across a wall
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

private theorem below {A B : Forecourt Q.scope} {c c' : Face}
    {a : A.Stage c} {b : B.Stage c'} {J : g.setup.Jog} {μ ν}
    (h : a.book.FromBelow b.book (calls A B J) (c.extendTo c') 1 μ ν) :
    a.FundsBelow b J μ ν :=
  Forecourt.Stage.FundsBelow.of h (by
    rintro _ _ ⟨s,t,k,rfl,rfl⟩
    exact ⟨s,t,k,rfl,rfl⟩)

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)] [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}

variable {p : AbsPlan g K} {x y : Palette g.clock mainU} {i j : R.Pad mainU}
    {X Y : Col → g.clock.Color} {l u : Fold g.d.Leg}
variable {b : s.Tables} {border : Legend.Patch Q.scope}
    {r : Q.RHitch R} {f : Q.film.Fountain D} {m : Multiplier} {n : ℕ}
    {a : Ticket Q.scope → Q.film.Tariff D}


namespace Glint
open _root_.CategoryTheory

variable (h : Glint b border r f a m n) (turns : States Q.scope roots)
    {v : Vista g K}
include h

theorem turn (w : Aim d l l X (v.cut d l) R n x i)
    (w' : Aim d u u X (v.cut d u) R n x i) (rot : l.Rotate u) (M) :
    beam b r f turns v l m X x.shape i M =
      beam b r f turns v u m X x.shape i M := by
  have ⟨k, t, q⟩ : ∃ k t, Quarter l u k t :=
    let ⟨_,_,a,b,c,d⟩ := rot
    ⟨_,_,a,b,c,d⟩
  refine salary_rotate turns v.r h.subscribe q (h.eligible w) (h.eligible w') (fun _ _ => rfl)
    (h.trusted w M) (h.trusted w' M) (below ?_)
  rw [Face.extendTo_self]
  exact h.dawn.round w'.aims w.aims (.inr (.rotate v d l u rot)) rfl
    (h.face w') (h.face w) (q.runs Q.scope (fun _ _ => rfl) n) M

theorem through {z : Palette g.clock mainU} {k : R.Pad mainU}
    (w : Aim d l l X (v.cut d l) R n x i)
    (w' : Aim d u u X (v.cut d u) R n y j)
    (left : Aim d l u X (v.wall d l u) R n x i)
    (right : Aim d l u X (v.wall d l u) R n y j)
    (mid : Aim d l u X (v.wall d l u) R n z k)
    (wall : l.Wall u) (le : x ≤ z) (le' : y ≤ z)
    {M N} (e : Nonempty ((R.absInc D (v.wall d l u) x z i k).h.obj M ≅
                      (R.absInc D (v.wall d l u) y z j k).h.obj N)) :
    beam b r f turns v l m X x.shape i M =
      beam b r f turns v u m X y.shape j N := by
  refine salary_wall turns v.r h.subscribe h.ready wall (h.eligible w) (h.eligible w')
    (h.eligible mid) le.1 le'.1 (fun _ _ => rfl) (fun _ _ => rfl)
    (h.trusted w M) (h.trusted w' N)
    (h.dawn.calm _ mid.aims (h.verge mid) ((R.absInc D (v.wall d l u) y z j k).h.obj N))
    (below ?_) (below ?_)
  · exact h.dawn.beyond w.aims left.aims mid.aims (.inr (.left v d l u wall)) rfl
      (h.face w) (h.verge left) (h.verge mid)
      ((h.eligible left).restricts h.ready le.1 (fun _ _ => rfl))
      (Eligible.cross wall false (h.eligible w) (fun _ _ => rfl) n) le e
  · exact h.dawn.beyond w'.aims right.aims mid.aims (.inr (.right v d l u wall)) rfl
      (h.face w') (h.verge right) (h.verge mid)
      ((h.eligible right).restricts h.ready le'.1 (fun _ _ => rfl))
      (Eligible.cross wall true (h.eligible w') (fun _ _ => rfl) n) le' ⟨Iso.refl _⟩

end Glint

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
