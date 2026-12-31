module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Stripe.LiftDeck
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Panel

/-!
# A sector Rig; seat comparison
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

/-- Size and torsion conditions used for radial broadness. -/
structure Room (O : Octave K F.v) (J : Finset ℕ) : Prop extends F.Row J where
  spare : ∃ i : F.Axis, i.val ∉ J
  big : 6 ≤ Fintype.card F.Axis
  tors : Injective (fun x : F.Y => O.p • x)

namespace Room

variable {F} {O : Octave K F.v} {J} (R : F.Room O J)

def mark (i : ℕ) : F.Axis := if h : F.OpenAxis i then F.toAx h else R.spare.choose

theorem val (hi : i ∈ J) : (R.mark i).val = i := by
  rw [mark,dite_eq_left (show F.OpenAxis i from ⟨R.sub hi,R.ne hi⟩)]

theorem inj : Set.InjOn R.mark J := by
  intro i hi j hj e
  rw [←R.val hi,←R.val hj,e]

theorem extra : ∃ k, ∀ i ∈ J, R.mark i ≠ k :=
  R.spare.imp fun _ h _ hi e => h (by rw [←e,R.val hi]; exact hi)

end Room
end Oven

namespace Oven.Stripe
open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {s s' : F.Axis → ℝ} {t t' : F.Axis → WithTop ℝ}
  {i j k l : F.Axis} {a b r u : ℝ}
  {J A : Finset ℕ}

def edge (i : F.Axis) := F.b i / S.mass i

section
omit [F.Oiled]

theorem edge_pos (i : F.Axis) : 0 < S.edge i := div_pos (F.pos _) (mass_pos _)

def foot (_S : Stripe O) (A : Finset ℕ) (a : ℝ) (i : F.Axis) :=
  if i.val ∈ A then -a else 0

def roof (A : Finset ℕ) (i : F.Axis) : WithTop ℝ :=
  if i.val ∈ A then ⊤ else S.edge i

theorem tall (hi : i.val ∈ A) : S.roof A i = ⊤ := ite_eq_left hi

theorem standing (A a) : Live (S.foot A a) (S.roof A) := by
  intro i
  by_cases h : i.val ∈ A
  · rw [S.tall h]; exact WithTop.coe_lt_top _
  · simp [foot,roof,h,S.edge_pos]

theorem raised (p : F.Row A) : F.active (S.roof A) = F.plus A := by
  apply F.active_eq (mem_insert_self ..) p.perm
  intro i
  simp [roof,(F.openAx i).2]

theorem floor_twist (p : F.Row A) (a) :
    S.twist (S.foot A a) (S.roof A) = S.lift A a := calc
  _ = ∑ i : F.Axis, if i.val ∈ A then S.post i a else 0 := by
    apply sum_congr rfl
    intro i _
    have : S.edge i * S.mass i = F.b i := div_mul_cancel₀ _ (mass_pos _).ne'
    by_cases h : i.val ∈ A <;> simp [foot,roof,h,rib,tab,this]
  _ = _ := by
    rw [←sum_filter]
    refine sum_bij (fun i _ => i.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun _ hi => ?_) (fun _ _ => rfl)
    exact ⟨F.toAx ⟨p.sub hi,p.ne hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
end

theorem perch_block (p : F.Row A) (a) :
    S.perch A a = S.block (S.foot A a) (S.roof A) := by
  rw [block,S.raised p,S.floor_twist p]

theorem perch_rope (p : F.Row A) (hi : i.val ∈ A) (hj : j.val ∈ A) (ij : i ≠ j) :
    S.perch A a ⊓ S.rope i j r = S.net (F.plus A) (S.lift A a) i j r := by
  rw [S.perch_block p,←S.raised p,←S.floor_twist p]
  exact le_antisymm (fun _ h => S.localize (S.standing A a) (S.tall hi) (S.tall hj) ij h.1 h.2)
    (le_inf (S.knot_le (S.standing A a) (S.tall hi) (S.tall hj) ij) (S.rope_gen ij))

namespace Vision
variable {S} {X : Type} [AddCommGroup X] [Module F.target.R X] [Loc F.target X]
  (V : S.Vision X) {x : X} (R : F.Room O J) (p : A ⊆ J)

def board : Board V.ray J where
  mark := R.mark
  inj := R.inj
  spare := R.extra
  b := S.edge
  pos := S.edge_pos
  broad := V.broad R.big R.tors

include p

theorem axes : i ∈ (V.board R).axes A ↔ i.val ∈ A := by
  rw [Board.mem_axes]
  constructor
  · rintro ⟨_,hi,rfl⟩
    exact (R.val (p hi)).symm ▸ hi
  · exact fun hi => ⟨_,hi,Subtype.ext (R.val (p hi))⟩

theorem border_seat (h : 0 ≤ a) :
    border (S.foot A a) (S.roof A) = quad (fun _ => -a) ∩ (V.board R).seat A := by
  ext y
  change (∀ i, _) ↔ (∀ i, _) ∧ (∀ i, _)
  rw [←forall_and]
  refine forall_congr' fun i => ?_
  simp only [foot,roof,V.axes R p,mem_base]
  change _ ↔ -a ≤ y i ∧ (_ → _ ∧ y i < S.edge i)
  by_cases t : i.val ∈ A
  · simp [t]
  · simp only [t,ite_false,WithTop.coe_lt_coe,not_false_eq_true,true_implies]
    exact (and_iff_right_of_imp (fun g => le_trans (neg_nonpos.mpr h) g.1)).symm

theorem perch_seat (h : 0 ≤ a) :
    V.film.On x (quad (fun _ => -a) ∩ (V.board R).seat A) ↔ V.incl x ∈ S.perch A a := by
  rw [←V.border_seat R p h,S.perch_block (R.mono p)]
  exact V.frame_live (S.standing A a)

theorem covers (m) :
    x ∈ (V.board R).form m A ↔ ∃ a, m.ok a ∧ V.incl x ∈ S.perch A a := by
  cases m with
  | disk =>
    simp only [Mode.ok,exists_eq_left]
    rw [←V.perch_seat R p le_rfl,neg_zero]
    exact V.film.mem_part
  | laurent =>
    rw [Board.form,Board.row,Screen.mem_part]
    constructor
    · intro hx
      obtain ⟨s,g⟩ := V.cover x
      have : ∀ᶠ a in atTop, ∀ i, -(s i) ≤ a := eventually_all.mpr fun _ => eventually_ge_atTop _
      obtain ⟨a,y,h⟩ := (this.and (eventually_ge_atTop 0)).exists
      exact ⟨a,h,(V.perch_seat R p h).mp ((g.mono
        (fun _ z i => (neg_le.mp (y i)).trans (z i))).inter hx)⟩
    · rintro ⟨_,h,v⟩
      exact ((V.perch_seat R p h).mpr v).right

theorem shape (m) :
    S.all.part (F.folio m A) = ((V.board R).form m A).map V.incl := by
  ext x
  rw [S.perch_folio (R.mono p)]
  constructor
  · rintro ⟨a,h,v⟩
    have : x ∈ V.incl.range :=
      V.image.ge (S.whole_sub _ _ ((S.perch_block (R.mono p) a).le v))
    obtain ⟨y,rfl⟩ := this
    exact ⟨_,(V.covers R p m).mpr ⟨a,h,v⟩,rfl⟩
  · rintro ⟨_,y,rfl⟩
    exact (V.covers R p m).mp y

omit p

def rig : F.Rig J where
  ι := F.Axis
  X := X
  D := V.ray
  B := V.board R
  incl := V.incl
  inj := V.inj
  photo := S.all.op

end Vision

structure Exhibit (R : F.Room O J) where
  rig : F.Rig J
  photo : rig.photo = S.all.op
  shape {A : _} : A ⊆ J → ∀ m, S.all.part (F.folio m A) = (rig.B.form m A).map rig.incl
  links (i j : ℕ) (r : ℝ) : (rig.D.K (rig.B.mark i) (rig.B.mark j) r).map rig.incl =
    S.rope (R.mark i) (R.mark j) r

theorem Vision.exhibit {S : Stripe O} {X : Type} [AddCommGroup X] [Module F.target.R X] [Loc F.target X]
    (V : S.Vision X) (R : F.Room O J) : Nonempty (S.Exhibit R) :=
  ⟨V.rig R,rfl,V.shape R,fun _ _ _ => V.map_on S.rope_sub⟩

theorem exhibit (R : F.Room O J) : Nonempty (S.Exhibit R) :=
  letI := S.native.loc
  S.native.vision.elim fun V => V.exhibit R

opaque display (R : F.Room O J) : S.Exhibit R := Classical.choice (S.exhibit R)

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
