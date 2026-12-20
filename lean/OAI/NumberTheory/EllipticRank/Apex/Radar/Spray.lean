module
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Receiver
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Surface

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

def val (z : ZMod 2) : Cp two := z.val

lemma unit_val (z) : ‖val z‖ ≤ 1 := by
  rcases show z.val = 0 ∨ z.val = 1 by fin_cases z <;> decide with h|h <;> rw [val,h] <;> simp

namespace Cabin

def pin (P : Cabin C α) (i) := val ∘ P.wire i

lemma unit (P : Cabin C α) (i) (k) : ‖P.pin i k‖ ≤ 1 := unit_val _

lemma sound {M : Model.{1} S (Cp two)} (x : M.Symbol α) (P : Cabin C α) (i) :
    High 0 (x.val (P.pin i)) :=
  .value x fun k => by simpa [High] using P.unit i k

lemma Shield.pin {P : Cabin C α} {d : ℝ} {c : Config S K α}
    (h : P.Shield d c) (i) : c.Holds (S.core 0) (P.pin i) :=
  (h.held (.inl i)).comp val

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}
variable {M : Model.{1} S (Cp two)} {x : M.Symbol α}
variable {c : Config S K α} {ts : Multiset (ATest S (Cp two) α)}

local notation "F" => frame a
local notation "e" => M.act.e (frame a)
local notation "L" => Real.log 2

/-- Halo confinement modulo log 2, by successively cutting along faces. -/
lemma Shield.clear (h : P.Shield d c) (hd : 0 < d) (acc : Accepts R c ts x) (ok : Valid c ts)
    (q : C.Port) :
    let y := x.val (val ∘ P.send q)
    High L (y - e (halo (C.color q) d) y) := by
  intro y
  let z (f) : (F).M := dual ι (dab (C.color q) d f)
  let U (s : Finset (Face ι)) : Set (F).M := {t | ∀ f ∈ s, ⟪z f,t⟫ < L}
  have lp : 0 < L := by positivity
  have aux (s) (sub : s ⊆ (C.color q).faces) : IsCell (U s) ∧ High L (y - e (U s) y) := by
    induction s using Finset.cons_induction with
    | empty =>
      rw [show U ∅ = univ by simp [U],M.act.univ,sub_self]
      exact ⟨.univ,.zero⟩
    | cons f s nf ih =>
      obtain ⟨u,i⟩ := ih fun k hk => sub (Finset.mem_cons.mpr (.inr hk))
      rw [show U (.cons f s nf) = U s ∩ half (z f) L by ext; simp [U,and_comm]]
      by_cases zero : z f = 0
      · rw [show half (z f) L = univ by ext; simp [zero,lp],inter_univ]
        exact ⟨u,i⟩
      have cut : IsCut (U s) (z f) L := ⟨u,zero,fun _ => lp.ne'⟩
      refine ⟨cut.left,?_⟩
      rw [← M.act.cut F cut,← sub_sub] at i
      refine i.redo (acc.wall ok (fun _ => unit_val _) ((h.held q).comp val) (z f)
        ((h.dry q f (sub (Finset.mem_cons_self ..))).comp val)
        cut.flip.left (fun t ht => ?_))
      exact (neg_lt_neg_iff.mp ((inner_neg_left ..).symm.trans_lt ht.2)).le
  rw [show halo (C.color q) d = U (C.color q).faces by
    ext t; change _ ↔ ∀ f ∈ _, ⟪dual ι _,t⟫ < L; simp only [halo_iff _ hd,dual_inner]]
  exact (aux _ (Finset.Subset.refl _)).2

lemma Shield.focal (h : P.Shield d c) (hd : 0 < d) (acc : Accepts R c ts x) (ok : Valid c ts)
    (i) :
    High L (x.val (P.pin i) - e (halo (A.color i) d) (x.val (P.pin i))) :=
  h.clear hd acc ok (.inl i)

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
