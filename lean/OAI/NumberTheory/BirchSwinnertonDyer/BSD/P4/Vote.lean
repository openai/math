module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES

/-!
# Voting in a sensor

For pointwise slot calculations. Two kinds of arrow:

* Step, vertical (change slot by multiplication, restriction or tail);
* Vote, horizontal (a heard operation with enough width difference).

They make commuting squares. No regularity/concentration needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {ps qs rs : List (Cut (STw p I))}
variable {x y z x' y' : STw p I} {a b c : Wrd I} {f : WOp a b} {g : WOp b c}

theorem Sense.shared (ks : List (WKey I))
    (h : ∀ k ∈ ks, S.Listens ps k) (h' : ∀ k ∈ ks, S.Listens qs k) :
    ∃ rs, S.Restr rs ps ∧ S.Restr rs qs ∧ ∀ k ∈ ks, S.Listens rs k := by
  induction ks with
  | nil => exact ⟨[],by simp⟩
  | cons k ks ih =>
    simp only [List.forall_mem_cons] at h h' ⊢
    obtain ⟨s,hs⟩ := h.1
    obtain ⟨t,ht⟩ := h'.1
    obtain ⟨rs,hp,hq,hk⟩ := ih h.2 h'.2
    refine ⟨(k.withPin (max s t)).scuts p ++ rs, ?_, ?_, ?_, ?_⟩
    · exact S.restr_append.mpr ⟨(S.restr_withPin (le_max_left ..)).trans hs,hp⟩
    · exact S.restr_append.mpr ⟨(S.restr_withPin (le_max_right ..)).trans ht,hq⟩
    · exact ⟨_, S.restr (List.subset_append_left ..)⟩
    · exact fun k hk' => (hk k hk').res (S.restr (List.subset_append_right ..))

@[reassoc]
theorem WOp.Heard.step_eval (hp : f.Heard S ps) (hq : f.Heard S qs)
    (h : QSlot.Step (S.X a) x ps x' qs) (k : QSlot.Step (S.X b) y ps y' qs)
    (hxy hxy') :
    h.hom ≫ (f.eval S qs).app x' y' hxy' =
      (f.eval S ps).app x y hxy ≫ k.hom := by
  obtain ⟨rs,rp,rq,hl⟩ := Sense.shared _ hp.listens hq.listens
  have hr : f.Heard S rs := ⟨hp.ready,hl⟩
  rw [← hr.descend rq, ← hr.descend rp]
  exact h.hom_descend k ..

namespace Sense

structure Vote (S : Sense R p I) (ps : List (Cut (STw p I))) (x y : STw p I)
    (f : WOp a b) : Prop where
  heard : f.Heard S ps
  cost : x + STw.ofTT p f.cost ≤ y

namespace Vote

def hom (h : S.Vote ps x y f) : (S.slot a ps).obj x ⟶ (S.slot b ps).obj y :=
  (f.eval S ps).app x y h.cost

@[reassoc]
theorem step (hp : S.Vote ps x y f) (hq : S.Vote qs x' y' f)
    (h : QSlot.Step (S.X a) x ps x' qs) (k : QSlot.Step (S.X b) y ps y' qs) :
    h.hom ≫ hq.hom = hp.hom ≫ k.hom :=
  hp.heard.step_eval hq.heard h k ..

theorem comp (h : S.Vote ps x y f) (k : S.Vote ps y z g) :
    S.Vote ps x z (f.comp g) :=
  ⟨h.heard.comp k.heard, by
    rw [WOp.cost_comp,map_add,← add_assoc]
    exact (add_le_add_left h.cost _).trans k.cost⟩


theorem id (h : x ≤ y) : S.Vote ps x y (.id a) :=
  ⟨by simp, by simpa⟩

theorem res (h : S.Vote ps x y f) (k : S.Restr ps qs) : S.Vote qs x y f :=
  ⟨h.heard.res k,h.cost⟩

theorem le (h : S.Vote ps x y (.id a)) : x ≤ y := by simpa using h.cost

theorem hom_id (h : S.Vote ps x y (.id a)) :
    h.hom = (QSlot.Step.inc (ps:=ps) h.le (F:=S.X a)).hom := by
  rw [QSlot.Step.hom_eq_map]
  rfl

@[reassoc (attr := simp)]
theorem hom_comp (h : S.Vote ps x y f) (k : S.Vote ps y z g) :
    h.hom ≫ k.hom = (h.comp k).hom := by
  unfold hom
  rw [WOp.eval_comp,Sat.relax_app,Sat.comp_app _ _ h.cost k.cost]

end Vote
end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
