module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Trip.Stretch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dichro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}

namespace Trip
variable (t : Trip b I)

theorem deliver (h : Permit M b B) : t.Good M B :=
  t.good h fun _ l => t.carries_of_hue l (fun _ _ hue => stretched _ hue l)

private lemma mate (h : Permit M b B) :
    (M.station b B).Works t.gate t.fee (fun i => (t.op i).mate) := by
  have u : M.Valid b B (fun i => (t.src i).dual) :=
    h.accept (.ins (.minus t.A) _ t.ld)
  have v : M.Valid b B (fun i => (t.tgt i).dual) :=
    h.accept (.ins (.minus t.A) _ t.lc)
  exact (t.deliver h).mate u v
    ((M.station b B).coev_ins (.plus t.A) t.y _ t.ld (h.src t) u)
    ((M.station b B).ev_ins (.plus t.A) t.x _ t.lc (h.tgt t) v)

end Trip


theorem delivery (M : Model R) [M.Full] (b : Budget α) (B : α → AxBlock ℝ I) :
    (M.station b B).Transport := by
  constructor
  intro a x y c d e w P he hf hp hc hd
  change M.Valid b B _ at hc hd
  have h : Permit M b B := ⟨hc.light_ins,hc.allows⟩
  let k : Track b I := ⟨x,y,he.1,e,he.2⟩
  rcases a with ⟨A,_|_⟩
  · let t : Trip b I := ⟨k,A,c,d,hc.lin_ins,hd.lin_ins,hf,w,P,hp⟩
    exact t.deliver h
  · let t : Trip b I := ⟨k.flip,A,d,c,hd.lin_ins,hc.lin_ins,hf,!w,P,fun i => (hp i).transpose⟩
    have j := t.mate h
    have fee : t.fee = (Dial.ord b I).plain (Twist.unary (if w then x else y) P) := by
      cases w <;> rfl
    rw [fee] at j
    exact Station.Works.rev_iff.mp j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
