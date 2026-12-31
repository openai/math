module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.Shines.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Marked exits of motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable [HaveCanSpec] [EvalRank] [WithLine] [Rack.NatTransferWorks.{0,0}] [HighAPI]

namespace Flow

variable [LMS.RevalueAPI.{0}] {B : Base} [Full B.R] {p : Nat.Primes}
  {s : Spindle B.R} {T : PlaceTower} {d : Flow B s}
  {n : Marking B} {w : ℝ} {F : GField} {e : (B.prime p).Eval} {ι : F →+* Cp p} {r : Request F}

theorem Good.exit_shines (hd : d.Good T) (hs : s.Valid B.pal Set.univ 1)
    (hn : n.CanopyAt p) (hle : d.marking T ≤ n)
    (ok : Allowed B T w (p := p) e ι r) {Z f} (ex : s.Exit w r Z f) (a) :
    ((d.stream w p ι r).push Z f).Shines n e ι r ((s.target w p r).push Z f) a := by
  obtain ⟨b,hw⟩ := exists_widen ok.fits ok.uniform a
  have F := hd.fulfills hs ok
  have g : (d.stream w p ι r).Shines n e ι r (s.target w p r) b :=
    ⟨F.pos, F.good, F.meets _, fun _ _ hu _ hc =>
      hle p e _ _ _ (d.visible ok _ b hu hc)⟩
  have ker := hs.kernel_level (p := p) ex (Set.mem_univ _) ok.fits.width_pos.le
  exact g.project (hs.exit_pos ex (Set.mem_univ _) ok.fits) f hn hw
    (F.good.push fun k h i _ => ker k h i)
    (fun k h _ _ i _ => Sp.push_of_le _ _ _ _ _ ex.epic (ker k h i))

end Flow

theorem quotientsAPI : Flow.QuotientsAPI where
  quotLaw := by
    intro _ B _ s T d p hs hd h
    constructor
    · intro m hm
      obtain ⟨n,le,hn⟩ := Marking.exists_canopyAt (d.marking T ⊔ m)
      refine (hn p hm).joint.mono ?_
      intro e S U Z y hy
      change y ∈ _ ∪ _ at hy
      rcases hy with hq|hm'
      · cases hq with
        | play hU ok ex _ hc =>
          exact (hd.exit_shines hs (hn p hm) (le_sup_left.trans le) ok ex _).visible hU hc
      · exact le p e S U Z (Or.inr hm')
    · intro _ _ _ _ _ ok _ _ ex
      obtain ⟨n,le,hn⟩ := Marking.exists_canopyAt (d.marking T)
      have g := hd.exit_shines hs (hn p h) le ok ex
      obtain ⟨a⟩ := (inferInstance : Nonempty Scope)
      exact ⟨(g a).pos,(g a).good,fun a => (g a).meets⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
