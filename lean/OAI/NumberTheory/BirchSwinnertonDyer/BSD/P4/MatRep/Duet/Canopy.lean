module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chamber

/-!
# The pole bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace MatRep.Duet
open AInf

variable {u : Band p R} {c : Cut p} {d : X.Duet u}

lemma clears_poly (f : R →+* S) (w b : S)
    (h : ∀ n : ℕ, w * b^n ∈ f.range)
    (g : T →+* R) (P : Polynomial T) :
    w * P.eval₂ (f.comp g) b ∈ f.range := by
  simp only [Polynomial.eval₂, Polynomial.sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm]
  exact mul_mem (show _ ∈ f.range from ⟨_,rfl⟩) (h _)

lemma clear_gauge (f : R →+* S) (A : X.Desk) (s : X.Seed) (k : c.D →+* R) (z : S) (w : R)
    (h : X.IsCris ∨ ∀ n : ℕ, f w * (-z)^n ∈ f.range) :
    (f w • A.gauge s c (f.comp k) z).Descends f := by
  rcases h with cr | hz
  · rw [A.gauge_cris _ _ cr, Desk.gauge_zero]
    exact ⟨w • (A.pad s c).map k, by rw [map_scale, map_chain]⟩
  rw [Desk.gauge, ← Matrix.smul_mul, ← map_chain, RingHom.comp_assoc]
  exact .mul (.of_entry fun i j => clears_poly _ _ _ hz _ ((s.translation s).val i j)) (.of_map ..)

/-- A pole bound from the log, or no log needed. -/
def Anchor (d : X.Duet u) (w : R) : Prop :=
  X.IsCris ∨ ∃ c : Cut p, u.Access c ∧ d.shift.Pole w c

namespace Match

variable (s : d.Match) (a : u.Access c) (A : X.Desk) (o : Dir)

def tilt (z : u.H c) :=
  (s.seed .toX).tau (s.seed .toX) ((u.punct c).comp (a.dew .toX)) z

lemma tilt_panel (z) :
    (s.tilt a z).val * s.panel a A o =
      A.gauge (s.seed o) c (a.hp o) (d.log o c - z) := by
  have h := A.translate_gauge (s.seed o) (s.seed o) c (a.hp o) (d.log o c - z) z
  rw [sub_add_cancel] at h
  rw [tilt, ← s.tau s a o]
  exact h

def plain := ((A.pad (s.seed o) c).map (a.pull o))

lemma tilt_plain :
    (s.tilt a (d.log o c)).val * s.panel a A o =
      (s.plain a A o).map (u.punct c) := by
  rw [tilt_panel, sub_self, Desk.gauge_zero]
  rfl

lemma den_plain : Denom (s.plain a A o) (u.of c (u.den A o c)) := by
  have h := (A.den_pad (s.seed o) c).map (a.pull o)
  rw [Band.Access.pull_of] at h
  exact h

lemma tilt_opposite {w : R} (h : X.IsCris ∨ d.shift.Pole w c) :
    (u.hole c w • ((s.tilt a (d.log o c)).val * s.panel a A o.rev)).Descends (u.punct c) := by
  rw [tilt_panel]
  refine clear_gauge _ _ _ (a.pull _) _ (u.of c w) ?_
  refine h.imp_right fun hp n => ?_
  rw [neg_sub]
  cases o
  · simp only [log, Dir.dest_toX, Dir.rev_toX, Dir.dest_toY, zero_sub]
    rw [← mul_neg_one, mul_pow, ← mul_assoc]
    exact mul_mem (hp n) (pow_mem (neg_mem (one_mem _)) _)
  · simp only [log, Dir.dest_toY, Dir.rev_toY, Dir.dest_toX, sub_zero]
    exact hp n

end Match
namespace Scene

variable (e : d.Scene) (a : u.Access c) {w : R}

lemma pole_at (h : X.IsCris ∨ d.shift.Pole w c) :
    (u.hole c w • e.play a).Descends (u.punct c) := by
  obtain ⟨s⟩ := e.has
  apply (s.den_plain a e.dst e.o).regular_of_cop (u.cop_den _ _ _ e.hd)
  rw [Matrix.mul_smul, ← s.tilt_plain, Matrix.mul_assoc, play_eq]
  exact s.tilt_opposite _ _ _ h

lemma pole (h : d.Anchor w) :
    (u.hole c w • e.play a).Descends (u.punct c) := by
  rcases h with cr | ⟨k,b,h⟩
  · exact e.pole_at a (.inl cr)
  have hp := e.pole_at b (.inr h)
  rcases le_total k.a c.a with le | le
  · have eq : (u.hole c w • e.play a).map (u.resH le) =
        u.hole k w • e.play b := by rw [map_scale, Band.resH_hole, res_play]
    refine .of_entry fun i j => u.member_punct le _ ?_
    rw [← eq] at hp
    exact hp.entry i j
  · obtain ⟨M,eM⟩ := hp
    have eq : (u.punct c).comp (u.res le) = (u.resH le).comp (u.punct k) :=
      RingHom.ext (fun _ => (u.resH_punct le _).symm)
    exact ⟨M.map (u.res le), by rw [map_chain, eq, ← map_chain, eM, map_scale,
      Band.resH_hole, res_play]⟩

end Scene
end MatRep.Duet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
