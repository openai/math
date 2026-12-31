module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Shadow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

/-!
# Shadow of a woven strip
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector Filter
open scoped Ac
variable {I J : Type}

section
variable {U : UFrame I} {M : Machine I} {p q r : Batch M.N}

lemma zigzag {f : MX M p q} {b : MX M q p}
    {g : MX M q r} {d : MX M r q}
    (hf : (f.seq b).Same U (.id _ _))
    (hg : (g.seq d).Same U (.id _ _)) :
    ((f.seq g).seq (d.seq b)).Same U (.id _ _) := by
  have m := (MX.Same.refl f).seq (hg.seq (.refl b))
  rw [MX.id_seq] at m
  rw [MX.assoc, ← MX.assoc g]
  exact m.trans hf

lemma zigzag_left {f : MX M p q} {b : MX M q p}
    (hf : (f.seq b).Same U (.id _ _)) :
    ((f.wr r).seq (b.wr r)).Same U (.id _ _) := by
  have m := hf.wr r
  rwa [MX.wr_seq, MX.wr_id] at m

lemma zigzag_right {f : MX M p q} {b : MX M q p}
    (hf : (f.seq b).Same U (.id _ _)) :
    ((f.wl r).seq (b.wl r)).Same U (.id _ _) := by
  have m := hf.wl r
  rwa [MX.wl_seq, MX.wl_id] at m
end

variable {K : Ac.{0}} [Tensor K]

lemma mul_grades (p q : Pkt K Grade) :
    grades (p.mul q) = Set.image2 (· + ·) (grades p) (grades q) := by
  ext g
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    exact ⟨⟨i,j⟩,rfl⟩

variable [Serre.Available.{0}] {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}

def woven (s : Shadow u p p') (t : Shadow u q q') : Shadow u (p.mul q) (p'.mul q') where
  core := s.core.mul t.core
  strip := s.strip.mul t.strip
  go := (s.go.wr q).seq (t.go.wl s.core)
  back := (t.back.wl s.core).seq (s.back.wr q)
  ev := (s.ev.and t.ev).mono fun i h => by
    change grades ((s.core i).mul (t.core i)) = grades ((p i).mul (q i))
    rw [mul_grades, mul_grades, h.1, h.2]
  fst := zigzag (zigzag_left s.fst) (zigzag_right t.fst)
  snd := zigzag (zigzag_right t.snd) (zigzag_left s.snd)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
