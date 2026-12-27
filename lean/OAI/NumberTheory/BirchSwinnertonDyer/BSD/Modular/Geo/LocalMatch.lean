module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Absolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage.Angles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin

/-!
# Realization of fixed symbols at a prescribed local level; ES
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

variable {p q : Nat.Primes} {t : Packet p} {m : ℕ}

namespace Matches

variable {s : Stage q} {x : H t}

lemma pullI {y : Kummer m s.G} (h : Matches x y) : Matches x (s.pull y) :=
  h.pull s.IG

lemma W {y : Kummer m s.I} (h : Matches x y) : Matches (weyl q • x) (s.W y) :=
  h.deck _ s.normal_w

lemma Tr {y : Kummer m s.I} (h : Matches x y) : Matches (trK q x) (s.Tr y) := by
  rw [trK_eq_sum]
  exact h.transfer s.row

lemma actF {y : Kummer m s.F} (h : Matches x y) (g) :
    Matches (hereF q g • x) (s.actF g y) := h.deck _ (s.normal_hereF g)

lemma Tr_W {y : Kummer m s.G} (h : Matches x y) :
    Matches (Auto.hecke q x) (s.Tr (s.W (s.pull y))) := by
  have hx : FixedAt q ⊤ x := by simpa using h.fixed.here q
  simpa only [hx.trK_weyl_eq] using h.pullI.W.Tr

end Matches

variable {x : H t}

private lemma stage_update {L : LocalLevel q} (hx : FixedAt q L x) :
    ∃ s : Stage q, Fixed (s.G.update q L) x := by
  obtain ⟨K,h⟩ := x.smooth
  obtain ⟨s,hs⟩ := Stage.cofinal (Level.update_self K q ⊤)
  have e := Level.update_mono hs (le_refl L)
  rw [Level.update_update] at e
  exact ⟨s,(h.update hx).mono e⟩

private lemma match_fixed {U : Level} (hU : Marked U) (hx : Fixed U x) :
    ∃ (m : ℕ) (y : Kummer m U), Power p m ∧ Matches x y := by
  obtain ⟨n,hn⟩ := x.primary
  obtain ⟨y,h⟩ := exists_match (.pow p n) hU hx hn
  exact ⟨_,y,.pow ..,h⟩

lemma matchG (hx : FixedAt q ⊤ x) :
    ∃ (s : Stage q) (m : ℕ) (y : Kummer m s.G), Power p m ∧ Matches x y := by
  obtain ⟨s,h⟩ := stage_update hx
  have e : s.G.update q ⊤ = s.G :=
    Level.ext fun r => by rcases eq_or_ne r q with rfl|ne <;> simp [*]
  rw [e] at h
  exact ⟨_,match_fixed s.markedG h⟩

lemma matchI (hx : FixedAt q (iw q) x) :
    ∃ (s : Stage q) (m : ℕ) (y : Kummer m s.I), Power p m ∧ Matches x y := by
  obtain ⟨s,h⟩ := stage_update hx
  exact ⟨s,match_fixed s.markedI h⟩

lemma matchF (hx : FixedAt q (LocalLevel.ball q 1) x) :
    ∃ (s : Stage q) (m : ℕ) (y : Kummer m s.F), Power p m ∧ Matches x y := by
  obtain ⟨s,h⟩ := stage_update hx
  rw [← s.F_update] at h
  exact ⟨s,match_fixed s.markedF h⟩

namespace Absolute

variable (good : ∀ s : Stage q, Bad.Good q (E.j s.G))
variable (hne : q ≠ p) (hx : FixedAt q ⊤ x)

include good hne hx

theorem unram {i : Gq q} (hi : i ∈ Iq q) : action t (loc q i) x = x := by
  obtain ⟨s,m,y,hm,h⟩ := matchG hx
  have hi' := s.angles.unram (good s) (hm.primeTo hne) (h.clean hm s.markedG) hi
  rw [← autRat_atGal]
  exact ((matchesAction hm s.markedG h _).iff_eq h hm).mpr hi'

theorem es :
    action t (Frob q) x + q.val • action t ((Frob q)⁻¹) x = hecke q x := by
  obtain ⟨s,m,y,hm,h⟩ := matchG hx
  have hF := matchesAction hm s.markedG h (atGal q (Fq q))
  have hI := matchesAction hm s.markedG h (atGal q ((Fq q)⁻¹))
  rw [autRat_atGal] at hF
  rw [autRat_atGal,map_inv] at hI
  refine ((hF.add (hI.nsmul q.val)).iff_eq h.Tr_W hm).mpr ?_
  exact (s.angles.es (good s) (hm.primeTo hne) (h.clean hm s.markedG)
    (h.centered hm) (h.Tr_W.clean hm s.markedG)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Absolute
