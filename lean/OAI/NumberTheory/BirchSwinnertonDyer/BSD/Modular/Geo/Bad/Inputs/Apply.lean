module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Inputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Targets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Singer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Pilot.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Tower.Noncusp

/-!
# Application at the chosen level

See [Results](../../Results.lean) for the detection and inertia theorems
on clean Kummer classes at each of the three levels.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open E TCard

namespace Inputs

variable {q : Nat.Primes} {s : Stage q} (d : Inputs s)

lemma belowG : d.tower.Below AllRows (pull s.FG) d.t :=
  ⟨d.coord, _, s.beneathFG, d.deck⟩

lemma belowI : d.tower.Below Upper (pull s.FI) (pull s.IG d.t) :=
  ⟨(pull_trans ..).trans d.coord,_,s.beneathFI,d.deck⟩

include d in
public theorem good : Good q (j s.G) := by
  refine Good.change d.goodG.gauss (good_of_disk d.goodG.projects ?_)
  rintro (_|x)
  · exact d.goodG.infinite
  · by_cases h : (atPrime q).δ x = 0
    · exact d.goodG.cusp x h
    · exact Plain.diskAt (d.belowG.noncusp_all h)

lemma gal_fixed (σ) : localGal q s.F σ d.tower.coord = d.tower.coord :=
  DFunLike.congr_fun (d.galois σ).compat _

lemma fixedI (σ) :
    localGal q s.I σ (pull s.IG d.t) = pull s.IG d.t := by
  apply pull_injective s.FI
  rw [localGal_def,← gal_pull,d.belowI.coord]
  exact d.gal_fixed σ

include d in
public theorem atI (hp : ProxInertia (j s.I) (localGal q s.I)) :
    IGeo (j s.G) (j s.I) (pull s.IG) (localGal q s.I) (centerDeck s.I) := by
  obtain ⟨z,hz⟩ := d.center
  let g (U) := localGal q U (Fq q ^ 4) * (centerDeck U z).toRingEquiv
  have hs : d.tower.Scaling (g s.F).toRingHom (mult q) := by
    rw [← one_mul (mult q)]
    exact (d.galois (Fq q ^ 4)).scaling.comp hz
  have he (u) : g s.F (pull s.FI u) = pull s.FI (g s.I u) := by
    change localGal q s.F _ (centerDeck s.F z _) = _
    rw [centerDeck_pull,localGal_def,gal_pull]
    rfl
  have fix : g s.I (pull s.IG d.t) = pull s.IG d.t := by
    apply pull_injective s.FI
    rw [← he,d.belowI.coord]
    exact DFunLike.congr_fun hs.compat _
  refine IGeo.change d.goodI.gauss d.goodG.gauss (iGeo d.goodG.projects d.goodI.projects rfl
    (above _) d.fixedI ?_ (z := z) rfl fix ⟨d.goodI.infinite,?_⟩)
  · exact hp.change fun v => (d.goodI.gauss v).symm
  · intro x
    by_cases hx : (atPrime q).δ x = 0
    · exact .inl (d.goodI.cusp x hx)
    · exact (d.belowI.noncusp_upper hx hs (op := (g s.I).toRingHom)
        (RingHom.ext he)).imp_left Ordinary.diskAt

/-! ## Full level -/

variable {τ : Gq q} (ht : IsTameGen τ)

def pilot : Pilot q (E s.F) where
  t := d.tower.coord
  D := s.deckF
  τ := τ
  tame := ht
  T := localGal q s.F τ
  above := above _ _
  commute g x := s.gal_deckF _ g x
  Dt g := DFunLike.congr_fun (d.deck g).compat _
  Tt := d.gal_fixed τ

lemma pilot_op (f g) (h : (d.pilot ht).Frames f g) : d.tower.Operator f g := by
  obtain ⟨n,rfl⟩ := h
  have := (d.galois (τ^n)).comp (d.deck g)
  rw [map_pow,one_mul] at this
  exact this

include ht in
public theorem atF :
    ∃ N : HQ q, Singer N ∧ ∀ (s : Stage q), Inputs s → ∀ a,
      ProxOuter s.deckF (j s.F) (localGal q s.F τ) a →
      FGeo s.deckF (localGal q s.F τ) a N := by
  obtain ⟨N,hN⟩ := (tameRoot ht).companion
  refine ⟨N,hN.singer,?_⟩
  intro s d a hp
  have hz := d.goodF
  rw [d.coord] at hz
  obtain ⟨S,hS,hS'⟩ := d.tower.noncusp (d.pilot_op ht)
  refine Pilot.fGeo (p := d.pilot ht) (S := S) ⟨hz.infinite, ?_, hS⟩ hz.projects hN
    (hp.change fun v => (hz.gauss v).symm)
  intro x hx
  by_cases h : (atPrime q).δ x = 0
  · exact hz.cusp x h
  · exact Ordinary.diskAt (hS' x hx h)

end Inputs
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
