module

public import OAI.NumberTheory.Langlands.BlochKato.OrderRat
public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreMission
public import OAI.NumberTheory.Langlands.BlochKato.TP.Squadron
import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Born.RealizeProof
import OAI.NumberTheory.Langlands.BlochKato.TP.PackedSynthesis
import OAI.NumberTheory.Langlands.BlochKato.TP.PortPlate
import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.TracePrinciple
import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.HitLemmas

/-!
# Reduction of the lower bound to the Mission

Assemble the inputs for TP from coefficient supply, and read off the
consequence of an average lower bound over embeddings. In particular
our version uses the upper bound in proving the lower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open BKF Wind Ports FRep CMP

universe u

variable [PeriodRings]

/-- Arithmetic facts for negative weight: if after extending
coefficients the representation is a sum of geometric ones. -/
def WingOcean : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) {w : ℤ}
    (X : FRep ℚ_[p] (AbsGal ℚ))
    {S : Type} [Fintype S] (A : S → FRep (QpBar p) (AbsGal ℚ)),
    w < 0 → X.IsContinuous →
    (X.baseChange (QpBar p)).Iso (FRep.pi A) →
    (∀ s, (A s).Geometric) → (∀ s, (A s).HasWeight ι w) →
      Flutters X ∧ altitude X = ∑ s, (A s).hSelmer ∅

/-- Coefficient supply; the input is represented among a squadron. -/
def SquadronSupply : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ)),
    V.Geometric → V.Simple → V.HasWeight ι (-1) →
    ∃ (E S D : Type) (_ : Field E) (_ : NumberField E)
      (_ : Fintype S) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (σ : S ≃ (E →ₐ[ℚ] QpBar p))
      (A : S → AbsGal ℚ →* Matrix D D (QpBar p)) (s : S),
      Squadron ι σ A ∧ V.Iso (ofMatrix (A s))

variable {p : ℕ} [Fact p.Prime]

omit [PeriodRings] in
lemma cycloGood {q : Nat.Primes} (hne : q ≠ ⟨p, Fact.out⟩) : CycloGood p q :=
  cyclo_facts hne

variable [LocalWDData] [BearingTheory]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {H : HilbRep (TimeGroup K)}

section

variable {E S D : Type} [Field E] [NumberField E] [Fintype S] [Fintype D]
      [DecidableEq D] [Nonempty D] [Nonempty S]
    {σ : S ≃ (E →ₐ[ℚ] QpBar p)} {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}
    {ι : QpBar p ≃+* ℂ}

/-- Two copies of every embedding, packed into one cargo. Test-score
ceiling: twice the sum of the h's plus the split contribution. -/
theorem Squadron.cargo (unitary : H.Unitary) (active : Active H)
    (source : Source.{u}) (tate : TateOK 2) (ocean : WingOcean)
    (sq : Squadron ι σ A)
    (hm : 0 < ∑ s, ((ofMatrix (A s)).ordL ι ∅).toNat) :
    ∃ (I d : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (_ : Fintype d) (c : Cargo K p D I d) (t : Toy 2) (u : Toy p) (r : ℕ)
      (bad : Finset Nat.Primes) (n : ℕ)
      (h : Plate A c.R bad n),
      r = dPlus (pRep h.sound.gal) ∧
      c.HasWind ∧ c.χ.Born H c.R.U ∧
      4 * (∑ s, ((ofMatrix (A s)).ordL ι ∅).toNat) ≤ c.C.rank ∧
      c.Limit.{u} t u r (2 * ∑ s, (ofMatrix (A s)).hSelmer ∅) := by
  classical
  obtain ⟨_,U,_,_,_,f⟩ := sq.activate active
  obtain ⟨R,a,hU,h⟩ := f.plate
    (fun _ hn => cycloGood (fun e => hn (e.symm ▸ f.pBad)))
    (tracePrinciple (ι.toRingHom.comp (algebraMap _ _)))
  obtain ⟨fl,eq⟩ := ocean ι _ _ (by decide)
    (pRep_continuous _ h.sound.P_continuous)
    h.split_gal (fun s => sq.geom _) (fun s => sq.weight _)
  obtain ⟨q,hq⟩ := h.sound.exists_lesser
  have marking := Pack.synthesis a unitary f.bright
  dsimp only at marking
  rw [← funext hU] at marking
  obtain ⟨d,_,χ,C,hb,x,s,r⟩ := marking
  have hχ : χ.Sound := by obtain ⟨_,i,_⟩ := hb; exact i.sound
  obtain ⟨c,t,u,hc,_,h₁,h₂,wind,_,_,l⟩ :=
    h.cargo source tate fl hq hχ (hb.lesser q hq) (x (by omega)) s
  subst χ C
  subst R
  rw [eq, Fintype.sum_prod_type, Fin.sum_univ_two] at l
  exact ⟨_,_,_,_,inferInstance,_,c,t,u,_,_,_,h,rfl,wind,hb,r, by rw [two_mul]; exact l⟩

private lemma average (win : Mission.{u} H) (unitary : H.Unitary)
    (active : Active H)
    (source : Source.{u}) (tate : TateOK 2) (ocean : WingOcean)
    (sq : Squadron ι σ A) :
    (∑ s, ((ofMatrix (A s)).ordL ι ∅).toNat) ≤
      ∑ s, (ofMatrix (A s)).hSelmer ∅ := by
  classical
  by_cases hm : 0 < ∑ s, ((ofMatrix (A s)).ordL ι ∅).toNat
  · obtain ⟨I,d,_,_,_,_,c,t,u,_,_,_,_,_,wind,hb,r,l⟩ :=
      sq.cargo unitary active source tate ocean hm
    have := l.rank_le (win c l.legal wind hb)
    omega
  · omega

end

theorem Mission.lowerRat [AnalyticOrders]
    (win : Mission.{u} H) (unitary : H.Unitary)
    (active : Active H) (source : Source.{u}) (tate : TateOK 2)
    (ocean : WingOcean) (fleet : SquadronSupply)
    (upper : RatWith (· ≤ ·)) :
    LowerRat := by
  intro p _ V ι hg hs hw
  obtain ⟨E,S,D,_,_,_,_,_,_,σ,A,s,sq,h⟩ := fleet ι V hg hs hw
  have : Nonempty S := ⟨s⟩
  rw [(hg.normalization ι).iso h, h.hSelmer]
  by_contra! bad
  refine (average win unitary active source tate ocean sq).not_gt
    (Finset.sum_lt_sum (fun i _ => ?_) ⟨s, Finset.mem_univ _, by omega⟩)
  have := upper (sq.geom i) (sq.simple i) (sq.weight i)
  omega

end OAI.NumberTheory.Langlands.BlochKato.TP
