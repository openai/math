module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis
public import OAI.NumberTheory.Langlands.BlochKato.TP.PortSplit
public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreBound
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Mission and completion lemma
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open BKF Local

universe u
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {p : ℕ} [Fact p.Prime]

/-- Mission of the two-carrier construction. -/
def Mission (H : HilbRep (TimeGroup K)) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {D I d : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
    [Fintype d] [Nonempty D] [Nonempty I]
    (c : Cargo K p D I d),
    c.Legal.{u} → c.HasWind → c.χ.Born H c.R.U → c.Wins.{u}

omit [Stabilizers K] in
lemma Rotor.Sound.exists_lesser {J : Type} [Fintype J] [DecidableEq J]
    {R : Rotor K p J} (hr : R.Sound) : ∃ q, R.Lesser q := by
  let ρ : K →* Matrix J J ℝ := ⟨⟨R.U, hr.U_one⟩, hr.U_mul⟩
  let f := ρ.toHomUnits
  let σ := (Units.coeHom _).comp (QuotientGroup.kerLift f)
  have h : Continuous σ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hr.U_continuous
  have e := (h.isClosedEmbedding (Units.val_injective.comp (QuotientGroup.kerLift_injective _))).isEmbedding
  have := e.t2Space
  have := IsMatrixLie.of_alg_embedding σ e
  let q : LieQuotient K := ⟨f.ker, inferInstance, IsLie.isCompactLie _⟩
  refine ⟨q, fun x y h => ?_⟩
  have : f (x/y) = 1 := (q.proj_eq x y).mp h
  rw [map_div, div_eq_one] at this
  exact congrArg Units.val this

variable [PeriodRings]

theorem obtain_wing (source : Source.{u})
    {J : Type} [Fintype J] [DecidableEq J] (ρ : AbsGal ℚ →* Matrix J J ℤ_[p])
    (h : Flutters (pRep ρ)) :
    ∃ (K : Kit p J) (W : K.Wing), W.Sound.{u} ∧ W.Relevant ∧ 0 < K.n ∧
      ∀ g, ρ ((base p).galMap g) = K.ρ g := by
  let τ := ρ.comp (base p).galMap.toMonoidHom
  obtain ⟨wt,prov⟩ := source.general τ _ _ (realizes_pRep ρ (fun _ => rfl))
    (base_at.dRadm _ h.deRham)
  let n := Finset.univ.sup (fun k => (wt k).natAbs) + 1
  have hn k : (wt k).natAbs < n :=
    Nat.lt_succ_iff.mpr (Finset.le_sup (f := fun k => (wt k).natAbs) (Finset.mem_univ k))
  obtain ⟨K,W,r,_,e,_,s,q⟩ := prov n (2*n) (by omega)
    (fun k => by have := hn k; omega) (fun k => by have := hn k; omega)
  exact ⟨K,W,s,q, e ▸ Nat.succ_pos _, DFunLike.congr_fun r.symm⟩

open CMP

variable [BearingTheory]
variable {D I S : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
variable {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}
  {R : Rotor K p (D × I)} {bad : Finset Nat.Primes} {r : ℕ}

theorem Ports.Plate.cargo (source : Source.{u}) (tate : TateOK 2)
    (hp : Ports.Plate A R bad r)
    (h : Flutters (pRep hp.sound.gal))
    {q : LieQuotient K} (hq : R.Lesser q)
    {d : Type} [Fintype d] {χ : Chime K d} {C : Choir K d (D × I)}
    (sound : χ.Sound) (less : χ.Lesser q) (x : χ.Spare) (hC : C.Sound χ R.U) :
    ∃ (c : Cargo K p D I d) (t : Toy 2) (u : Toy p),
      c.R = R ∧ c.q = q ∧ c.χ = χ ∧ c.C = C ∧
      c.HasWind ∧ c.wing.Relevant ∧ t.wing.Relevant ∧
      c.Limit.{u} t u (dPlus (pRep hp.sound.gal)) (altitude (pRep hp.sound.gal)) := by
  obtain ⟨k,w,s,y,pos,f⟩ := obtain_wing source _ h
  let n := r + 2 * k.w + 1
  obtain ⟨W,hW⟩ := hp.winds q hq n (by dsimp [n]; omega)
  let c : Cargo K _ D I d := ⟨R,n,bad,q,χ,C,k,w⟩
  have deep : 2 * k.w < n := by dsimp [n]; omega
  have hc : c.Legal.{u} := ⟨⟨hp.sound,hp.rate,hp.awake,hq,hp.pBad,hp.unram,sound,
    less,x,hC,s,pos,deep⟩, f⟩
  obtain ⟨t,u,rt,l⟩ := Cargo.limit_of_flutters source tate hc y h
  exact ⟨c,t,u,rfl,rfl,rfl,rfl,⟨W,hW⟩,y,rt,l⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
