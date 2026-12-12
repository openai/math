module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Realizable

/-!
# Simultaneous synchronization of obtainable lengths

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds VolumeComparison PriceSelection Groups Grid Transport Filter Nonstandard

section
variable [M : World] [Arith M] {S : Scale}

abbrev Outputs (d : PacketFields S) := InternalChoices S d → ★ ℝ → ℝ → Prop

variable {d : PacketFields S} {n : Ix}

/-- The outputs in X can be jointly realized. On-meshPoint exponents need not
have even a single output (e.g., exceptional). -/
structure JointLengths (X : Outputs d) (m : ★(LengthDiagram n)) (p : ★ TestPlan) (T : ★ ℝ) : Prop where
  temp : 0 < st T
  count : Standard ☆(p.N)
  ready : ☆(Ready ⬡(S.k) m.plate p.plan)
  supply (J τ tol : ★ ℝ) (_ : 0 < st J) (_ : 0 < st τ) (_ : 0 < st tol) :
    ∃ (t : ★ unitInterval) (c : ★(Contract n p d.K ⬡(S.k))),
      0 < st ☆((t:ℝ)) ∧ ☆((t:ℝ) ≤ 1/2) ∧
      Standard ☆(c.M) ∧
      ☆(∀ β ∈ Set.Icc ⬡(S.b₀) ⬡(S.b₁), c.Paid β ⬡(S.X)) ∧
      ∀ H β x, X H β x →
        ∃ C z, Limited C ∧ Limited z ∧ st z = x ∧
          ☆(Realizable m T J τ t c H β tol C z)

/-- A particular request does realize the outputs. -/
def Scheduled (X : Outputs d) (b : Request d) :=
  ReadyRequest b ∧ ∀ H β x, X H β x →
    ∃ C z, Limited C ∧ Limited z ∧ st z = x ∧
      ∀ C', C ≤ C' → ☆(∃ r : b.RealizationData β C' H, r.cost = z)

end

lemma schedule :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good) (d : PacketFields S) (X : Outputs d)
      (n : Ix) (m : ★(LengthDiagram n)) (p : ★ TestPlan) (T : ★ ℝ),
      JointLengths X m p T → ∀ ε : ℝ, 0 < ε →
        ∃ b, Scheduled X b ∧ st ☆((⬡(b : Request d)).P.tol) = ε := by
  eventually M =>
  intro S g d X n m p T f ε hε
  obtain ⟨a,_,rfl⟩ := exists_st ε
  let P := ☆(Settings.mk p.N T a)
  have spec : ☆(P = Settings.mk p.N T a) := by unfold P; transfer; rfl
  have safe : SafeBudget.Safe P := by
    refine ⟨(congrArg Standard ?_).mp f.count,
      (congrArg SafeBill ?_).mp (SafeBill.of_st_pos f.temp),
      (congrArg SafeBill ?_).mp (SafeBill.of_st_pos hε)⟩ <;>
      unfold P <;> transfer <;> rfl
  have good : ☆(P.Good) := by
    have h₁ := pos_of_st_pos f.temp
    have h₂ := pos_of_st_pos hε
    transfer [spec,h₁,h₂]
    rw [spec]; exact ⟨h₁.le,h₂⟩
  obtain ⟨t,c,hpos,ht,std,pay,out⟩ := f.supply ☆(P.J) ☆(P.τ) ☆(P.margin)
    (SafeBill.st_pos (‡Settings.J_budgeted _ safe) (by transfer; exact
      (zero_lt_one.trans_le P.J_one).ne'))
    (SafeBill.st_pos (‡Settings.τ_budgeted _ safe) (by transfer [good]; exact good.τ_pos.ne'))
    (SafeBill.st_pos (‡margin_budgeted _ safe) (by transfer [good]; exact good.margin_pos.ne'))

  obtain ⟨b,hb⟩ : ∃ b : Request d, ☆(b = ⟨P,t,n,p,m,c⟩) := by
    transfer; exact ⟨_,rfl⟩
  have valid : ☆(b.Valid) := by
    have pos := pos_of_st_pos hpos
    have ready := f.ready
    have big : 2 ≤ S.k := by simpa using (g.k 2).le
    have cut := ((SafeBill.limited (‡Settings.cutoff_budgeted _ safe)).lt g.k.log.sqrt).le
    transfer [hb,spec,big,cut,good,pos,ht,ready]
    rw [hb]
    exact ⟨big,good,by rw [spec],pos,ht,cut,ready⟩
  have req : ReadyRequest b := by
    refine ⟨valid,(congrArg SafeBudget.Safe ?_).mp safe,
      (congrArg SafeBill ?_).mp (SafeBill.of_st_pos hpos),
      (congrArg Standard ?_).mp std, ?_⟩
    · transfer [hb]; rw [hb]
    · transfer [hb]; rw [hb]
    · transfer [hb]; rw [hb]
    · transfer [hb,pay]; rw [hb]; exact pay
  refine ⟨b, ⟨req,?_⟩, congrArg st (by transfer [hb,spec]; rw [hb,spec])⟩
  intro H β x hx
  obtain ⟨C,z,c₁,c₂,c₃,h⟩ := out _ _ _ hx
  refine ⟨_,_,c₁,c₂,c₃, fun C' le => ?_⟩
  transfer [hb,spec,h,valid,le]
  apply Call.toScene valid le
  subst b
  subst P
  exact h

lemma playback :
    ∀ᵂ M, ∀ (S : Scale) (d : PacketFields S) (X : Outputs d)
      (b : Request d), Scheduled X b →
      ∀ (H : InternalChoices S d), Released b H →
      ∀ β, OnMesh S β → ∀ x y, X H β x → X H β y → x - y ≤ st ☆(b.P.tol) := by
  eventually M =>
  intro S d X b v H rel β meshPoint x y h k
  obtain ⟨c,z,hc,hz,rfl,e⟩ := v.2 _ _ _ h
  obtain ⟨c',z',hc',hz',rfl,e'⟩ := v.2 _ _ _ k
  obtain ⟨n,hn⟩ := (hc.max hc').exists_nat_gt
  let C := (n : ★ ℝ) + 1
  have le := max_le_iff.mp (hn.le.trans (show _ ≤ C from le_add_of_nonneg_right zero_le_one))
  have a := e C le.1
  have a' := e' C le.2
  have paid := rel n C rfl β meshPoint
  rw [← hz.st_sub hz']
  apply (hz.sub hz').st_mono
  · refine (congrArg Limited ?_).mp (SafeBill.limited v.1.2.1.2.2)
    transfer; rfl
  transfer [paid,a,a']
  obtain ⟨r,rfl⟩ := a
  obtain ⟨r',rfl⟩ := a'
  exact paid r r'

theorem premiere :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good) (d : PacketFields S) (X : Outputs d)
      (n : Ix) (m : ★(LengthDiagram n)) (p : ★ TestPlan) (T : ★ ℝ),
      JointLengths X m p T →
      ∀ᶠ H in costFilter d, ∀ β, OnMesh S β → ∀ x y, X H β x → X H β y → x = y := by
  eventually M =>
  intro S g d X n m p T hp
  have hit : ∀ᶠ H in costFilter d, ∀ q : ℚ, 0 < (q : ℝ) →
      ∀ β, OnMesh S β → ∀ x y, X H β x → X H β y → x - y ≤ q := by
    rw [eventually_countable_forall]
    intro q
    rw [eventually_countable_forall]
    intro hq
    obtain ⟨b,v,e⟩ := ‡schedule S g d X n m p T hp q hq
    rw [← e]
    filter_upwards [‡release S g d b v.1] using ‡playback S d X b v
  filter_upwards [hit] with H h
  intro β hb
  have le (x y : ℝ) (hx : X H β x) (hy : X H β y) : x ≤ y := by
    by_contra! lt
    obtain ⟨q,hq,l⟩ := exists_rat_btwn (sub_pos.mpr lt)
    exact l.not_ge (h q hq β hb x y hx hy)
  exact fun x y hx hy => (le x y hx hy).antisymm (le y x hy hx)

end OAI.AlgebraicGeometry.ZilberPink.Lengths
