module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Wardrobe
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Count

/-! # Solutions as compact primitives -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

open Function

open GC (GMod)
variable {S : Finset VPlace}
    (A : GMod (GS S)) [Finite A] [DiscreteTopology A] {T : Coef}

local notation "L" => GS.locs S

abbrev smallFiber (v : ↥S) := A.res (GS.loc S v)

omit [Finite A] [DiscreteTopology A] in
lemma cocycle_iff (f : GS S → A) :
    A.Z1 f ↔ ∀ g h, f (GS.pi S g * h) =
      A.ρ (GS.pi S g) (f h) + f (GS.pi S g) := by
  constructor
  · intro e g h
    rw [e, add_comm]
  · intro e g h
    obtain ⟨g,rfl⟩ := GS.surjective S g
    rw [e, add_comm]

lemma solutions_count [Nonempty (↥S)]
    (δ : LocalMaps S T (coat A).M)
    (b : T →+ ((L).localCx A).X 1)
    (g : T →+ (L).Hc A 2)
    (hb : ∀ t, ((L).localCx A).d 1 (b t) = 0)
    (e : ∀ t, ((L).compact A).cls (0,b t) = g t)
    (eval : ∀ (v : ↥S) σ t, (smallFiber A v).eval1 (b t v) σ = δ v σ t) :
    Nat.card (Solutions S (coat A).dye δ) = Nat.card A * Nat.card ((L).Hc A 1) * Nat.card g.ker := by
  let f := (((L).loc A).relIn 1).comp b
  let P := pairs ((L).compact A) f
  have count : Nat.card P = _ := compact_count L A f g
    (fun t ↦ ((L).loc A).cycle_relIn (hb t)) e
  refine Eq.trans ?_ count
  have criterion (t : T) (x) :
      (t,x) ∈ P ↔ A.Z1 (A.eval1 x.1) ∧
        ∀ (v : ↥S) σ, A.eval1 x.1 (GS.loc S v σ) =
          A.ρ (GS.loc S v σ) ((smallFiber A v).eval0 (x.2 v)) -
            (smallFiber A v).eval0 (x.2 v) + δ v σ t := by
    refine (primitive_iff L A (b t) x).trans ?_
    exact and_congr_right fun _ ↦ forall_congr' fun v ↦ forall_congr' fun σ ↦ by
      rw [← eval]
  let pack : P → Solutions S (coat A).dye δ :=
    fun z ↦ ⟨(z.val.1, A.eval1 z.val.2.1, fun v ↦ (smallFiber A v).eval0 (z.val.2.2 v)),
      (IsLocallyConstant.iff_continuous _).mpr (A.continuous_eval1 _),
      (cocycle_iff A _).mp ((criterion _ _).mp z.2).1, ((criterion _ _).mp z.2).2⟩
  symm
  refine Nat.card_congr (Equiv.ofBijective pack ⟨?_,?_⟩)
  · intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂

    exact Subtype.ext (Prod.ext h₁ (Prod.ext (A.eval1_inj h₂)
      (funext fun v ↦ (smallFiber A v).eval0_inj (congrFun h₃ v))))
  · rintro ⟨⟨t,z,w⟩,lc,hz,hw⟩
    let x : ((L).compact A).X 1 := (A.mk1 z lc.continuous, fun v ↦ (smallFiber A v).mk0 (w v))
    have e₁ : A.eval1 x.1 = z := A.eval1_mk1 z lc.continuous
    have e₂ (v) : (smallFiber A v).eval0 (x.2 v) = w v := GMod.eval0_mk0 ..
    have hx : (t,x) ∈ P := by
      rw [criterion, e₁, cocycle_iff]
      exact ⟨hz,fun v σ ↦ by rw [e₂]; exact hw ..⟩
    exact ⟨⟨_,hx⟩,Subtype.ext (Prod.ext rfl (Prod.ext e₁ (funext e₂)))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
