module

public import OAI.NumberTheory.Langlands.BlochKato.SplittingAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.LinHomExact

/-!
# From extensions of the unit to general weight splitting

We pull back the `linHom` sequence at the identity vector.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open FRep Function

section Linear

variable {k : Type} [Field k] {G : Type} [Group G]
  {X Y Z : FRep k G} {i : X.Hom Y} {q : Y.Hom Z}

private theorem pull (e : ShortExact i q) (z : Z) (hz : ∀ g, Z.ρ g z = z) :
    ∃ S : (Y.prod 1).Subrep, ∃ i' : X.Hom ((Y.prod 1).sub S),
      ∃ q' : ((Y.prod 1).sub S).Hom 1, ShortExact i' q' ∧
        ∀ s : FRep.Hom 1 ((Y.prod 1).sub S), RightInverse s q' → ∃ y, q y = z ∧ ∀ g, Y.ρ g y = y := by
  let S : (Y.prod 1).Subrep := {
    toSubmodule := {
      carrier := {x : Y × k | q x.1 = x.2 • z}
      zero_mem' := (map_zero q).trans (zero_smul k z).symm
      add_mem' := fun {x y} hx hy =>
        (map_add q x.1 y.1).trans ((congrArg₂ (·+·) hx hy).trans (add_smul ..).symm)
      smul_mem' := fun b x hx =>
        (map_smul q b x.1).trans ((congrArg (b • ·) hx).trans (mul_smul ..).symm)
    }
    apply_mem_toSubmodule := fun g x hx => by
      change q x.1 = x.2 • z at hx
      change q (Y.ρ g x.1) = x.2 • z
      rw [q.comm, hx, map_smul, hz]
  }
  let i' : X.Hom ((Y.prod 1).sub S) := .mk' _ _
    ((i.toLinearMap.prod (0 : X →ₗ[k] k)).codRestrict S.toSubmodule
      (fun x => (e.zero x).trans (zero_smul k z).symm))
    (fun g x => Subtype.ext (Prod.ext (i.comm g x) rfl))
  let q' : ((Y.prod 1).sub S).Hom 1 := .mk' _ _
    (LinearMap.snd k Y k ∘ₗ S.toSubmodule.subtype) (fun _ _ => rfl)
  refine ⟨S,i',q',⟨?_,?_,?_⟩,?_⟩
  · exact fun _ _ h => e.injective (congrArg (·.val.1) h)
  · intro c
    obtain ⟨y,hy⟩ := e.surjective ((c : k) • z)
    exact ⟨⟨(y,c),hy⟩,rfl⟩
  · intro p
    constructor
    · intro h
      have h₀ : p.val.2 = (0 : k) := h
      have hp : q p.val.1 = p.val.2 • z := p.prop
      rw [h₀, zero_smul] at hp
      obtain ⟨x,hx⟩ := (e.exact _).mp hp
      exact ⟨x, Subtype.ext (Prod.ext hx h₀.symm)⟩
    · rintro ⟨_,rfl⟩
      rfl
  · intro s hs
    have h₁ : (s (1 : k)).val.2 = (1 : k) := hs _
    refine ⟨_, ?_, fun g => congrArg (·.val.1) (s.comm g (1 : k)).symm⟩
    have hp : q (s (1 : k)).val.1 = (s (1 : k)).val.2 • z := (s (1 : k)).prop
    rwa [h₁, one_smul] at hp

private theorem pullId (e : ShortExact i q) :
    ∃ S : ((Z.linHom Y).prod 1).Subrep,
      ∃ i' : (Z.linHom X).Hom (((Z.linHom Y).prod 1).sub S),
      ∃ q' : (((Z.linHom Y).prod 1).sub S).Hom 1, ShortExact i' q' ∧
        ∀ s : FRep.Hom 1 (((Z.linHom Y).prod 1).sub S),
          RightInverse s q' → ∃ t : Z.Hom Y, RightInverse t q := by
  have h (g : G) : (Z.linHom Z).ρ g LinearMap.id = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change Z.ρ g (Z.ρ g⁻¹ x) = x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨S,i',q',e',lift⟩ := pull (e.linPost Z) LinearMap.id h
  refine ⟨_,_,_,e', fun s hs => ?_⟩
  obtain ⟨f,eq,hf⟩ := lift s hs
  refine ⟨.mk' _ _ f (fun g x => ?_), fun x => LinearMap.congr_fun eq x⟩
  have E := Z.linEval_ρ Y f g x
  rwa [hf] at E

private theorem unique (e : ShortExact i q) (van : ∀ f : Z.Hom X, f = 0)
    {a b : Z.Hom Y} (ha : RightInverse a q) (hb : RightInverse b q) : a = b := by
  have k : q.linPost Z (a-b).toLinearMap = 0 := by
    apply LinearMap.ext
    intro z
    change q (a z - b z) = 0
    rw [map_sub, ha z, hb z, sub_self]
  obtain ⟨u,hu⟩ := ((e.linPost Z).exact _).mp k
  have eq (z) : i (Z.linEval X u z) = (a-b) z := LinearMap.congr_fun hu z
  have commute (g z) : Z.linEval X u (Z.ρ g z) = X.ρ g (Z.linEval X u z) := by
    apply e.injective
    rw [eq, (a-b).comm, i.comm, eq]
  let f : Z.Hom X := .mk' _ _ _ commute
  apply sub_eq_zero.mp
  ext z
  change (a-b) z = 0
  rw [← eq]
  change i (f z) = 0
  rw [van f]
  exact map_zero i

end Linear

variable [PeriodRings]

@[expose] public def UnitCase : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y : FRep (QpBar p) (AbsGal F)}
    {ι : QpBar p ≃+* ℂ} {i : X.Hom Y} {q : Y.Hom 1},
    ShortExact i q →
    X.Geometric → X.WeightsIn ι (Set.Ici 0) →
    Y.IsContinuous → (∀ v : FinPlace F, (Y.loc v).LocalGeometric) →
    ∃ s : FRep.Hom 1 Y, RightInverse s q

variable [GeoAPI]

private theorem section_of_unit (unit : UnitCase)
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y Z : FRep (QpBar p) (AbsGal F)}
    {ι : QpBar p ≃+* ℂ} {j : ℤ} {i : X.Hom Y} {q : Y.Hom Z}
    (h : WeightSplitting.Hyp ι j i q) :
    ∃ s : Z.Hom Y, RightInverse s q := by
  obtain ⟨S,a,b,e,lift⟩ := pullId h.toShortExact
  have w : (Z.linHom X).WeightsIn ι (Set.Ici 0) :=
    (h.wt_right.linHom h.wt_left).mono (by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact sub_nonneg.mpr ((show y ≤ j from hy).trans hx))
  have c := h.geom_right.isContinuous.linHom h.cont
  have l (v) : ((((Z.linHom Y).prod 1).sub S).loc v).LocalGeometric := by
    have l : ((Z.linHom Y).galRes v.loc).LocalGeometric := by
      apply ((Z.dual_tensor_hom Y).galRes v.loc).localGeometric_iff.mp
      rw [galRes_tensor, galRes_dual]
      exact (h.geom_right.loc v).dual.tensor (h.loc v)
    have g : (((Z.linHom Y).prod 1).loc v).LocalGeometric :=
      l.prod localGeometric_one
    exact g.of_embeds (((ses_sub_quot _ S).galRes v.loc).embeds)
  obtain ⟨s,hs⟩ := unit e (h.geom_right.linHom h.geom_left) w
    ((c.prod isContinuous_one).sub _) l
  exact lift s hs

public theorem splitting (unit : UnitCase) : WeightSplitting where
  split := section_of_unit unit
  unique_of_strict h w :=
    let ⟨_,hs⟩ := section_of_unit unit h
    ⟨_,hs,fun _ ht => unique h.toShortExact
      (h.wt_right.hom_eq_zero w (by
        rw [Set.disjoint_left]
        simp only [Set.mem_Iic, Set.mem_Ioi]
        exact fun _ => not_lt_of_ge)) ht hs⟩

end OAI.NumberTheory.Langlands.BlochKato.Mixed
