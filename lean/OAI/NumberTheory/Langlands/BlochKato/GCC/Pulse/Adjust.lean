module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Reads
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Similar
public import OAI.NumberTheory.Langlands.GM.Ordinary
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Separate

/-! # At tight unramified monodromy, matching the semisimple Φ values is enough -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

open LieTheory.Langlands

open GM Module LocalWD WeilDegree

set_option autoImplicit false

variable {k Γ W S : Type} [Field k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Gl n k)}

-- As GM.Class
private theorem adjust {x y : G} (hgen : idComp k G ⊔ Subgroup.zpowers x.val = G)
    (h : IsConj x y) :
    ∃ a : G, a.val ∈ idComp k G ∧ a * x * a⁻¹ = y := by
  obtain ⟨b,rfl⟩ := isConj_iff.mp h
  have hb : b.val ∈ (↑(idComp k G ⊔ Subgroup.zpowers x.val) : Set (Gl n k)) := by
    rw [hgen]
    exact b.property
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _
    (Subgroup.zpowers_le.mpr (le_normalizer_idComp x.property))] at hb
  obtain ⟨a,ha,_,⟨n,rfl⟩,ea⟩ := hb
  refine ⟨⟨a, idComp_le ha⟩, ha, Subtype.ext ?_⟩
  change a * x.val * a⁻¹ = b.val * x.val * b.val⁻¹
  change a * x.val ^ n = _ at ea
  conv_rhs => rw [← ea,mul_inv_rev,mul_assoc a,
    ((Commute.refl x.val).zpow_left n).eq, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel_right]

variable [CharZero k] [IsAlgClosed k] {C : Comparison k Γ W S}
  {l : Γ →* G} (c : Coordinates C l) (e : Works C l)
  {U : WD k W} (P : C.Frame ((taut G).comp l) U) (hu : U.Unramified)

include c e P hu

private theorem unram {X : FRep k G} (hx : X.Algebraic)
    {D : WD k W} (F : C.Frame (X.comp l) D) : D.Unramified := by
  have h (i : W ⊕ k) (hi : c.read e i = 1) : D.operator i = 1 :=
    LinearMap.ext fun x => (c.iso hx F).injective <| by
      rw [← c.read_action e, hi, map_one]
      rfl
  constructor
  · refine endExp_inj D.nilpotent ⟨1,pow_one _⟩ ?_
    have p := h (.inr 1) (c.unram_exp e P hu 1)
    rwa [WD.operator, one_smul, ← endExp_zero] at p
  · exact fun w hw => h (.inl w) (c.unram_inertia e P hu hw)

-- As GM.Ordinary
private theorem gen (ht : Tight C l) {φ} (hf : deg φ = 1) :
    idComp k G ⊔ Subgroup.zpowers (c.r e φ).val = G := by
  rw [c.unram_frob e P hu, hf, zpow_one]
  let x := c.r e (frob W)
  let J := idComp k G ⊔ Subgroup.zpowers x.val
  have h : idComp k G ≤ J := le_sup_left
  have hx : x.val ∈ J := Subgroup.zpowers_le.mp le_sup_right
  refine le_antisymm (sup_le idComp_le (Subgroup.zpowers_le.mpr x.property))
    (ht J h (fun w => ?_))
  have j : (c.r e w).val ∈ J := by
    rw [c.unram_frob e P hu]
    exact J.zpow_mem hx _
  exact J.inv_mem_iff.mp ((J.mul_mem_cancel_left j).mp (h (c.read_component e (.inl w))))

omit c

theorem adjust_tight [LAG.CompactAPI] (i : k ≃+* ℂ)
    (ht : Tight C l) (sem : ∀ X : FRep k G, X.Algebraic → X.Semisimple)
    {φ : W} (hf : deg φ = 1)
    {t : ∀ X : FRep k G, X.Algebraic → End k X} (op : IsTensorOp t)
    (test : ∀ (X : FRep k G) (hx : X.Algebraic), X.Simple →
      ∃ (D : WD k W), Nonempty (C.Frame (X.comp l) D) ∧
        (D.N = 0 → Aligned (t X hx) (D.r.ρ φ))) :
    Reads C l φ t := by
  obtain ⟨c⟩ := e.coordinates
  let x := c.read e (.inl φ)
  obtain ⟨y,hy⟩ := op.exists_group e.closed
  have align (X : FRep k G) (hx : X.Algebraic) : Aligned (X.ρ y) (X.ρ x) := by
    apply aligned_of_simple (sem X hx)
    rintro Y ⟨a,h⟩ hs
    have ha := hx.of_injective a h
    rw [hy Y ha]
    obtain ⟨D,⟨F⟩,k⟩ := test Y ha hs
    obtain ⟨s,w⟩ := k (unram c e P hu ha F).1
    have q : Similar (D.r.ρ φ) (Y.ρ x) :=
      ⟨c.iso ha F, fun z => (c.read_action e (.inl φ) ha F z).symm⟩
    exact ⟨s.trans q, q.ss.mp w⟩
  obtain ⟨s,w⟩ := align _ (taut_algebraic G)
  have h : IsConj x y := separate i e.closed (sem _ (taut_algebraic G))
    w (s.ss.mpr w) (fun X hx => (align X hx).1.trace.symm)
  obtain ⟨a,ha,eq⟩ := adjust (gen c e P hu ht hf) h
  let d := c.act a ha
  have dy : d.read e (.inl φ) = y := (c.read_act ..).trans eq
  refine ⟨d, fun X hx D F => ⟨unram d e P hu hx F, fun z => ?_⟩⟩
  rw [← hy X hx, ← dy, d.read_action]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
