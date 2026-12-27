module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.ScreenAPI

/-!
# Smooth proper specialization of cohomology
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open Abelian Trace

namespace Spreads

variable {k L : Type} [Field k] [Countable k] [Field L] [Finite L]
  {w : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

open BSD.Moon

variable {X Y : Scheme.{0}}

lemma conjugate_trans {G H I : Type} [Group G] [Group H] [Group I]
    {V : Rho G} {W : Rho H} {Z : Rho I} {σ : G} {τ : H} {ϕ : I}
    (p : Conjugate V σ W τ) (q : Conjugate W τ Z ϕ) :
    Conjugate V σ Z ϕ := by
  obtain ⟨e, he⟩ := p
  obtain ⟨d, hd⟩ := q
  exact ⟨e.trans d, fun x => by rw [LinearEquiv.trans_apply, he, hd]; rfl⟩

lemma conjugate_iso {G : Type} [Group G] {V W : Rho G} (h : V.Iso W) (σ : G) :
    Conjugate V σ W σ := by
  obtain ⟨e⟩ := h
  exact ⟨e.toLinearEquiv, e.isIntertwining _ _ σ⟩

lemma conjugate_roots {G H : Type} [Group G] [Group H] {V : Rho G} {W : Rho H}
    {σ : G} {τ : H} (p : Conjugate V σ W τ) :
    V.roots σ = W.roots τ := by
  obtain ⟨e, he⟩ := p
  have eq : e.conj (V.ρ σ) = W.ρ τ := by
    ext x
    simpa using he (e.symm x)
  unfold Rho.roots
  rw [← eq, LinearEquiv.charpoly_conj]

variable {T : Land}

/-! Package the lisse adic direct image with its cohomology interpretation. -/

open Box

private def Via (g : Y ⟶ T.scm) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Prop :=
  ∃ (B : Box T) (a : Adic ℓ B), Lisse B ∧
    ∀ {k : Type} [Field k] [Countable k] (x : spec k ⟶ T)
      {X : Scheme.{0}} {f : X ⟶ Spec (.of k)},
      Pulls f x.scm g →
      ∀ (s : Pin k) (w : ℕ), Computes f w ℓ (rho s (a.pull x) w)

private lemma via_land {S : Land} (g : S ⟶ T) (sm : SM g) (pr : Proper g) (v : T.Inv ℓ) :
    Via g.scm ℓ := by
  have a : Adic ℓ (R g (U ℓ S)) := (adic_U ℓ S).R_proper v pr
  refine ⟨_, a, R_lisse v sm pr, ?_⟩
  intro k _ _ x X f p s w
  obtain ⟨e, he⟩ := (Pulls.pb ..).iso p
  apply Computes.transport _ e he
  exact R_fiber_computes v pr x s (a.pull x) w

private lemma via (g : Y ⟶ T.scm) [Smooth g] [IsProper g] (v : T.Inv ℓ) :
    Via g ℓ := by
  let b : T.over g ⟶ T := Land.arrow g
  have h : b.scm = g := Land.arrow_scm _
  have sm : Smooth b.scm := h.symm ▸ inferInstanceAs (Smooth g)
  have pr : IsProper b.scm := h.symm ▸ inferInstanceAs (IsProper g)
  rw [← h]
  exact via_land b sm pr v

lemma cohom (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] (w : ℕ)
    (h : ringChar k ≠ ℓ.val) :
    (∃ V, Computes f w ℓ V) ∧
      ∀ V, Computes f w ℓ V →
        (∀ W, Computes f w ℓ W → V.Iso W) ∧ Soft ℓ V := by
  have v : (spec k).Inv ℓ := by
    rw [Land.inv_iff]
    exact top_unique fun x _ => (mem_invert_spec ℓ (𝟙 _) x).mpr h
  obtain ⟨B, a, -, q⟩ := via (T := spec k) f v
  have p := q (𝟙 (spec k)) (f := f) (by rw [Land.id_scm]; exact .id f) (Pin.std k) w
  exact ⟨⟨_, p⟩, fun _ u => ⟨fun _ t => u.unique t, (rho_soft _ _ _).congr (p.unique u)⟩⟩

/-! Specialization. -/

variable {Z : Scheme.{0}}
  {f : X ⟶ Spec (.of k)} {h : Z ⟶ Spec (.of L)}
  {V : Rho (Galois k)} {W : Rho (Galois L)}

def Agree {U : Scheme.{0}} (η : Spec (.of k) ⟶ U) (y : Spec (.of L) ⟶ U)
    (V : Rho (Galois k)) (W : Rho (Galois L)) : Prop :=
  Unram η V (y default) ∧
    ∀ σ, Lift η (y default) (Nat.card L) σ →
      ∀ ϕ, GeometricFrob ϕ → Conjugate V σ W ϕ

private lemma agree_land {g : Y ⟶ T.scm} [Smooth g] [IsProper g] (v : T.Inv ℓ)
    {η : spec k ⟶ T} (n : NormalGeneric η.scm) {y : spec L ⟶ T}
    (pf : Pulls f η.scm g) (ph : Pulls h y.scm g)
    (cf : Computes f w ℓ V) (ch : Computes h w ℓ W) :
    Agree η.scm y.scm V W := by
  obtain ⟨B, a, l, q⟩ := via g v
  obtain ⟨s⟩ := (inferInstance : Nonempty (Pin k))
  obtain ⟨t⟩ := (inferInstance : Nonempty (Pin L))
  have e := cf.unique (q η pf s w)
  have d := (q y ph t w).unique ch
  refine ⟨(rho_unram _ _ n a l _).iso e.symm, ?_⟩
  intro σ hσ ϕ hϕ
  rw [Subsingleton.elim (default : Spec (.of L)) (IsLocalRing.closedPoint L)] at hσ
  have r (x) : ϕ x ^ Nat.card L = x := by
    rw [← hϕ]
    exact ϕ.symm_apply_apply x
  exact conjugate_trans (conjugate_trans (conjugate_iso e σ)
    (rho_conjugate s w n t a l hσ r)) (conjugate_iso d ϕ)

lemma agree_inv {g : Y ⟶ T.scm} [Smooth g] [IsProper g] (v : T.Inv ℓ)
    {η : Spec (.of k) ⟶ T.scm} (n : NormalGeneric η) {y : Spec (.of L) ⟶ T.scm}
    (pf : Pulls f η g) (ph : Pulls h y g)
    (cf : Computes f w ℓ V) (ch : Computes h w ℓ W) :
    Agree η y V W := by
  obtain ⟨η, rfl⟩ : ∃ z : spec k ⟶ T, z.scm = η := ⟨_, Land.arrow_scm _⟩
  obtain ⟨y, rfl⟩ : ∃ z : spec L ⟶ T, z.scm = y := ⟨_, Land.arrow_scm _⟩
  exact agree_land v n pf ph cf ch

lemma agree {g : Y ⟶ T.scm} [Smooth g] [IsProper g]
    {η : Spec (.of k) ⟶ T.scm} (n : NormalGeneric η) {y : Spec (.of L) ⟶ T.scm}
    (pf : Pulls f η g) (ph : Pulls h y g) (r : ringChar L ≠ ℓ.val)
    (cf : Computes f w ℓ V) (ch : Computes h w ℓ W) :
    Agree η y V W := by
  let U := invert T.scm ℓ
  have s : Set.range y ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, (mem_invert_spec ℓ y x).mpr r⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z, z ≫ U.ι = y := ⟨_, IsOpenImmersion.lift_fac _ _ s⟩
  have : Nonempty U := ⟨z default⟩
  obtain ⟨ζ, e, m⟩ := n.exists_open U.ι
  let T' := T.over U.ι
  have v : T'.Inv ℓ := by
    rw [Land.inv_iff]
    change invert U ℓ = _
    rw [← preimage_invert ℓ U.ι]
    exact top_unique fun x _ => x.property
  have pb := Pulls.pb g U.ι
  rw [← e] at pf
  obtain ⟨u, h⟩ := agree_inv v m (pf.of_comp pb) (ph.of_comp pb) cf ch
  exact ⟨(unram_open _ e).mp u, fun σ l => h σ ((lift_open _ e).mpr l)⟩

lemma specialize : SpecializeGoal := by
  intro R _ _ _ _ k _ _ _ _ X Y f g _ _ L _ _ a Z h w ℓ _ V W pf ph r cf ch
  have := (IsFractionRing.injective R k).countable
  exact agree (T := spec R) (NormalGeneric.spec R k) pf ph r cf ch

end Spreads

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
