module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Statement
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Kummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Projective

/-!
# Tate statements bridge
-/

noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.ArithmeticGeometry.FunctionField
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {ℓ : ℕ} [Fact ℓ.Prime]

section
variable (Y : SchFT k)

abbrev toGeo (Ω : Type) [Field Ω] [Algebra k Ω] :=
  Y.cart (Sp.map (algebraMap k Ω))

lemma gal (σ : Gal(Ω/k)) : galMap Y.π σ = Mu.galMap (toGeo Y Ω) σ := by
  apply pullback.hom_ext
  · rw [galMap, pullback.map, pullback.lift_fst, Category.comp_id]
    exact (Mu.galMap_fst (toGeo Y Ω) σ).symm
  · rw [galMap, pullback.map, pullback.lift_snd]
    exact (Mu.galMap_snd (toGeo Y Ω) σ).symm

-- Surjectivity onto the invariants for S, hence also for larger sets of σ.
lemma crit {U V G : Type*} (c : U → V) (σ : G → V → V)
    (c' : (S : Set G) → U → {v // ∀ g ∈ S, σ g v = v})
    (e : ∀ S u, (c' S u).1 = c u)
    {S : Set G} (h : Function.Surjective (c' S))
    (P : V → Prop)
    (forth : ∀ v, (∀ g, σ g v = v) → P v)
    (back : ∀ v, P v → ∀ g ∈ S, σ g v = v) :
    Set.range c = {v | P v} := Set.ext fun v => by
  constructor
  · rintro ⟨u, rfl⟩
    rw [← e Set.univ]
    exact forth _ fun g => (c' Set.univ u).2 g trivial
  · intro hv
    obtain ⟨u, hu⟩ := h ⟨v, back v hv⟩
    exact ⟨u, (e S u).symm.trans (congrArg Subtype.val hu)⟩

variable (h : (ℓ : k) ≠ 0) {S : Set Gal(Ω/k)}

lemma rangeQ (s : Function.Surjective (Mu.cycleQ ℓ (toGeo Y Ω) h S))
    (T : Set Gal(Ω/k)) (st : S ⊆ T) :
    Set.range (cycleQ Y.π Ω (kummer ℓ) h) =
      {v | ∀ g ∈ T, (kummer ℓ).pullQ (galMap Y.π g) v = v} := by
  refine crit _ (fun g => (kummer ℓ).pullQ (Mu.galMap (toGeo Y Ω) g))
    (fun T => Mu.cycleQ ℓ (toGeo Y Ω) h T) (fun _ _ => rfl) s _ ?_ ?_
  · intro v hv g _
    rw [gal]
    exact hv g
  · intro v hv g hg
    rw [← gal]
    exact hv g (st hg)


end

abbrev bundle {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f] : SchFT k :=
  @SFT.mk _ X f .mk

public theorem surface (hs : Mu.SurfaceDivisor) : Surface := by
  refine ⟨picard, fun ℓ _ => ⟨kummer ℓ, ?_⟩⟩
  intro k _ _ X f _ p d Ω _ _ _ h
  have := isProjective p
  have := IsProjective.isProper f
  let Y := bundle f
  refine (rangeQ Y h (hs k Y d Ω _ (toGeo Y Ω) ℓ h) _ (Set.Subset.refl _)).trans
    (Set.ext fun x => ⟨fun e => e _ rfl, fun e g hg =>
      (Set.mem_singleton_iff.mp hg).symm ▸ e⟩)

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
