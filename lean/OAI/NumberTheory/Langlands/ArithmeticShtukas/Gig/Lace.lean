module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Identity
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Funds

/-!
# Swatch representatives at primary identity

At a redeemed appointment the FG gift may be represented by a
swatch: take limits of finite spans of the literal payments. Thus at
the identity appointment the remote sponsor may pay each mask bill
with swatches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Almanac Anchor Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
  {I : Type} {U : UFrame I}

lemma actual_swatch [U.CI] {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {μ}
    (h : P.Invests U μ) (sound : ∀ᶠ i in U.f, (s i).Sound)
    (Ω : Plaque S) :
    ∃ k, P.Earns U Ω k ∧ ∀ᶠ i in U.f, (s i).Swatch S o.sys (k i) := by
  let t := actualTariff o T s U
  change P.gift U Ω ∈ t.In (fun i => (s i).Swatch S o.sys)
  refine (t.closed_in _).mem_of_tendsto (h Ω).stores.tends (.of_forall fun u => ?_)
  refine ⟨_,Tariff.Tracks.finset_sup (fun d _ => h.tracks d.property), ?_⟩
  filter_upwards [sound] with i hi
  refine Finset.sup_induction (p := (s i).Swatch S o.sys)
    (Shipment.swatch_bot _ _ hi) (fun _ h _ => Shipment.Swatch.sup _ _ hi h) ?_
  intro d _
  unfold Placard.sale Placard.receipt
  exact Shipment.swatch_freight _ _ hi _ _

lemma primary_pays [U.CI] {T : I → Terrain l (fun _ => a)}
    {s : I → Shipment}
    {P : Placard o b (primaryTour T).site (fun i => s i.1)} {μ}
    (h : P.Invests ((primaryTour T).during U) μ)
    (sound : ∀ᶠ i in ((primaryTour T).during U).f, (s i.1).Sound)
    (Ω : Plaque S) :
    ∃ x, P.Earns ((primaryTour T).during U) Ω ((primaryTour T).lifted (w := word s) x) ∧
      ∀ᶠ i in U.f, (s i).Swatch S o.sys (x i) := by
  obtain ⟨k,hk,v⟩ := actual_swatch h sound Ω
  refine ⟨fun i => k ⟨i,()⟩,?_,v⟩
  have eq : (primaryTour T).lifted (w := word s) (fun i => k ⟨i,()⟩) = k := by
    funext i
    exact congrFun (Mission.lift_stationary (.id _) (T i.1) (k i)) ()
  rwa [eq]

variable [VelocityKit.{0}] [Serre.Available.{0}] [U.CI]

lemma primary_swatch {T : I → Terrain l (fun _ => a)}
    {g : Foundry B S} {s : g.Shop} {K : Career s U (fun _ => o.sys)}
    {D : Daylight S} {E : U.Epoch} {n wide μ}
    (h : K.Funded ⟨o,l,a,primaryTour T,b⟩ D E n wide μ)
    {t} (c : K.Covers wide t) (Ω : Plaque S) :
    ∃ x, K.Reads ⟨o,l,a,primaryTour T,b⟩ t Ω x ∧
      ∀ᶠ i in U.f, (K.note b.x b.z t i).Swatch S o.sys (x i) := by
  have j := (h t c).crown
  exact primary_pays (T := T) (b := b) (s := K.note b.x b.z t)
    j.redeemed.invests j.sound Ω

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
