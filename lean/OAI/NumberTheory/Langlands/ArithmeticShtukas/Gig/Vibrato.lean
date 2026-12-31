module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Settles

/-!
# Actual sample fees

On replaying the width episode climates, actual receipts will travel
with their fees. One needn't specify row climates to set up the replay;
passing through both limits along any sampled trajectories suffices.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Supply Stereo Filter _root_.Topology Choreo

lemma pickRows {α : Type*} {β : α → Type*} [∀ i, Nonempty (β i)]
    {l : Filter α} {P : ∀ i, β i → Prop} (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ y : ∀ i, β i, ∀ᶠ i in l, P i (y i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {D : Daylight S}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {u : Tune l a} {j : ℚ}

variable {I J : Type} {U : UFrame I} {Z : UFrame J}
  {I' : J → Type} {U' : ∀ i, UFrame (I' i)}

lemma vibrato (π : (Z.bind U').Reindex U)
    {f T t} (h : u.Sky D U f T t)
    {μ : J → PIT.Qty → ℝ}
    (rows : ∀ᶠ i in Z.f, ∃ g v,
      u.Sky D (U' i) g (T ∘ (fun a => π ⟨i,a⟩)) v ∧ μ i = (u.dial j).price v)
    {q : PIT.Qty} {qs : J → PIT.Qty}
    (r : Progress Z u.pair.face q qs) :
    Tendsto (fun i => μ i (qs i)) Z.f (𝓝 ((u.dial j).price t q)) := by
  refine (Cuisine.Tide.rows_tendsto_iff _ ?_).mp
    ((h.reindex π).tendsto_price j (xs := qs ∘ Sigma.fst) ?_)
  · filter_upwards [rows] with i
    rintro ⟨g,v,s,e⟩
    rw [e]
    exact s.tendsto_price j (xs := fun _ => qs i) (fun _ _ => tendsto_const_nhds)
  · intro b _
    exact (Rat.continuous_coe_real.tendsto _).comp
      ((tendsto_pi_nhds.mp r.approaches.tendsto b).comp (Z.bindFst U').tendsto)

variable [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  {o : Outpost B} {l : S.Scope o.p}
open Cuisine.Tide

@[expose] def Jingle (K : Career s U (fun _ => o.sys))
    (D : Daylight S) (u : Tune l a) (j : ℚ)
    (T : I → Terrain l (fun _ => a)) {w} (F : K.Film w)
    (wide : PIT.Qty → Prop) (x : K.Draft) : Prop :=
  ∃ f t, u.Sky D U f T t ∧ K.Engages T (u.dial j).b F wide ((u.dial j).price t) x

lemma jingle_sample (slide : Slide s) (π : (Z.bind U').Reindex U)
    {K : Career s U (fun _ => o.sys)} {u : Tune l a}
    (face : K.f = u.pair.face)
    {T w} {F : K.Film w} {wide x} {x' : ∀ i, (K.row π i).Draft}
    (h : Jingle K D u j T F wide x)
    (rows : ∀ᶠ i in Z.f,
      Jingle (K.row π i) D u j (T ∘ (fun a => π ⟨i,a⟩)) (F.row π i) wide (x' i)) :
    K.Resampled π (Both Z wide) x x' := by
  obtain ⟨f,t,sky,e⟩ := h
  have pick : ∀ᶠ i in Z.f, ∃ μ,
      (∃ g t', u.Sky D (U' i) g (T ∘ (fun a => π ⟨i,a⟩)) t' ∧ μ = (u.dial j).price t') ∧
      (K.row π i).Shows (T ∘ (fun a => π ⟨i,a⟩)) (u.dial j).b (F.row π i) wide μ (x' i) := by
    filter_upwards [rows] with i
    rintro ⟨g,v,k,l⟩
    exact ⟨_,⟨g,v,k,rfl⟩,l.shows⟩
  obtain ⟨μ,hy⟩ := pickRows pick
  refine slide.actual π _ (fun _ => wide) μ e ?_ (hy.mono fun _ h => h.2)
  intro q qs d r
  exact ⟨vibrato π sky (hy.mono fun _ h => h.1) (face ▸ r),d⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
