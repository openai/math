module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Hue
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Resolve

/-!
# Folding a bank
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable (l : g.setup.Scope p)
variable {v : Visit g K} {f : Face} {x : Col → g.clock.Color}

lemma Visit.OK.same_fold (h : v.OK) (p : ℕ) :
    g.clock.fold p v.l = g.clock.fold p v.r := by
  rcases h.wall with e|e
  · rw [e]
  unfold ClockData.fold Fold.lag
  rw [e.1]

lemma Visit.OK.bank_strict (h : v.OK) (hp : p = v.d.p) {t} (hv : v.Fits t) :
    g.clock.Strict ((g.shape l v.l v.r).order (g.bankSide p v.l v.r t))
      (g.clock.fold p v.l t) ∧
    g.clock.Spread (Real.log p) (g.clock.fold p v.l t) := by
  subst p
  by_cases he : g.clock.Chamber v.d.p v.l t
  · rw [show g.bankSide v.d.p v.l v.r t = false by simp [Config.bankSide,he]]
    exact ⟨he.strict,he.spread⟩
  · have hr := hv.resolve_left he
    have dne : v.l ≠ v.r := fun e => he (e.symm ▸ hr)
    rw [show g.bankSide v.d.p v.l v.r t = true by simp [Config.bankSide,he,dne], h.same_fold]
    exact ⟨hr.strict,hr.spread⟩

lemma Visit.OK.bank_climate (h : v.OK) (hp : p = v.d.p)
    {z : g.setup.clock.Panel → StringTag p} {Z : I → g.setup.clock.Panel → StringTag p}
    {X : I → Col → g.clock.Color}
    (hv : ∀ a ∈ f, v.Fits (x a))
    (colors : ∀ a ∈ f, ∀ᶠ i in U.f, X i a = x a)
    (legal : (⟨g.shape l v.l v.r,z⟩ : l.Quake).Legal)
    (std : (⟨g.shape l v.l v.r,z⟩ : l.Quake).Standard)
    (tags : ∀ d, ∀ᶠ i in U.f, TagSynch d (Z i) z) :
    Terrain.Climate U f (fun i => g.bank l v.l v.r (Z i) (X i)) (g.bank l v.l v.r z x) where
  chamber a ha := h.bank_strict l hp (hv a ha)
  legal _ _ := legal
  standard _ _ := std
  venue _ _ j d := (tags d).mono fun _ h => h j
  side a ha := (colors a ha).mono fun _ => congrArg (g.bankSide p v.l v.r)
  colors a ha := tendsto_const_nhds.congr' ((colors a ha).mono fun _ e =>
    congrArg (g.clock.fold p v.l) e.symm)

lemma Visit.OK.legal (h : v.OK) :
    (⟨g.shape l v.l v.r,g.tags p v.l.turn⟩ : l.Quake).Legal := by
  rcases h.wall with e|e
  · rw [e]
    exact g.shape_legal l _ _
  exact g.legal_wall l _ _ e

lemma Visit.OK.divided (h : v.OK) :
    (⟨g.shape l v.l v.r,g.tags p v.l.turn⟩ : l.Quake).Divided := by
  rcases h.wall with e|⟨-,w,i,j,s,h₁,h₂,hne⟩
  · rw [e]
    exact .inl rfl
  exact .inr ⟨i, j, ⟨w,s,h₁,h₂⟩, fun e => hne ((Coil.hue_anti p).injective e)⟩

lemma Visit.OK.fits (h : v.OK) (hp : p = v.d.p)
    (hv : ∀ a ∈ f, v.Fits (x a)) :
    (g.bankVisit l v x).Fits f where
  legal := {
    chamber := fun a ha => h.bank_strict l hp (hv a ha)
    legal := fun _ _ => h.legal l
    standard := fun _ _ => g.tags_standard l _ _
  }
  openQ _ _ := (h.legal l).orders
  dividedQ _ _ := h.divided l

lemma Visit.OK.fitting (h : v.OK) (hp : p = v.d.p)
    {X : I → Col → g.clock.Color}
    (hv : ∀ a ∈ f, v.Fits (x a))
    (colors : ∀ a ∈ f, ∀ᶠ i in U.f, X i a = x a) :
    Terrain.Fitting U f (fun i => g.bankVisit l v (X i)) := by
  refine ⟨g.bankVisit l v '' {y | ∀ a ∈ f, y a = x a}, ⟨?_,?_⟩, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact h.fits l hp (fun a ha => by rw [hy a ha]; exact hv a ha)
  · intro J U T t
    exact ⟨_, ⟨x,fun _ _ => rfl,rfl⟩, {
      toLegal := (h.fits l hp hv).legal
      venue := fun _ _ _ _ => t.mono fun i hi => by
        obtain ⟨y,_,e⟩ := hi
        dsimp only
        rw [← e]
        simp only [Config.bankVisit, Config.bank, sub_self]
        exact zero_mem _
      side := fun a ha => t.mono fun i hi => by
        obtain ⟨y,hy,e⟩ := hi
        rw [← e]
        exact congrArg (g.bankSide p v.l v.r) (hy a ha)
      colors := fun a ha => tendsto_const_nhds.congr' (t.mono fun i hi => by
        obtain ⟨y,hy,e⟩ := hi
        dsimp only
        rw [← e]
        exact congrArg (g.clock.fold p v.l) (hy a ha).symm)
    }⟩
  · exact (eventually_all.mpr fun a : f => colors a.1 a.2).mono
      fun i hi => ⟨X i, fun a ha => hi ⟨a,ha⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
