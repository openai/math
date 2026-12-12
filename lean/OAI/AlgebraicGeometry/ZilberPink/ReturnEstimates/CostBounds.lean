module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ExactLocus
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.TierScales
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.IndexSet

/-!
# Simple payment lemmas
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

section native

theorem Root.Size.mono {ι : Type} {r : Root ι} {d h d' h' : ℝ} (hs : r.Size d h)
    (hd : d ≤ d') (hh : h ≤ h') : r.Size d' h' :=
  fun i => (hs i).mono hd hh

end native

theorem RootPay.unit :
    ∀ᵂ M, ∀ {l : Tier}, Sound l →
      ∀ {i : Ix} {r : Chart i}, RootPay l r →
        ∃ d h, l.wide d ∧ l.high h ∧ 1 ≤ d ∧ 1 ≤ h ∧ ☆(r.Size d h) := by
  eventually M =>
  rintro l g i r ⟨d,h,hd,hh,hs⟩
  refine ⟨_,_,g.wide.max hd g.wide.one,g.high.max hh g.high.one,
    le_max_right ..,le_max_right ..,?_⟩
  transfer [hs]; exact hs.mono (le_max_left ..) (le_max_left ..)

theorem RootPay.step :
    ∀ᵂ M, ∀ {l l' : Tier}, Sound l → Step l l' →
      ∀ {i : Ix} {r : Chart i}, RootPay l r → RootPay l' r := by
  eventually M =>
  intro l l' g e i r hr
  obtain ⟨_,_,hd,hh,hd0,hh0,hs⟩ := ‡RootPay.unit g hr
  exact ⟨_,_,e.wide hd (zero_le_one.trans hd0),e.high hh (zero_le_one.trans hh0),hs⟩

theorem RootPay.complexity :
    ∀ᵂ M, ∀ {l : Tier}, Strong l →
      ∀ {i : Ix} {r : Chart i}, RootPay l r →
        ∀ {Z : ★ (Set (i.α → ℂ))}, ☆(r.Represents Z) →
          l.high ☆(ReturnEstimates.complexity Z : ℝ) := by
  eventually M =>
  intro l g i r hr Z hZ
  obtain ⟨d,h,hd,hh,hd0,_,hs⟩ := ‡RootPay.unit g.toSound hr
  have b := g.high.max (g.lift hd (zero_le_one.trans hd0)) hh
  apply g.high.lower (g.high.add b g.high.one) (by transfer; positivity)
  transfer [hd0, hs, hZ]
  exact (Nat.cast_le.mpr (hZ.complexity_le <| hs.mono
    ((le_max_left d h).trans (Nat.le_ceil _))
    ((le_max_right d h).trans (Nat.le_ceil _)))).trans
      (Nat.ceil_lt_add_one (by positivity)).le

theorem Pays.step [M : World] [Arith M] [Book M] {l l' : Tier}
    {i : Ix} {x : Space i} (h : Pays l x) (e : Step l l') : Pays l' x :=
  fun j => (h j).step e

theorem Pays.proj :
    ∀ᵂ M, ∀ {l : Tier} {i k : Ix} (π : ★ (k.α → i.α))
      {x : Space i}, Pays l x → ∀ {y : Space k}, ☆(y = x ∘ π) → Pays l y := by
  eventually M =>
  intro l i k π x hx y hy j
  obtain ⟨a,e⟩ : ∃ a, atIdx y j = atIdx x a := by transfer [hy]; rw [hy]; exact ⟨_,rfl⟩
  exact e ▸ hx a

theorem pays_join :
    ∀ᵂ M, ∀ {l : Tier} {i k : Ix} {x : Space (i.sum k)},
      Pays (i := i) l ☆(x ∘ Sum.inl) → Pays (i := k) l ☆(x ∘ Sum.inr) → Pays l x := by
  eventually M =>
  intro l i k x hi hk j
  rcases show (∃ a, atIdx x j = atIdx (i := i) ☆(x ∘ Sum.inl) a) ∨
      (∃ a, atIdx x j = atIdx (i := k) ☆(x ∘ Sum.inr) a) from by
      transfer
      cases j
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inr ⟨_,rfl⟩ with ⟨a,e⟩|⟨a,e⟩
  · exact e ▸ hi a
  · exact e ▸ hk a

theorem MatchedSample.proj :
    ∀ᵂ M, ∀ {u : ★ ℝ} {i k : Ix} (π : ★ (k.α → i.α))
      {x x' : Space i}, MatchedSample u x x' →
      ∀ {y y' : Space k}, ☆(y = x ∘ π) → ☆(y' = x' ∘ π) → MatchedSample u y y' := by
  eventually M =>
  rintro u i k π x x' ⟨a,h⟩ y y' e e'
  refine ⟨a,fun j => ?_⟩
  obtain ⟨c,hc,hc'⟩ : ∃ c, atIdx y j = atIdx x c ∧ atIdx y' j = atIdx x' c := by
    transfer [e, e']; rw [e,e']; exact ⟨_,rfl,rfl⟩
  rw [hc,hc',h]

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
