module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.DiscDensity
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.HalfRadius
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.SmoothAssignment
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-! The low row gives the required market estimates. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

open LowEnergy

section
variable [M : World]

abbrev SystemData (i : Ix) := ★(i.α → ℤ)

abbrev CellPath (i : Ix) := ★(ℂ → Matrix i.α i.α ℂ)

abbrev eval {i : Ix} (g : CellPath i) (z : ★ℂ) :
    Band.IMat i i ℂ := ☆(g z)

variable [Arith M] {a : ★ Arena} {i : Ix}

abbrev Enough (k : ★ℝ) (g : CellPath i) (p : SystemData i) :=
  ☆(Frame g p ((k^12)⁻¹))

abbrev Stock (k c : ★ℝ) (p : SystemData i) (f : Files a rig i) :=
  ☆(LowEnergyBounds f p k 50 (Real.exp (c*k)))

end

lemma edge_X : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c) (P l r : ℤ),
    l ≤ P → r - 1 ≤ l →
    (cellAt e.W (l,-P)).X (cellAt e.W (r,-P)) ≤ k := by
  eventually M =>
  intro _ k β a c e P l r h t
  rcases le_or_gt r l with b|b
  · exact (e.lowX (show (r,-P) ≤ (l,-P) from ⟨b,le_rfl⟩) (by dsimp; omega)).lt e.huge_k |>.le
  · obtain rfl : r = l+1 := by omega
    exact (e.rightX ..).lt e.huge_k |>.le

lemma lowQ : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (P : ℕ),
    ∃ q, Codes I (fun _ => -(P:ℤ)) q := by
  eventually M =>
  intro I _ _ P
  obtain ⟨q,r⟩ := ‡(asVec_surjective ℤ) I (fun _ => ((-(P:ℤ) : ℤ) : ★ℤ))
  exact ⟨q,r.symm⟩

lemma stock : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Finite I]
    {P d p q}, InScale P d → Codes I d p → Codes I (fun _ => -(P:ℤ)) q →
    Stock k (c : ★ℝ) p (notate I e.W p q) := by
  eventually M =>
  intro _ k β a c e I _ _ P d p q h b t
  let f := notate I e.W p q
  have B (i) : f (toIx I i) = cellAt e.W (d i,-P) := by
    change _ = cell e.W (d i) (((fun _ : I => -(P:ℤ)) i : ℤ) : ★ℤ)
    rw [congrFun b i,congrFun t i]
    unfold f notate
    lin_transfer; rfl
  have dial : ∀ i, (f i).GridParameters 50 := by
    rw [(toIx I).surjective.forall]
    intro i; rw [B]; exact e.dials _
  have alive : ∀ i, (f i).Viable := by
    rw [(toIx I).surjective.forall]
    intro i; rw [B]; exact (e.sound _).viable

  have := ixOf_finite I
  have speed := e.speed f (by
    rw [(toIx I).surjective.forall]
    exact fun i => ⟨_,(B i).symm⟩)
  have price : ∀ i j : (ixOf I).E, ☆(p j) - 1 ≤ ☆(p i) → (f i).X (f j) ≤ k := by
    intro i j
    obtain ⟨i,rfl⟩ := (toIx I).surjective i
    obtain ⟨j,rfl⟩ := (toIx I).surjective j
    have val (r) : ☆(p ⬡(toIx I r)) = (d r : ★ℤ) := by
      rw [congrFun b r]; lin_transfer; rfl
    rw [B,B,val,val]
    intro l; exact ‡edge_X e P _ _ (h i).2 (by exact_mod_cast l)
  have nn := e.huge_k.nonneg
  change Stock k c p f
  transfer [nn,dial,alive,speed,price]
  exact ⟨nn,(Real.exp_pos _).le,fun i => (alive i).2,speed,price,dial⟩

lemma shows_fill : ∀ᵂ M, ∀ [BandRules M] {i : Ix} [Finite i.E] {a k}, ComesFromEngine a → Huge k →
    ∀ {c : ℕ} {p} {g : CellPath i} {f : Files a rig i}, 1 ≤ c →
      Stock k c p f → Enough k g p → f.stack.Viable →
      ∃ u : Belt a rig i, u.Tight ∧ (∀ w, u w = f.stack.play (eval g w.z)) ∧
        ∀ z, cnorm z ≤ 1/2 → (encircle u z).rd (f.stack.play (eval g z)) ≤ 1 := by
  obtain ⟨d,H⟩ := threshold
  eventually M =>
  intro _ i _ a k w hk c p g f l m e v
  have c₁ : (1:★ℝ) ≤ c := by exact_mod_cast l
  have c₂ := ((Limited.natCast c).lt hk).le
  have card := (i.standard.limited.lt hk).le
  have big := ((‡(standard_fixed d)).limited.lt hk).le
  transfer [w,m,e,v,c₁,c₂,card,big]
  obtain ⟨u,rfl⟩ := w
  obtain ⟨t,b,s,r⟩ := H (e := u) big card c₁ c₂ e m v.1
  exact ⟨t,s,b,r⟩

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
