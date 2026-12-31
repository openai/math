module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Sea

import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# From recipe to payout. Work pre-mint here; also used to travel horizontally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

abbrev till (a : Room K r) := Stand.coeff a.raw a.U a.recd

abbrev coin (ρ : Jacquard a M) (Ω : M) (ℓ : Qty) (b : LotBatch a) :
    Row M (till a).C := Stand.due a.raw a.U a.recd ρ Ω ℓ b

abbrev cost {b c : LotBatch a} (f : Tape a.bow.M b c) :=
  mealMap a.U (a.raw.lamp a.recd) f

structure Funds (a : Room K r) : Prop where
  complete : LengthComplete (till a).C
  collects {M : Type} [GeneralizedBooleanAlgebra M] (Ω : M)
      {V : (till a).C} {k : M → Sb V} {μ : M → ℝ} :
    Revenue k μ → Assembly Ω k μ (collect Ω k).β

structure Flat (a : Room K r) (F : Face) : Prop where
  mini {ℓ} {b : LotBatch a} : Buoyant F ℓ b → Mini b
  iso {b c : LotBatch a} {f : Tape a.bow.M b c} {ℓ} :
    Buoyant F ℓ b → Match a.U f → (cost f).IsIso

private def overIso {C : Ac} {X Y : C} {f : Mor X Y} (h : f.IsIso) : X ≅ Y :=
  ⟨f,h.iso.inv,h.iso.hom_inv,h.iso.inv_hom⟩

lemma Flat.calm [Db.Law] {F} (h : Flat a F) : Calm a F where
  mini := h.mini
  iso {_ _ f _} hb hf := by
    exact (a.br.mint.up.mapIso (overIso (h.iso hb hf))).isIso_hom

omit [Serre.Available] in
lemma stampVisa {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {Ω : M} {x y : Row M C}
    {k : M → Sb x.src} {j : M → Sb y.src} {μ : M → ℝ}
    (hx : Assembly Ω k μ x.cash) (hy : Assembly Ω j μ y.cash)
    (f : Mor x.src y.src) (hf : f.IsIso) (g : ∀ i, f.push (k i) ≤ j i) :
    x.Visa y f := by
  have epic := hx.epic hy g hf.epic
  have iso : (act x.cash y.cash f).IsIso := by
    refine Mor.Monic.isIso (len_faithful C |>.monic_of_rk ?_) epic
    rw [(len C).rk_epic epic, hx.attains, hy.attains]
  exact ⟨Row.isoMk (overIso hf) (overIso iso) (hx.comm hy g), rfl⟩

structure Money (ρ : Jacquard a M) (Ω : M) (F : Face) (ℓ : Qty) : Prop where
  rich {b : LotBatch a} :
    Buoyant F ℓ b → (coin ρ Ω ℓ b).Assembled Ω
  slide {b c : LotBatch a} {f : Tape a.bow.M b c} :
    Buoyant F ℓ b → Match a.U f →
      (coin ρ Ω ℓ b).Visa (coin ρ Ω ℓ c) (cost f)

variable {ρ : Jacquard a M} {Ω : M} {F : Face} {ℓ : Qty} {wide : Qty → Prop}

lemma money (p : Funds a) (h : Flat a F)
    (l : Live (station a F) ρ wide) (w : wide ℓ) :
    Money ρ Ω F ℓ := by
  let := p.complete
  obtain ⟨fee,g,_⟩ := l
  constructor
  · rintro b ⟨_,_,_,s⟩
    exact ⟨_, _, p.collects Ω (g.earns w s)⟩
  · intro b c f hb m
    have i := h.iso hb m
    obtain ⟨_,_,_,s⟩ := hb
    have t := m.swell s
    have x := p.collects Ω (g.earns w s)
    have y := p.collects Ω (g.earns w t)
    exact stampVisa x y _ i
      (g.sends w s w t le_rfl (.of_forall fun _ => le_rfl) f)

lemma Money.jackpot [Db.Law] (k : Money ρ Ω F ℓ) (p : Funds a)
    (m : a.br.mint.Good 1) : Jackpot ρ Ω F ℓ where
  rich hb := ⟨till a, a.br.mint.lift, 1, _, m, p.complete, k.rich hb, ⟨Iso.refl _⟩⟩
  slide hb hf := (k.slide hb hf).map _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
