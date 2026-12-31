module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Silver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Credit

/-! Medal glitter in haze

For each dawn tag and anchoring panel issue silver effectively using one diadem,
trading at all neighboring terrain tags realized by it. This is how we obtain
a head and uniform rate despite the panel tags (including between different
visits) not needing to all be polynomials of a single parameter. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

namespace Medal

theorem constant {M : Medal g l}
    (ap : M.k.market.aperture = 1/4)
    (cen : M.f.base = g.arcCenter l)
    (deg : M.f.m = g.clock.totalDim / 2)
    (erm : M.cloth = (g.arcCenter l).ermine) : M.Constant := by
  refine ⟨ap, deg, by rw [cen, erm], ?_, ?_⟩
  · rw [cen]
    exact Badger.single _ (g.sash_word l).symm (g.sashMosaic_eq l)
  · rw [erm, deg, g.sash_degree l ((g.arcCenter l).a), Nat.mul_div_cancel_left _ (by decide)]
    exact (g.arcCenter l).ermine_homog

open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [Orientation l.ground.k]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

/-- Uniform gilt. The range of the lantern can depend on `M` and hence,
in applications, the donor. It need not be chosen uniformly across donors,
unlike the rate obtained through `Constant`. -/
theorem rule {M : Medal g l} (c : M.Constant) (silver : M.f.Silver M.k)
    (pay : g.Issues l M.f.made)
    {a : Census} (basic : a.Basic) {u : ℕ} (hi : l.moon a.min ≤ u)
    (por : (l.setting Unit).Portrait) : M.Rule a u := by
  refine ⟨c, ?_, pay⟩
  have late : Late (fun D : Diadem (g.arcRise l) =>
      D.A.T.Fine 1 ∧
      ∀ A : Ordnance (g.arcForm l),
        A.T = D.A.T → A.N = D.A.N → A.D.Portrait → A.Epoch → M.f.Luster M.k A 1) := by
    intro T hT
    obtain ⟨m, v⟩ := silver.anchored (Or.inr hT)
    refine ⟨m, fun D d hm anchor => ⟨d.symm ▸ hT, fun A dt dn => ?_⟩⟩
    exact v A (dt.trans d) (dn.symm ▸ hm) (fun _ => dn.symm ▸ anchor)
  apply (late.lantern basic hi por).mono
  rintro z ⟨b, tags, g, fine, market⟩
  have shine := market b.A rfl rfl g.ready.portrait b.k.epoch
  refine ⟨b, tags, ⟨c, g, fun A dt dn p e => (market A dt dn p e).trade, shine.issues, ?_⟩, fine⟩
  intro σ _ d r U o v y dv priced valid star nonneg nz rp backs
  rw [← c.rate]
  exact shine.trade.award_cheap g.ready.body dv o priced valid star c.homog nonneg nz rp
    (by rw [c.aperture]; exact backs)

end Medal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
