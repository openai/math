module
public import OAI.NumberTheory.EllipticRank.Flux.Embed
public import OAI.NumberTheory.EllipticRank.Flux.Security

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Seat

/-- Price cap and monotonicity (on safe cuts, through fee scale), with
  seat dimension moderate at pay scale. Holds through `Big` by embedding and additivity. -/
structure Rated (a : p.Seat) : Prop where
  mass : payScale.Mod a.X.dim.val
  cap (j) : a.price j ⊤ ≤ (p.target j / 1000) * a.X.dim
  mono (j) {U V} : a.Safe U → a.Safe V → U ≤ V →
    (a.price j U).val ≤ₐ[feeScale.v] (a.price j V).val

theorem mono_of_embed {a : p.Seat} (e : Embed a (p.deck Big)) (j : p.tests)
    {U V} (u : a.Safe U) (v : a.Safe V) (le : U ≤ V) :
    (a.price j U).val ≤ₐ[feeScale.v] (a.price j V).val := by
  rw [← e.score (score_price j) U, ← e.score (score_price j) V]
  have s {W} (w : a.Safe W) : p.Sync (e.f.image W) := by
    apply Safe.sync
    rw [Safe, neg_inj.mp (e.score score_security W)]
    exact w
  exact p.ok.price_mono j (s u) (s v) (e.f.image_mono le)

theorem pow_price_top (a : p.Seat) (j : p.tests) :
    (a.pow I).price j ⊤ = z.G.res (hcard I) * a.price j ⊤ := by
  simpa only [HX.Obj.Sub.pow_top] using (score_price j).pow a ⊤ I

end Seat

theorem Seat.pow_mass (a : p.Seat) :
    (a.pow I).X.dim = z.G.res (hcard I) * a.X.dim := by
  simpa only [one_mul,HX.Obj.Sub.pow_top,HX.Obj.Sub.dim_top] using
    (Score.dim_rate 1).pow a ⊤ I

theorem base_rated (p : Job m) : p.base.Rated where
  mass := by change payScale.Mod p.V.dim.val; xrtrop
  cap j := by
    have h : (p.base.pow Big).price j ⊤ ≤ _ * (p.base.pow Big).X.dim := p.ok.price_top j
    rw [Seat.pow_price_top,Seat.pow_mass,mul_left_comm] at h
    exact le_of_mul_le_mul_left h (by rw [Big,hcard_hFin]; xrtrop)
  mono j {_ _} := by
    have h : 0 < EjN 12 := by exact_mod_cast (show (0 : ℝˢ) < EjN 12 by xrtrop)
    have ne : Nonempty Big := by unfold Big; standardize with h; exact ⟨⟨0,h⟩⟩
    exact Seat.mono_of_embed (.single p.base ne.some) j

theorem deck_rated (p : Job m) (hI : hcard I ≤ hcard Big) : (p.deck I).Rated where
  mass := by
    rw [deck,Seat.pow_mass]
    rw [Big,hcard_hFin] at hI
    xrtrop [p.base_rated.mass, show (hcard I : ℝˢ) ≤ EjN 12 by exact_mod_cast hI]
  cap j := by
    rw [deck,Seat.pow_price_top,Seat.pow_mass,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (p.base_rated.cap j) (by xrtrop [z.G.small_mod I])
  mono j := Seat.mono_of_embed (Embed.by_hcard p.base hI).some j
