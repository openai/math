module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Glint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Fixes.Match
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Returning to lag income
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}


section
variable {b : s.Tables} {r : Q.RHitch R} {f : Q.film.Fountain D}
    {m : Multiplier} {n : ℕ} {c : Face} {a : Q.film.Tariff D}

private lemma spray_return {y y'} {t : Terrain Q.scope y} {t' : Terrain Q.scope y'}
    (eq : (⟨_,t⟩ : Sigma (Terrain Q.scope)) = ⟨_,t'⟩)
    (h : (t.venue.quake n).SoundWave) (h' : (t'.venue.quake n).SoundWave)
    {z z'} (ret : ∃ e, z' = MarkCH.transfer (Q.scope.setting Unit).wtRep e z) :
    (∀ᶠ k in atTop, (f.spray (b.sunlit _ h c t.sched) t k).income () (degree g) 0 z =
      a.fee c c t k) →
    (∀ᶠ k in atTop, (f.spray (b.sunlit _ h' c t'.sched) t' k).income () (degree g) 0 z' =
      a.fee c c t' k) := by
  cases eq
  obtain ⟨_,rfl⟩ := ret
  exact id

omit [BM (Space Q.scope.ground.k)] [WTProgram (Q.scope.roster Unit)] in
private lemma claim_return {i : R.Pad mainU}
    {y y'} {t : Terrain Q.scope y} {t' : Terrain Q.scope y'}
    (eq : (⟨_,t⟩ : Sigma (Terrain Q.scope)) = ⟨_,t'⟩) :
    Q.rClaim r a (fun _ => m) c c (fun _ => t') i =
      Q.rClaim r a (fun _ => m) c c (fun _ => t) i := by
  cases eq; rfl

end

variable [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]

variable {p : AbsPlan g K} {x y : Palette g.clock mainU} {i j : R.Pad mainU}
    {X Y : Col → g.clock.Color} {l u : Fold g.d.Leg}
variable [WTBasicAPI (Q.scope.roster Unit)]
variable {b : s.Tables} {border : Legend.Patch Q.scope}
    {r : Q.RHitch R} {f : Q.film.Fountain D} {m : Multiplier} {n : ℕ}
    {a : Ticket Q.scope → Q.film.Tariff D}

namespace Glint

variable {turns : States Q.scope roots}
    {k : g.d.High → ℤ}

lemma reflect (h : Glint b border r f a m n)
    (w : Aim d (g.d.highFold k) (g.d.highFold k) X p R n x i)
    (fixed : g.Fixes (d.frobs k))
    (eq : g.clock.fold d.p (g.d.highFold k) ∘ X = Y)
    {z v} (ret : Returns turns k z v)
    (M) :
    beam b r f turns p.vista (g.d.highFold k) m X x.shape i M z =
      RClaim r (a v) p m x.shape i k Y M := by
  let l := g.d.highFold k
  let t := ray d l l X
  have moves :
      (⟨_,g.plainLag Q.scope k Y⟩ : Sigma (Terrain Q.scope)) =
        ⟨_,t.terrain Q⟩ := by
    subst Y
    exact fixed.bankMatches Q.scope h.theta X
  have sold := h.sells w.look.slots (lagCoupon h.theta fixed (h.eligible w) eq n) v
  have priced := h.dawn.rate t w.aims rfl (h.face w) ((h.eligible w).state h.subscribe)
    (clew turns l z) (a v)
    (spray_return (n := n) moves (lagSound _ _ _ _) (sound Q.scope l l) ret sold)
  rw [claim_return moves] at priced
  have income := congrFun priced M
  rw [beam, salary_apply]
  refine (congrArg ((scale d.p p.vista.r l : ℂ) * ·) income).trans ?_
  let C := Q.rClaim r (a v) (fun _ => m) x.shape x.shape (fun _ => g.plainLag Q.scope k Y) i M
  let A := g.amp (p.vista.r - l.lag d.p)
  let B := t.cost p.vista
  change ((A * B : ℝ) : ℂ) * (B⁻¹ • C) = A • C
  have nz : B ≠ 0 := (g.clock.vol_pos _).ne'
  rw [← Complex.real_smul, smul_smul, mul_assoc, mul_inv_cancel₀ nz, mul_one]

end Glint

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
