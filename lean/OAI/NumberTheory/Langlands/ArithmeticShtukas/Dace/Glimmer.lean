module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Acorn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.GlassLaw.Glass
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Synchronized scans through a mirror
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

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}

lemma even_ocean (a : Room K r) (t : Twin) : (ocean a t).Even := by
  intro i
  exact (a.br.salt i).armor.scale ()

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

lemma plugged (t : Twin) (u : Arc e g) : (bridge e t).Plugged :=
  (bridge e t).plugged_of_even u.whole (even_ocean _ _) (even_ocean _ _)

lemma mirror_complete [a.U.CI] (e : Link a o) (t : Twin) :
    LengthComplete (mirror e t).C := by
  dsimp only [mirror, Flash.combined, Heart.step]
  infer_instance

structure Beam (a : Room K r) (t : Twin) (N : Metal) (T : Type) where
  read : T → (jointDock a t).D.Obj ⥤ N.C.Obj

abbrev Beam.scan {N : Metal} {T : Type} (b : Beam a t N T) (hi : Filter T) :
    Scanner (jointDock a t).D := ⟨_, _, b.read, hi⟩

def Sync (W : u.Awake t.face (joint r)) (σ : Strait t)
    (v : JointWord a t) (n : Mint (mirror e t)) : Prop :=
  ∃ (T : Type) (hi : Filter T) (l : Beam a t n.metal T) (r : Beam o t n.metal T),
    (l.scan hi).Good ∧ (r.scan hi).Good ∧
    ∀ᶠ p in hi, ∃ (x : Visit σ v (front (plugged t u) n))
      (y : Visit σ (W.echo v) (back n)),
      Calculates W _ n x y ∧
      Nonempty (x.win.look ≅ l.read p) ∧ Nonempty (y.win.look ≅ r.read p)

variable [WakeLaw] [Db.Law] [S.Pulls] [a.U.CI] [o.U.CI]
    [PrismLaw] [Probe.PricingAPI] [InkLaw] [Rollout.Tools] [MedalLaw]
    (W : u.Awake t.face (joint r))

theorem parallel [MintLaw] (v : JointWord a t) (k : Ticket e σ ρ τ)
    (a₀ : Abundant σ ρ Ω) (o₀ : Abundant σ τ Ω)
    (s : ∀ n : Mint (mirror e t), n.Good 1 → Sync W σ v n) :
    Parallel (F := (e.pass t.face (joint r)).h) σ
      (w := W.echo v) (v := v) (W.start v (.unit g)) ρ τ Ω := by
  obtain ⟨n,h⟩ := MintLaw.rich (mirror e t)
  obtain ⟨_,_,_,_,l,r,j⟩ := s n h.toGood
  refine ⟨⟨_,l,j.mono ?_⟩, _,r,j.mono ?_⟩
  · rintro _ ⟨x,_,_,hx,_⟩
    exact ⟨x.win,hx⟩
  rintro _ ⟨x,y,c,_,hy⟩
  have := mirror_complete e t
  exact ⟨x.win,y.win,agree_of_calculates W k a₀ o₀ _ n x y c,hy⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
