module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Vocal
public import OAI.NumberTheory.HeckeWeil.G.Height

/-!
# Stage output with representation on final rooms
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} [Copies F] {S : Signals F}
variable {P : Type} {ν : P → ℝ}

/-- Synchronized generic web realized in each sky. -/
structure Ensemble (ν : P → ℝ) (r : P → Room S) extends Singer S where
  pos : ∀ v, 0 < ν v
  [tight : AllTight W]
  [triv : TrivialCenter W]
  d (v : P) : Stave toSinger (r v)

attribute [instance] Ensemble.tight Ensemble.triv

variable {r : P → Room S}

@[instance_reducible]
def Ensemble.bare (e : Ensemble ν r) : Bare ν where
  F := F
  pos := e.pos
  X := e.W
  Y v := (r v).W
  R v := (e.d v).R
  solar v := (e.d v).solar
  R_act v g x := by rw [Stave.R, (e.d v).e.act]; rfl
  R_ten v x y := by rw [Stave.R, (e.d v).e.ten]; rfl
  R_stack v I x := by rw [Stave.R, (e.d v).law.stack]; rfl
  R_mix v I g x := by rw [Stave.R, (e.d v).law.mix]; rfl

/-- Stage output. -/
structure Gala (ν : P → ℝ) (r : P → Room S) extends Ensemble ν r where
  h : HeightFn toEnsemble.bare
  good : IsHeight toEnsemble.bare h
  bound {A : F} (x : S.Var A) : h (v x) ≤ ↑(S.cost x)

namespace Gala
variable (g : Gala ν r) {A : F}

@[instance_reducible]
def stage : Stage ν where
  toBare := g.toEnsemble.bare
  h := g.h
  isHeight := g.good

lemma free (x : S.Var A) (hx : S.cost x ≤ 0) : g.stage.h (g.v x) = 0 :=
  le_antisymm ((g.bound x).trans (WithTop.coe_le_coe.mpr hx)) (g.stage.h_nonneg _)

lemma windows [Nonempty P] (h : ∀ v, (r v).W.Windows) : g.stage.Windows := by
  inhabit P
  exact ⟨(g.d default).passage.windows (fun _ => h _), h⟩

end Gala

variable [Fintype P]

/-- For each broadcast and cue, pairings have bounded nonnegative
excess at local rooms (and controlled total), exact in auxiliary. -/
def Soundcheck (ν : P → ℝ) (r : P → Room S) (aux : Room S) : Prop :=
  ∀ {A : F} (z : Broadcast S A) (m : Cue A),
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      aux.pairing z m t = t*c ∧
      (∀ v, t*c ≤ (r v).pairing z m t) ∧
      (∑ v, ν v * ((r v).pairing z m t - t*c)) ≤ z.cost

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
