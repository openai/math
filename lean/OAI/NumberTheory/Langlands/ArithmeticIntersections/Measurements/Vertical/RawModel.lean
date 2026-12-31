module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-! Interface to spectral assembly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace Raw

theorem approx_exists (c : Cp p) :
    ∃ v : ℕ → QpBar p, Tendsto (fun i => algebraMap _ (Cp p) (v i)) atTop (𝓝 c) ∧
      (∀ a : QpBar p, c = algebraMap _ _ a → v = fun _ => a) := by
  by_cases hc : c ∈ Set.range (algebraMap (QpBar p) (Cp p))
  · obtain ⟨b,rfl⟩ := hc
    refine ⟨fun _ => b, tendsto_const_nhds, fun a h => ?_⟩
    rw [(algebraMap (QpBar p) (Cp p)).injective h]
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (Cp.denseRange p c)
  choose v hv using hw
  exact ⟨v,(funext hv).symm ▸ ht,fun a h => (hc ⟨a,h.symm⟩).elim⟩

def approx (c : Cp p) : ℕ → QpBar p :=
  (approx_exists c).choose

theorem tendsto_approx (c : Cp p) :
    Tendsto (fun i => algebraMap _ (Cp p) (approx c i)) atTop (𝓝 c) :=
  (approx_exists c).choose_spec.1

@[simp] theorem approx_algMap (a : QpBar p) :
    approx (algebraMap _ (Cp p) a) = fun _ => a :=
  (approx_exists _).choose_spec.2 a rfl

variable (rank : Ω → ℕ)

def sc (c : Cp p) : Raw p Ls := Raw.scalars (fun n => approx c (rank n))

@[simp] theorem sc_algMap (a : QpBar p) :
    (sc rank (algebraMap _ (Cp p) a) : Raw p Ls) = Raw.scalars (fun _ => a) := by
  simp [sc]

@[simp] theorem sc_zero : (sc rank 0 : Raw p Ls) = 0 := by
  rw [← map_zero (algebraMap (QpBar p) (Cp p)), sc_algMap]
  exact map_zero _

@[simp] theorem sc_one : (sc rank 1 : Raw p Ls) = 1 := by
  rw [← map_one (algebraMap (QpBar p) (Cp p)), sc_algMap]
  exact map_one _

end Raw

variable [Finite L] [∀ n, Finite (Ls n)]

/-- Input data for the spectral assembly theorem. -/
abbrev Stage.rawData (D : Stage p N κ) : Assembly.Data p N L where
  W := World D
  Cost := World.Cost
  Z := Raw p Ls
  Live := World.Live
  Read := World.Read
  Holds := World.Holds
  bit := Raw.bit κ
  sc := Raw.sc D.rank
  Rename := Perms Ω
  renameW e w := w.rename e
  renameZ := Raw.rename
  Fixes e w := w.Fixes e

namespace World

variable {D : Stage p N κ} (w : World D)

abbrev Secured := D.rawData.Secured w
abbrev Ray := D.rawData.Ray w
abbrev Val := D.rawData.Val w
abbrev Right := D.rawData.Right w
abbrev Left := D.rawData.Left w
abbrev Compact := D.rawData.Compact w
abbrev Null := D.rawData.Null w

end World
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

