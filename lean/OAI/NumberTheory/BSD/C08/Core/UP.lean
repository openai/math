module

public import OAI.NumberTheory.BSD.C08.Core.Cheap
public import OAI.NumberTheory.BSD.C04.RLim.Build

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

instance : UFree Rot.up :=
  ⟨_, tendsto_nat_floor_atTop.mono_left Rot.up_le⟩

namespace AC.Bundle

variable {A : AC} (B : A.Bundle)

theorem upParams : RLim.Params Rot.up (fun _ => 1) (fun _ => B.Cut) :=
  .rank (.of_forall fun _ => zero_le_one) isBoundedUnder_const

/-- Rank ultrapower of the generic cut lattice. -/
def UP : Type 1 := B.upParams.target.K

instance : RankLat B.UP := B.upParams.target.lat

def upLim : RLim Rot.up (fun _ => 1) (fun _ => B.Cut) B.UP :=
  B.upParams.target.r

def up (X : ℝ → B.Cut) : B.UP := B.upLim.lim X

def fix (X : B.Cut) : B.UP := B.up fun _ => X

theorem up_surj : Function.Surjective B.up := B.upLim.surj

namespace UP

variable {B}

/-- Representatives, no price guarantee. -/
def rep (x : B.UP) : ℝ → B.Cut := B.upLim.rep x

@[simp] theorem up_rep (x : B.UP) : B.up x.rep = x := B.upLim.lim_rep _

@[elab_as_elim]
theorem induction {P : B.UP → Prop} (x : B.UP) (h : ∀ X, P (B.up X)) : P x :=
  B.upLim.induction x h

end UP

theorem up_bot : B.up (fun _ => ⊥) = ⊥ := B.upLim.lim_bot

theorem up_top : B.up (fun _ => ⊤) = ⊤ := B.upLim.lim_top

theorem up_inf (X Y : ℝ → B.Cut) :
    B.up (fun n => X n ⊓ Y n) = B.up X ⊓ B.up Y :=
  B.upLim.lim_inf _ _

theorem up_sup (X Y : ℝ → B.Cut) :
    B.up (fun n => X n ⊔ Y n) = B.up X ⊔ B.up Y :=
  B.upLim.lim_sup _ _

theorem up_finset_inf {ι : Type*} (s : Finset ι) (X : ι → ℝ → B.Cut) :
    B.up (fun n => s.inf fun i => X i n) = s.inf fun i => B.up (X i) :=
  B.upLim.lim_finset_inf ..

theorem up_finset_sup {ι : Type*} (s : Finset ι) (X : ι → ℝ → B.Cut) :
    B.up (fun n => s.sup fun i => X i n) = s.sup fun i => B.up (X i) :=
  B.upLim.lim_finset_sup ..

theorem up_len (X : ℝ → B.Cut) :
    Tendsto (fun n => len (X n)) Rot.up (𝓝 (len (B.up X))) := by
  simpa only [up, one_mul] using B.upLim.tendsto_len X

theorem up_gap (X Y : ℝ → B.Cut) :
    Tendsto (fun n => gap (X n) (Y n)) Rot.up (𝓝 (gap (B.up X) (B.up Y))) := by
  simpa only [up, one_mul] using B.upLim.tendsto_gap X Y

theorem up_dist (X Y : ℝ → B.Cut) :
    Tendsto (fun n => dist (X n) (Y n)) Rot.up (𝓝 (dist (B.up X) (B.up Y))) := by
  simpa only [up, one_mul, dist_eq_d1] using B.upLim.tendsto_d1 X Y

section

variable {X Y : ℝ → B.Cut}

theorem up_le_iff :
    B.up X ≤ B.up Y ↔ Tendsto (fun n => gap (X n) (Y n)) Rot.up (𝓝 0) := by
  unfold up
  rw [B.upLim.lim_le_iff]
  simp only [one_mul]

theorem up_eq_iff :
    B.up X = B.up Y ↔ Tendsto (fun n => dist (X n) (Y n)) Rot.up (𝓝 0) := by
  unfold up
  rw [B.upLim.lim_eq_iff]
  simp only [one_mul, dist_eq_d1]

theorem up_mono (h : ∀ᶠ n in Rot.up, X n ≤ Y n) :
    B.up X ≤ B.up Y :=
  B.upLim.lim_mono h

theorem up_congr (h : X =ᶠ[Rot.up] Y) : B.up X = B.up Y :=
  B.upLim.lim_congr h

end

theorem up_const (X : B.Cut) : B.up (fun _ => X) = B.fix X := rfl

@[simp] theorem fix_bot : B.fix ⊥ = ⊥ := B.up_bot

@[simp] theorem fix_top : B.fix ⊤ = ⊤ := B.up_top

@[simp] theorem fix_inf (X Y : B.Cut) : B.fix (X ⊓ Y) = B.fix X ⊓ B.fix Y :=
  B.up_inf (fun _ => X) (fun _ => Y)

@[simp] theorem fix_sup (X Y : B.Cut) : B.fix (X ⊔ Y) = B.fix X ⊔ B.fix Y :=
  B.up_sup (fun _ => X) (fun _ => Y)

@[simp] theorem len_fix (X : B.Cut) : len (B.fix X) = len X :=
  tendsto_nhds_unique (B.up_len fun _ => X) tendsto_const_nhds

@[simp] theorem gap_fix (X Y : B.Cut) : gap (B.fix X) (B.fix Y) = gap X Y :=
  tendsto_nhds_unique (B.up_gap (fun _ => X) (fun _ => Y)) tendsto_const_nhds

@[simp] theorem dist_fix (X Y : B.Cut) : dist (B.fix X) (B.fix Y) = dist X Y :=
  tendsto_nhds_unique (B.up_dist (fun _ => X) (fun _ => Y)) tendsto_const_nhds

@[simp] theorem fix_le {X Y : B.Cut} : B.fix X ≤ B.fix Y ↔ X ≤ Y := by
  rw [← gap_eq_zero, gap_fix, gap_eq_zero]

theorem isometry_fix : Isometry B.fix :=
  Isometry.of_dist_eq B.dist_fix

theorem fix_injective : Function.Injective B.fix :=
  B.isometry_fix.injective

@[simp] theorem fix_inj {X Y : B.Cut} : B.fix X = B.fix Y ↔ X = Y :=
  B.fix_injective.eq_iff

theorem len_top_UP : len (⊤ : B.UP) = B.rank := by
  rw [← B.fix_top, len_fix]
  exact B.fiber.len_top

@[simp] theorem total_UP : total B.UP = B.rank := B.len_top_UP

end AC.Bundle
end OAI.NumberTheory.BSD
