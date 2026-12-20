module

public import OAI.NumberTheory.BSD.C02.Compare.Bench
public import OAI.NumberTheory.BSD.C02.Sync.Result
import OAI.NumberTheory.HeckeWeil.G.ResetProof

/-!
# Padding to a stage and installing one height

While still using a finite measured set, we want the framework
of *all* places; this lets us eventually vary the set. Use copies
of the generic as the missing locals. Heights reset successfully
because the extra charge terms for solar tests are exactly zero.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open HeckeWeil AR G Sync

variable {B : Bench} {M : Mesh B.wt} {T : Frame} [Copies T]
  {D : Persona M T}

/-- Package of data for one place. -/
structure Terminal (X : Web T) [Lat X] [Blocks X] [Conic X] where
  Y : Web T
  [lat : Lat Y]
  [blocks : Blocks Y]
  R : ∀ {A}, X A → Y A
  solar {A} : AxialSolar (R (A := A))
  R_act {A C} (g : A ⟶ᵍ C) (x : X A) : R (g ▷ᵍ x) = g ▷ᵍ R x
  R_ten {A C} (x : X A) (y : X C) : R (x ⊗ᵍ y) = R x ⊗ᵍ R y
  R_stack {A} (I : Slots) (x : I → X A) : R (stack I x) = stack I (fun i => R (x i))
  R_mix {A} (I : Slots) (g : I.GLQ) (x : X (T.copy I ▣ A)) : R (mix I g x) = mix I g (R x)

attribute [instance] Terminal.lat Terminal.blocks

variable (E : Result D)

abbrev measured (v : B.V) : Terminal E.X where
  Y := E.Y v
  R := E.beam.R v
  solar := E.beam.solar v
  R_act := E.beam.R_act v
  R_ten := E.beam.R_ten v
  R_stack := E.beam.R_stack v
  R_mix := E.beam.R_mix v

abbrev home : Terminal E.X where
  Y := E.X
  R := id
  solar := ⟨isSolar_id, fun _ _ => rfl⟩
  R_act _ _ := rfl
  R_ten _ _ := rfl
  R_stack _ _ := rfl
  R_mix _ _ _ := rfl

def terminal (v : B.F.Pl) : Terminal E.X :=
  open Classical in if h : v ∈ B.S then measured E ⟨v,h⟩ else home E

theorem here (v : B.V) : terminal E v = measured E v :=
  dite_eq_left v.2

theorem away {v : B.F.Pl} (hv : v ∉ B.S) : terminal E v = home E :=
  dite_eq_right hv

@[implicit_reducible] def pad : Bare B.F.wt where
  F := T
  pos := B.F.wt_pos
  X := E.X
  Y v := (terminal E v).Y
  R v := (terminal E v).R
  solar v := (terminal E v).solar
  R_act v := (terminal E v).R_act
  R_ten v := (terminal E v).R_ten
  R_stack v := (terminal E v).R_stack
  R_mix v := (terminal E v).R_mix

private theorem testable {A} {m : (pad E).X A} (h : (pad E).Testable m) : E.bare.Testable m := by
  induction h with
  | anchor => exact .anchor ..
  | act _ _ ih => exact .act _ ih
  | ten _ _ a b => exact .ten a b
  | stack _ _ ih => exact .stack _ ih
  | mix _ _ _ ih => exact .mix _ _ ih

private theorem fee {A} (x m : E.X A) (s : Finset B.F.Pl) :
    ∃ t, (pad E).fee s x m (fun v => (pad E).R v m) =
      E.bare.fee t x m (fun v => E.bare.R v m) := by
  classical
  refine ⟨s.subtype (· ∈ B.S), ?_⟩
  symm
  unfold Bare.fee
  let f (v : B.F.Pl) := B.F.wt v * (charge (terminal E v).R x ((terminal E v).R m) - pair x m)
  change _ = ∑ v ∈ s, f v
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := B.S)) (f := f)]
  · apply Finset.sum_bij (fun v _ => v.val)
    · exact fun v hv => Finset.mem_inter.mpr ⟨Finset.mem_subtype.mp hv,v.2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨a,b⟩
      exact ⟨⟨v,b⟩, Finset.mem_subtype.mpr a,rfl⟩
    · intro v _
      unfold f
      rw [here]
      rfl
  · intro v hv hn
    have h : v ∉ B.S := fun hv' => hn (Finset.mem_inter.mpr ⟨hv,hv'⟩)
    unfold f
    rw [away E h]
    change _ * (charge id x m - _) = 0
    rw [charge_id, sub_self, mul_zero]

private theorem feasible : Feasible (pad E).tests E.quotes where
  zero := E.feasible.zero
  ticks := E.feasible.ticks
  ten := E.feasible.ten
  fee_le := by
    rintro A x a hx s _ m _ ⟨hm,rfl⟩
    obtain ⟨t,h⟩ := fee E x m s
    rw [h]
    exact E.feasible.fee_le hx (Finset.empty_subset t) ⟨testable E hm,rfl⟩

theorem has_height :
    ∃ h : HeightFn (pad E), IsHeight (pad E) h ∧
      ∀ {A} {x : D.Family A} {b}, D.Quote x b → h (E.name x) ≤ ↑b := by
  obtain ⟨h,hh,_,q⟩ := resetAPI.exists_height (feasible E)
  exact ⟨_,hh,fun hx => q (E.honor hx)⟩

@[implicit_reducible] def landed : Stage B.F.wt where
  toBare := pad E
  h := (has_height E).choose
  isHeight := (has_height E).choose_spec.1

theorem ticket {A} {x : D.Family A} {b} (hx : D.Quote x b) :
    (landed E).h (E.name x) ≤ ↑b :=
  (has_height E).choose_spec.2 hx

theorem free {A} {x : D.Family A} (hx : D.Quote x 0) {t : ℝ} (ht : 0 ≤ t) :
    (landed E).h (dil t (E.name x)) = 0 := by
  have h : (landed E).h (E.name x) = 0 :=
    le_antisymm (ticket E hx) ((landed E).arith.nonneg _)
  rw [(landed E).arith.homog ht, h, mul_zero]

theorem windowed (hg : Windows E.X) (hl : ∀ v, Windows (E.Y v)) :
    Windowed (landed E).toBare where
  generic := hg
  loc v := by
    change Windows (terminal E v).Y
    by_cases hv : v ∈ B.S
    · rw [here E ⟨v,hv⟩]
      exact hl _
    · rw [away E hv]
      exact hg

end OAI.NumberTheory.BSD.C02.Landing
