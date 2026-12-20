module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Transfer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Row

/-!
# The unused (vacuum) side

The same thin negative slice embeds in the vacuum with almost full dimension;
W-detection supplies the injectivity needed by Coding.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Jet Panel Board Coding

variable {R : ℕ} [NeZero R]

/-- Chart on the pre-push scalar band. -/
def chart (m w R : ℕ) [NeZero R] :
    Band k (Mark d) (R*m) (R*w) ≃ₗ[k] (Digit R × Unit → Band k (Mark d) m w) where
  toFun x := splitBand R m w (fun _ ↦ x)
  map_add' x y := map_add (splitBand R m w) (fun _ ↦ x) (fun _ ↦ y)
  map_smul' r x := map_smul (splitBand R m w) r (fun _ ↦ x)
  invFun z := (splitBand R m w).symm z ()
  left_inv x := by simp
  right_inv z := (splitBand R m w).apply_symm_apply z

variable {m : ℕ} (P : Panel k d)

/-- Construct the coding vacuum. -/
def vault (n T b w wc : ℕ) (V : (P.D m).TB (Digit R × Unit)) :
    Coding.Vault k (Band k (Mark d) m w)
      (Band k (Mark d) (R*m) (R*w)) (Digit R × Unit) where
  act := boost R
  chart := chart m w R
  vac := P.slot T (digitMargin R b) w V
  N := input P (R*m) n ((R:ℤ)*b) (R*w) wc
  Nplus := input P (R*m) n ((R:ℤ)*b) (R*w) (wc+R*T)
  e := lamp .W

variable {P} {n T b w t wc : ℕ} {V : (P.D m).TB (Digit R × Unit)}

lemma vault_vert {x} :
    let v := vault P n T b w wc V
    v.chart x ∈ v.vac.V ↔ x.Vert ((R:ℤ)*b) := by
  exact (splitBand_vertical R b (fun _ : Unit ↦ x)).trans (by simp)

lemma Stitch.vacuum (h : Stitch P (P.more (t+n^3) 1) V) {x} :
    chart m w R x ∈ P.horSide (digitMargin R b) w V ↔
      x ∈ high P (R*m) n ((R:ℤ)*b) (R*w) t :=
  h b w (fun _ ↦ x)

lemma Transfer.vacuumPlus {U}
    (h : Transfer P U (P.more (t+n^3) 1) V) (T : ℕ) :
    Stitch P (P.more (t+R*T+n^3) 1) (P.more T V) := by
  rw [Nat.add_right_comm,more_add]
  exact h.more T

variable [ExpansionLaw]

private lemma inj (h : Stitch P (P.more (t+n^3) 1) V)
    (hd : P.WDetect (digitMargin R b) w V)
    (x) (hx : x ∈ input P (R*m) n ((R:ℤ)*b) (R*w) t)
    (e : lamp .W * x = 0) : x = 0 :=
  congrFun (h.detect hd (x := fun _ ↦ x) (input_le P t hx) (funext fun _ ↦ e)) ()

/-- Size conditions of a coding vault. -/
structure Fit (d m n R K : ℕ) : Prop where
  pos : 0 < n
  size : R^2 ≤ n^K
  cost : R*m*(6*n^2+n^3)*Fintype.card (Mark d)*n^20 ≤ R^2

omit [ExpansionLaw] in
lemma chart_size (R : ℕ) : Fintype.card (Digit R × Unit) = R^2 := by simp [Digit,sq]

variable {K : ℕ}

private lemma dim (h : Stitch P (P.more (t+n^3) 1) V)
    (size : Fit d m n R K) :
    (Module.finrank k (P.horSide (digitMargin R b) w V) : ℝ) ≤
      Module.finrank k (input P (R*m) n ((R:ℤ)*b) (R*w) t) +
        Fintype.card (Digit R × Unit) / (n:ℝ)^20 := by
  have e := (chart m w R).ofSubmodules (high P (R*m) n ((R:ℤ)*b) (R*w) t)
    (P.horSide (digitMargin R b) w V) (by
      apply Submodule.ext
      intro v
      rw [Submodule.mem_map_equiv, ← h.vacuum, LinearEquiv.apply_symm_apply])
  rw [← e.finrank_eq, chart_size]
  refine le_trans (Nat.cast_le (α := ℝ) |>.mpr (cost P t)) ?_
  rw [Nat.cast_add]
  have := size.pos
  gcongr
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast size.cost

lemma good {U} (h : Transfer P U (P.more (wc+n^3) 1) V)
    (dets : P.WDetect (digitMargin R b) w V ∧
      P.WDetect (digitMargin R b) w (P.more T V))
    (size : Fit d m n R K) : (vault P n T b w wc V).Good n where
  chart c x := splitBand_smul R c (fun _ ↦ x)
  idem := lamp_idem _
  inj := inj h.stitch dets.1
  injPlus := inj (h.vacuumPlus _) dets.2
  dim := dim h.stitch size
  dimPlus := dim (h.vacuumPlus _) size

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
