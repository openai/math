module

public import OAI.NumberTheory.Beal.JetBounds.OverlapMeet
public import OAI.NumberTheory.Beal.JetBounds.Lowering

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

section
omit [NumberField K]

def lower {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) :
    (α → ModO K n') →+ (α → ModO K n) :=
  AddMonoidHom.pi (fun k => (down h i).comp (Pi.evalAddMonoidHom _ k))

theorem surj_lower {n n' : ℕ} (α : Type) (h : n ∣ n') :
    ∀ᶠ (i : ι) in u, Function.Surjective (lower (K := K) (α := α) h i) := by
  filter_upwards [surj_down (K := K) h] with i hi x
  choose y hy using fun k => hi (x k)
  exact ⟨y, funext hy⟩

theorem lower_modO {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) (x : α → 𝓞 K) :
    lower h i (fun k => modO _ (x k)) = fun k => modO _ (x k) :=
  funext (fun _ => down_modO h i _)

end

def mulAll (n : ℕ) (i : ι) : Coord s b →+ Coord s b :=
  AddMonoidHom.pi (fun k => (mulBy (n : 𝓞 K) i).comp (Pi.evalAddMonoidHom _ k))

variable (T : Frame L P b)

theorem kill_jet {i : Slot v.resPrime K} (hi : i.1 ≤ b.shifts)
    {g : Strip b} {e : ℕ} (hl : g.Low (e * threshold v.resPrime i.1)) :
    T.C.star ((v.resPrime.val ^ (e*2) : ℕ) : P.R) (T.jet I i 2 g) = ⊥ := by
  let a := (v.resPrime.val : P.R)
  let t := P.teich i.1 v.resPrime.val
  have k := T.C.kill_down (T.jet_le I i 2 g) (T.kill_teich_p_pow I _ _ hl)
  have d : P.eta i ∣ a - t := (P.xi_def i.1) ▸ P.eta_dvd_xi i
  have d' : P.eta i ^ 2 ∣ (a^e - t^e)^2 :=
    pow_dvd_pow_of_dvd (d.trans (sub_dvd_pow_sub_pow ..)) 2
  have d'' : t^e ∣ (a^e)^2 - (a^e - t^e)^2 :=
    (dvd_of_eq (sub_sub_cancel (a^e) (t^e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow, pow_mul, T.C.star_congr (T.C.kill_dvd k d'')]
  exact T.C.kill_dvd (T.kill_jet I hi le_rfl g) d'

theorem kill_marker (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val) :
    (marker T F I U).pull (mulAll (v.resPrime.val ^ (e*2))) = ⊥ := by
  simp only [marker, pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun D hd =>
    Finset.sup_le fun m hm => Finset.sup_le fun τ _ => ?_)
  let i := branch v m τ
  let a := v.resPrime.val ^ (e*2)
  have hl : (Strip.rect b D U).Low (e * threshold v.resPrime m) := by
    obtain ⟨onD, hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
    refine (onD.low hc).mono ?_
    rw [threshold, ← mul_div_assoc, ← factor, le_div_iff₀' (factor_pos v.resPrime m), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Band.le_iff.mp (F.tile_le hd hm)).2 hu).trans h
  let Q := T.jet I i 2 (Strip.rect b D U)
  have hk : (Q.pull T.lit).pull (mulBy (a : 𝓞 K)) = ⊥ := by
    rw [T.lit_mulBy, map_natCast, kill_jet T (i := i) (hs D hd m hm) hl, pull_bot]
  have he := congrArg (fun q => q.pull (fun _ => entry (s.slot τ))) hk
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le

/-- Descend to precision fixed from U. -/
theorem descend (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ (e*2) ∣ v.resPrime.val ^ b.n) :
    ∃ Q : BProbe L I (fun _ => overlapCoords s → ModO K (v.resPrime.val ^ (e*2))),
      Q.pull (lower hd) = meet T F I A U ∧ Q.Ceil U := by
  apply exists_descend hu ((marker_ceil T hu).of_le inf_le_left) (lower hd) (surj_lower _ hd)
    (mulAll (v.resPrime.val ^ (e*2)))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (kill_marker T hu hs h))
  · intro i x hx
    choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
    exact ⟨y, funext hy⟩

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
