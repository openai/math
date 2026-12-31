module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.BoilCable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Boiling
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.CircuitProof

/-!
# Final MGF estimate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}



namespace Office

variable {o : Office d}

open Conservatory
variable {t : o.Side} {u : o.Orchestra}

namespace Orchestra

abbrev H (o : Office d) (J : ℝ) (s : ℕ) := o.g.κ*(scale s * J)

variable (u)

lemma priced [HaveSun] (rd : d.Ready)
    {J} (hJ : 0 < J) {s} (j : d.c.space p s) (f : o.Word s → ℝ) :
    (u.rawCost J s f p j).price =
      boil j (H o J s) f (u.lead p o.g.κ s) (u.follow p s) o.e.inv := by
  have hH : 0 ≤ H o J s := (mul_pos o.κpos (mul_pos (scale_pos _) hJ)).le
  erw [boil_wave j (show (u.lead p o.g.κ s).Good from o.canon_good rd _)
    (show (u.follow p s).Good from o.canon_good rd _) hH, Sail.wave, wind, Scene.pull_score,
    Sail.top, ← State.val_pull, Scene.pull_record]
  rfl

variable {u}

lemma stable [HaveSun] (p : Nat.Primes) (g : u.Plays) (s) :
    u.lead p 0 s = u.lead p 0 0 ∧ u.follow p s = u.follow p 0 := by
  unfold lead follow
  constructor <;> refine congrArg Crate.canonical (Place.Lat.pt_injective (A := o.A.asB) ?_)
  · rw [(g.hit s).plain p le_rfl,(g.hit 0).plain p le_rfl]
  · rw [(g.aim s).plain p zero_le_one,(g.aim 0).plain p zero_le_one]

private def close (m C s : ℝ) (x : EReal) :=
  x ∈ Set.Icc ((m - C*s : ℝ) : EReal) ((m + C*s : ℝ) : EReal)

private lemma bounds (m s r a b : ℝ) (x : EReal) (hs : 0 ≤ s)
    (hu : x ≤ ↑m + ↑(s*r) + ↑(s*a))
    (hl : ↑m + ↑(s*r) ≤ x + ↑(s*b))
    (C : ℝ) (hC : max (r+a) (b-r) ≤ C) :
    close m C s x := by
  obtain ⟨h,k⟩ := max_le_iff.mp hC
  constructor
  · apply (EReal.addLECancellable_coe (s*b)).add_le_add_iff_right.mp
    refine le_trans ?_ hl
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · rw [← EReal.coe_add, ← EReal.coe_add] at hu
    exact hu.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))

variable [HaveSun] [EvalRank] [BT.AptAPI.{0}] [∀ p, BFSingAPI (B.prime p).Tors]

private lemma small (p : Nat.Primes) (g : u.Plays) (rd : d.Ready) {J} (hJ : 0 < J) :
    ∃ k, ∀ C, k ≤ C → ∀ᶠ s in haze.f, ∀ (j : d.c.space p s) (f : o.Word s → ℝ),
      close (mgf (H o J s) f) C (scale s) (u.rawCost J s f p j).price := by
  obtain ⟨a,ha⟩ := (B.prime p).exists_hasBound (u.lead p 0 0).g.hom
  obtain ⟨b,hb⟩ := (B.prime p).exists_hasBound (u.follow p 0).g.inv
  obtain ⟨c,hc⟩ := (B.prime p).exists_hasBound (u.follow p 0).g.hom
  obtain ⟨e,he⟩ := (B.prime p).exists_hasBound (u.lead p 0 0).g.inv
  let r := o.g.κ * rayHeat (S := Generic B) o.f J
  refine ⟨max (r+(a+b)) ((c+e)-r), fun C hC => ?_⟩
  filter_upwards [o.wired p (aid _) o.e.inv, o.wired p o.e.inv o.e.hom] with s high low j f
  rw [u.priced rd hJ]
  rw [← (stable p g s).1] at ha he
  rw [← (stable p g s).2] at hb hc
  have hp : (u.lead p o.g.κ s).Good := o.canon_good rd _
  have h₀ : (u.lead p 0 s).Good := o.canon_good rd _
  have h₁ : (u.follow p s).Good := o.canon_good rd _
  have hH : 0 < H o J s := mul_pos o.κpos (mul_pos (scale_pos s) hJ)
  have high := boil_post j hp h₀ h₁ hH.le ha hb f (aid _) o.e.inv high
  have low := boil_post j hp h₁ h₀ hH.le hc he f o.e.inv o.e.hom low
  have heat : (D j).through (H o J s)
      ((u.lead p o.g.κ s).g.hom ≫ₐ (u.lead p 0 s).g.inv) = ↑(scale s * r) := by
    have hh := g.heated rd j le_rfl o.κpos hJ
    rw [sub_zero, show o.g.κ * o.highpay J s = scale s * r from mul_left_comm ..] at hh
    exact hh
  rw [Mor.aid_seq] at high
  rw [o.e.inv_hom] at low
  rw [boil_silent j hp h₀ hH, heat] at high low
  exact bounds _ _ r _ _ _ (scale_pos _).le high low C hC

lemma boiling (g : u.Plays) (rd : d.Ready) : u.Boiling := by
  intro J hJ
  choose k hk using fun p => small p g rd hJ
  obtain ⟨C,hC⟩ := (o.E.finite_toSet.image k).bddAbove
  refine ⟨C,?_⟩
  filter_upwards [eventually_all.mpr fun p : o.E => hk p C (hC ⟨_,p.prop,rfl⟩)] with s h p hp
  exact h ⟨p,hp⟩

end Orchestra
end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
