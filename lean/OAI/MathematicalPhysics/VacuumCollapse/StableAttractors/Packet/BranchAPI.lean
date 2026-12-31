module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.Reg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Back -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Leakage

-- internal

/-!
# Positive branch symbol API (EPacket, Slice.3)

For geometry fitting locally: regularity (including locality, radial law),
first one or two terms in semiclassical expansion, ordinary symbol identities,
leakage (through geometry accuracy), linearity of measurement reset operator.

See `Branch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open ER PS
open scoped Matrix.Norms.Elementwise

/-! ## Regularity and order -/

namespace Scope

variable (S : Scope)

lemma regular_vel : S.Regular 1 S.vel := /-impl-/
  (Frame.vel (S := S)).regular

lemma regular_read : S.Regular (1 / 2) S.read := /-impl-/
  (Frame.reading (S := S)).regular

lemma regular_lift : S.Regular (-(1 / 2)) S.lift := /-impl-/
  (Frame.writing (S := S)).regular

lemma regular_gen : S.Regular 1 S.gen := /-impl-/
  (Frame.gen (S := S)).regular

lemma regular_back {m : ℝ} (hm : m < S.maxChange) : S.RegularChange m 1 S.back := /-impl-/
  (Back.back_cov hm).regular

end Scope

variable {S : Scope} {P : Patch S} {G : ℋ Glass}

namespace Patch.Fits
open scoped Est Pad.Q

variable (hg : P.Fits G)
include hg

/-! ## Principal symbols

And subprincipal for the generators (left convention).
-/

lemma lead_vel :
    P.Principal P.ℓ (S.vel G) (root IdS G.ham) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  apply (N.vel .e).principal
  rw [N.vel_zero]
  exact N.has_root

lemma lead_read :
    P.Principal ((1 / 2) * P.ℓ) (S.read G) (fun z => cx (G.topB z)) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  exact (Frame.reading.mark N).principal (Frame.has_reading N)

lemma lead_lift :
    P.Principal ((-(1 / 2)) * P.ℓ) (S.lift G) (fun z => cx (G.topLift z)) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  exact (Frame.writing.mark N).principal (Frame.has_writing N)

lemma lead_gen :
    P.TwoTerm P.ℓ (S.gen G) (root BIndex G.ham) (fun z => cx (G.turnLeft z)) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  rw [← one_mul P.ℓ]
  apply (Frame.gen.mark N).twoTerm _ (Frame.has_gen_prime N)
  change (Frame.gen.q N 0).Has _
  rw [Frame.gen_zero]
  exact N.has_root

lemma lead_back {m : ℝ} {W : ℋ Change} (hm : m < S.maxChange) (hw : P.Field m W) :
    P.TwoTerm (m + P.ℓ) (S.back G W)
      (root (Fin 2) (G.phase W)) (fun z => cx (G.subLeft W z)) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  let D : Drift P m := ⟨W, hw, hm⟩
  exact (D.back N).twoTerm (D.back_zero N) (D.has_back_prime N)

/-! ## Evolution identities in ordinary calculus (h = 1) -/

/-- Riccati equation: if ∂t given by `vel`, ∂t² has the correct acceleration. -/
lemma riccati :
    S.K.Negl (
      pd (.inl 0) (S.vel G 1) P.z +
      S.plan.prod 1 (S.vel G 1) (S.vel G 1) P.z -
      (accel0 G.wave 1 P.z +
       S.plan.prod 1 (accel1 G.wave 1) (S.vel G 1) P.z)) := /-impl-/
  Node.ric_raw ⟨G, hg⟩ Rule.e P.z P.box_self

attribute [local est high] Coin.has_one -- internal

lemma read_lift :
    S.K.Negl (S.plan.prod 1 (S.read G 1) (S.lift G 1) P.z - 1) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  have h := Frame.read_write N 1
  pages at h
  exact h P.z P.box_self

lemma lift_read :
    S.K.Negl (S.plan.prod 1 (S.lift G 1) (S.read G 1) P.z - 1) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  have h := Frame.write_read N 1
  pages at h
  exact h P.z P.box_self

lemma evolves_read :
    S.K.Negl (
      pd (.inl 0) (S.read G 1) P.z +
      S.plan.prod 1 (S.read G 1) (S.vel G 1) P.z -
      S.plan.prod 1 (S.gen G 1) (S.read G 1) P.z) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  have h := Frame.evolution N 1
  rw [Coin.push_one] at h
  pages at h
  exact h P.z P.box_self

lemma evolves_lift :
    S.K.Negl (
      pd (.inl 0) (S.lift G 1) P.z +
      S.plan.prod 1 (S.lift G 1) (S.gen G 1) P.z -
      S.plan.prod 1 (S.vel G 1) (S.lift G 1) P.z) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  have h := Frame.evolution' N 1
  rw [Coin.push_one] at h
  pages at h
  exact h P.z P.box_self

/-! ## Lower triangularity of the generator (in clean geometry)

Bounds on upper blocks: leakage grows like geometry error, allowing
losses in powers of frequency.
-/

lemma leak_cy {m : ℝ} (hc : P.Clean m G) :
    S.K.Bd (m + 100 * S.r) ((S.gen G 1 P.z).submatrix BIndex.c BIndex.y) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  exact (N.c_leak hc BIndex.y (fun _ _ => by simp)).mono (by cash P)

lemma leak_cx {m : ℝ} (hc : P.Clean m G) :
    S.K.Bd (m + 100 * S.r) ((S.gen G 1 P.z).submatrix BIndex.c BIndex.x) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  exact (N.c_leak hc BIndex.x (fun _ _ => by simp)).mono (by cash P)

lemma leak_yx {m : ℝ} (hc : P.Clean m G) :
    S.K.Bd (m + 100 * S.r) ((S.gen G 1 P.z).submatrix BIndex.y BIndex.x) := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  exact (N.yx_leak hc).mono (by cash P)

/-! ## Linearity of back action -/

lemma back_add {m : ℝ} {V W : ℋ Change} {h : ℋ ℝ}
    (hm : m < S.maxChange) (hv : P.Field m V) (hw : P.Field m W) (hh : S.Small h) :
    S.K.Negl (S.back G (V + W) h P.z - (S.back G V h P.z + S.back G W h P.z)) := /-impl-/ by
  let A : Drift P m := ⟨V, hv, hm⟩
  let B : Drift P m := ⟨W, hw, hm⟩
  let C : Drift P m := ⟨_, A.field.add B.field, hm⟩
  let hmix : Drift.Mix 1 1 A B C :=
    ⟨0, S.K.const_bd 1, S.K.const_bd 1, by intro; rw [one_smul, one_smul]; rfl⟩
  have e := hmix.back_mixed ⟨G, hg⟩ ⟨h, hh⟩
  pages at e
  simpa only [Pad.push, one_smul] using! e P.z P.box_self

lemma back_smul {m b : ℝ} {W : ℋ Change} {h c : ℋ ℝ}
    (hm : m < S.maxChange) (hb : b + m < S.maxChange)
    (hw : P.Field m W) (hc : S.K.Bd b c) (hh : S.Small h) :
    S.K.Negl (S.back G (c • W) h P.z - c • S.back G W h P.z) := /-impl-/ by
  let B : Drift P m := ⟨W, hw, hm⟩
  let C : Drift P (b + m) := ⟨_, B.field.scale hc, hb⟩
  let hmix : Drift.Mix c 0 B B C := ⟨b, hc, .zero, by simp [B, C]⟩
  have e := hmix.back_mixed ⟨G, hg⟩ ⟨h, hh⟩
  pages at e
  simpa only [Pad.push, zero_smul, Pi.zero_apply, add_zero] using! e P.z P.box_self

end Patch.Fits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
