module

public import OAI.NumberTheory.BSD.C14.Compare.Leak
public import OAI.NumberTheory.BSD.C14.Compare.Spec
public import OAI.NumberTheory.BSD.C14.Compare.Probe
public import OAI.NumberTheory.BSD.C14.Dual.Mixed
import OAI.NumberTheory.BSD.C14.Dual.Spec
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C14.Box.PlaceLength
import OAI.NumberTheory.BSD.C14.Box.PlaceSpec
import OAI.NumberTheory.BSD.C14.Register.Blocks
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C14.Cost.PurseAPI
import OAI.NumberTheory.ShaFiniteness.Flags.MixRead

/-!
# Marker sampling

In a scene the bank marker `marker` is turned (by the gate actions) and
mixed. We can represent this mixed marker by a single cut `dot` in the scene
register.

For **any natural probe** q at B, the mixed marker in B ⊗ scene register
samples q, generically and at the place. The proof:

* before mixing, the pure marker samples q since they use separate factors;
* each gate is represented by an integral isomorphism fixing the inputs
  and hence (by naturality) fixing q, so each moved marker still samples;
* mixing preserves samples, since the selector still spans after
  specialization and q is inert along that factor.

Thus only the inputs need bank invariance here. In particular, no frame
on B is needed.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.C14

variable {A : AC} [A.Tensor] {v : A.Place} {B D : A.Bundle}
    {σ : Type} [Fintype σ]

open AC.BarePlace

namespace Compare.Samples

variable {θ : ℝ}

lemma of_iso (e : B ≅ᵦ D) (U M : D.DCut)
    (h : Samples v θ B (e.fiber.hom.dmap U) (e.fiber.hom.dmap M)) :
    Samples v θ D U M where
  len_eq := by
    have hi := e.fiber.dmap_embed.inf U M
    have a := h.len_eq
    rw [← hi, e.fiber.len_dmap, e.fiber.len_dmap] at a
    exact a
  red {t} ht := by
    let e' : v.RL t B ≅ₒ v.RL t D := (v.redL t).mapIso e.obj
    have m (x : D.DCut) :
        e'.hom.dmap (v.dspec t D x) = v.dspec t B (e.fiber.hom.dmap x) :=
      (v.dspec_dmap_iso t e x).symm
    have a := h.red ht
    have hi := e'.dmapIso.map_inf (v.dspec t D U) (v.dspec t D M)
    simp only [Iso.dmapIso_apply] at hi
    rw [← m, ← m, ← hi, e'.len_dmap, e'.len_dmap] at a
    exact a

variable [EvalGap]

lemma box (U : B.DCut) (M : D.DCut) (h : len M = θ * D.rank) :
    Samples v θ (B ⊗ᵦ D) (U ⊗ᵈ ⊤) (⊤ ⊗ᵈ M) where
  len_eq := by
    rw [← DCut.inf_tens_inf, inf_top_eq, top_inf_eq, DCut.len_tens, h, mul_left_comm,
      DCut.len_tens, DCut.len_top]
    rfl
  red _ := by
    rw [v.dspec_tens, v.dspec_tens, v.dspec_top, v.dspec_top,
      ← dbox_inf, inf_top_eq, top_inf_eq, v.len_dbox_dspec_right, h,
      mul_left_comm, v.len_dbox_top_right]

lemma mix [A.TorsionComplete] (b : Blocks B.DCut σ)
    (hb : ∀ t : ℝ, 0 < t → (⨆ i, v.dspec t B (b.block i)) = ⊤)
    (U M : σ → D.DCut)
    (h : ∀ i, Samples v θ D (U i) (M i)) :
    Samples v θ (B ⊗ᵦ D) (B.dmix D b U) (B.dmix D b M) where
  len_eq := by
    rw [← B.dmix_inf, B.len_dmix, B.len_dmix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h i).len_eq, mul_left_comm]
  red {t} ht := by
    have g := hb t ht
    rw [v.dspec_dmix t B D b g U,
      v.dspec_dmix t B D b g M,
      ← v.dmix_inf t B D b g, v.len_dmix t B D b g, v.len_dmix t B D b g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h i).red ht, mul_left_comm]

end Compare.Samples

namespace Loom.Scene

open Compare
variable {w : Word A} {K : Frames w} {W : Sites A}
  (R : Scene K W v σ)

abbrev middle := R.N ⊗ᵦ R.I

abbrev mid : K.Frame R.middle (R.n ∪ R.i) :=
  R.fn.tens R.fi R.ni

def orb (j : σ) : R.middle.DCut :=
  R.mid.back (K.B.gate (R.g j) R.marker)

def dot : R.bundle.DCut :=
  ⨆ j, R.block j ⊗ᵈ R.orb j

theorem here_gate_marker (j : σ) :
    K.B.Here (R.n ∪ R.i) (K.B.gate (R.g j) R.marker) :=
  ((R.fi.send_here R.D).mono Finset.subset_union_right).gate (R.on j) R.support

theorem send_orb (j : σ) :
    R.mid.send (R.orb j) = K.B.gate (R.g j) R.marker :=
  R.mid.send_back (R.here_gate_marker j)

theorem send_dot :
    R.frame.send R.dot = R.b.glue (fun j => K.B.gate (R.g j) R.marker) := by
  rw [dot, R.frame.send_iSup, Blocks.glue]
  refine iSup_congr fun j => ?_
  rw [show R.frame = R.fz.tens R.mid R.zni from rfl, R.fz.tens_send, send_orb, R.part]

theorem exists_gate (j : σ) :
    ∃ e : R.middle ≅ᵦ R.middle, R.mid.Handles (R.g j) e.fiber ∧
      e.fiber.hom.dmap (R.orb j) = ⊤ ⊗ᵈ R.D := by
  obtain ⟨e, h⟩ := R.mid.exists_handles (R.on j) R.support
  refine ⟨e, h, ?_⟩
  suffices R.orb j = e.fiber.hom.dcomap (⊤ ⊗ᵈ R.D) by rw [this, Iso.dmap_dcomap]
  apply R.mid.send_injective
  rw [send_orb, h.send, mid, R.fn.tens_send_right]

private theorem exists_blocks : ∃ b : Blocks R.Z.DCut σ, b.block = R.block := by
  obtain ⟨b, hb⟩ := R.fz.exists_sendBlocks (b := R.b)
    (fun i => by rw [R.part]; exact R.fz.send_here _)
  exact ⟨b, funext fun i => R.fz.send_injective
    (((R.fz.sendBlocks_eq_iff).mp hb i).trans (R.part i))⟩

private theorem len_D : len R.D = len R.marker * R.I.rank := by
  rw [marker, R.fi.len_send, mul_comm _ R.I.rank, mul_inv_cancel_left₀ R.fi.pos.ne']

theorem here_block (j : σ) : K.B.Here R.z (R.b.block j) := by
  rw [R.part]
  exact R.fz.send_here _

theorem len_dot : len R.dot = len R.marker * R.bundle.rank := by
  have h : len (R.frame.send R.dot) = len R.marker := by
    rw [send_dot, K.B.len_glue R.here_block R.zni R.here_gate_marker]
    simp_rw [RIso.len_eq]
    exact K.B.sum_len_block_mul ..
  rw [← h, R.frame.len_send, mul_comm _ R.bundle.rank,
    mul_inv_cancel_left₀ R.frame.pos.ne']

/-- Turning and mixing on an invariant flag marked by a pure marker
is the same as simply marking by the mixed marker. -/
theorem mix_dot {d : Sites A} {x : K.B.X}
    (hd : Disjoint R.z d) (hx : K.B.On d x)
    (fix : ∀ j, K.B.act (R.g j) x = x) (P : ℝ) :
    R.b.mix (fun j => K.B.act (R.g j) (cadd x (dil P (indic R.marker)))) =
      cadd x (dil P (indic (R.frame.send R.dot))) := by
  have a := K.B.fits R.here_block hd hx
  have b j := (K.B.split R.here_block R.zni (R.here_gate_marker j)).fits_indic.dil P
  simp_rw [Bank.act_cadd, fix, Bank.act_dil, Bank.act_indic]
  rw [R.b.mix_cadd (fun _ => a) b, a.mix_const, ← R.b.dil_mix, R.b.mix_indic, send_dot]

variable {κ : Type*}
    {q : Probe B κ} (h : q.Law)
    {f : κ → K.B.X} (hf : ∀ k, K.B.Step R.n (f k))
    (fix : ∀ j k, K.B.act (R.g j) (f k) = f k)

include h hf

private theorem samples_pure [EvalGap] :
    Samples v (len R.marker) (B ⊗ᵦ R.middle)
      (q R.middle (R.mid.inputs f)) (⊤ ⊗ᵈ (⊤ ⊗ᵈ R.D)) := by
  apply Samples.of_iso (B.assoc R.N R.I)
  rw [AC.Bundle.assoc_fiber, dmap_assoc_tens, DCut.top_tens_top, mid,
    h.inputs_tens R.fn hf R.fi]
  exact Samples.box _ _ (len_D R)

include fix in
private theorem samples_orb [EvalGap] (j : σ) :
    Samples v (len R.marker) (B ⊗ᵦ R.middle)
      (q R.middle (R.mid.inputs f)) (⊤ ⊗ᵈ R.orb j) := by
  obtain ⟨e, hg, he⟩ := R.exists_gate j
  have hs (k : κ) := (hf k).mono (Finset.subset_union_left (s₂ := R.i))
  have r := R.mid.inputs_fit hs
  have hq := h.iso r r e fun k t => by
    suffices cut (R.mid.inputs f k) t =
        e.fiber.hom.dcomap (cut (R.mid.inputs f k) t) by
      exact (congrArg _ this).trans (e.fiber.dmap_dcomap _)
    apply R.mid.send_injective
    rw [hg.send, R.mid.send_inputs hs, ← Bank.cut_act, fix]
  apply Samples.of_iso ((AC.Bundle.Iso.refl B).tens e)
  change Samples v _ (B ⊗ᵦ R.middle) ((B.fiber.id ⊗ₕ e.fiber.hom).dmap _)
    ((B.fiber.id ⊗ₕ e.fiber.hom).dmap _)
  rw [hq, Hom.dmap_tens_epi (fun x => ⟨x, rfl⟩) e.fiber.surjective, Hom.id_dmap, he]
  exact R.samples_pure h hf

/-- Transform the sample test, moving the Z-factor to the outside. -/
private def turn (B : A.Bundle) :
    R.Z ⊗ᵦ (B ⊗ᵦ R.middle) ≅ᵦ B ⊗ᵦ R.bundle :=
  (R.Z.braid _).trans
    ((B.assoc R.middle R.Z).trans
      ((AC.Bundle.Iso.refl B).tens (R.middle.braid R.Z)))

omit h hf in
private theorem turn_dmap (B : A.Bundle) (x) :
    (R.turn B).fiber.hom.dmap x =
      (R.Z.fiber.braid (B.fiber ⊗ₒ R.middle.fiber)).hom.dmap
        ((B.fiber.assoc R.middle.fiber R.Z.fiber).hom.dmap
          ((B.fiber.id ⊗ₕ (R.middle.fiber.braid R.Z.fiber).hom).dmap x)) := by
  rw [← Hom.comp_dmap _ (B.fiber.assoc _ _).hom, ← Hom.comp_dmap]
  rfl

omit h hf in
private theorem turn_dot (B : A.Bundle) :
    (R.turn B).fiber.hom.dmap (⊤ ⊗ᵈ R.dot) =
      ⨆ j, R.block j ⊗ᵈ (⊤ ⊗ᵈ R.orb j) := by
  have e : (⊤ : B.DCut) ⊗ᵈ R.dot = ⨆ j, (⊤ : B.DCut) ⊗ᵈ (R.block j ⊗ᵈ R.orb j) :=
    (grid B R.bundle).box_iSup_right ..
  rw [e, Hom.dmap_iSup]
  refine iSup_congr fun j => ?_
  rw [turn_dmap, Hom.dmap_tens_epi (fun x => ⟨x, rfl⟩) (Iso.surjective _),
    Hom.id_dmap, dmap_braid_tens, dmap_assoc_tens, dmap_braid_tens]

private theorem turn_probe :
    (R.turn B).fiber.hom.dmap (q R.bundle (R.frame.inputs f)) =
      ⊤ ⊗ᵈ q R.middle (R.mid.inputs f) := by
  have hs (k : κ) := (hf k).mono (Finset.subset_union_left (s₂ := R.i))
  have hx := (R.mid.tens R.fz R.zni.symm).inputs_fit
    (fun k => (hs k).mono Finset.subset_union_left)
  have hy := R.frame.inputs_fit (fun k => (hs k).mono Finset.subset_union_right)
  have r := h.iso hx hy (R.middle.braid R.Z) fun k t => by
    rw [show R.frame = R.fz.tens R.mid R.zni from rfl, R.mid.inputs_tens_right hs,
      AC.Bundle.braid_fiber, dmap_braid_tens, R.mid.inputs_tens hs]
  rw [AC.Bundle.braid_fiber] at r
  rw [turn_dmap, r, h.inputs_tens R.mid hs, dmap_braid_tens]

include fix

/-- Sampling by a mixed marker, valid for any natural probe. -/
theorem samples [A.TorsionComplete] [EvalGap] :
    Samples v (len R.marker) (B ⊗ᵦ R.bundle)
      (q R.bundle (R.frame.inputs f)) (⊤ ⊗ᵈ R.dot) := by
  obtain ⟨b, hb⟩ := R.exists_blocks
  apply Samples.of_iso (R.turn B)
  rw [R.turn_probe h hf, R.turn_dot, ← R.Z.dmix_const _ b, ← hb]
  refine Samples.mix b ?_ _ _ (R.samples_orb h hf fix)
  intro t ht
  simpa only [hb, Finset.sup_univ_eq_iSup] using R.span ht

end Loom.Scene
end OAI.NumberTheory.BSD.C14
