module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Slope
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Eul

namespace FamilyProof
variable {T : Tower} {W : Coh} [W.Linear KB] [T.Laws]
  {F G : Pen T W.C} (h : F.Family) {u v : HMat ℕ}
include h

lemma ep_r (u) : F.ep W.r u = F.rk :=
  (h.shell_r.eq_of_nonneg_width (fun _ hw => by rw [h.ep_r_eq (h.mem hw)]; exact W.r_nonneg _)
    u 0).trans (h.ep_r_eq h.zero_mem)

lemma r (hu : u ∈ F.dom) : W.r (F.obj u) = F.rk :=
  (h.ep_r_eq hu).symm.trans (ep_r h u)

section
variable [Laws] [W.Metric]

lemma mono : Monotone (F.ep W.d) := by
  refine h.shell_d.pins.monotone ?_
  intro u hu v hv le
  rw [h.ep_d_eq (h.mem hu), h.ep_d_eq (h.mem hv)]
  exact h.toSeparated.d_le h.bun (h.mem hu) (h.mem hv) le
    ((r h (h.mem hu)).trans (r h (h.mem hv)).symm)

lemma ep_d : ∀ u, F.ep W.d u = W.d (F.obj 0) + F.delta u := by
  let p := F.ep W.d
  have E u : (d u • p) 0 = p u - p 0 := by
    simpa using (h.shell_d.along_of_monotone (mono h) u).d_eval 0
  let l : HMat ℕ →L[ℝ] ℝ :=
    { toFun := fun u => (d u • p) 0
      map_add' := by simp [add_smul]
      map_smul' := by simp [smul_assoc]
      cont := by
        simp_rw [E]
        exact p.continuous.sub continuous_const }
  unfold delta
  refine Classical.epsilon_spec (p := fun l : HMat ℕ →L[ℝ] ℝ =>
    ∀ u, p u = W.d (F.obj 0) + l u) ⟨l, fun u => ?_⟩
  change p u = _ + (d u • p) 0
  rw [E, ← h.ep_d_eq h.zero_mem]
  exact (add_sub_cancel _ _).symm

lemma d_deg (hu : u ∈ F.dom) : W.d (F.obj u) = W.d (F.obj 0) + F.delta u :=
  (h.ep_d_eq hu).symm.trans (ep_d h u)

lemma delta_mono : Monotone F.delta := by
  intro u v huv
  simpa [ep_d h] using mono h huv

lemma delta_nonneg (hu : 0 ≤ u) : 0 ≤ F.delta u := by simpa using delta_mono h hu

lemma pins : (Poly.lin F.delta).Pins F.supp := by
  have : Poly.lin F.delta = F.ep W.d - Algebra.algebraMap ℝ _ (W.d (F.obj 0)) := by
    ext; simp [ep_d h]
  exact this.symm ▸ h.shell_d.pins.sub (.algebraMap _)

end

section
variable [Laws] [W.Metric]

lemma delta_eq (l : HMat ℕ →L[ℝ] ℝ) (hp : (Poly.lin l).Pins F.supp)
    (he : ∀ u ∈ F.dom, W.d (F.obj u) = W.d (F.obj 0) + l u) :
    F.delta = l := by
  have hl : Poly.lin F.delta = Poly.lin l := h.fine.cone.ext (pins h) hp (by
    intro u hu
    have := (d_deg h hu).symm.trans (he u hu)
    simpa using this)
  exact ContinuousLinearMap.ext (fun u => by simpa using congrArg (fun p : Poly (HMat ℕ) => p u) hl)

lemma delta_smul {a : ℝ} (g : G.Family) (es : F.supp = G.supp)
    (he : ∀ u ∈ F.dom, W.d (F.obj u) = W.d (F.obj 0) + a * G.delta u) :
    F.delta = a • G.delta := by
  apply delta_eq h
  · have : Poly.lin (a • G.delta) = a • Poly.lin G.delta := by ext; simp
    rw [this, es]
    exact (pins g).smul a
  · exact he

end

variable {X : W.C.Ob}

omit h in
lemma const [Laws] (hx : W.Bundle X) : (constant T X).Family :=
  ⟨constant_ex .., constant_linear .., fun _ _ => hx, all_empty.symm⟩

omit h in
lemma delta_const [Laws] [W.Metric] (hx : W.Bundle X) :
    (constant T X).delta = 0 := by
  apply delta_eq (const hx)
  · rw [show Poly.lin (0 : HMat ℕ →L[ℝ] ℝ) = 0 by ext; simp]
    exact .zero
  · simp

-- Private lemmas below take a common set of instances for convenience.
set_option linter.unusedSectionVars false
variable [Laws] [W.Metric]

lemma tensR (hx : W.Bundle X) : (F.tensR X).Family :=
  (h.sound.tensR_bundle hx).family h.dom

lemma tensL (hx : W.Bundle X) : (F.tensL X).Family :=
  (h.sound.tensL_bundle hx).family h.dom

lemma delta_tensR (hx : W.Bundle X) :
    (F.tensR X).delta = W.r X • F.delta := by
  refine delta_smul (tensR h hx) h rfl ?_
  intro u hu
  rw [tensR_obj, tensR_obj, W.d_mul' _ hx, W.d_mul' _ hx,
    d_deg h hu, r h hu, r h h.zero_mem]
  ring

lemma delta_tensL (hx : W.Bundle X) :
    (F.tensL X).delta = W.r X • F.delta := by
  refine delta_smul (tensL h hx) h rfl ?_
  intro u hu
  rw [tensL_obj, tensL_obj, W.d_mul hx, W.d_mul hx,
    d_deg h hu, r h hu, r h h.zero_mem]
  ring

section
variable (g : G.Family) (hd : Disjoint F.supp G.supp)
include g hd

lemma product : (F.prod G).Product F G := h.sound.product_bundle g.sound hd

lemma obj_zero : (F.prod G).obj 0 = F.obj 0 * G.obj 0 := by
  simpa using (product h g hd).obj h.zero_mem g.zero_mem

lemma rk_prod : (F.prod G).rk = F.rk * G.rk := by
  rw [rk, obj_zero h g hd, W.r_mul, rk, rk]

lemma prod : (F.prod G).Family := by
  have p := h.sound.prod_bundle g.sound hd
  refine p.family (Set.Subset.antisymm p.subset_all ?_)
  rw [prod_dom, prod_supp]
  intro u hu
  obtain ⟨q,-,hb⟩ := Steps.bound (show (-u).On _ from (HMat.Width.on hu).neg)
  refine ⟨hu, -(q • HMat.diagId (F.supp ∪ G.supp)), ?_, neg_le.mp hb⟩
  rw [HMat.diagId_union hd, smul_add, neg_add]
  exact ⟨_, h.mem (.neg ((HMat.Width.diagId _).rat_smul _)),
    _, g.mem (.neg ((HMat.Width.diagId _).rat_smul _)), rfl⟩

lemma delta_prod (hu : u.On F.supp) (hv : v.On G.supp) :
    (F.prod G).delta (u+v) = F.rk * G.delta v + F.delta u * G.rk := by
  have p := prod h g hd
  have e := (product h g hd).ep_split_d h.fine g.fine p.fine (.inl h.bun) u v hu hv
  rw [ep_r h, ep_r g, ep_d h, ep_d g, ep_d p, obj_zero h g hd,
    W.d_mul (h.bun h.zero_mem), r h h.zero_mem, r g g.zero_mem] at e
  linarith only [e]

end

variable {S : Finset ℕ} {b : HMat ℕ}

section
variable {Q : QMat ℕ ℕ} (p : FitsPull S F.supp Q)
  (hb : b.Width F.supp)
include p hb

lemma pull : (F.pull S Q b).Family := by
  have hs : all S ⊆ (F.pull S Q b).dom := by
    intro u hu
    change HMat.Width u S at hu
    exact ⟨hu, h.mem ((p.width hu).add hb)⟩
  have s := h.sound.pull p ⟨0, hs HMat.Width.zero⟩
  exact s.family (s.subset_all.antisymm hs)

lemma rk_pull : (F.pull S Q b).rk = F.rk := by
  simpa [rk] using r h (h.mem hb)

lemma delta_pull (hu : u.On S) : (F.pull S Q b).delta u = F.delta (u.pull Q) := by
  have g := pull h p hb
  have e := h.fine.sound_true.ep_pull W.additiveOn_d p g.nonempty hu
  rw [ep_d g, ep_d h, map_add] at e
  simp [d_deg h (h.mem hb)] at e
  linarith only [e]

end

section
variable (p : S ⊆ F.supp)
  (hb : b.Width F.supp)
include p hb

lemma slice : (F.slice S b).Family := by
  have hs : all S ⊆ (F.slice S b).dom := by
    intro u hu
    change HMat.Width u S at hu
    exact ⟨hu, h.mem ((hu.mono p).add hb)⟩
  have s := h.sound.slice p ⟨0, hs HMat.Width.zero⟩
  exact s.family (s.subset_all.antisymm hs)

lemma rk_slice : (F.slice S b).rk = F.rk := by
  simpa [rk] using r h (h.mem hb)

lemma delta_slice (hu : u.On S) : (F.slice S b).delta u = F.delta (u) := by
  have g := slice h p hb
  have e := h.fine.sound_true.ep_slice W.additiveOn_d p g.nonempty hu
  rw [ep_d g, ep_d h, map_add] at e
  simp [d_deg h (h.mem hb)] at e
  linarith only [e]

end

section
variable {f : ℕ → ℕ} (p : ∀ i ∈ S, color (f i) = color i)
  (m : ∀ i ∈ S, f i ∈ F.supp)
  (hb : b.Width F.supp)
include p m hb

lemma renAdd : (F.renAdd S f b).Family := by
  have hs : all S ⊆ (F.renAdd S f b).dom := by
    intro u hu
    change HMat.Width u S at hu
    exact ⟨hu, h.mem ((hu.ren_of_mapsTo p (fun i => m i)).add hb)⟩
  have s := h.sound.renAdd p (fun i => m i) ⟨0, hs HMat.Width.zero⟩
  exact s.family (s.subset_all.antisymm hs)

lemma rk_renAdd : (F.renAdd S f b).rk = F.rk := by
  simpa [rk] using r h (h.mem hb)

lemma delta_renAdd (hu : u.On S) : (F.renAdd S f b).delta u = F.delta (u.ren f) := by
  have g := renAdd h p m hb
  have e := h.fine.sound_true.ep_renAdd W.additiveOn_d p (fun i => m i) g.nonempty hu
  rw [ep_d g, ep_d h, map_add] at e
  simp [d_deg h (h.mem hb)] at e
  linarith only [e]

end

end FamilyProof

open FamilyProof

public theorem familyService [Laws] : FamilyService where
  api {T W} _ _ _ := {
    r := r
    d h _ u := d_deg h u
    ep_r := ep_r
    ep_d h := ep_d h
    delta_pins h := pins h
    delta_mono h := delta_mono h
    delta_nonneg h _ u := delta_nonneg h u
    constant := const
    rk_constant _ := rfl
    delta_constant := delta_const
    tensR h x := FamilyProof.tensR h x
    tensL h x := FamilyProof.tensL h x
    rk_tensR _ _ := W.r_mul ..
    rk_tensL _ _ := (W.r_mul ..).trans (mul_comm _ _)
    delta_tensR h x := delta_tensR h x
    delta_tensL h x := delta_tensL h x
    prod h g := FamilyProof.prod h g
    rk_prod h g := rk_prod h g
    delta_prod h g d _ _ hu hv := delta_prod h g d hu hv
    ready h g := h.sound.ready_bundle g.sound
    product h g := product h g
    obj_prod_zero h g := obj_zero h g
    pull h p := FamilyProof.pull h p
    rk_pull h p := rk_pull h p
    delta_pull h p b _ u := delta_pull h p b u
    slice h p := FamilyProof.slice h p
    rk_slice h p := rk_slice h p
    delta_slice h p b _ u := delta_slice h p b u
    renAdd h p m := FamilyProof.renAdd h p m
    rk_renAdd h p m := rk_renAdd h p m
    delta_renAdd h p m b _ u := delta_renAdd h p m b u
    ren h p m := by simpa using FamilyProof.renAdd h p m .zero
    rk_ren h p m := by simpa using rk_renAdd h p m .zero
    delta_ren h p m _ u := by simpa using delta_renAdd h p m .zero u
  }

end OAI.NumberTheory.BSD.RADCOM.Pen
