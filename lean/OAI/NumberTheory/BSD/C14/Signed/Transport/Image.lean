module

import OAI.NumberTheory.BSD.C04.RLim.Cuts

public import OAI.NumberTheory.BSD.C14.Signed.Transport.FLim
public import OAI.NumberTheory.ShaFiniteness.Flags.Restrict
public import OAI.NumberTheory.BSD.C05.Flags.Scut

/-!
# Reduce flag limit theory to the case of surjective rank maps
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RMap
open HeckeWeil.AR ShaFiniteness Filter

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {r : RMap U k L K} {x y : ∀ i, F (L i)} {a b : F K}

/-- Inclusion of flags on the image. -/
abbrev inc (r : RMap U k L K) : F r.image → F K :=
  pushF Subtype.val

lemma FLim.cut_eq (h : r.FLim x a) (t : ℝ) :
    cut a t = ⨅ s < t, r.lim (fun i => cut (x i) s) := by
  apply le_antisymm
  · exact le_iInf₂ fun s hs => (cut_le_scut a hs).trans (h.scut_le s)
  rw [cut_eq_iInf_scut]
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨u, hu, hut⟩ := exists_between hs
  exact iInf₂_le_of_le u hut ((h.le_cut u).trans (cut_le_scut a hu))

lemma FLim.unique (h : r.FLim x a) (h' : r.FLim x b) : a = b :=
  cut_ext fun t => (h.cut_eq t).trans (h'.cut_eq t).symm

lemma FLim.lives (h : r.FLim x a) : Lives r.image a := by
  intro t
  rw [h.cut_eq]
  exact r.image.iInf_mem fun _ => r.image.iInf_mem fun _ => ⟨_, rfl⟩

lemma FLim_inc {z} : r.FLim x (r.inc z) ↔ r.core.FLim x z := by
  have p := r.image.embed.toPush
  constructor
  · intro h
    exact ⟨fun t => show Subtype.val _ ≤ _ from
      (p.scut_pushF z t).symm.trans_le (h.scut_le t),
      fun t => show _ ≤ Subtype.val _ from (h.le_cut t).trans_eq (p.cut_pushF z t)⟩
  · intro h
    exact ⟨fun t => (p.scut_pushF z t).trans_le (h.scut_le t),
      fun t => le_trans (show _ ≤ Subtype.val (cut z t) from h.le_cut t)
        (p.cut_pushF z t).symm.le⟩

lemma isometry_inc (r : RMap U k L K) : Isometry r.inc :=
  r.image.embed.isometry_push (Y := F K)

lemma inc_zero (r : RMap U k L K) : r.inc 0 = 0 :=
  r.image.embed.toPush.pushF_zero

lemma size_inc (r : RMap U k L K) (z) : size (r.inc z) = size z := by
  rw [size, size, ← r.inc_zero, r.isometry_inc.dist_eq]

lemma FLim2_inc {z} : r.FLim2 x (r.inc z) ↔ r.core.FLim2 x z := by
  constructor
  · intro h
    exact ⟨FLim_inc.mp h.toFLim, by simpa only [size_inc] using h.tendsto_size_sq⟩
  · intro h
    exact ⟨FLim_inc.mpr h.toFLim, by rw [size_inc]; exact h.tendsto_size_sq⟩

lemma FLim.to_core (h : r.FLim x a) :
    ∃ z, r.core.FLim x z ∧ r.inc z = a := by
  have he : r.inc h.lives.restrict = a := h.lives.pushSub_restrict
  exact ⟨_, FLim_inc.mp (by rw [he]; exact h), he⟩

lemma FLim2.to_core (h : r.FLim2 x a) :
    ∃ z, r.core.FLim2 x z ∧ r.inc z = a := by
  obtain ⟨z, -, rfl⟩ := h.toFLim.to_core
  exact ⟨z, FLim2_inc.mp h, rfl⟩

lemma FLim.congr_all (h : r.FLim x a) (e : ∀ i, x i = y i) : r.FLim y a :=
  funext e ▸ h

lemma FLim2.congr_all (h : r.FLim2 x a) (e : ∀ i, x i = y i) : r.FLim2 y a :=
  funext e ▸ h

lemma FLim2.unique (h : r.FLim2 x a) (h' : r.FLim2 x b) : a = b :=
  h.toFLim.unique h'.toFLim

lemma FLim.flim_eq (h : r.FLim x a) : r.flim x = a := by
  have hex : ∃ a, r.FLim x a := ⟨a, h⟩
  rw [flim, dite_eq_left hex]
  exact hex.choose_spec.unique h

section
variable {L' : ι → Type*} {K' : Type*} [∀ i, RankLat (L' i)] [RankLat K']
variable {p : ∀ i, L i → L' i} {q : K → K'} {c : ι → ℝ} {d : ℝ}

lemma FLim.pushF {k' : ι → ℝ} {r' : RMap U k' L' K'} (h : r.FLim x a)
    (hp : ∀ i, Push (c i) (p i)) (hq : Push d q)
    (comp : ∀ S, r'.lim (fun i => p i (S i)) = q (r.lim S)) :
    r'.FLim (fun i => pushF (p i) (x i)) (pushF q a) where
  scut_le t := by
    simp_rw [(hp _).cut_pushF, comp, hq.scut_pushF]
    exact hq.mono (h.scut_le t)
  le_cut t := by
    simp_rw [(hp _).cut_pushF, comp, hq.cut_pushF]
    exact hq.mono (h.le_cut t)

open scoped Topology in
lemma FLim2.grade {r' : RMap U k L' K'} (h : r.FLim2 x a)
    (hp : ∀ i, Grade (c i) (p i)) (hq : Grade d q) (hc : Tendsto c U (𝓝 d))
    (comp : ∀ S, r'.lim (fun i => p i (S i)) = q (r.lim S)) :
    r'.FLim2 (fun i => pushF (p i) (x i)) (pushF q a) where
  toFLim := h.toFLim.pushF (fun i => (hp i).toPush) hq.toPush comp
  tendsto_size_sq := by
    simp_rw [(hp _).size_pushF_sq, hq.size_pushF_sq, mul_left_comm (k _)]
    exact hc.mul h.tendsto_size_sq

end

lemma FLim_zero (r : RMap U k L K) : r.FLim (fun _ => 0) 0 := by
  have h := FLim_inc.mpr r.core.FLim_zero
  rwa [r.inc_zero] at h

lemma FLim2_zero (r : RMap U k L K) : r.FLim2 (fun _ => 0) 0 :=
  ⟨r.FLim_zero, by simp [size]⟩

lemma FLim.cadd (h : r.FLim x a) (g : r.FLim y b) :
    r.FLim (fun i => cadd (x i) (y i)) (cadd a b) := by
  obtain ⟨a, ha, rfl⟩ := h.to_core
  obtain ⟨b, hb, rfl⟩ := g.to_core
  simpa only [inc, r.image.embed.pushF_cadd] using FLim_inc.mpr (ha.cadd hb)

end OAI.NumberTheory.BSD.RMap
