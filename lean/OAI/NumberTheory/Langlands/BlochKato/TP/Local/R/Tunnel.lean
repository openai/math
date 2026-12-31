module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Global
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Matching initial sharp values along a color
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio

variable {p : ℕ} [Fact p.Prime] {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

structure Tunnel (a a' : TiltO p) (tag : Duet p) (e : Seam K) : Prop where
  root : Root a
  idem : tag * tag = tag
  through : ∃ E : GField, ∀ F ≥ E, ∀ z, e z ≠ 0 →
    ∀ (r s : F.G) (v : Gp p), color K F z = label p F r s v →
      tag * Duet.tag p F r s ≠ 0 →
      v • a.val.sharp = a'.val.sharp

namespace Tunnel

variable {a a' : TiltO p} {tag : Duet p} {e f : Seam K}

lemma sub (h : Tunnel a a' tag e) (hf : ∀ z, e z = 0 → f z = 0) :
    Tunnel a a' tag f :=
  let ⟨E,hE⟩ := h.through
  ⟨h.root,h.idem,E,fun F ge z hz => hE F ge z (mt (hf z) hz)⟩

lemma smul (h : Tunnel a a' tag e) (c : ℝ) : Tunnel a a' tag (c • e) :=
  h.sub (fun z hz => by simp [hz])

lemma pf (p : ℕ) [Fact p.Prime] (e : Seam K) :
    Tunnel (Tilt.pFlat p) (Tilt.pFlat p) 1 e := by
  refine ⟨root_pFlat, mul_one _, ⊥, fun F _ z _ r s v _ _ => ?_⟩
  rw [Tilt.sharp_pFlat]
  exact map_natCast (MulSemiringAction.toRingHom _ _ v) _

lemma mono (ha : Root a) (v : Gp p) (hv : a'.val = v • a.val) (e : Seam K) :
    ∃ E : GField, ∀ (r s : E.G), Tunnel a a' (Duet.tag p E r s) (e.piece E (label p E r s v)) := by
  obtain ⟨y,-,hy⟩ := global_integer (base p) _ ha
  obtain ⟨E,y,rfl⟩ := GField.exists_emb y
  have hy' : E.localCp (base p) y = a.val.sharp := hy
  refine ⟨E,fun r s => ⟨ha, Duet.tag_mul_self .., E, fun F ge z hz i j u hu ne => ?_⟩⟩
  have hc := e.monoHue_piece E (label p E r s v) z hz
  have : (r,s) = (GField.res ge i, GField.res ge j) := by
    by_contra ne'
    apply ne
    rw [← Duet.tag_res p ge, mul_comm (Duet.tag p F ..), ← mul_assoc,Duet.tag_tag p ne', zero_mul]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
  rw [← res_color K ge, hu, res_label] at hc
  have he : E.localProj (base p) u = E.localProj (base p) v :=
     (label_eq_iff.mp hc).trans (label_eq_iff.mp rfl).symm
  rw [hv,Tilt.sharp_smul, ← hy',← E.localCp_localProj,← E.localCp_localProj,he]

end Tunnel
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
