module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Consequence
public import OAI.NumberTheory.Langlands.BlochKato.TP.ZipFamily
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot

/-!
# Triangle identity wrappers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem tri_toAddSubgroup {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (X Y : ℝ → Submodule R M) (t : ℝ) :
    (tri X Y t).toAddSubgroup =
      tri (fun i => (X i).toAddSubgroup) (fun i => (Y i).toAddSubgroup) t := by
  ext
  simp only [tri, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, ← Submodule.sup_toAddSubgroup,
    Submodule.mem_toAddSubgroup, Submodule.mem_inf, Submodule.mem_iInf]

namespace Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] {B : Budget R U}

private def pad (X : Shape B ℝ) : Shape B (ℝ × ℝ) where
  level I p t := X.level I p t.2

private theorem pad_joint (X Y : Shape B ℝ) : X.pad.joint Y.pad = (X.triangle Y).pad := rfl

private theorem pad_family (X : Shape B ℝ) (I : Band) (C : ℝ → U) (v : ℝ → ℝ × ℝ) :
    X.pad.family I C v = X.family I C (fun r => (v r).2) := by
  apply le_antisymm
  · intro x hx
    exact ⟨hx.1, fun J h p t hp ht => hx.2 J h p (0,t) hp
      (fun r hr => ⟨posPart_nonneg (v r).1,ht r hr⟩)⟩
  · intro x hx
    exact ⟨hx.1, fun J h p t hp ht => hx.2 J h p t.2 hp (fun r hr => (ht r hr).2)⟩

variable [Module ℝ U]

private theorem pad_cone (X : Shape B ℝ) (I : Band) (a : U) (t : ℝ × ℝ) :
    X.pad.cone I a t = X.cone I a t.2 :=
  pad_family ..

private theorem pad_pulse (X : Shape B ℝ) (G : Type*) [AddCommGroup G] (a : U) (t : ℝ × ℝ) :
    X.pad.pulse G a t = X.pulse G a t.2 :=
  pulse_eq (pad_cone ..)

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {E : Point} [Module E.R R]

private theorem pad_sound {X : Shape B ℝ} (h : X.Sound E) : X.pad.Sound E := by
  have he : X.pad = X.change Prod.snd := by
    apply Shape.ext
    funext I p t
    exact (h.pos I p t.2).symm
  rw [he]
  exact h.change rate_snd

namespace Sound

variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

section

variable {X Y : Shape B ℝ} (hx : X.Sound E) (hy : Y.Sound E)
include hx hy

theorem triangle_family {I : Band} {C : ℝ → U} (hc : I.Lip C) {f : ℝ → ℝ}
    (hf : Multiplier I f) (t : ℝ) :
    (X.triangle Y).family I C (fun r => f r * t) =
      tri (fun i => X.family I C (fun r => f r * i))
        (fun j => Y.family I C (fun r => f r * j)) t := by
  replace hx := pad_sound hx
  replace hy := pad_sound hy
  simpa only [pad_joint, pad_family] using
    hx.joint_family hy.toRegular (hx.zip hy) hc (I.lip_const 0) hf t

theorem triangle_const {I : Band} {C : ℝ → U} (hc : I.Lip C) (t : ℝ) :
    (X.triangle Y).family I C (fun _ => t) =
      tri (fun i => X.family I C (fun _ => i))
        (fun j => Y.family I C (fun _ => j)) t := by
  simpa only [one_mul] using hx.triangle_family hy hc (.one I) t

theorem triangle_cone (I : Band) (a : U) (t : ℝ) :
    (X.triangle Y).cone I a t =
      tri (X.cone I a) (Y.cone I a) t :=
  hx.triangle_family hy (I.lip_smul a) (.identity I) t

end

variable [RadAPI] [IsReduced R]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

theorem joint_pulse {X Y : Shape B (S × ℝ)} (hx : X.Sound E)
    (hr : B.Radial E) (hy : Y.Sound E) (hs : B.Shimmers)
    (G : Type) [AddCommGroup G] [Finite G] (a : U) (b : S) (t : ℝ) :
    (X.joint Y).pulse G a (b,t) =
      tri (fun i => X.pulse G a (b,i)) (fun j => Y.pulse G a (b,j)) t :=
  (hr.light S).joint_pulse hx hy hs ..

theorem joint_slot {X Y : Shape B (S × ℝ)} (hx : X.Sound E)
    (hr : B.Radial E) (hy : Y.Sound E) (hs : B.Shimmers)
    (G : Type) [AddCommGroup G] [Finite G] (a : U) (b : S) (t : ℝ) :
    (X.joint Y).slot E G a (b,t) =
      tri (fun i => X.slot E G a (b,i)) (fun j => Y.slot E G a (b,j)) t := by
  apply Submodule.toAddSubgroup_injective
  simp only [(hx.joint hr hy).slot_add, tri_toAddSubgroup, hx.slot_add, hy.slot_add]
  exact hx.joint_pulse hr hy hs G a b t

theorem triangle_pulse {X Y : Shape B ℝ} (hx : X.Sound E)
    (hr : B.Radial E) (hy : Y.Sound E) (hs : B.Shimmers)
    (G : Type) [AddCommGroup G] [Finite G] (a : U) (t : ℝ) :
    (X.triangle Y).pulse G a t =
      tri (X.pulse G a) (Y.pulse G a) t := by
  simpa only [pad_joint, pad_pulse] using
    (pad_sound hx).joint_pulse hr (pad_sound hy) hs G a 0 t

theorem triangle_slot {X Y : Shape B ℝ} (hx : X.Sound E)
    (hr : B.Radial E) (hy : Y.Sound E) (hs : B.Shimmers)
    (G : Type) [AddCommGroup G] [Finite G] (a : U) (t : ℝ) :
    (X.triangle Y).slot E G a t =
      tri (X.slot E G a) (Y.slot E G a) t := by
  apply Submodule.toAddSubgroup_injective
  simp only [(hx.triangle hr hy).slot_add, tri_toAddSubgroup, hx.slot_add, hy.slot_add]
  exact hx.triangle_pulse hr hy hs G a t

end Sound
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
