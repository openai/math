module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ShearCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.Pink.TrivialShear

/-!
# Producing pings from a shear
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Shear

variable (S : Shear)

abbrev w (X : S.frames → ℂ) (i) := X (.inr (.inl i))
abbrev d (X : S.frames → ℂ) := X (.inr (.inr ()))
abbrev hum (X : S.frames → ℂ) := solo S.ψ S.v S.c (S.w X) (S.d X)

lemma lifts_one {X : S.frames → ℂ} (e : X (.inl ()) = 1) :
    S.lifts 1 (S.w X - S.v) (S.hum X) = X := by
  ext (_|i|_)
  · exact e.symm
  · change (1 • S.v + (S.w X - S.v)) i = _
    rw [one_smul,add_sub_cancel]
  · change S.c*1 + _ + _ = S.d X
    rw [hum,solo,riff,toBilin'_apply',mul_one]; abel

lemma lifts_w (w y) : S.w (S.lifts 1 w y) - S.v = w := by
  change (1:ℂ) • S.v + w - S.v = w
  rw [one_smul, add_sub_cancel_left]

lemma lifts_hum (w y) : S.hum (S.lifts 1 w y) = y := by
  rw [hum,solo,S.lifts_w,riff,toBilin'_apply']
  change S.c*1 + _ + y - _ - _ = _
  rw [mul_one]; abel

lemma ping {m : PointedDomain} (r : S.Realized m) :
    ∃ z, Nonempty (ShearCoordinates (m.h z) S.h S.ψ S.v S.c) := by
  obtain ⟨z,f,t⟩ := r
  let e : S.frames → ℂ := Sum.elim (fun _ => 1) 0
  let X (g) := (f.rep g).val *ᵥ e
  have u : X 1 = e := by unfold X; rw [map_one,Units.val_one,one_mulVec]
  have reg := regular_pi_iff.mp (show Regular X from
    f.regular_rep.units_val.matrix_mulVec regular_const)
  have gal (σ g) : X (m.P.gal σ g) = twist σ (X g) := by
    have et : twist σ e = e := by
      ext (_|_)
      · exact map_one σ
      · exact map_zero σ
    unfold X
    rw [twist_matrix_mulVec,et]
    rw [show f.rep (m.P.gal σ g) = twist σ (f.rep g) from congrArg Subtype.val (f.gal σ g)]
    rfl
  have step (s g) (hx : X g (.inl ()) = 1) :
      X (m.h z s * g) = S.lifts 1 ((S.h.rep s).val *ᵥ (S.w (X g) - S.v))
        (beat s * S.hum (X g)) := by
    unfold beat
    rw [← t,S.lifts_one hx]
    unfold X
    rw [map_mul,Units.val_mul,mulVec_mulVec]
  have top {g} (hg : g ∈ (m.h z).mumfordTate.inside) : X g (.inl ()) = 1 := by
    apply Hodge.pigment_stable ((reg _).zClosed_eq regular_const) _ _ _ hg
    · intro σ g hx
      rw [Set.mem_ofPred,gal]
      change σ _ = _
      exact (congrArg σ hx).trans (map_one σ)
    · intro s g hx
      rw [Set.mem_ofPred,step s g hx]; rfl
    · rw [Set.mem_ofPred,u]; rfl
  refine ⟨z,⟨⟨fun g => S.w (X g),fun g => S.d (X g),
    regular_pi_iff.mpr (fun _ => reg _),reg _,
    fun σ g => by rw [gal]; rfl,fun σ g => by rw [gal]; rfl,
    by rw [u]; rfl, by rw [u]; rfl, ?_,?_⟩⟩⟩
  · intro s g hg; rw [step s g (top hg),S.lifts_w]
  · intro s g hg; rw [step s g (top hg)]
    exact S.lifts_hum _ _

end Shear

lemma silent {m : PointedDomain} {c : ℂ} (r : (Dummy.shear c).Realized m)
    {n : Type} [Fintype n] [DecidableEq n] (k : Hodge (gl n)) (ψ : Matrix n n ℂ) :
    ∃ z, Nonempty (ShearCoordinates (m.h z) k ψ 0 c) := by
  obtain ⟨z,⟨p⟩⟩ := (Dummy.shear c).ping r
  change ShearCoordinates (m.h z) Dummy.h (J Unit ℂ) 0 c at p
  refine ⟨z,⟨⟨fun _ => 0,p.d,regular_const,p.d_reg,fun σ _ => (twist_zero σ).symm,
    p.d_gal,rfl,p.d_one,fun _ _ _ => by simp,?_⟩⟩⟩
  intro s g hg
  simpa [solo,riff] using p.d_step s hg
