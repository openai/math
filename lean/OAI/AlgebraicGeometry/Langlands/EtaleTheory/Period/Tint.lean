module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Studio
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cut

/-! Testing the strokes on constants. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open _root_.CategoryTheory Inf HTheory
open scoped TensorProduct

section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

private def seed (s : R) (x : R →+* A) (a : A) : (box s 1 x).X 0 :=
  (entry ..).symm (Env.v s 1 x _ Classical.ofNonempty a)

private lemma viz (s : R) (x : R →+* A) (a : A) :
    entry s 1 x 0 (seed s x a) = Env.v s 1 x _ Classical.ofNonempty a :=
  (entry ..).apply_symm_apply _

private lemma detect (s : R) (x : R →+* A) (I : Type) :
    Function.Injective (Env.red s 0 x I) :=
  (RingHom.injective_iff_ker_eq_bot _).mpr (by simpa using Env.nil s 0 x I)

private lemma any_cycle (s : R) (x : R →+* A) (c) : (box s 1 x).d 0 c = 0 := by
  apply (entry ..).injective
  apply detect
  rw [entry_d]
  simp [Finset.sum_range_succ,sgn,← RingHom.comp_apply,Env.red_face]

private lemma seed_step (s t : R) (x : R →+* A) (y : R →+* B) (a : A) (f : A →+* B)
    (h : ∀ r, f (x r) = y r) (l : t ∣ s) :
    (step x y f h l (le_refl 1)).f 0 (seed s x a) = seed t y (f a) := by
  apply (entry ..).injective
  rw [entry_step,viz,viz,Env.push_v]
  rfl

end

variable [PeriodRings] [PeriodRingModel] {p : ℕ} [Fact p.Prime]

namespace Studio

variable (s : Studio p)

private lemma test (h : SP (origin p)) (d)
    (c : (box 0 d (coeff p)).X 0) (hc : (box ..).d 0 c = 0)
    (k : (box 0 d (base p)).X 0) (hk : (box ..).d 0 k = 0)
    (e : (step (coeff p) (base p) (generic p) (fun _ => rfl) dvd_rfl le_rfl).f 0 c = k)
    (b : s.r.B)
    (q : ∀ n : ℕ, (s.r.crystal (n+1)).put d b =
      (step (coeff p) (coeff p) (.id _) (fun _ => rfl) (dvd_zero (level p n)) le_rfl).f 0 c)
    (x : DR.H DR.full (origin p) 0)
    (hx : s.cmp.cmp d (origin p) 0 (atH 0 d (base p) 0 ((box ..).cls k hk)) =
      DR.lower (DR.head_full d) _ _ x) :
    s.render d h 0 x = J.mk p d (s.r.ι b) ⊗ₜ (E p _).one := by
  let y := (atAff 0 d (coeff p)).f 0 c
  have hy : (Pot p d).Ob.d 0 y = 0 := (atAff ..).cocycle hc
  have hz : ((Pot p d).ρ (rests (origin p))).H 0 ((Pot p d).Ob.cls y hy) =
      atH 0 d (base p) 0 ((box ..).cls k hk) := by
    rw [Cx.Hom.H_cls,atH,Cx.Hom.H_cls]
    exact Cx.cls_congr _
      ((atAff_res (coeff p) (base p) (generic p) (fun _ => rfl) rfl 0 c).trans (congrArg _ e))
  rw [s.render_eq h _ _ _ _ hx,← hz]
  refine (s.spine d).base (s.prepared h d) y hy b (fun n => ?_)
  symm
  refine (((fade p d n).pull (hub p)).R_unit zariski 0 ((loadBox _ _ _).f 0 c)).trans
    (congrArg _ ?_)
  change ((unload _ _).app (sp (coeff p))).f _ _ = item (s.r.nib d n) (s.r.token d n b)
  rw [load_drop,s.r.nib_token,q]

lemma constant (d) (h : SP (origin p)) (z : ℤ_[p]) :
    s.render d h 0 (algebraMap ℚ_[p] (QpBar p) z • DR.unit _) =
      algebraMap ℚ_[p] _ z ⊗ₜ (E p _).one := by
  have q (n) :
      (s.r.crystal (n+1)).put d (s.r.σ z) = ground (level p n) d (coeff p) z := by
    cases d with
    | zero => exact Subsingleton.elim ..
    | succ d =>
      apply (entry ..).injective
      erw [(s.r.crystal (n+1)).entry_put, (s.r.crystal (n+1)).emb_base, entry_ground]
  rw [show algebraMap ℚ_[p] (QpBar p) z = base p z from (coe_coeff ..).symm]
  rw [s.test h d _ (ground_cycle 0 d _ z) _ (ground_cycle 0 d _ z)
    (ground_step ..) (s.r.σ z) (fun n => (q n).trans (ground_step ..).symm) _ (s.cmp.constant d z),
    s.r.ι_σ, AlgHom.commutes]

lemma residue (h : SP (origin p)) (x : Inte p) :
    same (J.res p) (s.render 1 h 0 (x.val • DR.unit _)) =
      algebraMap (QpBar p) _ x.val ⊗ₜ (E p _).one := by
  obtain ⟨b,hb⟩ := s.r.surj (inc p x)
  have q (n) : (s.r.crystal (n+1)).put 1 b = seed (level p n) (coeff p) x := by
    apply (entry ..).injective
    apply detect
    erw [(s.r.crystal (n+1)).entry_put, (s.r.crystal (n+1)).red_emb, viz, Env.red_v]
    rw [Prism.theta,RingHom.comp_apply,hb]
    exact reduce_inc ..
  rw [s.test h 1 (seed 0 (coeff p) x) (any_cycle ..)
      (seed 0 (base p) x.val) (any_cycle ..) (seed_step _ _ (coeff p) (base p) x (generic p) _ _)
      b (fun n => (q n).trans
        (seed_step _ _ (coeff p) (coeff p) x (.id _) _ _).symm) _
      (s.cmp.one _ _ _ (by rw [viz, Env.red_v])),
    same_tmul,J.res_mk,s.r.θ_ι,hb]
  rfl

@[expose] def miniature : Miniature p where
  finite h i := ((s.prepared h 0).fg i).Q
  part d := s.render d
  natural hx hy _ _ l := s.natural hx hy l
  cup _ _ h _ _ _ e := s.cup _ h e
  vanishes d _ h i x hx := by
    rw [s.render_eq h _ _ _ 0 (by rw [map_zero,(DR.mem_Fil d x).mp hx]),map_zero]
  constant := s.constant
  residue := s.residue

end Studio
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
