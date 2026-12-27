module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CordFiberOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ramp

/-!
# The performance on a pointed curve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open Common TruncPath Mesh Dia
open scoped Common.Analytic

lemma separates (v : meshAlg.V) : ∃ g : meshAlg.E v v, Injective (χ g) := by
  let g : (geo placeAlg).E v v := .loop .F
  have w : ((geo placeAlg).wave g : ℂ) = 6⁻¹ :=
    by unfold g; rw [geo_wave_loop]; simp [Pulse.wave]
  refine ⟨g,fun i j e => ?_⟩
  change χ (G := geo placeAlg) g i = χ g j at e
  simp only [χ,Units.val_zpow_eq_zpow_val] at e
  rw [w,inv_zpow,inv_zpow,inv_inj] at e
  have h : (6:ℝ)^i = (6:ℝ)^j := by
    apply Complex.ofReal_injective
    simpa
  exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<6)).injective h

open Ledge

variable {R : Type} [CommRing R] (a : Qbar →+* R)
variable (ha : a.Smooth) [(QP.spec a ha).AffCurve] (x : (Sch.spec a).pt (.id Qbar))

abbrev ok (v) : (place x.1 v).comp a = moon v := (tip a x v).2

variable {F D A Q Z : Dia (QP R)} {f : F ⟶ᵈ D} {l : F ⟶ᵈ Q}
    {c : ConeView f A} (e : ConeView (plusLift l f) Z)
    (w : F.restrict a ha ⟶ᵈ Q.bc x.1)

abbrev booth (F : Dia (QP R)) (r n) := (F.cordTotalN a ha placeAlg n).twist r

abbrev aerial (r n) : FMap (band Z x.1 r n) (booth a ha F r n) :=
  fun v => cover (τ := sky a v) (t := tip a x v) e (roofB a ha x w (moon v)) n

omit [(QP.spec a ha).AffCurve] in
lemma aerial_hom (r n) :
    (band Z x.1 r n).Hom (booth a ha F r n) (aerial a ha x e w r n) := by
  have hh : (Q.cordFiberN x.1 placeAlg n).Hom (F.cordTotalN a ha placeAlg n)
      (fun v => (roofB a ha x w (moon v)).sliceQ n) :=
    w.cord_B_slice placeAlg n
  exact (hh.comp ((Q.inl D ≫ᵈ e.ι).cordFiber_B_slice x.1 placeAlg n)).twist r

private lemma motionSquare {X : Type} [TopologicalSpace X] {τ : Param R X} {y : X}
    (hF : F.Threaded τ) (hD : D.Threaded τ) (f : F ⟶ᵈ D) (n) (p : PathQ y y) (z) :
    hF.stepN n p (f.height (τ y) n z) = f.height (τ y) n (hD.stepN n p z) :=
  Subtype.ext (hF.motionQ_natural hD ℚ f p _)

variable {a x w}
    (led : ∀ v, Ledge (sky a v) (tip a x v) f l (roofB a ha x w (moon v)))
    {m r j : ℤ} {b : Beat m}
    {W U : Cord meshAlg} {ι : FMap W U} {π : FMap U (unit meshAlg)}
    {d} {u : FMap U (booth a ha F r (j+1))}
    (s : Split ι π)
    (k : SetPiece a moon x.1 (ok a x) b r j (j+1) rfl D c U π d u)

omit [(QP.spec a ha).AffCurve] in
include led in
lemma setup :
    ∃ p : Desk k.S (band Z x.1 r (j+1)),
      (∀ v, aerial a ha x e w r (j+1) v (p.e v) = u v (s.sec v)) ∧
      (∀ v, p.i v = ramp c e (place x.1 v) _) ∧
      (∀ v, p.pr v = pr e (place x.1 v) _) := by
  choose t t₁ t₂ using fun v => cover_lift e (led v) _ _ _
    (k.lift v _ (s.proj v))
  exact ⟨{
    e := t
    i := _
    pr := _
    hom_i := ((entrance c e).cordFiber_B_slice x.1 placeAlg _).twist r
    hom_pr := ((Q.inr D ≫ᵈ e.ι).cordFiber_B_slice x.1 placeAlg _).twist r
    inj v := ramp_inj c e (led v) j (k.van v)
    unit := t₂
    comp v := pr_ramp c e _ _
  },t₁,fun _ => rfl,fun _ => rfl⟩

variable (tf : skyline a F) (td : skyline a D) (ta : skyline a A) (tz : skyline a Z)

section

variable (p : Desk k.S (band Z x.1 r (j+1)))
    (hi : ∀ v, p.i v = ramp c e (place x.1 v) _)
    (hp : ∀ v, p.pr v = pr e (place x.1 v) _)

include led hi hp

omit [(QP.spec a ha).AffCurve] in
include td ta in
lemma roll : Rolls tz (x := x) p.console := by
  intro v q
  have hh : k.S.Steps v ((ta v).stepN (x := tip a x v) (y := tip a x v) (j+1) q)
      ((td v).stepN (x := tip a x v) (y := tip a x v) (j+1) q) := by
    obtain ⟨q,rfl⟩ := Quotient.exists_rep q
    exact k.steps v q
  refine p.moves _ hh ?_ ?_ ?_
  · rw [hi]
    intro z
    exact motionSquare (tz v) (ta v) (entrance c e) (j+1) q z
  · rw [hp]
    intro z
    exact (motionSquare (td v) (tz v) (Q.inr D ≫ᵈ e.ι) (j+1) q z).symm
  · rw [hi]
    intro z
    apply ramp_lift c e (led v) j
    rw [map_sub, sub_eq_zero]
    exact (led v).roof_step e (j+1) (tz v) q z

end

variable {test : ∀ v, W v →ₗ[ℚ] (Sing.Betti ((Sch.spec a).pt (moon v)) ℚ).slice 1}
    {scale : ℚ}
    (cup : ∀ v y, (u v (ι v y)).val = F.baseCup (sky a v)
      (scale • (test v y).val) (d v 1).val)
    (hu : U.Hom (booth a ha F r (j+1)) u)
    (hm : 1 ≤ m.toNat)

abbrev aria (x : (Sch.spec a).pt (.id Qbar))
    (test : ∀ v, W v →ₗ[ℚ] (Sing.Betti ((Sch.spec a).pt (moon v)) ℚ).slice 1) :
    FForm W (stage a ha x m.toNat) :=
  fun v => (Sing.head (tip a x v) hm).flip ∘ₗ test v

include k tf td ta hu cup

include led tz e in
lemma sing :
    Audible b (P := stage a ha x m.toNat) (fun _ => centered)
      (s.hue (aria ha hm x test) scale) := by
  obtain ⟨p,pe,hi,hp⟩ := setup ha e led s k
  have h := roll ha e led k td ta tz p hi hp
  refine Desk.audible (d := p) s (aerial_hom ..) hu pe ?_ h.moves
    (shadow_assoc x tz h.long) (shadow_pair ha x tz r h.long) separates
  intro v z y hz
  rw [hi,hp]
  have sur : Surjective ((F.toFiber (sky a v) ℚ (tip a x v)).sliceQ j) :=
    Surjective.of_comp (g := d v) (k.gen v).2
  obtain ⟨t,r,pr,ht⟩ := cover_trim c e (led v) j z (scale • test v y) (d v 1)
    (tf v) (tz v) ((congrArg Subtype.val hz).trans (cup v y)) sur (h.long v) hm
  refine ⟨t,r,pr,fun q => ?_⟩
  rw [k.star]
  exact (shadow_val x tz h.long v t q).trans ((ht q).trans (by rw [map_smul]; rfl))

lemma perform :
    Audible b (P := stage a ha x m.toNat) (fun _ => centered)
      (s.hue (aria ha hm x test) scale) := by
  obtain ⟨Q,l,w,led⟩ := exists_ledge a ha x f
  refine sing ha (plusLift l f).view (w := w) (fun v => led _) s k tf td ta
    ?_ cup hu hm
  intro v
  apply (tf v).cone
  rintro (i | i)
  · exact (led _).threaded i
  · exact td v i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
