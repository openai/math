module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Norm.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.EvalMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Transporting presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Abelian Conductor Polynomial _root_.CategoryTheory CategoryTheory _root_.Function Function
open BSDSpec.P8.Norm

namespace BSD.P8.Voyager
open Common GS Shoal


section

variable {L : Type} [Field L] [NumberField L] [Places L] (A : AV L) (p : Nat.Primes)
    (C : Completions L)

def shaPSpec : ShaP p A.spec C ≃+ A.ShaPrimary p :=
  PPrimary.congr p (Sel.toSha _ C)

lemma shaP_iff : Subsingleton (ShaP p A.spec C) ↔ NoP A.Sha p :=
  ((shaPSpec A p C).toEquiv.subsingleton_congr).trans ⟨NoP.of_pri,NoP.pri_subsingleton⟩

attribute [local instance] AV.fg

lemma presentsSha (ht : NoP (A.pts L) p) (hr : A.rank = 0) : PresentsSha p A.spec C := by
  let s := A.specSelPri C p
  let t := shaPSpec A p C
  let e := AddEquiv.ofBijective _ (A.selObsPri_bijective p ht hr)
  refine ⟨s.trans (e.trans t.symm), (A.mapsBase_obs_iff (.pri p) _).mpr fun x => ?_⟩
  exact congrArg Subtype.val (t.apply_symm_apply (e (s x)))

variable (r : Rotor p (A.SelPri p)) (w : QModZ.Dual (A.SelPri p))

def display : R p →+ Y p A.spec C :=
  (QModZ.dual (A.specSelPri C p).toAddMonoidHom).comp (r.orbit w)

lemma display_apply (f : R p) (x : S p A.spec C) :
    display A p C r w f x = r.orbit w f (A.specSelPri C p x) := rfl

abbrev twist (s : A.toGS ⟶ A.toGS) : AddMonoid.End (A.SelPri p) := s.onSel (.pri p)

lemma present (hw : r.Guides w) (s : A.toGS ⟶ A.toGS)
    {n : ℕ} [NeZero n] (hs : twist A p s ^ n = 1) (he : r.wind = twist A p s ^ (n-1)) :
    Presentation p s.spec r.walls (display A p C r w) := by
  let e := A.specSelPri C p
  constructor
  · intro x
    obtain ⟨k,hk⟩ := r.primary (e x)
    exact ⟨k,e.injective (by rw [map_nsmul,map_zero,hk])⟩
  · intro f x a k hx
    have he : p.val ^ k • e x = 0 := by rw [←map_nsmul,hx,map_zero]
    rw [display_apply,Rotor.orbit_mul,Rotor.turn_C]
    change r.orbit w f (r.weigh a (e x)) = _
    rw [r.weigh_val he,map_nsmul]; rfl
  · let t := twist A p s
    have hn := Nat.sub_add_cancel (NeZero.pos n)
    have l : r.wind * t = 1 := by rw [he,←pow_succ,hn,hs]
    have h : t * r.wind = 1 := by rw [he,←pow_succ',hn,hs]
    let i : A.SelPri p ≃+ A.SelPri p :=
      { __ := t
        invFun := r.wind
        left_inv := DFunLike.congr_fun l
        right_inv := DFunLike.congr_fun h }
    refine ⟨e.trans (i.trans e.symm), (A.mapsBase_slice_iff (.pri p) _ _).mpr
      (fun x => e.apply_symm_apply (i (e x))), fun f x => ?_⟩
    rw [display_apply,Rotor.orbit_mul,Rotor.turn_X]
    change r.orbit w f (r.wind (e (e.symm (t (e x))))) = _
    rw [e.apply_symm_apply,←Smolder.mul_op,l]; rfl
  · exact (QModZ.dual_surjective _ e.injective).comp hw
  · intro f
    rw [display,AddMonoidHom.comp_apply,map_eq_zero_iff _
      (QModZ.dual_injective _ e.surjective)]
    exact hw.zero_iff

end

attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

variable {p q : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ} {χ : Character q n}
    {Θ : Polynomial ℤ}
local notation "W" => χ.wheel E
local notation "L" => Wheel.absolute W
local notation "H" => Wheel.hub E χ.κ (Wheel.basisEmb _)

lemma presentationA {V : Wheel E m} (M : (W).Step V)
    (C : Completions ℚ) (hc : (M.rotorA p).Cycled) :
    ∃ g, Presentation p (C := C) M.sa.spec (M.JA p) g :=
  let ⟨_,hw⟩ := hc
  ⟨_,present _ p C _ _ hw M.sa (M.ρ_pow p) rfl⟩

lemma Chart.diagram (c : Chart P y p χ Θ) :
    Diagram p (χ := χ) (H) ((W).J p) := by
  intro C
  obtain ⟨w,hw⟩ := c.cycled
  have sl := c.norm_slice (L) (χ.sound E)
  have e := c.j_norm (L) (χ.sound E)
  rw [Wheel.Step.relNorm, Wheel.degree_absolute, pow_one] at e
  let a := (L).A.specSelPri C p
  let b := (W).X.specSelPri C p
  let u := b.symm.toAddMonoidHom.comp (((L).inA p).comp a.toAddMonoidHom)
  have ub x : b (u x) = (L).inA p (a x) := b.apply_symm_apply _
  have hp := present _ p C _ _ (sl.guides hw) (L).sa ((L).ρ_pow p) rfl
  change Presentation _ _ ((L).JA p) _ at hp
  rw [e] at hp
  refine ⟨u, ((L).A.mapsBase_slice_iff (.pri p) (L).i _).mpr ub, _,_,
    present _ p C _ _ hw (W).s ((W).σ_pow p) rfl, hp, fun f x => ?_⟩
  exact (congrArg (((W).rotor p).orbit w f) (ub x)).trans
    (DFunLike.congr_fun (sl.project (w := w) f) _)

omit [NeZero n] in
lemma shapiro : Shapiro p E.spec q n :=
  let A := E.bc (algebraMap ℚ (K q n))
  ⟨A.spec_hasEv _, fun _ _ => Sel.eval_primary _ _ _ A.spec_isAV _ p⟩

variable (E χ)

lemma port_iff (C : Completions (K q n)) :
    Subsingleton (ShaP p (E.spec.over (K q n)) C) ↔ NoP (W).X.Sha p := by
  let := Places.canonical (K q n)
  let s := χ.pierSha E
  exact (shaP_iff (E.bc (algebraMap ℚ (K q n))) p C).trans
    ⟨fun h => h.of_injective s.toAddMonoidHom s.injective,
      fun h => h.of_injective s.symm.toAddMonoidHom s.symm.injective⟩

lemma points_iff (d : m ∣ n) :
    Bijective (E.mapPts (inc q d)) ↔ Surjective ((χ.layer E d).Δ.onPts ℚ) := by
  rw [Bijective,and_iff_right (E.mapPts_injective _),
    ← Surjective.of_comp_iff _ ((χ.lower d).pierPts E).surjective]
  have t : (χ.pierPts E) ∘ (χ.layer E d).Δ.onPts ℚ =
      E.mapPts (inc q d) ∘ ((χ.lower d).pierPts E) :=
    funext (χ.pierPts_layer E d)
  rw [←t]
  exact ⟨fun h y => let ⟨x,hx⟩ := h ((χ.pierPts E) y); ⟨x,(χ.pierPts E).injective hx⟩,
    (χ.pierPts E).surjective.comp⟩

end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
