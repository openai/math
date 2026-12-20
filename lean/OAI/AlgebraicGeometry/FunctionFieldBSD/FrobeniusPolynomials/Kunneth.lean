module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import all OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.ProperKunneth
import all OAI.NumberTheory.Transcendence.PeriodRelations.IntegralCohomology.SmoothKunneth
import OAI.NumberTheory.Transcendence.Deep.PBC.Defect


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open Et Et.Hirsch
open Function (Bijective)

variable {X Y Z : Scheme.{0}}
variable [EtLineLocalSurj] [EtLocalBC.{0}]

section

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {k : Type} [Field k] [IsAlgClosed k] {f : X ⟶ Sp k} [Smooth f]
variable {g : Y ⟶ Sp k} [QuasiCompact g] [QuasiSeparated g]
variable {p : Z ⟶ X} {q : Z ⟶ Y}

private lemma closed_stalk (n : ℕ) (sq : IsPullback p q f g)
    (z : KummerRoot.On ℓ (Sp k))
    (x : Sp k ⟶ X) (hx : x ≫ f = 𝟙 _) :
    ((alpha p (pull (ZMod (ℓ^n)) q)).app (Scheme.GeomPt.of x)).Qiso := by
  let a := Scheme.GeomPt.of x
  have pb := IsPullback.of_hasPullback p a.locMap
  have h1 := IntegralCohomology.SchemeKU.strict_prod z x hx ((pb.paste_horiz sq.flip).flip)
  have prime : ℓ.Prime := Fact.out
  have h : (pull (ZMod (ℓ^n)) (Limits.pullback.fst p a.locMap ≫ q)).Qiso := by
    refine Et.qiso_pull_zmod _ (pow_pos prime.pos _) (fun u hu hd => ?_)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hu prime).mp (hu.dvd_of_dvd_pow hd)
    exact h1
  rw [pull_comp] at h
  have e := ((EtSite.map (Limits.pullback.snd p a.locMap)).toStalk_qiso
    (coeff (ZMod (ℓ^n)) _) a.strict_loc.etCenter).comp h
  rw [← Cx.Hom.comp_assoc, pull, ← CxSh.Arrow.toStalk _ (EtSite.cart pb),
    Cx.Hom.comp_assoc] at e
  have : QuasiCompact p :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : QuasiSeparated p :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) sq.flip inferInstance
  have bc := EtLocalBC.bc pb (coeff_isGE (ZMod (ℓ^n)) _).boundedBelow
  change ((alpha p _).app a).Qiso
  rw [← a.push_locPt, alpha_app]
  exact (bc.arrow _ rfl (CxSh.Arrow.isPull_const_id _ _) _).cancel_left e

private lemma bijective_send (n : ℕ) (sq : IsPullback p q f g)
    (good : (ℓ : k) ≠ 0) (i : ℤ) :
    Bijective (send p (pull (ZMod (ℓ^n)) q) i) := by
  obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed good
  have h := closed_stalk n sq z.sp
  -- As in Deep/Artin/Curve's EtSite.qiso_of_kpt (avoid importing
  -- analytic comparison). Closed points detect.
  refine bijective_send_of_stalk _ _ (fun a _ => ?_) i
  let u := alpha p (pull (ZMod (ℓ^n)) q)
  change (u.app a).Qiso
  refine Cx.fiber.acyclic_iff.mp fun i => ?_
  let C := (CxSh.fiber u).H i
  suffices ∀ v : C.stalk a, v = 0 from ⟨fun b c => (this b).trans (this c).symm⟩
  intro v
  obtain ⟨x,hx,r,w,rfl⟩ := EtSite.act_from_closed f C.sheets a v
  have hw : w = 0 := ((Cx.fiber.acyclic_iff.mpr (h x hx)) i).elim w 0
  rw [hw]
  exact r.act_global C.additive.zero

end

open Hirsch EtaleHirsch KProof Deep

variable {l : ℕ} [Fact l.Prime]
variable {I : Type} [Fintype I] {d : I → ℤ}
variable {K : Type} [Field K] [IsAlgClosed K]
variable {f : Z ⟶ X} {g : Z ⟶ Y} {x : X ⟶ Sp K} {y : Y ⟶ Sp K}
variable [Smooth x] [QuasiCompact y] [QuasiSeparated y]
variable {b : ∀ a, cohomZ Y l (d a)}

private lemma defect_expand (hl : (l : K) ≠ 0) (h : Frame b) (hy : IsFinite Y l)
    (sq : IsPullback f g x y) (i : ℤ) :
    ∃ e : ℕ, ∀ n : ℕ, Defect (l^e)
      (expand f (fun a => pullH (ZMod (l^n)) g (d a) (b a n)) i) := by
  choose k hk hg using fun n => realize (R := ZMod (l^n)) (d := d)
    (K := cochain (ZMod (l^n)) Y) (fun a => b a n)
  have aux : ∃ e : ℕ, ∀ n, Defect (l^e) (pushK X (k n) (i := i)) := by
    refine defect_rg l (fun n => CxSh.Hom.const (EtSite X) (k n)) (fun n _ => ?_)
      (fun n _ => (coeff_isGE _ _).Rsections) (fun j => ?_) i
    · change (formal _ d).IsGE 0
      apply Cx.sum.isGE
      exact fun a j hj => Cx.single.isGE j (hj.trans_le (h.nonneg a))
    · obtain ⟨e,he⟩ := defect_realize hy h j
      exact ⟨e,fun n _ => he n _ (hk n) (hg n)⟩
  obtain ⟨e,he⟩ := aux
  refine ⟨e,fun n => (he n).transfer (join_bijective ..)
    (bijective_send n sq hl i) ?_⟩
  exact send_pushK_join _ (pull_linear _ _ g) (hk n) (fun a => by rw [hg]; rfl) i

private lemma rat_expand (hl : (l : K) ≠ 0) (h : Frame b)
    (hx : IsFinite X l) (hy : IsFinite Y l)
    (sq : IsPullback f g x y) (i : ℤ) :
    Bijective (expTow f g b i).rat := by
  have fin (n) : Finite (src l X d i n) := by
    have := hx.tower
    change Finite (∀ a, tower X l (i - d a) n)
    infer_instance
  obtain ⟨e,he⟩ := defect_expand hl h hy sq i
  apply rat_bijective _ (pow_ne_zero e (Fact.out (p := l.Prime)).ne_zero)
  intro n
  convert he n using 1
  funext x
  rw [expTow,sum_f]
  rfl

public theorem smooth_kunneth (hl : (l : K) ≠ 0)
    (sq : IsPullback f g x y) (hx : IsFinite X l) (hy : IsFinite Y l) :
    IsProduct l f g := by
  obtain ⟨I,_,d,b,h⟩ := exists_frame hy
  intro i
  have : Bijective (kMap l f g i ∘ assemble X b i) := by
    rw [Function.comp_def, funext (cmp f g b i)]
    exact rat_expand hl h hx hy sq i
  refine ⟨?_, this.2.of_comp⟩
  intro x y e
  obtain ⟨x,rfl⟩ := assemble_surjective X h i x
  obtain ⟨y,rfl⟩ := assemble_surjective X h i y
  exact congrArg _ (this.1 e)

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
