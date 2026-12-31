module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.Twine

/-! Recover invariance on the two-axis archive via pure-time secant. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Pulse _root_.Filter

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) (g : Config F)

variable [T.ProductLaws] [RankQuotients.{0}] [T.SecantLaws]

lemma loop {L : T.Lock} [L.CanFold]
    {X : B.R.N} {x : (L.prod (Option Unit)).Flag X} {js : List Unit}
    {y : (Unit → Dancer T g) → L.unary.Flag X} {G : Subgroup T.K}
    (sp : Recording.Spools (lateBeat T g) (ZF.subtype T.K g.i) js y x)
    (hj : js.Nodup) (hy : ∀ n, Pit.fixed G (y n)) :
    Pit.fixedAxes G x := by
  let U : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  have hu : U.f ≤ atTop := Ultrafilter.of_le _
  let s (t : ℝ) (_ : Unit) : Dancer T g := (.ofAdd t,1)
  have te (j) : Tendsto (fun t => s t j) U.f (lateBeat T g) :=
    tendsto_comap_iff.mpr (tendsto_id.mono_left hu)
  have hh : Hier (fun _ => lateBeat T g) U.f s js := by
    cases js with
    | nil => trivial
    | cons j js =>
      cases js with
      | cons k ks => exact ((List.nodup_cons.mp hj).1 (List.mem_cons.mpr (.inl rfl))).elim
      | nil =>
        refine ⟨fun p hp eq => ?_, trivial⟩
        filter_upwards [(te j).eventually (hp (s 0))] with t ht
        rw [eq (s t) (s 0) (by simp)]
        exact ht
  let z (t) := Recording.castAxis (ZF.subtype T.K g.i) (s t)
  have he : T.Escapes z U.f := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · change Tendsto (fun t : ℝ => |0-t|) U.f atTop
      simp only [zero_sub, abs_neg]
      exact tendsto_atTop_mono (fun _ => le_abs_self _) (tendsto_id.mono_left hu)
    · change Tendsto (fun t : ℝ => |t-0|) U.f atTop
      simp only [sub_zero]
      exact tendsto_atTop_mono (fun _ => le_abs_self _) (tendsto_id.mono_left hu)
    · exact (h rfl).elim
  intro k hk
  refine L.fixed_of_recover he (1,k) ?_ x (y ∘ s) (fun _ => hy _ k hk) (sp U s hh)
  rintro t (_|_)
  · exact Commute.one_right _
  · change Commute (1,k) (Multiplicative.ofAdd t,1)
    simp [Commute, SemiconjBy, Prod.mk_mul_mk]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
