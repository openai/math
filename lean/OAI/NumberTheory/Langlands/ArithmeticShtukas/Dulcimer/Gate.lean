module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Songbook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Loop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Linen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Alias.Shift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Preview.BandPreview

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup EN
open Compression Pulse FieldSetup Audition _root_.Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

open Tori Bandstand
variable (sh : Shell g)

@[expose]
def Gate (T : Tower B) [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
    (f : Festival B P R) (g : Config F) (sh : Shell g) (S : Finset Nat.Primes)
    (m : Micro) : Prop :=
  ∀ {M : Lab finiteKit} {k : ℝ} {z : Msg (setup g sh).Main Unit M}, RipeAt m k z →
    ∀ {b : (setup g sh).Ledger Unit} {c}, b.OK S → b.Static c →
    ∀ (j : ℝ) (w : PosReal),
    ∃ x : ((T.levelLock S).prod (Option Unit)).Flag (f.rep.wire (R w M)),
      (pit T f g sh S).airy _ w x ∧ Pit.fixedAxes (KF T.K g.i) x ∧
      ∀ d ∈ crowdK T f g sh S, ∀ {t : d.scope.Stop Unit} {c'} {a},
        b.At t c c' → (∀ i, rep T g (a i) (t.x i)) →
        (∀ u, (b.song t c c' j (arguments u)).Bounded k) →
          d.ear.Hinted m w z (b.song t c c' j ∘ arguments) a x

variable [HorizontalLockAPI] [Hushing T] [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}]
variable [Reprise] [Pirouette] [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
variable [DiagLaw] [DiagApprox] [ReflexLaws] [HaveKinematics] [Ledger.OrchestraAPI]
variable [ScalarAPI g.E] [ScopeAPI T] [Picard T.K]
variable [(T.levelLock S).CanFold] [T.SecantLaws] [RankQuotients.{0}]

include hf hs
variable [InterpolationAPI] [Absorption T.K] [SecondCountableTopology T.K]

theorem gate (hsplit : ∃ n, g.split = P.K n) :
    ∀ᶠ m in comap Micro.M atTop, Gate T f g sh S m := by
  filter_upwards [striking (setup g sh).Main] with m hf₀
  intro M k z hz b c hb hc j w
  have hp := pristine g sh hs
  have su := hb.book_suited (Ledger.OrchestraAPI.split _) hp hc j
  obtain ⟨u,hu,fix⟩ := songbook T hf g hs hsplit su hz.valid w
  obtain ⟨js,js_nodup,js_all,x,hx,sp⟩ := InterpolationAPI.interpolate hf hs u
  refine ⟨x,hx,loop T g sp js_nodup (fix 1),?_⟩
  rintro _ ⟨d,h,hv₀,hd,s,concert,r,hr⟩ t c' a hat ha hbd
  let l := scope g sh P d h hv₀
  have hl : b.On t c c' S P :=
    ⟨hb,hc,hat,rfl,hd,hp _ hd⟩
  have hv := hl.pristine.unram l.v
  have o := (Ledger.OrchestraAPI.ready l).1
  choose α hα e he using fun i => wind g P d h hd hv (ha i)
  let f' := (Dulcimer.mic T f g sh S d h hv₀ s r).ear.signal m w z ∘ (b.song t c c' j ∘ arguments)
  have lt : tolerance m / 8 * √w < tolerance m / 2 * √w :=
    mul_lt_mul_of_pos_right (by linarith [tolerance_pos m]) (Real.sqrt_pos.mpr w.2)
  suffices ∃ V : UFrame ℤ, V.f ≤ atTop ∧
      Hierarchical (r.Recovered a f' x) V js (tolerance m / 2 * √w) by
    obtain ⟨V,hV,hh⟩ := this
    exact ⟨V,js,hV,js_nodup,hh⟩
  rw [← hr.F] at e
  refine r.from_spool sp js_all _ _ (stage_tendsto g P d h hv)
    (stage_mono _ _ _ _ hv).injective _ hα e _ lt ?_
  have hct : ∀ᶠ n : Unit → ℤ in atTop, ∀ i, 0 ≤ ct (step T g (α i (n i))) := by
    simp_rw [ct_step]
    refine eventually_all.mpr fun i => ?_
    have he : Tendsto (fun n : Unit → ℤ => n i) atTop atTop := by
      refine tendsto_atTop.2 fun v => ?_
      exact (eventually_ge_atTop (fun _ : Unit => v)).mono fun n hn => hn i
    exact ((tendsto_comap_iff.mp (hα i)).comp he).eventually (eventually_ge_atTop _)
  filter_upwards [hl.seed j o, hct] with n seed ct
  exact Alias.late (h := h) hf u hu concert hr hd hv hf₀ hz _ ct (fun i => he i (n i))
    seed (hl.sane j o _) (hbd _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
