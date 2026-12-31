module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Preview.BandPreview
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Concert.LateShow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandHorizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Headliner.OnBill

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)
open EN Pulse FieldSetup Audition Compression Tori _root_.Filter

variable [HorizontalLockAPI] [Hushing T] [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}]
variable [Pulse.HitAPI] [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
variable [DiagLaw] [DiagApprox] [ReflexLaws] [HaveKinematics] [Ledger.OrchestraAPI]
variable [ScalarAPI g.E] [ScopeAPI T] [Picard T.K]
variable [(T.levelLock S).CanFold] [T.SecantLaws] [RankQuotients.{0}]

include hf hs

theorem teaser (hsplit : ∃ n, g.split = P.K n)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (forecast :
      ∀ {κ : Type} [Fintype κ] {D : BandData g.setup.Main κ J g.split}
        {M : Lab finiteKit} {z : Msg g.setup.Main Unit M} {w : PosReal}
        (u : Daybook T f g S D z w), u.Interpolates) :
    ∀ᶠ m in comap Micro.M atTop, Preview T f g S m J := by
  filter_upwards [striking g.setup.Main] with m hf₀
  intro M k z hz b c hb hc j w
  have hp : ∀ p ∉ S, g.setup.Pristine p :=
    fun p h => Ledger.OrchestraAPI.pristine g (mt (@hs p) h)
  have su := hb.book_suited (Ledger.OrchestraAPI.split _) hp hc j
  have lag := (hf.production w _ hsplit).lag (slot_horizontal T hf g hs w)
  obtain ⟨season⟩ := lag.hasSeason su hz.valid
  choose still stored using fun t α =>
    GLift.has_archive (season.view_hor (step T g ∘ α)) t
  let u : Daybook T f g S (b.book c j) z w := ⟨season,still,stored⟩
  obtain ⟨js,js_nodup,js_all,x,hx,sp⟩ := forecast u
  refine ⟨x,hx,?_⟩
  rintro _ ⟨d,h,hd,s,concert,r,hr⟩ t c' a hat ha hbd
  let l := g.scope P d h
  have hl : b.On t c c' S P :=
    ⟨hb,hc,hat,rfl,hd,hp _ hd⟩
  have hv := hl.pristine.unram l.v
  have o := (Ledger.OrchestraAPI.ready l).1
  choose α hα e he using fun i => wind g P d h hd hv (ha i)
  let f' := (mic T f g S d h s r).ear.signal m w z ∘ (b.song t c c' j ∘ arguments)
  have lt : tolerance m / 8 * √w < tolerance m / 2 * √w :=
    mul_lt_mul_of_pos_right (by linarith [tolerance_pos m]) (Real.sqrt_pos.mpr w.2)
  suffices ∃ V : UFrame ℤ, V.f ≤ atTop ∧
      Hierarchical (r.Recovered a f' x) V js (tolerance m / 2 * √w) by
    obtain ⟨V,hV,hh⟩ := this
    exact ⟨V,js,hV,js_nodup,hh⟩
  rw [← hr.F] at e
  refine r.from_spool sp js_all _ _ (stage_tendsto g P d h hv)
    (stage_mono _ _ _ _ hv).injective _ hα e _ lt ?_
  have hct : ∀ᶠ n : J → ℤ in atTop, ∀ i, 0 ≤ ct (step T g (α i (n i))) := by
    simp_rw [ct_step]
    refine eventually_all.mpr fun i => ?_
    have he : Tendsto (fun n : J → ℤ => n i) atTop atTop := by
      refine tendsto_atTop.2 fun v => ?_
      exact (eventually_ge_atTop (fun _ : J => v)).mono fun n hn => hn i
    exact ((tendsto_comap_iff.mp (hα i)).comp he).eventually (eventually_ge_atTop _)
  filter_upwards [hl.seed j o, hct] with n seed ct
  exact Concert.late hf u concert hr hd hv hf₀ hz _ ct (fun i => he i (n i))
    seed (hl.sane j o _) (hbd _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
