module

public import OAI.NumberTheory.Langlands.HilbRep.Attains

public import OAI.NumberTheory.Langlands.Inclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Alignment.Covers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreReflect
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-!
# Capture of horizontal wires and cuts

Via core reflection along phase morphisms. To lift a saturated cut
in the horizontal model (along a based lift), it suffices to capture
the wire and enough generic cuts in the *ambient* arithmetic:
namely the underlying core cut at all its translates.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Alignment

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith}

private lemma sub_lift {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G) (exact : m.CutExact)
    {X : C} (U : Sb (G.bundle X).obj) (hu : IsBundle U.quot)
    (p : (F.bundle X).Cut) (hp : m.cut p = (G.bundle X).fiber U) :
    ∃ V, m.sub V = U := by
  have rat : (F.bundle X).Rational p := by
    rw [← Bundle.d_ne_bot, ← m.d_cut exact, hp, Bundle.d_ne_bot]
    exact Bundle.rational_fiber ..
  let V := (F.bundle X).sat p
  refine ⟨V, Bundle.IsSat.unique (X := (G.bundle X).fiber U) ⟨?_, ?_⟩ ⟨rfl, hu⟩⟩
  · rw [← hp]
    refine (Bundle.fiber_push (m.bundle (F.bundle X)) _ (m.ciso X).hom (m.c.sub V)).trans ?_
    rw [AddMap.fiber_sub, rat.fiber_sat]
    rfl
  · have : IsBundle V.quot := rat.isSat.2
    rw [BasedAddMap.sub, IsoA.push_eq_pull]
    apply S.isBundle_quot_pull
    rw [show m.c.sub V = (m.c.map V.proj).ker by rw [← m.exactC.sub_ker, V.ker_proj]]
    exact S.isBundle_quot_ker _

open Filter

variable {G : Type} [Group G] [TopologicalSpace G] {Q : PrimePlaces S}

private lemma family_congr {m n : PrimeMotion Q G} (ret : m.retained = n.retained)
    (eq : ∀ {a}, a ∈ m.retained → ∀ e, m.h a e = n.h a e)
    {A : S.Bundle} {u : TimeGroup G → A.Cut} (h : n.sample.IsCoreFamily A u) :
    m.sample.IsCoreFamily A u := by
  refine ⟨h.neutral, h.visible, h.continuous, h.cheap, fun ε hε => ?_⟩
  obtain ⟨c, hc, k⟩ := h.matching ε hε
  refine ⟨c, hc, ?_⟩
  intro z γ sel b hb hb'
  rw [PrimeMotion.selected_sample] at sel
  have he : γ.theta m.sample = γ.theta n.sample := by
    unfold ReturnGerm.theta ReturnGerm.lim limUnder
    congr 2
    apply Filter.map_congr
    filter_upwards [sel] with _ hi
    exact eq hi _
  rw [ret] at sel
  rw [he]
  exact k z γ ((n.selected_sample γ).mpr sel) hb hb'

variable [R.Full] [S.Full] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
variable {P : PrimePlaces R} {L : ℝ}
    {t : Tape P L} {l : t.Label G} {m : PrimeMotion P G}
    {t' : Tape Q L} {l' : t'.Label G} {n : PrimeMotion Q G} {f : Map R S}

variable [SetupPricesAPI] [EvalMPAPI]

private lemma reflect (h : PhaseMorph f l m l' n)
    {A : R.Bundle} {u : TimeGroup G → A.Cut}
    (k : n.sample.IsCoreFamily (f.bundle A) (fun z => f.g.sub (u z))) :
    m.sample.IsCoreFamily A u := by
  have := h.left.prices.ambient
  have := h.right.prices.ambient
  have g : f.Matches P Q m.sample.uses := by
    rw [PrimeMotion.sample_uses]
    exact ⟨h.strong, h.left.motion.places, by rw [h.retained]; exact h.right.motion.places,
      fun _ => h.place _⟩
  apply TapeMap.core_reflect g
  rw [← PrimeMotion.sample_extend]
  exact family_congr h.retained h.motion k

/-- Tokens to capture, for lifting one horizontal wire cut. -/
noncomputable def probe (n : PrimeMotion Q G) {Y : S.N}
    (p : n.D.sub.sys.pred Y) (z : TimeGroup G) : S.Token :=
  Token.arr .g (show (S.ofN Y).Cut from n.D.eval z p.1).incl

variable [PhaseCarriesAPI] [Jet.SetupAPI] [OptimizationAPI]

omit [EvalMPAPI] [PhaseCarriesAPI] in
private lemma action (h : l.UnitPhase m) : m.sample.Action := by
  have := h.prices.ambient
  exact (h.toPhase.slotSetup h.full).good.optimizerLaws.toAction

theorem probe_lift (h : PhaseMorph f l m l' n) (inj : Function.Injective f.token)
    {X : R.N} (p : n.D.sub.sys.pred (h.strong.neutral X))
    (hp : ∀ z, probe n p z ∈ Set.range f.token) :
    ∃ q : m.D.sub.sys.pred X, h.carries.emb q = p := by
  have a := action h.right
  have c := (a.D_mem p.1).mp p.2
  have hz (z : TimeGroup G) : ∃ u : (R.ofN X).Cut,
      f.g.sub u = n.sample.act (S.ofN (h.strong.neutral X)) z p.1 := by
    rw [← a.D_eval z p.1]
    exact f.sub_lifts inj (P := (R.ofN X).gen) _ (hp z)
  choose u hu using hz
  have ok : m.sample.IsCoreFamily (R.ofN X) u := by
    apply reflect h
    rw [show (fun z => f.g.sub (u z)) = _ from funext hu]
    exact c.family
  refine ⟨⟨u 1, ((action h.left).D_mem _).mpr ok.core_one⟩, ?_⟩
  apply n.D.sub.incl.injective
  change h.strong.wireEmb.app (X := X) (u 1) = p.1
  exact (h.strong.wireEmb_app _).trans ((hu 1).trans c.act_one)

variable {M : Extension.Model m.D} {N : Extension.Model n.D}

private inductive BasedGood (hs : f.Strong) (g : BasedMap M.F (hs.neutral.seq N.F)) :
    ∀ Y, Lift g.c (N.bundle Y).obj → Prop where
  | mk (X : R.N) : BasedGood hs g (hs.neutral X) ⟨_, g.ciso X⟩

/-- The wire lifting criterion used to show `Covers` by a family. -/
theorem based_capture [BasedTestAPI] (h : PhaseMorph f l m l' n)
    (inj : Function.Injective f.token)
    (hM : Extension.Valid m.D false M) (hN : Extension.Valid n.D false N)
    {g : BasedMap M.F (h.strong.neutral.seq N.F)}
    (hg : Extension.Lift h.carries M N g) :
    ∃ Good : (Y : S.N) → Lift g.c (N.bundle Y).obj → Prop,
      (∀ Y, (S.ofN Y).token ∈ Set.range f.token → ∃ A, Good Y A) ∧
      (∀ X Y (a : Mor X Y), Token.arr .c (S.nObj.map a) ∈ Set.range f.token →
        ∀ A B, Good X A → Good Y B → A.Arr B ((N.F.toAF.seq N.R.obj).map a)) ∧
      (∀ Y (U : Sb (N.bundle Y).obj), IsBundle U.quot →
        (∀ z, probe n (N.ofCut ((N.bundle Y).fiber U)) z ∈ Set.range f.token) →
        ∀ A, Good Y A → A.Sub U) := by
  refine ⟨BasedGood h.strong g, fun Y hp => ?_, ?_, ?_⟩
  · obtain ⟨B, hb⟩ := (f.bundle_mem_range_iff _).mpr hp
    let X : R.N := ⟨B, (h.strong.neutral_bundle_iff B).mp (by rw [hb]; exact S.neutral_ofN Y)⟩
    have e : h.strong.neutral X = Y := Subtype.ext hb
    rw [← e]
    exact ⟨_, .mk X⟩
  · rintro _ _ a hp _ _ ⟨X⟩ ⟨Y⟩
    have : ∃ b : Mor X Y, h.strong.neutral.map b = a :=
      (f.arr_mem_range_iff inj .c (X := R.nObj X) (Y := R.nObj Y) _).mp hp
    obtain ⟨b,rfl⟩ := this
    exact ⟨_, g.cAI.natural b⟩
  · rintro _ U hu hp _ ⟨X⟩
    obtain ⟨q,hq⟩ := probe_lift h inj _ hp
    have cut := hg q
    rw [hq, hN.full.cut_ofCut] at cut
    exact sub_lift g (hg.cutExact hM hN) U hu _ cut

end OAI.NumberTheory.Langlands.FundamentalCurve.Alignment

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Alignment

open ED ArithmeticIntersections Arith Filter

/-- Package the ambient data for descent. -/
structure Arena (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (L : ℝ) where
  R : Arith
  [full : R.Full]
  P : PrimePlaces R
  t : Tape P L
  l : t.Label G
  m : PrimeMotion P G
  s : Scalar R
  phase : l.UnitPhase m
  valid : s.Valid

namespace Arena

attribute [instance] full

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {L : ℝ}

variable [Division]

noncomputable abbrev H (A : Arena G L) := A.m.heightRep A.s false

variable {B : Arena G L} {ι : Type*} {A : ι → Arena G L} {l : Filter ι}
    [CountableInterFilter l]

omit [Division] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private lemma attain_aux {V : HilbRep (TimeGroup G)} {W : ι → HilbRep (TimeGroup G)}
    {J : ∀ i, W i →ₗᵢ[ℂ] V} (eq : ∀ i z x, J i ((W i).ρ z x) = V.ρ z (J i x))
    (cap : ∀ x, ∀ᶠ i in l, x ∈ Set.range (J i))
    {b : TimeMode G} {d : ℝ} (h : V.Attains b d) :
    ∀ᶠ i in l, (W i).Attains b d := by
  obtain ⟨α,_,X,hd,hX,h⟩ := h
  have : ∀ᶠ i in l, ∀ a, X a ∈ Set.range (J i) :=
    eventually_countable_forall.mpr fun _ => cap _
  filter_upwards [this] with i hi
  choose Y hY using hi
  refine ⟨α, inferInstance, Y, hd, ?_, fun a => ?_⟩
  · apply LinearIndependent.of_comp ((J i).restrictScalars ℝ)
    convert hX using 1
    exact funext hY
  · obtain ⟨p,hp⟩ := h a
    refine ⟨p,fun z => ?_⟩
    rw [← (J i).inner_map_map, eq, hY, hp]

open Extension

lemma attain [Division.Laws] [PencilExtension.{0}] [IntervalAPI]
    [SetupPricesAPI] [EvalMPAPI] [HeightAPI]
    [ResolutionAPI false] [BasedTestAPI] [BasedLiftAPI false] [BasedUniqueAPI]
    [PhaseCarriesAPI] [Jet.SetupAPI] [OptimizationAPI]
    {f : ∀ i, Map (A i).R B.R}
    (r : ∀ i, RunnerMorph (f i) (A i).l (A i).m (A i).s B.l B.m B.s)
    (inj : ∀ i, Function.Injective (f i).token)
    (cap : ∀ u : TimeGroup G → B.R.Token, ∀ᶠ i in l, ∀ z, u z ∈ Set.range (f i).token)
    {b : TimeMode G} {d : ℝ} (h : B.H.Attains b d) :
    ∀ᶠ i in l, (A i).H.Attains b d := by
  have setup (C : Arena G L) : C.m.D.HeightSetup C.s false :=
    C.phase.heightSetup C.valid (by simp)
  let M (C : Arena G L) : Model C.m.D := (C.m.D.sub.horiz false).toArithModel
  have val C : Valid _ false (M C) := valid_horiz (setup C).form
  choose g hg using fun i =>
    exists_lift (r i).toPhaseMorph.carries (val (A i)) (val B) le_rfl
  choose J hJ using fun i =>
    relates_actual (setup (A i)) (setup B) (r i).scalar (hg i)
  have covers : Covers ((M B).F.toAF.seq (M B).R.obj) (fun i => (g i).toMap) l := by
    choose D h₁ h₂ h₃ using fun i =>
      based_capture (r i).toPhaseMorph (inj i) (val (A i)) (val B) (hg i)
    refine ⟨fun X i => D i X, fun X => ?_, fun X Y a => ?_, fun X U hu => ?_⟩
    · exact (cap (fun _ => _)).mono (fun i hp => h₁ i X (hp 1))
    · exact (cap (fun _ => _)).mono (fun i hp => h₂ i X Y a (hp 1))
    · exact (cap _).mono (fun i hp => h₃ i X U hu hp)
  refine attain_aux (J := J) (fun i => (hJ i).equiv) ?_ h
  exact covers.mem (val B).generates (actual_good (setup B)) (actual_total (setup B))
    (fun i => based_similarity (g i) (A i).valid B.valid (r i).scalar) hJ

end Arena
end OAI.NumberTheory.Langlands.FundamentalCurve.Alignment
