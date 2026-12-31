module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ScheduleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Schedule
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TintBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymBirth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymDyadic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.APIClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriClosure
import OAI.NumberTheory.Langlands.Tensor.ComparisonChange
import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.BudgetClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Slip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ClosureRawPG

/-!
# Multisite shuffle schedule
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Runway
  open Filter Tensor MeasureTheory
  open scoped Classical

  attribute [local instance] scoreAPI scoreBudgetAPI symAPI symBridgeAPI costAPI volXAPI

  variable {F S : Type} [Field F] [PseudoMetricSpace S]
    {r : Runway S} {g : Price S F}

  lemma plane (h : g.MetricLaw .trivial) (e : ℂ → S)
      (hi : Isometry e) (eq : ∀ J : ℝ, e J = r.far J) :
      (g.along e).MetricLaw .trivial ∧
        Raw.ofPrice (g.along e) = (r.ofPrice g).single (e Complex.I) := by
    have hl := h.along hi
    refine ⟨hl,?_⟩
    dsimp only [Raw.ofPrice,RawX.single]
    congr 1
    funext R T C _ _ _ x
    let D := Format.single (e Complex.I) (α := T)
    change limUnder atTop (standard.net (g.along e) (.single Complex.I) x) =
      limUnder atTop (r.net g D x)
    congr 1
    funext J
    let A := standard.fmt (R:=R) (C:=C) (T:=T) J (.single Complex.I)
    have fa : A.map e = r.fmt J D := by
      simp only [A,fmt,Format.map_prod,Format.map_single,center,standard,eq,D]
    unfold net priced
    rw [← fa]
    congr 2
    apply eq_of_forall_ge_iff
    intro c
    have hs : A.LocalSum x.scores := standard.scores_local ..
    rw [hl.toLaw.score.sector_id _ hs, h.toLaw.score.sector _ _ hs]
    simp_rw [Price.along_eval,Format.map_pi]

  variable {b₀ : S} {U : Ultrafilter ℕ+}

  lemma legacy (iso : Isometry r.far) (h : g.MetricLaw .trivial)
      (d : dist r.center b₀ = 1) :
      ∃ G, Legacy G U (r.ofPrice g) b₀ := by
    let G : Sheet F := {
      U := U
      abs := fun _ => AbsoluteValue.trivial
      nonarch := fun _ => by
        intro x y
        rcases eq_or_ne x 0 with rfl|hx
        · simp
        apply le_sup_of_le_left
        rw [AbsoluteValue.trivial_apply hx]
        by_cases e : x+y=0
        · simp [e]
        · rw [AbsoluteValue.trivial_apply e]
      scale := fun _ => 1
      pos := fun _ => zero_lt_one
      tiny := fun d => by
        by_cases e : (d.val : F) = 0
        · simp [e]
        · simp [AbsoluteValue.trivial_apply e]
      raw := fun _ => _
      law := fun _ => price_single iso h rfl d }
    exact ⟨G,rfl,fun _ _ hz => AbsoluteValue.trivial_apply hz,fun _ => rfl⟩

  omit [PseudoMetricSpace S] in
  lemma forTrivial {G : Sheet F} (tr : G.Trivial) {u : RawX F S}
      (h : u.Law .trivial) (K) : u.Law (G.tariff K) := by
    have eq : (G.tariff K).charge = (Tariff.trivial (K:=F)).charge := by
      funext a
      by_cases ha : a = 0
      · simp [ha]
      rw [Tariff.charge_trivial ha,Tariff.charge]
      have : (G.tariff K).abs a = 1 := tr K _ ha
      simp [this]
    refine ⟨h.reindex,h.shift,?_,?_,h.face_le,h.prod,h.pow,h.reps,h.copies⟩
    · rw [eq]
      exact h.row_le
    · rw [eq]
      exact h.col_le

  variable [NumberField F]

  lemma schedule {G : Sheet F} (v : FinPlace F) {pool : Set S} {k : ℝ}
      (iso : Isometry r.far) (hg : g.MetricLaw .trivial) (ad : g.HasLaws .finite)
      (pg : (r.ofPrice g).HasPG)
      (top : U.toFilter ≤ atTop) (d : dist r.center b₀ = 1)
      (leg : Legacy G U (r.ofPrice g) b₀) (cost : r.Cover pool k)
      {B : Type} {s : Assay F B} {p : B → ℕ+} {l : Layout S p} (hl : l.On pool)
      {A : B → Row s.C} (x : ∀ b, s.Page p (A b))
      (same : ∀ b, (A b).Same (s.bath b))
      (small : ∀ b, (x b).Small) :
      ∃ (H : G.Sym s p) (D : Deck s p U v),
        D.panel (.geo 0) = ⟨G,H⟩ ∧ Stamp l (r.ofPrice g) b₀ H x := by
    obtain rfl := leg.filter
    have hg' := VolXAPI.price iso hg rfl
    let P : G.Palette p :=
      ⟨S,fun _ => r.ofPrice g, forTrivial leg.trivial hg'.law,k,pool,
       fun _ => hg'.reserve _ _ (cost.2 _ _ hg rfl),l,hl⟩
    obtain ⟨H,sticky,touch⟩ := SymAPI.first G P x same small
    have eq {b} (fb : l.book b = .single b₀) {E} (y : s.Page p E)
        (n : ℕ) (en : E.grade = (s.bath b).grade ^ n) :
        G.vol y = P.vol y := by
      have ef : l.fmt s E.grade = .single b₀ := by rw [en,l.single s fb]
      simp only [Sheet.vol,Sheet.Palette.vol,P,leg.raw,ef]
      rfl
    suffices round : ∀ z : ℝ, 0 < z → ∃ (L : Sheet F) (Q : L.Palette p), Schedule.Round s v z P Q by
      obtain ⟨D,panel⟩ := Schedule.spin (v := v) (P := P) top leg.trivial (fun _ => pg) sticky round
      exact ⟨H,D,panel,P.bulk (fun _ => rfl) sticky,
        fun b => P.touch (fun _ => rfl) (touch b),
        fun b fb => (touch b).trans (eq fb _ 1 (by rw [pow_one,(same b).grade_eq])).symm,
        fun _ fb _ y n en => (eq fb y n en).le.trans (sticky.dominates _)⟩
    intro z hz
    have joint (K : ℕ+) : ∃ μ, r.Tandem g μ v (z / K.val) := by
      have pos := div_pos hz (Nat.cast_pos.mpr K.2)
      obtain ⟨q,h,b⟩ := ad (fun _ : Unit => v.toPlace)
        (fun _ _ _ => Subsingleton.elim ..) (fun _ => trivial)
        (fun _ => _) (fun _ => pos)
      exact ⟨q (), pos, ⟨iso,hg,rfl⟩,h (),b⟩
    choose μ hj using joint
    have slip : r.Slip G.U (fun _ => g) μ v z := ⟨top,hj⟩
    let L := Schedule.localSheet v top hz
      (fun K => (r.mean (μ K)).single b₀)
      (fun K => mean_single iso ((hj K).ready.ae.mono fun _ w => w.law) rfl d)
    let Q : L.Palette p :=
      ⟨S,fun K => r.mean (μ K),fun K => (hj K).ready.rules,k,pool,
       fun K => (hj K).ready.reserve cost,l,hl⟩
    exact ⟨L,Q,rfl,fun _ => rfl,fun _ => rfl,
      fun y => slip.lower y _ (P.tendsto_vol y) (Q.tendsto_vol y),
      fun y f hy => slip.upper y f hy _ (P.tendsto_vol _) (Q.tendsto_vol _)⟩

end Runway

public theorem multiScheduleAPI : MultiScheduleAPI := by
  let := rawXPG
  refine ⟨Runway.plane, fun _ => Runway.legacy, ?_⟩
  intro _ _ _ _ _ _ _ _ v _ _ _ _ iso hg ad
  exact Runway.schedule v iso hg ad (RawXPG.price iso hg)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
