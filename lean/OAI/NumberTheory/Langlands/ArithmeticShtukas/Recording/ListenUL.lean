module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Listen
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Restore
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
import OAI.NumberTheory.Langlands.WireSys.ULSpec

/-! Separated placements yield embeddings. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
open Filter FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
variable (r : Recording L D p)
variable {J I : Type} {U : UFrame I} (a : J → T.Z) {k : I → J → ℤ}

private lemma pair (P : Option J → Prop)
    (hh : ∀ j, P (some j) → Tendsto (fun i => k i j) U.f atTop)
    (hs : ∀ j j', P (some j) → P (some j') → j ≠ j' →
      Tendsto (fun i => |k i j - k i j'|) U.f atTop)
    (u v : Option J) (hu : P u) (hv : P v) (hne : u ≠ v) :
    Tendsto (fun i => |(r.turn a (k i) u).1.toAdd - (r.turn a (k i) v).1.toAdd|) U.f atTop := by
  let n := fun i (u : Option J) => Option.elim u (0 : ℤ) (k i)
  let t : Option J → ℝ := fun u => u.elim 0 (fun j => (a j).1.toAdd)
  have h : Tendsto (fun i => |n i u - n i v|) U.f atTop := by
    cases u <;> cases v
    · exact (hne rfl).elim
    · simpa [n] using tendsto_atTop_mono (fun _ => le_abs_self _) (hh _ hv)
    · simpa [n] using tendsto_atTop_mono (fun _ => le_abs_self _) (hh _ hu)
    · exact hs _ _ hu hv (fun e => hne (congrArg some e))
  have hf := (tendsto_intCast_atTop_atTop.comp h).atTop_mul_const r.pos
  have hw i u : (r.turn a (k i) u).1.toAdd = t u + n i u * r.F.1.toAdd := by
    cases u <;> simp [turn, t, n]
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hf.eventually (eventually_ge_atTop (b + |t u - t v|))] with i hi
  simp only [Function.comp_apply, Int.cast_abs, Int.cast_sub] at hi
  rw [← abs_of_pos r.pos, ← abs_mul] at hi
  rw [hw, hw]
  convert le_trans (le_sub_iff_add_le.mpr hi) (abs_sub_abs_le_abs_add ..) using 2
  · ring

lemma escapes (hk : Lags.Escapes U k) : T.Escapes (fun i => r.turn a (k i)) U.f :=
  fun u v => r.pair a (fun _ => True) (fun j _ => hk.high j)
    (fun _ _ _ _ h => hk.sep h) u v trivial trivial

lemma escapesOn {y : J} (hk : Pulse.PartialEscape U k y) :
    T.EscapesOn (channel y) (fun i => r.liftTurn a y (k i)) U.f := by
  intro u v h hne
  have hu : u ≠ some y := by
    rintro rfl
    simp [channel, Ne.symm hne] at h
  have hv : v ≠ some y := by rintro rfl; simp [channel,hu] at h
  simp only [liftTurn,hu,hv,↓reduceIte]
  apply r.pair a (· ≠ some y) _ _ u v hu hv hne
  · simpa using hk.high
  · simpa using hk.sep

variable [Finite J] [RankQuotients.{0}] [T.SecantLaws]
variable {S : WireSys B.R.N}

theorem lags_UL (hk : Lags.Escapes U k)
    (Q : UL U (fun _ => D) S) :
    ∃ e : (L.prod (Option J)).Emb S,
      (∀ j {X} (x : L.unary.pred X),
        e (L.axis j x) = Q.cls fun i => r.still (L.shift (r.turn a (k i) j) x)) ∧
      ∀ g : I → (L.prod (Option J)).Spec D,
        (∀ i, r.Lags a (k i) (g i)) → ∀ {X} (x : (L.prod (Option J)).pred X),
        e x = Q.cls fun i => (g i).sp x := by
  obtain ⟨S',⟨Q'⟩⟩ := (bdd_const U L.unary).exists_ul
  obtain ⟨d,hd,_⟩ := L.secant (r.escapes a hk) Q'
  let e := (Q'.mapEmb Q (fun _ => r.still)).comp d
  have he j {X} (x : L.unary.pred X) : e (L.axis j x) = _ :=
    (congrArg ((Q'.mapEmb Q (fun _ => r.still)).app) (hd j x)).trans (Q'.mapEmb_cls ..)
  refine ⟨e,he,fun g hg X x => ?_⟩
  have h : Q.liftSpec g = e.spec := by
    refine L.spec_ext _ _ fun j _ y => ?_
    rw [UL.liftSpec_sp, he]
    exact congrArg Q.cls (funext fun i => hg i j y)
  rw [← Emb.spec_sp, ← h]
  rfl

variable {y : J}

theorem solo_UL (hk : Pulse.PartialEscape U k y)
    (Q : UL U (fun _ => L.prod Bool) S) :
    ∃ e : (L.prod (Option J)).Emb S,
      (∀ j {X} (x : L.unary.pred X),
        e (L.axis j x) = Q.cls fun i =>
          L.axis (channel y j) (L.shift (r.liftTurn a y (k i) j) x)) ∧
      ∀ g : I → (L.prod (Option J)).Spec (L.prod Bool),
        (∀ i, r.Solo a y (k i) (g i)) → ∀ {X} (x : (L.prod (Option J)).pred X),
          e x = Q.cls fun i => (g i).sp x := by
  obtain ⟨e,he,_⟩ := L.multiSecant (r.escapesOn a hk) Q
  refine ⟨e,he,fun g hg X x => ?_⟩
  have h : Q.liftSpec g = e.spec := by
    refine L.spec_ext _ _ fun j _ y => ?_
    rw [UL.liftSpec_sp, he]
    exact congrArg Q.cls (funext fun i => hg i j y)
  rw [← Emb.spec_sp, ← h]
  rfl

/-- Sample the lagged Solo on the disk, refining residuality separately
at each lag. The resulting embedding of the full horizontal system
is independent of all choices, and extends the specified placements. -/
theorem disk_UL (hk : Pulse.PartialEscape U k y)
    {I' : Type} {V : UFrame I'} {π : I' → I} {z : I' → Cyc.Pt p}
    (hz : Tendsto (fun i => (π i,z i)) V.f (U.f.curry (residual _)))
    (Q : UL V (fun _ => D) S) :
    ∃ e : (L.prod (Option J)).Emb S,
      (∀ j, j ≠ some y → ∀ {X} (x : L.unary.pred X),
        e (L.axis j x) = Q.cls fun i => r.still (L.shift (r.turn a (k (π i)) j) x)) ∧
      (∀ {X} (x : L.unary.pred X),
        e (L.axis (some y) x) = Q.cls fun i => r.swing (z i) (L.shift (a y) x)) ∧
      ∀ g : I → (L.prod (Option J)).Spec (L.prod Bool),
        (∀ i, r.Solo a y (k i) (g i)) → ∀ {X} (x : (L.prod (Option J)).pred X),
          e x = Q.cls fun i => r.duo.rep ((g (π i)).sp x) (z i) := by
  obtain ⟨S',⟨P⟩⟩ := (bdd_const U (L.prod Bool)).exists_ul
  obtain ⟨d,hd,hg⟩ := r.solo_UL a hk P
  obtain ⟨f,hf⟩ := r.duo.exists_map Q P hz
  refine ⟨f.comp d, ?_, ?_, ?_⟩
  · intro j hj X x
    rw [Emb.comp_app, hd, hf]
    simp only [channel, liftTurn, hj, ↓reduceIte]
    refine Q.cls_congr ?_
    exact hz.eventually (show ∀ᶠ iz in U.f.curry (residual _),
      r.duo.rep (L.axis false (L.shift (r.turn a (k iz.1) j) x)) iz.2 =
        r.still (L.shift (r.turn a (k iz.1) j) x) from
      (Eventually.of_forall (f := U.f) fun i => r.quiet (L.shift (r.turn a (k i) j) x)))
  · intro X x
    rw [Emb.comp_app, hd, hf]
    simp only [channel, liftTurn, ↓reduceIte]
    refine Q.cls_congr ?_
    exact hz.eventually (show ∀ᶠ iz in U.f.curry (residual _),
      r.duo.rep (L.axis true (L.shift (a y) x)) iz.2 = r.swing iz.2 (L.shift (a y) x) from
      (Eventually.of_forall (f := U.f) fun _ => r.loud _))
  · intro g hg' X x
    rw [Emb.comp_app, hg _ hg', hf]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
