module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Palette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Keys
public import OAI.NumberTheory.Langlands.PrismStrip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Split
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Old decks: Fill

Part of P1 realization:F:comparison.

Construction of palettes for a scalar shift. Use a mesh of HN
levels (on bass), legs via high inclusions or low projections.
On plain use just identity. Thus factorization is easy.
Printing uses the strip tests (Keys).

For proximity, estimate both sides simultaneously (`gap`). Each
*next* level floor, restricted to the current high part, fits
inside both the upper approximation and the shifted lower one;
this gives the induction step using modularity. Thus upper and
lower approximations are close; meanwhile they bracket the target
itself by the specialization strip property.

`fill` concludes for all split flags.
-/

@[expose] public section

noncomputable section

/-! ## Palettes for a scalar flag -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

namespace Keys

section
variable {R : Arith} [Coherent R] {A : R.Bundle} {Z ε : ℝ}
    (k : Keys A Z ε) (s : ℝ)

abbrev purePalette : Palette R :=
  ⟨Unit, fun _ => A, fun _ => s, fun _ => k.good⟩

lemma trust : (k.purePalette s).Trust A := by
  change (∑ᶠ _ : Unit, A.rank) = _
  simp [finsum_eq_sum_of_fintype]

variable {v : R.Place}

abbrev plainInks : Inks A := ⟨k.purePalette s, fun _ => aid _⟩

lemma plainInks_print (z) : (k.plainInks s).Print z (v.scalarLat A (z*s)) := by
  constructor
  · intro X g h
    have eq : A.map A (aid A.obj) ≫ₐ g = 0 := h ()
    simpa using eq
  · intro X N g
    change _ ↔ ∀ _ : Unit,
      (A.form.shift v (z*s)).Integral N (A.map A (aid A.obj) ≫ₐ g)
    simp

abbrev bassInks : Inks A where
  I := Option k.I
  P := Option.rec A k.sub
  score := Option.rec (k.score s 0) (k.score s)
  good := Option.rec k.good k.sub_good
  leg := Option.rec (aid _) k.inc

lemma factorInks : (k.bassInks s).Factor (k.plainInks s) Z := by
  rintro (_|i)
  · refine ⟨(), aid _, ?_, ?_⟩
    · exact (Mor.seq_aid _).symm
    · change (A.map A (aid A.obj)).push ⊤ ≤ A.hn.ge (Z*(k.score s 0-s))
      rw [k.score_eq, k.low]
      exact le_top
  · refine ⟨(), k.inc i, (Mor.seq_aid _).symm, ?_⟩
    change (R.gen.map (k.inc i)).push ⊤ ≤ A.hn.ge (Z*(k.score s i-s))
    rw [k.score_eq, Mor.push_top]
    exact (k.range_inc i).le

abbrev plainDyes : Dyes A := ⟨k.purePalette s, fun _ => aid _⟩

lemma plainDyes_print (z) : (k.plainDyes s).Print z (v.scalarLat A (z*s)) := by
  constructor
  · intro X g h
    have eq : g ≫ₐ A.map A (aid A.obj) = 0 := h ()
    simpa using eq
  · intro X N g
    change _ ↔ ∀ _ : Unit,
      N.Integral (A.form.shift v (z*s)) (g ≫ₐ A.map A (aid A.obj))
    simp

abbrev bassDyes : Dyes A where
  I := Option k.I
  P := Option.rec A k.quot
  score := Option.rec (k.score s k.last) (k.score s)
  good := Option.rec k.good k.quot_good
  leg := Option.rec (aid _) k.drop

lemma factorDyes : (k.bassDyes s).Factor (k.plainDyes s) Z := by
  rintro (_|i)
  · refine ⟨(), aid _, ?_, ?_⟩
    · exact (Mor.seq_aid _).symm
    · change (A.map A (aid A.obj)).push (A.hn.ge (Z*(k.score s k.last-s))) ≤ ⊥
      rw [k.score_eq, k.high, Mor.push_bot]
  · refine ⟨(), k.drop i, (Mor.aid_seq _).symm, ?_⟩
    change (R.gen.map (k.drop i)).push (A.hn.ge (Z*(k.score s i-s))) ≤ ⊥
    rw [k.score_eq, Mor.push_le_iff, Mor.pull_bot]
    exact (k.ker_drop i).ge

private lemma aux {I : Type} [Nonempty I] {L : Prop} {P : I → Prop}
    (Q : Option I → Prop)
    (h : ∀ i, P i ↔ L ∧ Q (some i))
    (g : Q none ↔ L) :
    (∀ i, P i) ↔ ∀ a, Q a := by
  simp only [h, forall_and, forall_const]
  rw [Option.forall, g]

variable (σ : Specialization v) [σ.Good] {z : ℝ}

lemma bassInks_print (hz : 0 ≤ z) :
    (k.bassInks s).Print z (k.lo σ s z) := by
  constructor
  · intro X g h
    have eq : A.map A (aid A.obj) ≫ₐ g = 0 := h none
    simpa using eq
  · intro X N g
    rw [lo, sup_test]
    simp only [Finset.mem_univ, forall_true_left]
    refine aux _ (fun i => k.low_test i σ
      (k.w_mono s hz (Fin.zero_le _)) N g) ?_
    change (A.form.shift v _).Integral N (A.map A (aid A.obj) ≫ₐ g) ↔ _
    rw [Bundle.map_aid, Mor.aid_seq]

lemma bassDyes_print (hz : 0 ≤ z) :
    (k.bassDyes s).Print z (k.hi σ s z) := by
  constructor
  · intro X g h
    have eq : g ≫ₐ A.map A (aid A.obj) = 0 := h none
    simpa using eq
  · intro X N g
    rw [hi, inf_test]
    simp only [Finset.mem_univ, forall_true_left]
    refine aux _ (fun i => k.high_test i σ
      (k.w_mono s hz (Fin.le_last _)) N g) ?_
    change N.Integral (A.form.shift v _) (g ≫ₐ A.map A (aid A.obj)) ↔ _
    rw [Bundle.map_aid, Mor.seq_aid]

end

variable {B : Base} [Coherent B.R] {A : B.R.Bundle} {Z ε : ℝ}
    (k : Keys A Z ε) (σ : ∀ p, Specialization (B.prime p)) [∀ p, (σ p).Good] (s : ℝ)

abbrev bottom : Stereo A where
  plain p z := (B.prime p).scalarLat A (z*s)
  bass p z := k.lo (σ p) s z

lemma tuneInks :
    (k.bassInks s).Tuned (k.plainInks s) Z (k.bottom σ s) :=
  ⟨k.factorInks s, fun _ _ hz => k.bassInks_print s _ hz,
    fun _ z _ => k.plainInks_print s z, k.trust s⟩

abbrev top : Stereo A where
  plain p z := (B.prime p).scalarLat A (z*s)
  bass p z := k.hi (σ p) s z

lemma tuneDyes :
    (k.bassDyes s).Tuned (k.plainDyes s) Z (k.top σ s) :=
  ⟨k.factorDyes s, fun _ _ hz => k.bassDyes_print s _ hz,
    fun _ z _ => k.plainDyes_print s z, k.trust s⟩

end Keys
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Mesh of strips -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
    {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
    {n : ℕ} (w : Fin (n+1) → ℝ) (U : Fin (n+1) → L)

abbrev base :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => R.strip (w 0) (w i) (U i))

abbrev cover :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => R.strip (w i) (w (Fin.last n)) (U i))

variable (hw : Monotone w) (hu : Antitone U) {δ : ℝ}
    (hd : 0 ≤ δ) (step : ∀ i : Fin n, w i.succ ≤ w i.castSucc + δ)
include hw hu hd step

private lemma gap :
    cover R w U ≤ shift (base R w U) δ := by
  let y := shift (base R w U) δ
  let z := cover R w U
  have cut (i) : z ≤ R.strip (w i) (w (Fin.last n)) (U i) :=
    Finset.inf'_le (fun i => R.strip (w i) (w (Fin.last n)) (U i)) (Finset.mem_univ i)
  have lower (i) : R.strip (w 0) (w i) (U i) ≤ base R w U :=
    Finset.le_sup' (fun i => R.strip (w 0) (w i) (U i)) (Finset.mem_univ i)
  have floor : shift o (w 0) ≤ y :=
    (R.le_strip ..).trans ((lower 0).trans (by
      simpa using shift_mono (le_refl (base R w U)) hd))
  have key (i : Fin n) : R.strip (w 0) (w i.succ) (U i.castSucc) ≤ y ⊓ z := by

    apply le_inf
    · refine le_trans ?_ (shift_mono (lower i.castSucc) (le_refl δ))
      rw [R.shift_strip]
      exact (R.strip_mono_left (le_add_of_nonneg_right hd) _ _).trans
        (R.strip_mono_right _ (step i) _)
    · apply Finset.le_inf'
      intro j _
      rcases le_or_gt j i.castSucc with h|h
      · exact (R.strip_mono_left (hw (Fin.zero_le j)) _ _).trans
          ((R.strip_mono_right _ (hw (Fin.le_last _)) _).trans
            (R.strip_mono _ _ (hu h)))
      · have gj : i.succ ≤ j := h
        exact (R.strip_le (hw (Fin.zero_le _)) _).trans
          ((shift_mono le_rfl (hw gj)).trans (R.le_strip ..))
  have each (i) : z ≤ y ⊓ z ⊔ shift o (w i) := by
    induction i using Fin.reverseInduction with
    | last =>
      refine le_trans ?_ le_sup_right
      simpa using cut (Fin.last n)
    | cast i ih =>
      refine (le_inf ih (cut i.castSucc)).trans ?_
      rw [sup_inf_assoc_of_le _ (inf_le_right.trans (cut i.castSucc)),
        inf_comm (shift o (w i.succ)),
        R.inf_strip_right (hw Fin.castSucc_lt_succ.le) (hw (Fin.le_last _)),
        ← R.sup_strip_left (hw (Fin.zero_le i.castSucc))]
      exact sup_le le_sup_left (sup_le ((key i).trans le_sup_left) le_sup_right)
  exact (each 0).trans (sup_le inf_le_left floor)

lemma bracket [RankCC X] [CutOK L] {F : Score L} {x : X}
    (hx : R.Sends F x)
    (bounds : F.InRange (w 0) (w (Fin.last n)))
    (cuts : w 0 < w (Fin.last n) → ∀ i, F.ge (w i) = U i) :
    base R w U ∈ Set.Icc (shift x (-δ)) (shift x δ) ∧
      cover R w U ∈ Set.Icc (shift x (-δ)) (shift x δ) := by
  obtain ⟨l, h⟩ := hx.bounds bounds
  have a : base R w U ≤ x := by
    apply Finset.sup'_le
    intro i _
    rcases le_or_gt (w (Fin.last n)) (w 0) with e|e
    · rw [R.strip_le_case ((hw (Fin.le_last i)).trans e)]
      exact l
    · rw [← cuts e i]
      exact (hx.strip_le ..).trans (sup_le le_rfl l)
  have b : x ≤ cover R w U := by
    apply Finset.le_inf'
    intro i _
    rcases le_or_gt (w (Fin.last n)) (w 0) with e|e
    · exact h.trans ((shift_mono le_rfl (e.trans (hw (Fin.zero_le i)))).trans (R.le_strip ..))
    · rw [← cuts e i]
      exact (le_inf le_sup_left h).trans ((hx.clip_le (hw (Fin.le_last i))).trans
        (R.strip_mono _ _ (F.gt_le_ge _)))

  have g := gap R w U hw hu hd step
  have left : shift x (-δ) ≤ base R w U := by
    rw [shift_le_iff, neg_neg]; exact b.trans g
  have right := g.trans (shift_mono a le_rfl)
  exact ⟨⟨left, (a.trans b).trans right⟩, ⟨left.trans (a.trans b), right⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Palette construction completes -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Geometry.Langlands

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

private lemma bump {X : Type*} [Lattice X] [MetricSpace X] [Ranked X] [BT X] [Zero X]
    [BTMetric X] [CAT0Cone X] (x : X) (b : ℝ) :
    coneAdd x (shift 0 b) = shift x b := by
  let y : X := shift 0 b
  let z := shift x b
  have lin (t : X) : pairing z t = pairing x t + pairing y t := by
    simp [z, y, pairing_shift]
  suffices dist (coneAdd x y) z ^ 2 ≤ 0 from
    dist_eq_zero.mp (sq_eq_zero_iff.mp (this.antisymm (sq_nonneg _)))
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self]
  linarith only [lin x, lin y, lin z, pairing_comm z x, pairing_comm z y,
    pairing_comm y x, pairing_coneAdd_ge x y z]

namespace Keys

section
variable {R : Arith} [Coherent R] [LMS.CompletionTheory.{0}]
    {v : R.Place} {A : Row R.B} {Z ε : ℝ}
    (k : Keys A.bdl Z ε) (σ : Specialization v) [σ.Good] (s z : ℝ)
    (hz : 0 ≤ z)

omit [Coherent R] in
private noncomputable def pt (v : R.Place) (A : Row R.B) :
    LatticeHom (v.Lat A.bdl) (v.Total A) where
  toFun x := ⟨x.pt⟩
  map_sup' x y := Weight.ext (Place.Lat.pt_sup x y)
  map_inf' x y := Weight.ext (Place.Lat.pt_inf x y)

include hz

private lemma bracket_pt (f : R.generic A)
    (hf : (A.toScore f).toScore =
      (A.bdl.hn.addConst (Z*s)).scale (z/Z)) :
    let l := shift (σ.solar f) (-(ε*z))
    let h := shift (σ.solar f) (ε*z)
    (k.lo σ s z).pt ∈ Set.Icc l h ∧ (k.hi σ s z).pt ∈ Set.Icc l h := by
  have w' (i) : k.w s z i = z/Z * (k.run i + Z*s) := by
    unfold w score
    field_simp [k.pos.ne']
    ring
  have hbound : (A.toScore f).toScore.InRange (k.w s z 0) (k.w s z k.last) := by
    rw [w', w', hf]
    exact (k.range.addConst _).scale (div_nonneg hz k.pos.le)
  have cuts : k.w s z 0 < k.w s z k.last → ∀ i,
      (A.toScore f).toScore.ge (k.w s z i) = k.U i := by
    intro h i
    have hz' : 0 < z/Z :=
      div_pos (hz.lt_of_ne' (by rintro rfl; simp [w] at h)) k.pos
    rw [w', hf, Score.ge_scale _ hz', mul_div_cancel_left₀ _ hz'.ne',
      Score.ge_addConst, add_sub_cancel_right]
  have := BTMetric.rankCC (v.Total A)
  have h := bracket (σ.prismSystem A) (k.w s z) k.U (k.w_mono s hz)
    (fun _ _ h => Score.ge_antitone _ (k.mono h)) (mul_nonneg k.err.le hz)
    (fun i => (k.w_step s z i).le) (σ.sends_app f) hbound cuts
  have lo : pt v A (k.lo σ s z) = base (σ.prismSystem A) (k.w s z) k.U := by
    unfold Keys.lo base
    rw [Finset.apply_sup'_eq_sup'_comp _ _ (map_sup (pt v A))]
    exact Finset.sup'_congr _ rfl (fun i _ => Weight.ext
      (σ.strip_prismSystem _ (k.w_mono s hz (Fin.zero_le i)) _).symm)
  have hi : pt v A (k.hi σ s z) = cover (σ.prismSystem A) (k.w s z) k.U := by
    unfold Keys.hi cover
    rw [Finset.apply_inf'_eq_inf'_comp _ _ (map_inf (pt v A))]
    exact Finset.inf'_congr _ rfl (fun i _ => Weight.ext
      (σ.strip_prismSystem _ (k.w_mono s hz (Fin.le_last i)) _).symm)
  rw [← lo, ← hi] at h
  exact h

end

end Keys

variable {B : Base}
    [Full B.R] [B.R.BsClosed] [LMS.CompletionTheory.{0}]
    {σ : ∀ p, Specialization (B.prime p)} [∀ p, (σ p).Good]
    {Z ε : ℝ}
    {A D : Row B.R.Bs}

theorem fill {x : (B.R.generic.pull B.R.bs.inclR) A} (hz : 0 < Z) (he : 0 < ε)
    (h : (B.R.generic.pull B.R.bs.inclR).Split x) :
    Filled σ Z ε (A := A) x := by
  refine Filled.split ?_ h
  intro A s
  obtain ⟨k⟩ := keys A.boundedSlopes_asB hz he
  have plain (p) {z} (h : 0 ≤ z) :
      ((B.prime p).scalarLat A.asB.bdl (z*s)).pt =
        (σ p).solar (dilate z (shift 0 s)) := by
    rw [Place.Lat.pt_scalarLat, dilate_shift _ h, dilate_zero, Specialization.solar_apply,
      Specialization.app_shift, Specialization.app_zero]
  have hf (z) : (A.asB.toScore (dilate (z/Z) (corrected (A := A) Z (shift 0 s)))).toScore =
      (A.asB.bdl.hn.addConst (Z*s)).scale (z/Z) := by
    rw [corrected, dilate_shift _ hz.le, dilate_zero, bump, Row.toScore_dilate,
      Row.toScore_shift, Score2.dilate_eq, ← B.R.toScore_hnFlag]
    rfl
  have br (p) {z} (h : 0 ≤ z) := k.bracket_pt (σ p) s z h _ (hf z)
  exact ⟨⟨_, ⟨plain, fun p _ h => (br p h).1⟩, _, _, k.tuneInks σ s⟩,
    ⟨_, ⟨plain, fun p _ h => (br p h).2⟩, _, _, k.tuneDyes σ s⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
