module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform

/-!
# Linear structure in the junction row problem

Fields in mixed bands, including support conditions and slot
bookkeeping. These lemmas include closure under liftable integration
and interchange of the prism solve with table sums. In the latter
step additivity alone wouldn't suffice: we use liftability along
partial sums.

Use the algebraic lemmas e.g. `hf.add (hb.bark hs) hg`.
For the interchange lemmas use a prism solve toolkit (e.g.
`(hv.laws.casting hL).cast_tabInt ...`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd Matrix

variable [Zoom]

section Aux

/-- Uniformity under reversal. -/
theorem Prism.uniform_revF {w : ℝ} {f : MF} (h : UniformZ w f) :
    UniformZ w (revF f) := by
  apply UniformZ.matrix
  intro i j
  simp only [revF_apply]
  refine (UniformZ.const _).ksmul ((h.entry i j).pre_linear revLin fun X hX => ?_)
  change High w (J.rev X)
  refine high_pi_iff.mpr fun k => ?_
  rw [rev_apply]
  exact ((price_revWeight k).mul_high (hX.apply k)).mono (zero_add w).symm.le

private theorem ne_of_rev {f : MF} {X : K4} (h : revF f X ≠ 0) :
    f (rev X) ≠ 0 := by
  intro hz
  apply h
  ext i j : 1
  rw [revF_apply, hz, Matrix.zero_apply, smul_zero]

private theorem ne_of_bar {f : MF} {X : K4} (h : bar f X ≠ 0) :
    f X ≠ 0 := by
  intro hz
  apply h
  ext i j : 1
  rw [bar_apply, hz, Matrix.zero_apply, map_zero]

private theorem rev_two (X : K4) : rev X 2 = X 2 := by
  rw [rev_apply]
  exact one_mul _

end Aux

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} (B : b.Bark s) (M : Prism.MapLaw s b)
variable {L : Lens} {m : Ink b.Wave} {i : Beat}
variable {f g : MF} {a c : KC} {r : ℝ}

private theorem sound_neg : s.sound (-i) = -s.sound i := by
  rw [Stage.sound, Stage.sound, Beat.pair_neg]
  simp only [Clk.tone, Prod.fst_neg, Prod.snd_neg, neg_mul]
  exact (neg_add _ _).symm

omit [Request] [Design] [Forecast] in
theorem Prism.softInk_flip : SoftInk b m.flip ↔ SoftInk b m := by
  simp [SoftInk, Book.charge]

omit [Request] [Design] [Forecast] in
theorem Prism.brief_flip : L.Brief b m.flip ↔ L.Brief b m := by
  simp [Lens.Brief, show m.flip = 0 ↔ m = 0 from
    ⟨fun h => by simpa using congrArg Ink.flip h, fun h => by simp [h]⟩]

open Prism

/-! ## Algebra -/

namespace Tine

include B

theorem zero : Tine s b m i 0 :=
  ⟨B.matrix.mpr (fun _ _ => B.zero ..), .zero, UniformZ.const _, fun h => (h rfl).elim⟩

theorem add (hf : Tine s b m i f) (hg : Tine s b m i g) : Tine s b m i (f + g) := by
  refine ⟨B.matrix.mpr (fun j k => ?_), hf.sym.add hg.sym,
    hf.uniform.add' hg.uniform, fun h => ?_⟩
  · exact B.add (B.matrix.mp hf.toCane j k) (B.matrix.mp hg.toCane j k)
  · by_cases hz : f = 0
    · exact hg.live (by rwa [hz, zero_add] at h)
    · exact hf.live hz

theorem smul (z : KC) (hf : Tine s b m i f) : Tine s b m i (z • f) :=
  ⟨B.matrix.mpr (fun j k => B.smul z (B.matrix.mp hf.toCane j k)), hf.sym.const_smul _,
    (UniformZ.const z).smul hf.uniform, fun h => hf.live (fun e => h (by rw [e, smul_zero]))⟩

theorem neg (hf : Tine s b m i f) : Tine s b m i (-f) := by
  simpa only [neg_one_smul] using hf.smul B (-1)

theorem sub (hf : Tine s b m i f) (hg : Tine s b m i g) : Tine s b m i (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add B (hg.neg B)

include M

theorem rev (hf : Tine s b m i f) : Tine s b m.flip (-i) (revF f) := by
  refine ⟨?_, hf.sym.revF, uniform_revF hf.uniform, fun hn =>
    M.live_flip (hf.live (fun he => hn (by rw [he, revF_zero])))⟩
  rw [sound_neg]
  refine B.matrix.mpr fun j k => ?_
  simp only [revF_apply, KC.smul_def]
  exact B.smul _ (B.reversal (B.matrix.mp hf.toCane j k))

theorem «conj» (hf : Tine s b m i f) : Tine s b m.flip (-i) (bar f) := by
  refine ⟨?_, hf.sym.bar, UniformZ.matrix (fun j k => (hf.uniform.entry j k).conjKC), fun hn =>
    M.live_flip (hf.live (fun he => hn (by rw [he, bar_zero])))⟩
  rw [sound_neg]
  exact B.matrix.mpr fun j k => B.star (B.matrix.mp hf.toCane j k)

end Tine

namespace ShortAt

theorem zero : ShortAt s b L r m 0 :=
  ⟨fun _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩

theorem mono (hf : ShortAt s b L r m f)
    (h : Function.support g ⊆ Function.support f) : ShortAt s b L r m g :=
  ⟨h.trans hf.gap, fun hm => h.trans (hf.core hm)⟩

theorem add (hf : ShortAt s b L r m f) (hg : ShortAt s b L r m g) :
    ShortAt s b L r m (f + g) :=
  ⟨(Function.support_add f g).trans (Set.union_subset hf.gap hg.gap),
    fun hm => (Function.support_add f g).trans (Set.union_subset (hf.core hm) (hg.core hm))⟩

theorem smul (z : KC) (hf : ShortAt s b L r m f) : ShortAt s b L r m (z • f) :=
  hf.mono fun _ h e => h (by rw [Pi.smul_apply, e, smul_zero])

theorem neg (hf : ShortAt s b L r m f) : ShortAt s b L r m (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub (hf : ShortAt s b L r m f) (hg : ShortAt s b L r m g) :
    ShortAt s b L r m (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem rev (hf : ShortAt s b L r m f) : ShortAt s b L r m.flip (revF f) := by
  refine ⟨fun X h => ?_, fun hm X h => ?_⟩
  · simpa only [Soft.gap, Set.mem_ofPred_eq, rev_two] using hf.gap (ne_of_rev h)
  · simpa only [Soft.core, Set.mem_ofPred_eq, rev_two] using
      hf.core (brief_flip.mp hm) (ne_of_rev h)

theorem «conj» (hf : ShortAt s b L r m f) : ShortAt s b L r m.flip (bar f) :=
  ⟨fun _ h => hf.gap (ne_of_bar h), fun hm _ h => hf.core (brief_flip.mp hm) (ne_of_bar h)⟩

end ShortAt

namespace Entry

include B

theorem zero : Entry s b L m i 0 0 :=
  ⟨.zero B, .zero, fun h => (h rfl).elim⟩

theorem add (hf : Entry s b L m i f a) (hg : Entry s b L m i g c) :
    Entry s b L m i (f + g) (a + c) := by
  refine ⟨hf.toTine.add B hg.toTine, hf.toShortAt.add hg.toShortAt, fun h => ?_⟩
  by_cases hz : a = 0
  · exact hg.goal (by rwa [hz, zero_add] at h)
  · exact hf.goal hz

theorem smul (z : KC) (hf : Entry s b L m i f a) :
    Entry s b L m i (z • f) (z * a) :=
  ⟨hf.toTine.smul B _, hf.toShortAt.smul _, fun h => hf.goal (right_ne_zero_of_mul h)⟩

theorem neg (hf : Entry s b L m i f a) : Entry s b L m i (-f) (-a) := by
  simpa only [neg_one_smul, neg_one_mul] using hf.smul B (-1)

theorem sub (hf : Entry s b L m i f a) (hg : Entry s b L m i g c) :
    Entry s b L m i (f - g) (a - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hf.add B (hg.neg B)

include M

theorem rev (hf : Entry s b L m i f a) : Entry s b L m.flip (-i) (revF f) a := by
  refine ⟨hf.toTine.rev B M, hf.toShortAt.rev, fun h => ?_⟩
  obtain ⟨hl, hm, hit⟩ := hf.goal h
  rw [softInk_flip, M.slot_flip, Ne, Option.map_eq_none_iff]
  exact ⟨M.live_flip hl, hm, hit⟩

theorem «conj» (hf : Entry s b L m i f a) : Entry s b L m.flip (-i) (bar f) (conj a) :=
  ⟨hf.toTine.conj B M, hf.toShortAt.conj,
    fun h => (hf.rev B M).goal (fun e => h (by rw [e, map_zero]))⟩

end Entry

/-! ## Integration of shapes -/

variable {I R : Type} [Reps I R]
variable {μ : MeasureZ I}

omit [Request] [Design] [Forecast] in
private theorem witness {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {F : I → X} (h : (∫ᶻ x, F x ∂μ) ≠ 0) : ∃ x ∈ μ.set, F x ≠ 0 := by
  contrapose! h
  rw [← integralZ_zero μ]
  exact integralZ_congr h

theorem ShortAt.integral {F : I → MF}
    (h : ∀ x ∈ μ.set, ShortAt s b L r m (F x)) :
    ShortAt s b L r m (fun X => ∫ᶻ x, F x X ∂μ) := by
  refine ⟨fun _ he => ?_, fun hm _ he => ?_⟩
  · obtain ⟨x, hx, hn⟩ := witness he
    exact (h x hx).gap hn
  · obtain ⟨x, hx, hn⟩ := witness he
    exact (h x hx).core hm hn

omit [Request] [Design] [Forecast] in
theorem Prism.mat_entry_integral {n k : Type} [Finite n] [Finite k]
    (F : I → Matrix n k KC) (j l) :
    (∫ᶻ x, F x ∂μ) j l = ∫ᶻ x, F x j l ∂μ :=
  map_integralZ μ F (Matrix.entryLinearMap K KC j l)

section

variable [GenericTheory] [IntegrationTheory] [μ.Finite]

omit [Request] [Design] [Forecast] in
theorem Prism.uniform_integral {p : ℝ} {F : I → K4 → KC}
    (hf : Soft.Rows F μ.set) (h : ∀ x ∈ μ.set, UniformZ p (F x)) :
    UniformZ p (fun X => ∫ᶻ x, F x X ∂μ) where
  lifts := LiftsOn.integralZ_finite <|
    hf.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ hx => ⟨hx.2, hx.1⟩)
  hol X := hol_integralZ (fun x hx => (h x hx).hol X)
    (fun Y _ => (hf.comp (LiftsOn.id.pair (.const Y)) (fun _ hx => ⟨hx, trivial⟩)).integrableZ)

include B

theorem Tine.integral {F : I → MF}
    (hf : Soft.Rows F μ.set) (h : ∀ x ∈ μ.set, Tine s b m i (F x)) :
    Tine s b m i (fun X => ∫ᶻ x, F x X ∂μ) := by
  have hu (j k) : UniformZ (era s) (fun X => ∫ᶻ x, F x X j k ∂μ) :=
    uniform_integral (hf.entry j k) (fun x hx => (h x hx).uniform.entry j k)
  refine ⟨B.matrix.mpr (fun j k => ?_), SymF.iff.mpr (fun X j k => ?_),
    UniformZ.matrix (fun j k => ?_), fun hn => ?_⟩
  · simp only [mat_entry_integral]
    exact B.integral (hf.entry j k) (.of_uniform (hu j k))
      (fun x hx => B.matrix.mp (h x hx).toCane j k)
  · rw [mat_entry_integral, mat_entry_integral]
    exact integralZ_congr fun x hx => (h x hx).sym.apply X j k
  · simp only [mat_entry_integral]
    exact hu j k
  · obtain ⟨Y, hY⟩ := Function.ne_iff.mp hn
    obtain ⟨x, hx, hne⟩ := witness hY
    exact (h x hx).live (Function.ne_iff.mpr ⟨Y, hne⟩)

theorem Entry.integral {F : I → MF} {z : I → KC}
    (hf : Soft.Rows F μ.set) (h : ∀ x ∈ μ.set, Entry s b L m i (F x) (z x)) :
    Entry s b L m i (fun X => ∫ᶻ x, F x X ∂μ) (∫ᶻ x, z x ∂μ) :=
  ⟨.integral B hf (fun x hx => (h x hx).toTine),
   .integral (fun x hx => (h x hx).toShortAt),
   fun hn => by
    obtain ⟨x, hx, he⟩ := witness hn
    exact (h x hx).goal he⟩

end

/-! ## Table sums -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem rows_eval {A S C T : Type} [Reps A S] [Reps C T] {F : I → A → C}
    (h : Soft.Rows F Set.univ) (x : A) : Lifts (fun i => F i x) :=
  h.comp (LiftsOn.id.pair (.const x)) (fun _ _ => ⟨trivial, trivial⟩)
namespace Prism

variable [GenericTheory] [Tabular I]

section Kernel

omit [Request] [Design] [Forecast]

open Classical

private theorem step_sum {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    (p : I → Prop) (x : I) (hx : ¬p x) (F : I → X) :
    (∫ᶻ y, @ite X (y = x ∨ p y) (propDecidable _) (F y) 0 ∂tabZ I) =
      (∫ᶻ y, if p y then F y else 0 ∂tabZ I) + F x := by
  rw [← tabInt_ite_eq' x F, ← integralZ_add]
  refine tabInt_congr fun y => ?_
  by_cases h : y = x
  · subst y; simp [hx]
  · simp [h]

variable [IntegrationTheory]
variable {Y T : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y T] [AddCommGroup T] [Module ℝ T] [RepsCart Y T]

/-- Table sums commute with a row operation, observed at a
finite-dimensional coordinate. -/
private theorem row_pair_sum {F : I → MF} {z : I → KC}
    (op : MF → KC → Y) (P : MF → KC → Prop)
    (hf : Lifts (Function.uncurry F)) (hz : Lifts z)
    (h : ∀ x, P (F x) (z x))
    (zero : P 0 0)
    (integrate : ∀ {G : I → MF} {a : I → KC},
      Soft.Rows G (tabZ I).set → (∀ x, P (G x) (a x)) →
      P (fun X => ∫ᶻ x, G x X ∂tabZ I) (∫ᶻ x, a x ∂tabZ I))
    (add : ∀ {f g u v}, P f u → P g v → op (f + g) (u + v) = op f u + op g v)
    (lifts : ∀ {G : I → MF} {a : I → KC},
      Soft.Rows G Set.univ → Lifts a → (∀ x, P (G x) (a x)) →
      Lifts (fun x => op (G x) (a x))) :
    op (fun X => ∫ᶻ x, F x X ∂tabZ I) (∫ᶻ x, z x ∂tabZ I) =
      ∫ᶻ x, op (F x) (z x) ∂tabZ I := by
  let G (p : I → Prop) : MF := fun X => ∫ᶻ x, if p x then F x X else 0 ∂tabZ I
  let a (p : I → Prop) : KC := ∫ᶻ x, if p x then z x else 0 ∂tabZ I
  have legal (p : I → Prop) (hp : Lifts p) : P (G p) (a p) := by
    refine integrate (G := fun x X => if p x then F x X else 0) ?_ (fun x => ?_)
    · exact (hp.comp LiftsOn.id.fst (fun _ _ => trivial)).if_then_else
        (hf.mono (Set.subset_univ _)) (.const _)
    · by_cases hx : p x
      · simpa only [ite_eq_left hx] using h x
      · simp only [ite_eq_right hx]; exact zero
  rw [tabInt_steps (fun p => op (G p) (a p))]
  · have zop := add zero zero
    simp only [add_zero] at zop
    have zz : op 0 0 = 0 := by simpa using zop.symm
    change op (fun _ => 0) 0 = 0 at zz
    simp [G, a, zz]
  · intro p hp
    refine lifts ?_ ?_ (fun x => legal _ (hp.comp ((LiftsOn.const x).pair .id)
      (fun _ _ => trivial)))
    · refine LiftsOn.tabIntOn (p := fun w : I × K4 => fun y => if p w.1 y then F y w.2 else 0) ?_
      exact (hp.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ _ => trivial)).if_then_else
        (hf.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.snd) (fun _ _ => trivial)) (.const _)
    · refine LiftsOn.tabInt (p := fun x y => if p x y then z y else 0) ?_
      exact hp.if_then_else (hz.comp LiftsOn.id.snd (fun _ _ => trivial)) (.const _)
  · intro p hp x hx
    have g_step : G (fun y => y = x ∨ p y) = G p + F x :=
      funext fun X => step_sum p x hx (fun y => F y X)
    have a_step : a (fun y => y = x ∨ p y) = a p + z x := step_sum p x hx z
    rw [g_step, a_step, add (legal p hp) (h x)]

end Kernel

variable [IntegrationTheory]
variable {π : Prism s b}
variable {F : I → MF} {z : I → KC}

include B

/-- Freeze interchange at fixed frequencies. -/
theorem CastLaw.cast_tabInt (C : CastLaw π L) (e : ℤˣ)
    (hf : Lifts (Function.uncurry F)) (hz : Lifts z)
    (h : ∀ x, Entry s b L m i (F x) (z x)) :
    π.cast L e m i (fun X => ∫ᶻ x, F x X ∂tabZ I) (∫ᶻ x, z x ∂tabZ I) =
      ((fun X => ∫ᶻ x, (π.cast L e m i (F x) (z x)).1 X ∂tabZ I),
      ∫ᶻ x, (π.cast L e m i (F x) (z x)).2 ∂tabZ I) := by
  apply Prod.ext
  · funext X
    refine row_pair_sum (fun f u => (π.cast L e m i f u).1 X)
      (Entry s b L m i) hf hz h (.zero B)
      (fun hg eg => .integral B hg (fun x _ => eg x))
      (fun ef eg => congrArg (fun w => w.1 X) (C.cast_add e ef eg)) ?_
    intro G a hg ha eg
    exact rows_eval (C.rows_cast e (.const m) (.const i) hg ha (fun x _ => eg x)).1 X
  · exact row_pair_sum (fun f u => (π.cast L e m i f u).2)
      (Entry s b L m i) hf hz h (.zero B)
      (fun hg eg => .integral B hg (fun x _ => eg x))
      (fun ef eg => congrArg Prod.snd (C.cast_add e ef eg))
      (fun hg ha eg => (C.rows_cast e (.const m) (.const i) hg ha (fun x _ => eg x)).2)

theorem BindLaw.bind_tabInt (C : BindLaw π) (L' : Lens)
    (hf : Lifts (Function.uncurry F)) (h : ∀ x, Tine s b m i (F x)) :
    π.bind L' m i (fun X => ∫ᶻ x, F x X ∂tabZ I) =
      fun X => ∫ᶻ x, π.bind L' m i (F x) X ∂tabZ I := by
  funext X
  refine row_pair_sum (fun f _ => π.bind L' m i f X)
    (fun f _ => Tine s b m i f) hf (LiftsOn.const 0) h (.zero B)
    (fun hg eg => .integral B hg (fun x _ => eg x))
    (fun ef eg => congrFun (C.bind_add L' ef eg) X) ?_
  intro G a hg _ eg
  exact rows_eval (C.rows_bind L' (.const m) (.const i) hg (fun x _ => eg x)) X

theorem MarkLaw.mark_tabInt (C : MarkLaw π)
    (hf : Lifts (Function.uncurry F)) (h : ∀ x, Tine s b m i (F x)) :
    π.mark m i (fun X => ∫ᶻ x, F x X ∂tabZ I) =
      fun t => ∫ᶻ x, π.mark m i (F x) t ∂tabZ I := by
  funext t
  refine row_pair_sum (fun f _ => π.mark m i f t)
    (fun f _ => Tine s b m i f) hf (LiftsOn.const 0) h (.zero B)
    (fun hg eg => .integral B hg (fun x _ => eg x))
    (fun ef eg => congrFun (C.mark_add ef eg) t) ?_
  intro G a hg _ eg
  exact rows_eval (C.rows_mark (.const m) (.const i) hg (fun x _ => eg x)) t

end Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
