module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps

/-!
# References for the matching argument

Here we gather general bounds around a reference matching (`Scene`,
`Roster`), under the hypotheses of the joining stage (`Env`).
-/

/-!
## Tubes and errors

Convenience API for composing tame maps and controlling errors.

* `Adjacent l a x y`: same micro tube (displacement tiny).
* `Tracks k l a x f y`: tame at `x`, result adjacent to `y`.
  Tracks compose (for positive order).
* `Within l a w x y`: error on scale `w`, i.e., displacement `≲ w`.
* `Shadows k l a x w f g`: tame error on scale `w`.

Especially in large product spaces this interface can help performance, e.g.,
avoiding defeq costs on vector differences.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter

variable {ι ι' E F G : Type}
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
set_option maxSynthPendingDepth 3
variable [FastBox E] [FastBox F] [FastBox G]

def Adjacent (l : Filter ι) (a : ι → ℝ) (x y : ι → E) :=
  Tiny l a (fun i => x i - y i)

def Within (l : Filter ι) (a w : ι → ℝ) (x y : ι → E) :=
  ModLe l a (fun i => x i - y i) w

variable {l : Filter ι} {a v w : ι → ℝ} {l' : Filter ι'} {r : ι' → ι}
variable {x y z : ι → E} {s t : ι → F} {p q : ι → E × F}

namespace Adjacent

lemma sub (h : Adjacent l a x y) : Tiny l a (fun i => x i - y i) :=
  h

lemma zero (h : Tiny l a x) : Adjacent l a x (fun _ => 0) := by
  simpa only [Adjacent, sub_zero]

lemma of_eventuallyEq (h : x =ᶠ[l] y) : Adjacent l a x y := by
  have e : (fun _ => (0 : E)) =ᶠ[l] fun i => x i - y i :=
    h.mono fun i hi => (sub_eq_zero.mpr hi).symm
  exact Tiny.zero.congr e

lemma refl : Adjacent l a x x :=
  of_eventuallyEq .rfl

lemma symm (h : Adjacent l a x y) : Adjacent l a y x :=
  h.sub.symm

lemma trans (h : Adjacent l a x y) (h' : Adjacent l a y z) : Adjacent l a x z :=
  h.sub.trans h'.sub

@[elab_without_expected_type]
lemma reindex (h : Adjacent l a x y) (hr : Tendsto r l' l) :
    Adjacent l' (fun i => a (r i)) (fun i => x (r i)) (fun i => y (r i)) :=
  h.sub.comp_tendsto hr

lemma prod (h : Adjacent l a x y) (h' : Adjacent l a s t) :
    Adjacent l a (fun i => (x i, s i)) (fun i => (y i, t i)) :=
  h.sub.prod h'.sub

@[elab_without_expected_type]
lemma fst (h : Adjacent l a p q) : Adjacent l a (fun i => (p i).1) (fun i => (q i).1) :=
  h.sub.fst

@[elab_without_expected_type]
lemma snd (h : Adjacent l a p q) : Adjacent l a (fun i => (p i).2) (fun i => (q i).2) :=
  h.sub.snd

end Adjacent

namespace Within

lemma sub (h : Within l a w x y) : ModLe l a (fun i => x i - y i) w :=
  h

lemma zero (h : ModLe l a x w) : Within l a w x (fun _ => 0) := by
  simpa only [Within, sub_zero]

lemma of_eventuallyEq (h : x =ᶠ[l] y) : Within l a w x y := by
  have e : (fun _ => (0 : E)) =ᶠ[l] fun i => x i - y i :=
    h.mono fun i hi => (sub_eq_zero.mpr hi).symm
  exact ModLe.zero.congr_left e

lemma refl : Within l a w x x :=
  of_eventuallyEq .rfl

lemma symm (h : Within l a w x y) : Within l a w y x :=
  h.sub.symm_sub

lemma trans (h : Within l a w x y) (h' : Within l a w y z) : Within l a w x z :=
  h.sub.trans_sub h'.sub

lemma prod (h : Within l a w x y) (h' : Within l a w s t) :
    Within l a w (fun i => (x i, s i)) (fun i => (y i, t i)) :=
  h.sub.prod h'.sub

@[elab_without_expected_type]
lemma fst (h : Within l a w p q) : Within l a w (fun i => (p i).1) (fun i => (q i).1) :=
  h.sub.fst

@[elab_without_expected_type]
lemma snd (h : Within l a w p q) : Within l a w (fun i => (p i).2) (fun i => (q i).2) :=
  h.sub.snd

end Within

lemma Within.adj (h : Within l a w x y) (hw : Tiny l a w) : Adjacent l a x y :=
  hw.of_modLe h.sub

lemma Within.mono (h : Within l a v x y) (hw : ModLe l a v w) : Within l a w x y :=
  h.sub.trans hw

lemma Adjacent.moderate (h : Adjacent l a x y) (hy : Moderate l a y) : Moderate l a x := by
  simpa using h.sub.moderate.add hy

lemma adjacent_micro : Adjacent (micro l a x) (fun p => a p.1) (fun p => p.2) (fun p => x p.1) :=
  tiny_micro

variable {k : ℕ} {f f' : ι → E → F} {g : ι → F → G}

@[elab_without_expected_type]
lemma Tame.adj (h : Tame k l a y f) (d : Adjacent l a x y) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Adjacent l a (fun i => f i (x i)) (fun i => f i (y i)) :=
  h.tiny d.sub hk

@[elab_without_expected_type]
lemma Tame.within (h : Tame k l a y f) (d : Within l a w x y) (hw : Tiny l a w)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Within l a w (fun i => f i (x i)) (fun i => f i (y i)) :=
  (h.lip (d.adj hw).sub hk).trans d.sub

structure Tracks (k : ℕ) (l : Filter ι) (a : ι → ℝ)
    (x : ι → E) (f : ι → E → F) (y : ι → F) : Prop where
  tame : Tame k l a x f
  target : Adjacent l a (fun i => f i (x i)) y

@[elab_without_expected_type]
lemma Tame.track (h : Tame k l a x f) : Tracks k l a x f (fun i => f i (x i)) :=
  ⟨h, .refl⟩

namespace Tracks

variable {u : ι → G}

lemma id (h : Moderate l a x) : Tracks k l a x (fun _ z => z) x :=
  ⟨.id h, .refl⟩

lemma const (h : Moderate l a s) : Tracks k l a x (fun i _ => s i) s :=
  ⟨.const h, .refl⟩

@[elab_without_expected_type]
lemma prod {g : ι → E → G} (h : Tracks k l a x f s) (h' : Tracks k l a x g u) :
    Tracks k l a x (fun i z => (f i z, g i z)) (fun i => (s i, u i)) :=
  ⟨h.tame.prod h'.tame, h.target.prod h'.target⟩

@[elab_without_expected_type]
lemma fst {f : ι → G → E × F} (h : Tracks k l a u f p) :
    Tracks k l a u (fun i z => (f i z).1) (fun i => (p i).1) :=
  ⟨h.tame.fst, h.target.fst⟩

@[elab_without_expected_type]
lemma snd {f : ι → G → E × F} (h : Tracks k l a u f p) :
    Tracks k l a u (fun i z => (f i z).2) (fun i => (p i).2) :=
  ⟨h.tame.snd, h.target.snd⟩

@[elab_without_expected_type]
lemma adj (h : Tracks k l a y f s) (d : Adjacent l a x y) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Adjacent l a (fun i => f i (x i)) s :=
  (h.tame.adj d hk).trans h.target

@[elab_without_expected_type]
lemma trans (h : Tracks k l a x f s) (h' : Tracks k l a s g u)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tracks k l a x (fun i z => g i (f i z)) u :=
  ⟨h'.tame.comp h.tame h.target.sub hk, h'.adj h.target hk⟩

@[elab_without_expected_type]
lemma reindex (h : Tracks k l a x f s) (hr : Tendsto r l' l) :
    Tracks k l' (fun i => a (r i)) (fun i => x (r i)) (fun i => f (r i)) (fun i => s (r i)) :=
  ⟨h.tame.reindex hr, h.target.reindex hr⟩

@[elab_without_expected_type]
lemma adj_micro (h : Tracks k l a x f s) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Adjacent (micro l a x) (fun p => a p.1) (fun p => f p.1 p.2) (fun p => s p.1) :=
  (h.reindex micro_fst).adj adjacent_micro hk

lemma of_le (h : Tracks k l a x f s) {j} (hj : j ≤ k) : Tracks j l a x f s :=
  ⟨h.tame.of_le hj, h.target⟩

end Tracks

def Shadows (k : ℕ) (l : Filter ι) (a : ι → ℝ)
    (x : ι → E) (w : ι → ℝ) (f g : ι → E → F) :=
  Tame k l a x (fun i z => f i z - g i z) w

namespace Shadows

lemma error (h : Shadows k l a x w f f') : Tame k l a x (fun i z => f i z - f' i z) w :=
  h

lemma zero (h : Tame k l a x f w) : Shadows k l a x w f (fun _ _ => 0) := by
  simpa only [Shadows, sub_zero]

lemma of_eq (h : ∀ᶠ p in micro l a x, f p.1 p.2 = f' p.1 p.2) : Shadows k l a x w f f' :=
  Tame.zero.congr (h.mono fun _ hp => (sub_eq_zero.mpr hp).symm)

lemma refl : Shadows k l a x w f f :=
  of_eq (Eventually.of_forall fun _ => rfl)

lemma const (h : Within l a w s t) : Shadows k l a x w (fun i _ => s i) (fun i _ => t i) :=
  Tame.const_weight h.sub

lemma symm (h : Shadows k l a x w f f') : Shadows k l a x w f' f := by
  simpa only [Shadows, neg_sub] using h.error.neg

lemma trans {f''} (h : Shadows k l a x w f f') (h' : Shadows k l a x w f' f'') :
    Shadows k l a x w f f'' := by
  simpa [Shadows] using h.error.add h'.error

lemma mono (h : Shadows k l a x v f f') (d : ModLe l a v w) :
    Shadows k l a x w f f' :=
  h.error.mono d

lemma prod {p q : ι → E → G} (h : Shadows k l a x w f f') (h' : Shadows k l a x w p q) :
    Shadows k l a x w (fun i z => (f i z, p i z)) (fun i z => (f' i z, q i z)) :=
  h.error.prod h'.error

@[elab_without_expected_type]
lemma fst {p q : ι → E → F × G} (h : Shadows k l a x w p q) :
    Shadows k l a x w (fun i z => (p i z).1) (fun i z => (q i z).1) :=
  h.error.fst

@[elab_without_expected_type]
lemma snd {p q : ι → E → F × G} (h : Shadows k l a x w p q) :
    Shadows k l a x w (fun i z => (p i z).2) (fun i z => (q i z).2) :=
  h.error.snd

@[elab_without_expected_type]
lemma map (h : Shadows k l a x w f f') (hw : Tiny l a w)
    (h' : Tracks k l a x f' s) (hg : Tame (k + 1) l a s g)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Shadows k l a x w (fun i z => g i (f i z)) (fun i z => g i (f' i z)) :=
  h'.tame.trans_sub (hg.move h'.target.sub) h.error hw hk

end Shadows

/-- Invertibility criterion from a lower estimate with a small additive tolerance `w`.
Test with displacements on the square-root scale. -/
lemma Tame.regular_of_lower
    (h : Tame (k + 2) l a x f) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hw : Tiny l a w) (pos : ∀ᶠ i in l, 0 < w i)
    (hx : ModLe l a (fun i => f i (x i)) w)
    (lower : ∀ {l' : Filter ι}, Tendsto id l' l →
      ∀ y, Adjacent l' a y x → ∀ v, Tiny l' a v → ModLe l' a w v →
        ModLe l' a (fun i => f i (y i)) v → Within l' a v y x) :
    ModIso l a (fun i => fderiv ℝ (f i) (x i)) := by
  refine .of_ker hd h.fderiv.moderate ?_
  intro u hu z unit ker
  have hu' := tendsto_id'.mpr hu
  have h' : Tame (k + 2) u a x f := h.reindex hu'
  have hw' : Tiny u a w := hw.comp_tendsto hu'
  have pos' : ∀ᶠ i in (u : Filter ι), 0 < w i := pos.filter_mono hu
  have hx' : ModLe u a (fun i => f i (x i)) w := hx.comp_tendsto hu'
  let r i := √(w i)
  let y i := r i • z i + x i
  have eq i : y i - x i = r i • z i := add_sub_cancel_right ..
  have dy : Adjacent u a y x := by
    unfold Adjacent; simp only [eq, r]; growth [unit, hw']
  have rem := h'.remainder dy.sub
  simp only [eq, map_smul, r] at rem
  have fy : ModLt u a (fun i => f i (y i)) r := by
    unfold r
    growth [rem, unit, pos', hx', hw', ker]
  let v i := max (w i) ‖f i (y i)‖
  have vr : ModLt u a v r := by
    unfold r at fy; unfold v r; growth [fy, hw', pos']
  have tv : Tiny u a v := by
    unfold r at vr; growth [vr, hw']
  have d := (lower hu' y dy v tv (by unfold v; growth [pos']) (by unfold v; growth)).sub
  simp only [eq] at d
  have : ∀ᶠ _ in (u : Filter ι), (0 : ℝ) < 0 := by
    unfold r at d vr; growth [vr, d, unit, pos']
  exact lt_irrefl _ this.exists.choose_spec

end OAI.MathematicalPhysics.NewtonianGravity.One

/-! ## Reference setting -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

open Filter
open scoped RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord

set_option maxSynthPendingDepth 3

variable {P : Problem}

/-- Standing hypotheses of the join specification. -/
structure Env (P : Problem) : Prop where
  k : K.Spec
  layouts : P.Layouts
  legible : P.Legible
  straight : P.Straight
  input : P.GoodInput
  half : P.GoodHalf

variable {α β : Type} {l : Filter α} {m : Filter β} {r : β → α}
  {b : α → P.Bridge} {g : α → Gr P.D.d} {n : α → ℕ}

local notation "A" => fun i => Query.a (d (b i))
local notation "W" => fun i => Query.w (d (b i))

variable {e : α → Side → ℝ}

local notation "W₂" => fun i => Query.w (d (b i)) ^ 2
local notation "ε" => fun i => (Query.L (d (b i)))⁻¹

section

variable (b : P.Bridge)

lemma gain_future : b.gain .future = (1, 1) := rfl

lemma gain_past : b.gain .past = b.d.gain := by
  simp [gain, Half.gain]

lemma gain_pos (s : Side) : (b.gain s).Pos := by
  cases s
  · exact ⟨one_pos, one_pos⟩
  · rw [gain_past]; exact b.d.gain_pos

def Consistent (e : Side → ℝ) : Prop :=
  ∀ s, (b.gain s).2 ^ 2 * e s = e .future

lemma energy_consistent : b.Consistent b.energy := by
  rintro (_ | _)
  · simp [gain_future]
  · change _ * b.d.next.e = b.d.e
    rw [gain_past, b.d.next_e, mul_div_cancel₀ _ (pow_ne_zero _ b.d.gain_pos.2.ne')]

lemma repEnergy_consistent (c) : b.Consistent (b.repEnergy c) := by
  intro s
  simp only [repEnergy, Gr.resetEnergy, ← mul_div_assoc, b.energy_consistent s]

end

variable (l b e) in
/-- Compatible small energy levels. -/
structure Fuel : Prop where
  energy (s : Side) : ModLe l A (fun i => e i s) W₂
  consistent : ∀ᶠ i in l, (b i).Consistent (e i)

lemma Fuel.reindex (f : Fuel l b e) (hr : Tendsto r m l) :
    Fuel m (fun i => b (r i)) (fun i => e (r i)) :=
  ⟨fun s => (f.energy s).comp_tendsto hr, hr.eventually f.consistent⟩

namespace Batch

variable (h : Batch l b)
include h

lemma fuel : Fuel l b (fun i => (b i).energy) :=
  ⟨fun s => (h.levels s).fst, .of_forall fun _ => energy_consistent _⟩

lemma tiny_w2 : Tiny l A W₂ :=
  h.tiny_w.of_modLe h.w2

omit h in
lemma ε_le : ModLe l A ε W₂ :=
  .of_bound (.of_forall fun i => by
    let q := (b i).d
    rw [Real.norm_of_nonneg (inv_nonneg.mpr q.L_pos.le)]
    exact q.w_L.trans ((pow_le_pow_of_le_one q.w_pos.le q.w_le_one (by decide : 2 ≤ 100)).trans
      (le_abs_self _)))

lemma tiny_ε : Tiny l A ε :=
  h.tiny_w2.of_modLe ε_le

lemma compare_ε (s) : ModLe l A (fun i => ((b i).q s).L⁻¹) ε := by
  growth [h.compare s P.L_regular]

lemma above : Above l (fun i => (b i).d.o) A :=
  P.above_a.comp_tendsto h.query

lemma gainCompact (s : Side) :
    InCompact l (fun i => (b i).d.o) (fun i => (b i).gain s) {z | Gain.Pos z} := by
  cases s
  · simp only [gain_future]
    exact ⟨fun _ => {(1, 1)}, fun _ => ⟨isCompact_singleton,
      Set.singleton_subset_iff.mpr ⟨one_pos, one_pos⟩⟩, .of_forall fun _ => rfl⟩
  · simp only [gain_past]
    exact P.gain_compact.comp_tendsto h.query

lemma gainUnit (s : Side) : ModUnit l A (fun i => ((b i).gain s).2) := by
  refine OuterUnit.modUnit (OuterUnit.of_lim ?_) h.above
  filter_upwards [(h.gainCompact s).fibers] with p hp
  obtain ⟨z, hz, hlim⟩ := hp
  exact ⟨z.2, hz.2.ne', hlim.snd_nhds⟩

variable (H : Env P)
include H

lemma ω : Moderate l A (fun i => (b i).d.ω) :=
  ((H.layouts.ω_unit.comp_tendsto h.query).modUnit h.above).moderate

lemma ticket (s : Side) : Moderate l A (fun i => (b i).ticket s) :=
  ((H.half.ticket (h.active s)).moderate (P.above_a.comp_tendsto (h.tendsto s))).scale
    (h.subscale s)

end Batch

lemma Fuel.tiny (f : Fuel l b e) (h : Batch l b) (s) :
    Tiny l A (fun i => e i s) :=
  h.tiny_w2.of_modLe (f.energy s)

namespace Scene

variable (h : Scene l b g)
include h

lemma base : Moderate l A (fun i => Bridge.base P (g i)) :=
  (Moderate.const 0).prod ((h.moderate.prod (.const 0)).prod (.const 0))

variable (H : Env P)
include H

lemma start (s) : Moderate l A (fun i => (b i).start s (g i)) :=
  (h.ticket H s).prod (h.base.prod (h.ticket H s.flip))

lemma wind : Moderate l A (fun i => (b i).wind (g i)) :=
  h.moderate.snd.snd.mul (h.ω H)

lemma estimates (s) : Half.Estimates l (fun i => (b i).half s) g
    (fun i => ((b i).half s).ref (g i)) :=
  H.half.estimates (h.ref s)

/-- Equality of the ellipse readings at references. -/
lemma agree :
    ∀ᶠ i in l,
      let f := (b i).half .future
      let p := (b i).half .past
      f.showEllipse (f.ref (g i)) = p.showEllipse (p.ref (g i)) := by
  filter_upwards [h.query.eventually H.half.agree, h.mem, h.valid] with i hi hgi hv
  obtain ⟨ζ, hζ⟩ := hv
  simp only [half, hζ]
  exact hi ζ (g i) hgi

lemma straight (s) :
    Tame 3 l A (fun i => (((b i).half s).refCount (g i), ((b i).half s).ref (g i)))
      (fun i z => ((b i).half s).straight z.1 z.2) :=
  (h.estimates H s).straight.scale (h.subscale s)

end Scene

namespace Roster

variable (h : Roster l b g n) (H : Env P)
include h H

lemma estimates (s) :
    Half.FlightEstimates l (fun i => (b i).half s) g
      (fun i => ((b i).half s).ref (g i)) n :=
  H.half.flight (h.ref s) (h.countNear s)

lemma middle (s) : Tame 3 l A (fun i => ((b i).half s).ref (g i))
    (fun i => ((b i).half s).middle (n i)) :=
  (h.estimates H s).middle.scale (h.subscale s)

lemma error (s) : Tame 3 l A (fun i => ((b i).half s).ref (g i))
    (fun i z => ((b i).half s).middle (n i) z -
      ((b i).half s).straight (((b i).half s).count (n i)) z) ε :=
  ((h.estimates H s).error.scale (h.subscale s)).mono (h.compare_ε s)

lemma center_error (s) {x : α → Half.Args P.D}
    (d : Within l A W x (fun i => ((b i).half s).ref (g i))) :
    Within l A W
      (fun i => ((b i).half s).middle (n i) (x i))
      (fun i => ((b i).half s).straight (((b i).half s).refCount (g i))
        (((b i).half s).ref (g i))) := by
  have t : Within l A ε
      (fun i => ((b i).half s).middle (n i) (x i))
      (fun i => ((b i).half s).straight (((b i).half s).count (n i)) (x i)) :=
    ((h.error H s).move (d.adj h.tiny_w).sub).modLe
  have dc : Within l A W
      (fun i => ((b i).half s).count (n i))
      (fun i => ((b i).half s).refCount (g i)) :=
    h.count_le s
  exact ((t.mono Batch.ε_le).mono h.w2).trans
    ((h.straight H s).within (dc.prod d) h.tiny_w)

end Roster

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge
