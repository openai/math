module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Finish
public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Reading

/-!
# Slab assay readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory _root_.Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes} {n : ℕ}

variable {R : Radar F} {M : F.Model} {L : Filter ℝ} {c : ℝ}

section
variable {j : Mesh} {X Y : j.Index → Strip F p}
    {C : FlagChain F.Generic n} {s : j.Index} {i : Fin n}

private lemma through_le (o : Shadow F) (s : ℝ) (x y : ℝ → F)
    (C : FlagChain F.Generic n) (i K a t) :
    o.through s x C i K a t ≤ o.g (x t) (y t) + o.through s y C i K a t :=
  (o.g.triangle _ (o.view s y C i K t) _).trans
    (add_le_add ((o.g.sup_diag_le ..).trans (o.g.inf_diag_le ..)) le_rfl)

private lemma assay (f : Here R M p s.val) (deep : L ≤ atTop)
    (x : Box R M c s.val (X s)) (y : Box R M c s.val (Y s))
    (xy : Fits R L s.val (X s) (Y s))
    (yx : Fits R L s.val (Y s) (X s))
    (m : (basin Y).Mirrors R M C s i) :
    SameTest R M L X Y C s i := by
  let A := (basin X).raw R M C s i
  let B' := (basin Y).raw R M C s i
  let fee := fun t => gap R s.val (X s) (Y s) t + gap R s.val (Y s) (X s) t
  have fee_int t : Integrable (fee t) (legMeasure G p) :=
    (gap_int f x.under y t).add (gap_int f y.under x t)
  have fin K a t : ∀ᵐ z ∂legMeasure G p,
      (shadow R M p z).through s.val (X s z) C i K a t ≠ ⊤ := by
    filter_upwards [x.housed,y.housed,m.pointwise] with z u v h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨bounded f z (u.le t) (v t).1,h.finite K a t⟩) (through_le ..)
  have err K a {t} (ht : 0 < t) : ∀ᵐ z ∂legMeasure G p, ‖A K a t z - B' K a t z‖ ≤ fee t z := by
    filter_upwards [x.housed,y.housed,m.pointwise,fin K a t] with z u v h ok
    let o := shadow R M p z
    have lo := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨bounded f z (v.le t) (u t).1,ok⟩)
      (through_le o s.val (Y s z) (X s z) C i K a t)
    have hi := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨bounded f z (u.le t) (v t).1,h.finite K a t⟩)
      (through_le o s.val (X s z) (Y s z) C i K a t)
    rw [ENNReal.toReal_add (bounded f z (v.le t) (u t).1) ok] at lo
    rw [ENNReal.toReal_add (bounded f z (u.le t) (v t).1) (h.finite K a t)] at hi
    dsimp only [A,B',Basin.raw,basin,fee,Pi.add_apply,gap]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos f.pos ht), ← mul_add]
    have bound {a b c d : ℝ} (p : b ≤ d+a) (q : a ≤ c+b)
        (r : 0 ≤ c) (s : 0 ≤ d) : |a-b| ≤ c+d :=
      abs_le.mpr ⟨by linarith only [p,r], by linarith only [q,s]⟩
    exact mul_le_mul_of_nonneg_left (bound lo hi ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_pos f.pos ht).le
  have stages K a : ∀ᶠ t in atTop, Integrable (A K a t) (legMeasure G p) := by
    filter_upwards [eventually_gt_atTop 0, (m.slab K a).stages] with t ht ib
    have ma : AEMeasurable (A K a t) (legMeasure G p) :=
      (aemeasurable_const (b := s.val/t)).mul (((x.soft t).gaps f.jet f.good).lhs
        (F.triangle p s.val (t-K) (M.tip (C.hi i)))
        (F.rep (C.lo i))
        (F.triangle p s.val (t+a) (M.sect (C.lo i) (C.hi i)))).ennreal_toReal
    change Integrable (B' K a t) (legMeasure G p) at ib
    have := ((fee_int t).mono'
      (ma.aestronglyMeasurable.sub ib.aestronglyMeasurable) (err K a ht)).add ib
    rwa [sub_add_cancel] at this
  refine ⟨fin, stages, fun K a u => ?_⟩
  have diff : Tendsto (fun t => (∫ z in u, A K a t z ∂legMeasure G p) -
      ∫ z in u, B' K a t z ∂legMeasure G p) L (𝓝 0) := by
    unfold Fits at xy yx
    have lim := xy.add yx
    rw [add_zero] at lim
    refine squeeze_zero_norm' ?_ lim
    apply Eventually.filter_mono deep
    filter_upwards [stages K a,(m.slab K a).stages,eventually_gt_atTop 0] with t ia ib ht
    rw [← integral_sub ia.restrict ib.restrict, ← integral_add
      (gap_int f x.under y _) (gap_int f y.under x _)]
    refine le_trans (norm_integral_le_of_norm_le (fee_int _).restrict
      (ae_restrict_of_ae (err K a ht))) ?_
    exact setIntegral_le_integral (fee_int _) (Eventually.of_forall fun _ =>
      add_nonneg (gap_nonneg f.pos ht _) (gap_nonneg f.pos ht _))
  have h := diff.add (((m.slab K a).limit u).mono_left deep)
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

end

theorem readings_of_leaves [F.Sound] [RRAPI] [AxisAPI] [BasicAPI] [L.NeBot]
    (jet : R.JetLaws) (hm : M.Admissible) (b : Leaves R M)
    (deep : L ≤ atTop) (hc : 0 ≤ c) : Readings R M L c := by
  intro S m X A d x h
  obtain ⟨Y,y,tr⟩ := recovery_of_jet jet hm deep hc x ⟨A,d,h⟩
  have cert := tr A d h
  have lv := y.centers.level jet
  have sp := b.fair.sponsored lv ((Permit.laws jet hm).pays y.centers cert)
  refine ⟨Y,y,cert,fun _ => b.fair.bound lv sp, ?_⟩
  intro n C reg p s i
  have hp := x.good p
  have f : Prime R M p := ⟨jet, hp, fun z => jet.film_model hp z hm⟩
  have mir := b.mirror p hp _ (lv.level p)
    (fun _ hr => (b.fair.bound lv sp hr).measured p) C reg s i
  exact ⟨b.moments p hp _ (lv.level p) C reg ((b.fair.bound lv sp reg).measured p) s i, mir,
    assay (f.here s) deep (x.level p s).toBox (y.box p s)
      (y.agrees p s).1 (y.agrees p s).2 mir⟩

end OAI.NumberTheory.Langlands.BlochKato.Hedge
