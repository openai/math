module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness

/-!
# Closed tests for the choke

The choke sessions have price, aperture and other constraints. We
want to pass to an internal set of eligible sessions containing the
support of some liftable function (whose support is externally
known to consist of eligible sessions). For this it's important the
tests are closed rather than open, in the sense of detectability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace E

open ZoomCalc T.Glide
open scoped ZoomCalc.Tablet

variable {A R B S : Type} [Reps A R] [Reps B S]

def SealedZ (P : A → Prop) : Prop :=
  DetectOn Set.univ (fun a => ¬ P a)

namespace SealedZ
variable {P Q : A → Prop}

theorem detect (h : SealedZ P) : DetectOn Set.univ (fun a => ¬ P a) := h

theorem congr (h : SealedZ P) (e : ∀ a, P a ↔ Q a) : SealedZ Q :=
  h.detect.congr fun a _ => not_congr (e a)

theorem comp (h : SealedZ P) {f : B → A} (hf : Lifts f) :
    SealedZ (fun b => P (f b)) :=
  h.detect.comp hf (Set.mapsTo_univ ..)

theorem of_lifts (h : Lifts P) : SealedZ P :=
  h.not.detect

theorem const (p : Prop) : SealedZ (fun _ : A => p) :=
  DetectOn.const (¬ p)

theorem and (h : SealedZ P) (g : SealedZ Q) :
    SealedZ (fun x => P x ∧ Q x) :=
  (h.detect.or g.detect).congr fun _ _ => not_and_or.symm

theorem or (h : SealedZ P) (g : SealedZ Q) :
    SealedZ (fun x => P x ∨ Q x) :=
  (h.detect.and g.detect).congr fun _ _ => not_or.symm

theorem all {ι : Type} [Countable ι] {P : ι → A → Prop} (h : ∀ i, SealedZ (P i)) :
    SealedZ (fun a => ∀ i, P i a) :=
  (DetectOn.exists_countable fun i => (h i).detect).congr fun _ _ => not_forall.symm

theorem some_fin {ι : Type} [Finite ι] {P : ι → A → Prop} (h : ∀ i, SealedZ (P i)) :
    SealedZ (fun a => ∃ i, P i a) :=
  (DetectOn.forall_finite fun i => (h i).detect).congr fun _ _ => not_exists.symm

theorem imp {p : Prop} (h : p → SealedZ P) : SealedZ (fun a => p → P a) := by
  by_cases hp : p
  · exact (h hp).congr fun _ => by simp only [hp, true_implies]
  · exact (const True).congr fun _ => by simp [hp]

open Ultra in
theorem cuts [DiscreteZ A]
    (h : SealedZ P) (hd : DetectOn Set.univ Q) (e : ∀ a, Q a → P a) :
    ∃ R : A → Prop, Lifts R ∧ (∀ a, Q a → R a) ∧ (∀ a, R a → P a) := by
  let U := {a | Q a ∨ ¬ P a}
  obtain ⟨f,hf⟩ : LiftsOn P U := liftsOn_iff_detect_both.mpr
    ⟨(hd.mono (Set.subset_univ U)).congr fun a ha => ⟨e a, fun p => ha.resolve_right (not_not.mpr p)⟩,
     h.detect.mono (Set.subset_univ U)⟩
  have agrees (a) (ha : a ∈ U) : P a ↔ Ev (f (rep a)) := (hf ha (.rep a)).prop_iff
  refine ⟨fun a => Ev (f (rep a)), ⟨f, ?_⟩, fun a q => (agrees a (.inl q)).mp (e a q),
    fun a r => not_not.mp (fun hp => hp ((agrees a (.inr hp)).mpr r))⟩
  intro a _ _ hx
  exact Reads.congr (reads_prop_iff.mpr Iff.rfl)
    (((Reads.rep a).ev_eq hx).mono fun e => congrArg _ e)

variable [Zoom]

theorem some_Icc {p : A × K → Prop} (h : SealedZ p) (l r : K) :
    SealedZ (fun a => ∃ t ∈ Set.Icc l r, p (a,t)) :=
  ((h.detect.mono (Set.subset_univ _)).forall_Icc (l := l) (r := r)).congr fun _ _ => by simp

variable {f g : A → K}

theorem le (hf : Lifts f) (hg : Lifts g) :
    SealedZ (fun a => f a ≤ g a) :=
  (DetectOn.lt hg hf).congr fun _ _ => not_le.symm

theorem eq (hf : Lifts f) (hg : Lifts g) :
    SealedZ (fun a => f a = g a) :=
  DetectOn.neK hf hg

theorem price (hf : Lifts f) (p : ℝ) :
    SealedZ (fun a => Price p (f a)) :=
  DetectOn.not_priceK hf p

theorem int (hf : Lifts f) :
    SealedZ (fun a => IntK (f a)) :=
  (DetectOn.ne hf.wave (.const 1)).congr fun _ _ => not_congr KC.wave_eq_one_iff

omit [Zoom] in
/-- All positive real tolerances, via rational tests. -/
theorem tolerant {P : ℝ → A → Prop} (m : ∀ {s t a}, s ≤ t → P s a → P t a)
    (h : ∀ s, SealedZ (P s)) :
    SealedZ (fun a => ∀ s, 0 < s → P s a) :=
  (all (P := fun q : ℚ => fun a => 0 < (q : ℝ) → P q a)
    (fun q => .imp (fun _ => h q))).congr fun _ =>
      ⟨fun H _ ht => let ⟨_,a,b⟩ := exists_rat_btwn ht; m b.le (H _ a), fun H _ => H _⟩

theorem little (hf : Lifts f) (hg : Lifts g) :
    SealedZ (fun a => f a ≺ₖ₀ g a) :=
  (tolerant (P := fun r a => |f a| ≤ K.real r * |g a|)
    (fun e h => h.trans (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone e) (abs_nonneg _)))
    (fun _ => le hf.abs ((LiftsOn.const _).mul hg.abs))).congr fun _ => klittle_base_iff.symm

/-! ## Apertures -/

variable (d : Dial K) (b : Ann K) (t : K)

private def gap (x : K) : Prop :=
  ∀ r : ℝ, 0 < r → |x| ≤ d.edge b t + K.real r * d.Δ

theorem ap (hd : 0 ≤ d.Δ) (ha : b.a ≠ 0) :
    SealedZ (d.Ap b t) := by
  have h : SealedZ (gap d b t) :=
    tolerant (P := fun r x => |x| ≤ d.edge b t + K.real r * d.Δ)
      (fun e h => h.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone e) hd)))
      (fun _ => le LiftsOn.id.abs (.const _))
  apply or (const _)
  apply some_fin
  intro i
  let c := b.center i
  let P (z : K × K) := Turn ((z.1-z.2) * b.a⁻¹ - c) ∧ gap d b t z.2
  have hp : SealedZ P := by
    apply and _ (h.comp LiftsOn.id.snd)
    apply int
    simp only [div_eq_mul_inv]
    exact ((((LiftsOn.id.fst.sub LiftsOn.id.snd).mul (.const _)).sub (.const _)).mul (.const _))
  let r := d.edge b t + K.real 1 * d.Δ
  apply (hp.some_Icc (-r) r).congr
  intro y
  constructor
  · rintro ⟨x, _, hv, hx⟩
    refine ⟨_,hv, ?_⟩
    have e : y - b.a * (c + ((y-x) * b.a⁻¹ - c)) = x := by field_simp; ring
    exact e.symm ▸ hx
  · rintro ⟨v,hv,hx⟩
    refine ⟨_, abs_le.mp (hx 1 one_pos), ?_, hx⟩
    have e : (y - (y - b.a * (c + v))) * b.a⁻¹ - c = v := by field_simp; ring
    exact e.symm ▸ hv

end SealedZ
end E
end

open ZoomCalc T.Glide

theorem Dial.not_ap [Zoom] (d : Dial K) (b : Ann K) (t : K)
    (hd : 0 ≤ d.Δ) (ha : b.a ≠ 0) :
    DetectOn Set.univ (fun y => ¬ d.Ap b t y) :=
  E.SealedZ.ap d b t hd ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
