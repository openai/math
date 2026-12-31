module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Event
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Coloring

Used in place of explicit subdiagrams for Ck7: a component for each signed
subset of input arms and one residual component. If an event is clean, its
color tells us which arms occurred. Cleaning forces agreement with all
children's arms, so certain events cannot occur in the residual.

This file also defines the actual chamber quartic recipe incl. its
linearity properties, and records algebraic identities and an ordinary
Taylor estimate useful in relating that recipe to a nonlinear equation:
see `Palette` and `tail_bound`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section
namespace Event
open Classical Finset

abbrev Arms := Finset (Fin 4)
abbrev Tint := Bool × Arms
abbrev Bucket := Option Tint

def poison : Slot := full + full

/-- Use the extra bucket `none` for residuals.
Empty slots will be zero; poison them too for convenience. -/
def dye : Bucket → Color
  | none => fun _ => poison
  | some (v, T) => fun u => if u = v ∧ T.Nonempty then T.val else poison

lemma poison_bad : ¬ poison ≤ full := by
  intro h
  have := Multiset.card_le_card h
  rw [poison, Multiset.card_add, full_card] at this
  omega

variable {u : Bool} {T : Arms}

lemma dye_good (u) (hne : T.Nonempty) : dye (some (u, T)) u = T.val :=
  ite_eq_left ⟨rfl, hne⟩

lemma exists_of_dye_le {z : Bucket} (h : dye z u ≤ full) :
    ∃ T : Arms, z = some (u, T) ∧ T.Nonempty := by
  rcases z with _ | ⟨v, T⟩
  · exact (poison_bad h).elim
  change (if u = v ∧ T.Nonempty then T.val else poison) ≤ full at h
  split at h
  · rename_i hu
    exact ⟨T, by rw [hu.1], hu.2⟩
  · exact (poison_bad h).elim

lemma dye_full {z : Bucket} (h : dye z u = full) : z = some (u, univ) := by
  obtain ⟨T, rfl, hne⟩ := exists_of_dye_le h.le
  rw [dye_good _ hne] at h
  rw [val_injective h]

variable {n : ℕ} {p : Fin n → Bucket}

/-- Combine the labels; send all non-squarefree colors to the residual bucket. -/
def batch (p : Fin n → Bucket) : Bucket :=
  if h : ∃ t : Tint, (∑ l, dye (p l)) t.1 = t.2.val then some h.choose else none

private lemma child_le (p : Fin n → Bucket) (u) (l) : dye (p l) u ≤ (∑ l, dye (p l)) u := by
  rw [Finset.sum_apply]
  exact single_le_sum (f := fun l => dye (p l) u) (fun _ _ => zero_le) (mem_univ _)

private lemma under (e : (∑ l, dye (p l)) u = T.val) (l) :
    dye (p l) u ≤ full :=
  (child_le p u l).trans (e.trans_le (val_le_iff.mpr (subset_univ T)))

lemma batch_eq (hn : 0 < n) :
    batch p = some (u, T) ↔ (∑ l, dye (p l)) u = T.val := by
  unfold batch
  split
  · rename_i h
    have f := h.choose_spec
    generalize h.choose = d at f ⊢
    rcases d with ⟨v, R⟩
    rw [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact f
    intro e
    obtain ⟨_, e₁, -⟩ := exists_of_dye_le (under e ⟨0, hn⟩)
    obtain ⟨_, f₁, -⟩ := exists_of_dye_le (under f ⟨0, hn⟩)
    obtain rfl : u = v := congrArg Prod.fst (Option.some.inj (e₁.symm.trans f₁))
    exact ⟨rfl, val_injective (f.symm.trans e)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨(u, T), e⟩)

lemma batch_dye (hn : 0 < n) (h : (∑ l, dye (p l)) u ≤ full) :
    (∑ l, dye (p l)) u = dye (batch p) u := by
  let R : Arms := ⟨_, Multiset.nodup_of_le h univ.nodup⟩
  have e : (∑ l, dye (p l)) u = R.val := rfl
  have z := child_le p u ⟨0, hn⟩
  obtain ⟨T, eq, hne⟩ := exists_of_dye_le (z.trans h)
  rw [e, eq, dye_good _ hne] at z
  rw [(batch_eq hn).mpr e, dye_good _ (hne.mono (val_le_iff.mp z))]

section
variable {X : Type*} [AddCommGroup X]

/-- Assign all specified components and send the remainder to `none`. -/
def parcel (x : X) (f : Tint → X) : Bucket → X
  | none => x - ∑ t, f t
  | some t => f t

lemma sum_parcel (x : X) (f : Tint → X) : ∑ z, parcel x f z = x := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

end

lemma batch_iff (hn : 0 < n) :
    batch p = some (u, T) ↔
      ∃ r : Fin n → Arms, (∀ l, p l = some (u, r l)) ∧
        (∑ l, (r l).val = T.val) ∧ ∀ l, (r l).Nonempty := by
  rw [batch_eq hn]
  constructor
  · intro e
    choose r eq ne using fun l => exists_of_dye_le (under e l)
    refine ⟨r, eq, ?_, ne⟩
    rw [← e, Finset.sum_apply]
    exact sum_congr rfl fun l _ => by rw [eq, dye_good _ (ne l)]
  · rintro ⟨r, eq, e, ne⟩
    rw [← e, Finset.sum_apply]
    exact sum_congr rfl fun l _ => by rw [eq, dye_good _ (ne l)]

/-! ## Splitting Taylor coefficients -/

variable {I J K : Type*} [Fintype I] [CommSemiring K]

/-- Taylor coefficients, degrees two and higher, split by output. -/
def cargo (d : ℕ) (a : ∀ n : ℕ, (Fin n → I) → J → K)
    (g : Bucket → I → K) (z : Bucket) (j : J) : K :=
  ∑ n ∈ Icc 2 d, ∑ p : Fin n → Bucket with batch p = z,
    ∑ i, a n i j * ∏ l, g (p l) (i l)

/-- Precisely the square-free buckets reproduce the mixed Taylor formula. -/
lemma cargo_some {d : ℕ} (hd : 4 ≤ d) (a : Cc.Table I J K) (g : Bucket → I → K) :
    cargo d a g (some (u, T)) =
      Cc.mix a (fun R => g (some (u, R))) T (fun _ _ => 1) := by
  have rule {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Bucket) :
      batch p = some (u, T) ↔
        ∃ r ∈ Cc.parts T n, p = fun l => some (u, r l) := by
    rw [batch_iff (by omega)]
    exact ⟨fun ⟨r, e, f, g⟩ => ⟨r, Cc.mem_parts.mpr ⟨f, g⟩, funext e⟩,
      fun ⟨r, h, e⟩ => ⟨r, congrFun e, (Cc.mem_parts.mp h).1, (Cc.mem_parts.mp h).2⟩⟩
  funext j
  unfold cargo Cc.mix
  simp only [one_mul]
  have card := T.card_le_univ
  rw [Fintype.card_fin] at card
  rw [← sum_subset (Icc_subset_Icc le_rfl (card.trans hd))]
  · refine sum_congr rfl fun n hn => Eq.symm <| sum_bij
      (fun r _ l => some (u, r l)) (fun r hr => mem_filter.mpr ⟨mem_univ _,
        (rule (mem_Icc.mp hn).1 _).mpr ⟨r, hr, rfl⟩⟩) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ e => funext fun l =>
        congrArg Prod.snd (Option.some.inj (congrFun e l))

    · intro p hp
      obtain ⟨r, hr, rfl⟩ := (rule (mem_Icc.mp hn).1 p).mp (mem_filter.mp hp).2
      exact ⟨r, hr, rfl⟩
  · intro n hn h
    refine sum_eq_zero fun p hp => ?_
    have nlo := (mem_Icc.mp hn).1
    obtain ⟨_, hr, _⟩ := (rule nlo p).mp (mem_filter.mp hp).2
    exact (h (mem_Icc.mpr ⟨nlo, (Cc.mem_parts.mp hr).card_le⟩)).elim

/-! ## The inexpensive scalar test used alongside tracking

Through the bottom of a diagram one can sometimes pay much less than the
natural amount. This freedom is tamed by an invariant even without using
the characteristic geometry. At low frequencies nonlinear terms pay
*strictly* more than natural; and at intermediate frequencies they pay
at least twice the cheapest pin voltage. Below either threshold the only
possibility is to be at the top frequency.
-/

def Bargain (src : Prop) (r w : ℝ) : Prop :=
  w < 488 → w ≤ r → (src ∨ w < r) → 244 ≤ w ∧ r = 1000

namespace Bargain
open scoped RealArith

variable {p q : Prop} {r t t' w v : ℝ}

lemma mono (h : Bargain p r w) (gap : w ≤ v) : Bargain p r v := by
  intro cheap near src
  obtain ⟨floor, eq⟩ := h (gap.trans_lt cheap) (gap.trans near) (src.imp_right gap.trans_lt)
  exact ⟨floor.trans gap, eq⟩

lemma slack (h : Bargain p r w) (gap : w < v) : Bargain q r v := by
  intro cheap near _
  obtain ⟨floor, eq⟩ := h (gap.trans cheap) (gap.le.trans near) (.inr (gap.trans_le near))
  exact ⟨floor.trans gap.le, eq⟩

lemma weaken (h : Bargain p r w) : Bargain False r w :=
  fun cheap near src => h cheap near (src.imp_left False.elim)

lemma natural (h : r ≤ w) : Bargain False r w :=
  fun _ _ src => ((src.resolve_left not_false).not_ge h).elim

lemma pin (hi : r = 1000) (pay : 244 ≤ w) : Bargain p r w :=
  fun _ _ _ => ⟨pay, hi⟩

lemma combine (hw : 0 < w) (hv : 0 < v) (rule : r = t ∨ r = t' ∨ (r ≤ t ∧ r ≤ t'))
    (f : r ≤ t → Bargain p t w) (g : r ≤ t' → Bargain q t' v) :
    Bargain True r (w + v) := by
  have a : w < w + v := lt_add_of_pos_right _ hv
  have b : v < w + v := lt_add_of_pos_left _ hw
  rcases rule with rfl | rfl | ⟨h, h'⟩
  · exact (f le_rfl).slack a
  · exact (g le_rfl).slack b
  · intro cheap near _
    have aw := a.trans_le (near.trans h)
    have bv := b.trans_le (near.trans h')
    have fw := (f h (a.trans cheap) aw.le (.inr aw)).1
    have gv := (g h' (b.trans cheap) bv.le (.inr bv)).1
    exact False.elim (by rarith [fw, gv, cheap])

end Bargain

end Event
end

section
namespace Hard

open scoped Topology _root_.ContDiff FastInstances
open Finset Classical _root_.Filter WJ Cc

/-! ## Jets, extended linearly off the chamber

Here is a minor convenience that will give the quartic exact multilinearity
on all arguments, not just for smooth inputs. All applications inside the
chamber use jets at smooth points!
-/

variable {I : Type*} [Fintype I]

local notation "E" => (I → ℂ)
local notation "Fld" => (V 4 → E)

theorem lift_point (x : V 4) (i : Fin 4) :
    ∃ g : Fld →ₗ[ℂ] E,
      (∀ f, g (star f) = star (g f)) ∧
      ∀ f, DifferentiableAt ℝ f x → g f = pd i f x := by
  let d : Submodule ℂ Fld :=
    { carrier := {f | DifferentiableAt ℝ f x}
      zero_mem' := differentiableAt_const _
      add_mem' := DifferentiableAt.add
      smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c }
  let h : d →ₗ[ℂ] E := {
    toFun f := pd i f.val x
    map_add' f g := by
      change pd i (f.val + g.val) x = _
      rw [pd, fderiv_add f.property g.property]
      rfl
    map_smul' c f := by
      change pd i (c • f.val) x = _
      rw [pd, fderiv_const_smul f.property]
      rfl }
  obtain ⟨r, hr⟩ := h.exists_extend
  have eq (f : Fld) (hf : DifferentiableAt ℝ f x) : r f = pd i f x :=
    DFunLike.congr_fun hr ⟨f, hf⟩
  let s : Fld →ₗ[ℂ] E := {
    toFun f := star (r (star f))
    map_add' f g := by rw [star_add, map_add, star_add]
    map_smul' c f := by rw [star_smul, map_smul, star_smul, star_star]; rfl }
  refine ⟨(2⁻¹ : ℝ) • (r + s), fun f => ?_, fun f hf => ?_⟩
  · change (2⁻¹ : ℝ) • (r (star f) + star (r (star (star f)))) =
      star ((2⁻¹ : ℝ) • (r f + star (r (star f))))
    rw [star_star, star_smul, star_trivial (2⁻¹ : ℝ), star_add, star_star, add_comm]
  · let l := starL' ℝ (A := E)
    have hcf := l.hasFDerivAt.comp x hf.hasFDerivAt
    have e : pd i (star f) x = star (pd i f x) :=
      DFunLike.congr_fun hcf.fderiv _
    change (2⁻¹ : ℝ) • (r f + star (r (star f))) = _
    rw [eq f hf, eq (star f) hcf.differentiableAt, e, star_star, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

def diff (i : Fin 4) : Fld →ₗ[ℂ] Fld :=
  LinearMap.pi fun x => (lift_point x i).choose

lemma diff_star (i) (f : Fld) : diff i (star f) = star (diff i f) :=
  funext fun x => (lift_point x i).choose_spec.1 f

lemma diff_eq {f : Fld} {x} (hf : DifferentiableAt ℝ f x) (i) :
    diff i f x = pd i f x :=
  (lift_point x i).choose_spec.2 _ hf

def diffJet (x : V 4) : Fld →ₗ[ℂ] (JetIx I → ℂ) :=
  LinearMap.pi fun ⟨k, a⟩ =>
    LinearMap.proj a ∘ₗ LinearMap.proj x ∘ₗ
      match k with
      | .val => .id
      | .d i => diff i
      | .dd i j => diff i ∘ₗ diff j

lemma diffJet_star (x) (f : Fld) :
    diffJet x (star f) = star (diffJet x f) := by
  funext ⟨k, a⟩
  cases k with
  | val => rfl
  | d i => exact congrFun (congrFun (diff_star i f) x) a
  | dd i j =>
    change diff i (diff j (star f)) x a = _
    rw [diff_star, diff_star]; rfl

lemma diffJet_eq {f : Fld} {x} (hf : ContDiffAt ℝ 2 f x) :
    diffJet x f = coords (j2 f x) := by
  funext ⟨k, a⟩
  cases k with
  | val => rfl
  | d i => exact congrFun (diff_eq (hf.differentiableAt (by decide)) i) a
  | dd i j =>
    have e : diff j f =ᶠ[𝓝 x] pd j f :=
      (hf.eventually (by decide)).mono fun _ h => diff_eq (h.differentiableAt (by decide)) j
    have hj : ContDiffAt ℝ 1 (diff j f) x :=
      (hf.pd j (by decide)).congr_of_eventuallyEq e
    change diff i (diff j f) x a = pd i (pd j f) x a
    rw [diff_eq (hj.differentiableAt (by decide))]
    exact congrFun (congrFun (grad_congr e) i) a

/-! ## Actual quartic source formula -/

/-- Coefficients in `Cc.Table` order; real. -/
abbrev Rows (J : Type*) := Table (JetIx J) J (V 4 → ℝ)

/-- Coefficients at a point (complexified). -/
def Rows.atC (a : Rows I) (x : V 4) : Table (JetIx I) I ℂ :=
  fun n i j => a n i j x

/-- The two ingredients: local Taylor table at the smooth background,
and local elliptic continuation. -/
structure Recipe (J : Type*) where
  row : Rows J
  ell : (V 4 → J → ℂ) →ₗ[ℂ] (V 4 → J → ℂ)

open Event (Arms)

variable (r : Recipe I) (f : Fin 4 → V 4 → I → ℂ) {T : Arms}

/-- Nonlinear part of a slot coefficient, with jets. -/
def stir (a : Rows I) (v : Arms → Fld) (T : Arms) : Fld :=
  fun x => mix (a.atC x) (fun A => diffJet x (v A)) T 1

def Recipe.vm : Arms → Fld :=
  slotRoll f (fun v A => r.ell (stir r.row v A))

def Recipe.sn (T : Arms) : Fld :=
  stir r.row (r.vm f) T

/-- The quartic source. -/
def Recipe.root : Fld := r.sn f univ

lemma stir_dep (a : Rows I) {v w : Arms → Fld}
    (h : ∀ A, A.Nonempty → A ⊂ T → v A = w A) :
    stir a v T = stir a w T :=
  funext fun _ => mix_congr_input fun A ha hs => congrArg _ (h A ha hs)

lemma stir_star (a : Rows I) (v : Arms → Fld) (T : Arms) :
    stir a (star v) T = star (stir a v T) := by
  funext x j
  change mix (a.atC x) (fun A => diffJet x (star (v A))) T 1 j =
    starRingEnd ℂ (mix (a.atC x) (fun A => diffJet x (v A)) T 1 j)
  rw [map_mix]
  simp only [Rows.atC, diffJet_star, Pi.one_apply,
    map_one, Complex.conj_ofReal]
  rfl

lemma stir_blend (a : Rows I) {m : Blend (Fin 4) ℂ} {g h k : Arms → Fld}
    (H : ∀ A, A.Nonempty → A ⊂ T → m.Rel A (g A) (h A) (k A)) :
    m.Rel T (stir a g T) (stir a h T) (stir a k T) :=
  Blend.rel_pi fun _ => Blend.Rel.mix _ _ fun A ha hs => (H A ha hs).linear _

namespace Recipe

lemma vm_singleton (i : Fin 4) : r.vm f {i} = f i :=
  slotRoll_singleton ..

lemma vm_step (ht : 2 ≤ T.card) : r.vm f T = r.ell (r.sn f T) :=
  slotRoll_step f _ ht fun _ _ H => congrArg _ (stir_dep _ H)

lemma sn_small (ht : T.card < 2) : r.sn f T = 0 := by
  funext x j
  unfold sn stir mix
  rw [Icc_eq_empty ht.not_ge, sum_empty]
  rfl

def Real : Prop :=
  ∀ g, r.ell (star g) = star (r.ell g)

lemma vm_star (hr : r.Real) (ht : T.Nonempty) :
    r.vm (star f) T = star (r.vm f T) := by
  induction T, ht using slotInduction with
  | leaf => rw [vm_singleton, vm_singleton]; rfl
  | step _ ht ih =>
    rw [r.vm_step _ ht, r.vm_step _ ht, ← hr, sn, sn, ← stir_star]
    exact congrArg _ (stir_dep _ ih)

lemma root_star (hr : r.Real) : r.root (star f) = star (r.root f) := by
  unfold root sn
  rw [← stir_star]
  exact stir_dep _ fun _ ha _ => vm_star _ _ hr ha

lemma vm_multi (ht : T.Nonempty) : SlotLinear ℂ T (fun g => r.vm g T) := by
  rintro m g h k H
  dsimp only
  induction T, ht using slotInduction with
  | leaf => rw [vm_singleton, vm_singleton, vm_singleton]; exact H _
  | step _ ht ih =>
    rw [r.vm_step _ ht, r.vm_step _ ht, r.vm_step _ ht]
    exact (stir_blend _ ih).linear _

lemma root_multi : SlotLinear ℂ univ r.root :=
  fun m g h k H => stir_blend _ fun _ ha _ => vm_multi _ ha m g h k H

end Recipe

/-! ## Static coloring identity -/

open Event

def sprout {X : Type*} [AddCommMonoid X] (leaf : Fin 4 → X) (A : Arms) : X :=
  ∑ i, if A = {i} then leaf i else 0

variable {X : Type*} [AddCommMonoid X]

lemma sprout_one (leaf : Fin 4 → X) (i) : sprout leaf {i} = leaf i := by
  simp [sprout]

lemma sprout_other (leaf : Fin 4 → X) (ht : T.card ≠ 1) : sprout leaf T = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (fun e => ht (by rw [e, card_singleton]))

lemma sum_sprout (leaf : Fin 4 → X) : ∑ T, sprout leaf T = ∑ i, leaf i := by
  unfold sprout
  rw [sum_comm]
  simp

lemma Recipe.vm_eq : r.vm f T = sprout f T + r.ell (r.sn f T) := by
  by_cases h : 2 ≤ T.card
  · rw [sprout_other _ (by omega), zero_add, vm_step _ _ h]
  rw [sn_small _ _ (by omega), map_zero, add_zero]
  by_cases h' : T.card = 1
  · obtain ⟨_, rfl⟩ := card_eq_one.mp h'
    rw [vm_singleton, sprout_one]
  rw [sprout_other _ h', card_eq_zero.mp (by omega : T.card = 0), vm, slotRoll_empty]

/-- Data for an instance of the coloring identity. -/
structure Palette (J : Type*) where
  recipe : Recipe J
  leaf : Fin 4 → V 4 → J → ℂ
  pin : V 4 → J → ℂ
  /-- Solution minus smooth background. -/
  field : V 4 → J → ℂ
  /-- Dangerous contribution of this field to the source (degree ≥ 2). -/
  source : V 4 → J → ℂ

namespace Palette

variable (p : Palette I)

def branch : Bool → Fin 4 → Fld
  | true => p.leaf
  | false => star p.leaf

def pins : Bucket → Fld :=
  parcel p.pin fun t => sprout (p.branch t.1) t.2

def fields : Bucket → Fld :=
  parcel p.field fun t => p.recipe.vm (p.branch t.1) t.2

def sources : Bucket → Fld :=
  parcel p.source fun t => p.recipe.sn (p.branch t.1) t.2

omit [Fintype I] in
lemma pins_none : p.pins none = p.pin - ∑ i, (p.leaf i + star (p.leaf i)) := by
  unfold pins
  rw [parcel, Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only
  rw [sum_sprout, sum_sprout, sum_add_distrib]
  rfl

lemma sum_fields : ∑ z, p.fields z = p.field := sum_parcel ..
lemma sum_sources : ∑ z, p.sources z = p.source := sum_parcel ..

lemma fields_some (t : Tint) :
    p.fields (some t) = p.pins (some t) + p.recipe.ell (p.sources (some t)) :=
  Recipe.vm_eq ..

def base (g : Fld →ₗ[ℂ] Fld) : Fld := p.field - p.pin - g p.source

lemma fields_none (g : Fld →ₗ[ℂ] Fld) :
    p.fields none = p.base g + p.pins none + g (p.sources none) +
      ∑ t : Tint, (g - p.recipe.ell) (p.sources (some t)) := by
  have pin : ∑ z, p.pins z = p.pin := sum_parcel ..
  rw [base, ← p.sum_fields, ← pin, ← p.sum_sources]
  simp only [Fintype.sum_option, fields_some, LinearMap.sub_apply, sum_add_distrib,
    sum_sub_distrib, map_add, map_sum]
  abel

def omitted : Finset Bucket :=
  {z | ∀ u : Bool, z ≠ some (u, univ)}

lemma sources_omit (hr : p.recipe.Real) :
    p.source - (p.recipe.root p.leaf + star (p.recipe.root p.leaf)) =
      ∑ z ∈ omitted, p.sources z := by
  rw [← Recipe.root_star _ _ hr]
  change p.source - (p.sources (some (true, univ)) + p.sources (some (false, univ))) = _
  have e : omittedᶜ = {some (true, univ), some (false, univ)} := by
    ext; simp [omitted, ← not_or, or_comm]
  rw [← sum_pair (by simp), ← e, ← sum_sources, ← sum_add_sum_compl omitted, add_sub_cancel_right]

end Palette

/-- A single monomial. -/
def atom {n : ℕ} (a : Rows I) (i : Fin n → JetIx I) (v : Fin n → Fld) : Fld :=
  fun x j => (a n i j x : ℂ) * ∏ l, diffJet x (v l) (i l)

lemma stir_expand (a : Rows I) (v : Arms → Fld) (T : Arms) :
    stir a v T =
      ∑ n ∈ Icc 2 T.card, ∑ p ∈ parts T n, ∑ i, atom a i fun l => v (p l) := by
  funext x j
  simp only [stir, mix, Pi.one_apply, one_mul, Finset.sum_apply]
  rfl

/-- Diagonal Taylor evaluation. -/
def diagonal (L : Finset ℕ) (a : Rows I) (v : Fld) : Fld :=
  ∑ n ∈ L, ∑ i : Fin n → _, atom a i fun _ => v

namespace Palette

variable (p : Palette I) (d : ℕ)

/-- Contributions from visiting slots; bucket convolution. -/
def freight (z : Bucket) : Fld :=
  ∑ n ∈ Icc 2 d, ∑ b : Fin n → Bucket with batch b = z, ∑ i,
    atom p.recipe.row i fun l => p.fields (b l)

private lemma freight_eval (z : Bucket) (x : V 4) :
    p.freight d z x = cargo d (p.recipe.row.atC x) (fun y => diffJet x (p.fields y)) z := by
  funext j
  simp only [freight, Finset.sum_apply]
  rfl

lemma diagonal_expand (L : Finset ℕ) (a : Rows I) :
    diagonal L a p.field =
      ∑ n ∈ L, ∑ b : Fin n → Bucket, ∑ i, atom a i fun l => p.fields (b l) := by
  rw [← sum_fields, diagonal]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  funext x j
  simp only [atom, map_sum, Finset.sum_apply, Fintype.prod_sum, mul_sum]

lemma sum_freight :
    ∑ z, p.freight d z = diagonal (Icc 2 d) p.recipe.row p.field := by
  unfold freight
  rw [sum_comm, diagonal_expand]
  exact sum_congr rfl fun _ _ => sum_fiberwise ..

variable {d : ℕ}

lemma sources_some (hd : 4 ≤ d) (t : Tint) :
    p.sources (some t) = p.freight d (some t) := by
  rcases t with ⟨u, T⟩
  funext x
  rw [freight_eval, cargo_some hd]
  rfl

def tail (d : ℕ) : Fld :=
  p.source - diagonal (Icc 2 d) p.recipe.row p.field

lemma sources_none (hd : 4 ≤ d) :
    p.sources none = p.tail d + p.freight d none := by
  rw [tail, ← sum_freight, ← sum_sources]
  simp only [Fintype.sum_option, sources_some p hd, add_sub_add_right_eq_sub, sub_add_cancel]

end Palette
end Hard
end

namespace Hard
open scoped _root_.ContDiff FastInstances
open Finset Classical WJ Cc

/-! ## Taylor estimates to accompany the coloring -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f : E → F} {a x : E} {C : ℝ}

/-- Normalized summand. -/
def coef (f : E → F) (a x : E) (n : ℕ) : F :=
  (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f a (fun _ => x)

lemma coef_remainder
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) f (a + t • x))
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (a + t • x)‖ ≤ C) :
    ‖f (a + x) - ∑ k ∈ range (n + 1), coef f a x k‖ ≤
      C * ‖x‖ ^ (n + 1) / (n + 1).factorial := by
  let l : (Unit → ℝ) →L[ℝ] E := (ContinuousLinearMap.proj ()).smulRight x
  have lx : l 1 = x := one_smul ℝ x
  have ln : ‖l‖ ≤ ‖x‖ := l.opNorm_le_bound (norm_nonneg _) fun y => by
    change ‖y () • x‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (norm_nonneg _)
  let g := fun y => f (a + y)
  let h := fun z => g (l z)
  have hg (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (n + 1 : ℕ) g (l (t • 1)) := by
    rw [map_smul, lx]
    exact (hf t ht).comp _ (contDiffAt_const.add contDiffAt_id)
  have hh (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (n + 1 : ℕ) h (t • 1) :=
    (hg t ht).comp _ l.contDiff.contDiffAt
  have e1 : f (a + x) = h 1 := by simp only [h, g, lx]
  have e2 : Taylor.cut n h 1 = ∑ k ∈ range (n + 1), coef f a x k := by
    rw [Taylor.cut_sum]
    refine sum_congr rfl fun k hk => ?_
    have kle := Nat.cast_le (α := ℕ∞ω) |>.mpr (mem_range.mp hk).le
    have hg0 := (hg 0 ⟨le_rfl, zero_le_one⟩).of_le kle
    have hh0 := (hh 0 ⟨le_rfl, zero_le_one⟩).of_le kle
    rw [zero_smul] at hg0 hh0
    rw [Taylor.piece_diagonal hh0]
    unfold h
    rw [iteratedFDeriv_comp_clm l hg0,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, lx, map_zero]
    unfold g
    rw [iteratedFDeriv_comp_add_left, add_zero]
    rfl
  rw [e1, ← e2]
  refine (Taylor.norm_sub_cut_le (C := C * ‖x‖ ^ (n + 1)) hh ?_).trans_eq
    (by rw [norm_one, one_pow, mul_one])
  intro t ht
  unfold h
  rw [iteratedFDeriv_comp_clm l (hg t ht), map_smul, lx]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact mul_le_mul (hu t ht) (pow_le_pow_left₀ (norm_nonneg _) ln _)
    (by positivity) ((norm_nonneg _).trans (hu t ht))

lemma coef_zero : coef f a x 0 = f a := by simp [coef]

lemma coef_one : coef f a x 1 = fderiv ℝ f a x := by simp [coef]

end

section

variable {P I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]

local notation "R" => (I → ℝ)
local notation "Y" => P × Jet2 R
local notation "F" => (V 4 → I → ℂ)

lemma diagonal_sub (s : Finset ℕ) (a b : Rows I) (f : F) :
    diagonal s (b - a) f = diagonal s b f - diagonal s a f := by
  funext x i
  simp only [diagonal, atom, Finset.sum_apply, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
    sum_sub_distrib]

variable (Q : Form P I) (y : P × Jet2 (I → ℝ)) (j : Jet2 (I → ℝ))

/-- Agreement of rows at one point through a finite order. -/
def Rows.Model (a : Rows I) (x : V 4) (d : ℕ) : Prop :=
  ∀ n ≤ d, ∀ i k, a n i k x = Cc.taylor Q y n i k

variable {Q y j} {a : Rows I} {x : V 4} {v : V 4 → I → ℂ} {d : ℕ}

def complexify : R →L[ℝ] (I → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

omit [Fintype I] in
lemma complexify_apply (z : R) (k) : complexify z k = z k := rfl

lemma norm_complexify (z : R) : ‖complexify z‖ = ‖z‖ := by
  apply le_antisymm <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  · rw [complexify_apply, Complex.norm_real]; exact norm_le_pi_norm z _
  · rw [← Complex.norm_real, ← complexify_apply]; exact norm_le_pi_norm (complexify z) _

lemma Rows.Model.expand (ha : a.Model Q y x d) (b : ℕ)
    (hv : ∀ l, diffJet x v l = coords j l) :
    diagonal (Icc b d) a v x =
      -complexify (∑ n ∈ Icc b d, coef Q.resid y (0, j) n) := by
  rw [← map_neg, ← sum_neg_distrib, map_sum]
  unfold diagonal
  rw [Finset.sum_apply]
  refine sum_congr rfl fun n hn => ?_
  unfold coef
  rw [← neg_smul, ← taylor_eval, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  funext k
  rw [complexify_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [atom, ha n (mem_Icc.mp hn).2, hv, Complex.ofReal_mul, Complex.ofReal_prod]

lemma tail_identity {b : Rows I} {y' : Y} (ha : a.Model Q y x d) (hb : b.Model Q y' x d)
    (hq : Q.smoothAt (y.1, y.2.1.1))
    (hd : 1 ≤ d)
    (hv : ∀ l, diffJet x v l = coords j l) :
    complexify ((Q.lin y).resid j - Q.resid (y' + (0, j)) + Q.resid y') -
      diagonal (Icc 2 d) a v x - diagonal (Icc 1 d) (b - a) v x =
      -complexify (Q.resid (y' + (0, j)) - ∑ n ∈ range (d + 1), coef Q.resid y' (0, j) n) := by
  have e₁ (f : ℕ → R) : ∑ n ∈ range (d + 1), f n = f 0 + ∑ n ∈ Icc 1 d, f n := by
    rw [show range (d + 1) = insert 0 (Icc 1 d) by
      ext; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp)]
  have e₂ (f : ℕ → R) : ∑ n ∈ Icc 1 d, f n = f 1 + ∑ n ∈ Icc 2 d, f n := by
    rw [show Icc 1 d = insert 1 (Icc 2 d) by
      ext; simp only [mem_insert, mem_Icc]; omega, sum_insert (by simp)]
  rw [hq.lin_resid, diagonal_sub, Pi.sub_apply, ha.expand _ hv, hb.expand _ hv, ha.expand _ hv,
      e₁, coef_zero, e₂ (coef Q.resid y _), coef_one]
  simp only [map_sub, map_add]
  abel

open _root_.Filter in
lemma diffJet_complexify {f : V 4 → R} (hf : ContDiffAt ℝ 2 f x) (l) :
    diffJet x (fun y => complexify (f y)) l = coords (j2 f x) l := by
  have hf' := (complexify (I := I)).contDiff.comp_contDiffAt x hf
  rw [diffJet_eq (f := fun y => complexify (f y)) hf']
  rcases l with ⟨k, i⟩
  cases k with
  | val => rfl
  | d t => exact congrFun (pd_clm_comp complexify (hf.differentiableAt (by decide))) i
  | dd s t =>
    have e : pd t (fun y => complexify (f y)) =ᶠ[nhds x]
        (fun y => complexify (pd t f y)) :=
      (hf.eventually (by decide)).mono fun _ hy =>
        pd_clm_comp _ (hy.differentiableAt (by decide))
    have ht : ContDiffAt ℝ 1 (pd t f) x := hf.pd t (by decide)
    exact congrFun ((congrFun (grad_congr e) s).trans
      (pd_clm_comp _ (ht.differentiableAt (by decide)))) i

lemma j2_add {f g : V 4 → R} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f + g) x = j2 f x + j2 g x := by
  apply (coordsEquiv ℝ).injective
  rw [map_add]
  funext l
  change coords (j2 (f + g) x) l = coords (j2 f x) l + coords (j2 g x) l
  rw [← Complex.ofReal_inj, Complex.ofReal_add, ← diffJet_complexify (f := f + g) (hf.add hg),
      ← diffJet_complexify hf, ← diffJet_complexify hg,
      ← Pi.add_apply, ← map_add]
  exact congrArg (fun h => diffJet x h l) (funext fun _ => map_add _ _ _)

lemma tail_bound {b : Rows I} {y' : Y} (ha : a.Model Q y x d) (hb : b.Model Q y' x d)
    (hq : Q.smoothAt (y.1, y.2.1.1)) {C : ℝ}
    (reg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (d + 1 : ℕ) Q.resid (y' + t • (0, j)))
    (ub : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (d + 1) Q.resid (y' + t • (0, j))‖ ≤ C)
    (hd : 1 ≤ d)
    (hv : ∀ l, diffJet x v l = coords j l) :
    ‖complexify ((Q.lin y).resid j - Q.resid (y' + (0, j)) + Q.resid y') -
      diagonal (Icc 2 d) a v x - diagonal (Icc 1 d) (b - a) v x‖ ≤
      C * ‖j‖ ^ (d + 1) / (d + 1).factorial := by
  rw [tail_identity ha hb hq hd hv, norm_neg, norm_complexify]
  simpa only [Prod.norm_def ((0 : P), j), norm_zero, max_eq_right (norm_nonneg j)] using
    coef_remainder reg ub

end
end Hard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
