module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Section
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Action
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Row

/-!
# Slices in a model

A slice on some slots means a direct-summand decomposition along those
slots. Tools for the subspace calculus, including a comparison criterion
allowing tests by slices (even overlapping).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Glass

open OAI.NumberTheory.HeckeWeil.G Wire

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W] {d : Band}
variable (m : Glass W A d)
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ]

abbrev Space (ι : Type) := Submodule ℚ (ι → m.V)

structure Slice (e : ι → κ) (x : m.Space ι) (y : m.Space κ) : Prop where
  inj : Function.Injective e
  up : x.map (m.play (fwd A e)) ≤ y
  down : y.map (m.play (back A e)) ≤ x

namespace Slice

variable {m} {e : ι → κ} {x : m.Space ι} {y : m.Space κ}
  (h : m.Slice e x y) [Fintype τ] [Fintype υ]
include h

lemma extend {u} (hu : u ∈ x) : m.play (fwd A e) u ∈ y :=
  h.up ⟨_, hu, rfl⟩

lemma restrict {v} (hv : v ∈ y) : (fun i => v (e i)) ∈ x := by
  rw [← show m.play (back A e) v = _ from funext (m.play_back e v)]
  exact h.down ⟨_, hv, rfl⟩

lemma trans {f : κ → τ} {z} (k : m.Slice f y z) : m.Slice (fun i => f (e i)) x z where
  inj := k.inj.comp h.inj
  up := by
    rw [← fwd_comp e f, m.play_mul, Submodule.map_comp]
    exact (Submodule.map_mono h.up).trans k.up
  down := by
    rw [← back_comp e f, m.play_mul, Submodule.map_comp]
    exact (Submodule.map_mono k.down).trans h.down

lemma down_eq : y.map (m.play (back A e)) = x := by
  classical
  refine le_antisymm h.down ?_
  have k := Submodule.map_mono (f := m.play (back A e)) h.up
  rwa [← Submodule.map_comp, ← m.play_mul, back_fwd e h.inj, m.play_one, Submodule.map_id] at k

lemma eq_of {x'} (k : m.Slice e x' y) : x = x' := h.down_eq.symm.trans k.down_eq

lemma sup {x' y'} (k : m.Slice e x' y') : m.Slice e (x ⊔ x') (y ⊔ y') where
  inj := h.inj
  up := by rw [Submodule.map_sup]; exact sup_le_sup h.up k.up
  down := by rw [Submodule.map_sup]; exact sup_le_sup h.down k.down

lemma inf {x' y'} (k : m.Slice e x' y') : m.Slice e (x ⊓ x') (y ⊓ y') where
  inj := h.inj
  up := le_inf ((Submodule.map_mono inf_le_left).trans h.up)
    ((Submodule.map_mono inf_le_right).trans k.up)
  down := le_inf ((Submodule.map_mono inf_le_left).trans h.down)
    ((Submodule.map_mono inf_le_right).trans k.down)

lemma map {f : τ → υ} (hf : Function.Injective f)
    {a : Wire A ι τ} {b : Wire A κ υ} (s : Section e f a b) :
    m.Slice f (x.map (m.play a)) (y.map (m.play b)) where
  inj := hf
  up := by
    rw [← Submodule.map_comp, ← m.play_mul, ← s.col, m.play_mul, Submodule.map_comp]
    exact Submodule.map_mono h.up
  down := by
    rw [← Submodule.map_comp, ← m.play_mul, s.row, m.play_mul, Submodule.map_comp]
    exact Submodule.map_mono h.down

end Slice

lemma slice_bot (e : ι → κ) (he : Function.Injective e) : m.Slice e ⊥ ⊥ :=
  ⟨he, by simp, by simp⟩

lemma slice_top (e : ι → κ) (he : Function.Injective e) : m.Slice e ⊤ ⊤ :=
  ⟨he, le_top, le_top⟩

lemma slice_basic (e : ι → κ) (he : Function.Injective e) (x : m.Space ι) :
    m.Slice e x (x.map (m.play (fwd A e))) := by
  classical
  refine ⟨he, le_rfl, ?_⟩
  rw [← Submodule.map_comp, ← m.play_mul, back_fwd _ he, m.play_one, Submodule.map_id]

lemma slice_refl (x : m.Space ι) : m.Slice id x x := by
  classical
  simpa [fwd_id, m.play_one] using m.slice_basic id Function.injective_id x

lemma slice_empty [IsEmpty ι] (e : ι → κ) (x y) : m.Slice e x y where
  inj := Function.injective_of_subsingleton e
  up := by
    rintro _ ⟨u,_,rfl⟩
    rw [Subsingleton.elim u 0, map_zero]
    exact y.zero_mem
  down := by
    intro u _
    rw [Subsingleton.elim u 0]
    exact x.zero_mem

lemma slice_pack {P : Type*} {I : P → Type} [∀ p, Fintype (I p)]
    {e : ∀ p, I p → κ} (he : Divides e)
    (x : ∀ p, m.Space (I p)) (p) :
    m.Slice (e p) (x p) (he.live.sup fun q => (x q).map (m.play (fwd A (e q)))) := by
  cases isEmpty_or_nonempty (I p)
  · apply m.slice_empty
  refine ⟨he.inj p, Finset.le_sup (f := fun q => (x q).map (m.play (fwd A (e q))))
    ((he.mem_live p).mpr ‹_›), ?_⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Finset.sup_le fun q _ => ?_
  rw [← Submodule.map_le_iff_le_comap]
  by_cases h : p = q
  · subst q
    exact (m.slice_basic _ (he.inj p) (x p)).down
  · rw [← Submodule.map_comp, ← m.play_mul,
      back_fwd_disjoint _ _ (fun _ _ w => h (he.eq w)), map_zero]
    simp

lemma test {y z : m.Space κ}
    (h : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : m.Space ι),
      k ∈ Set.range e ∧ m.Slice e x y ∧ m.Slice e x' z ∧ x ≤ x') :
    y ≤ z := by
  classical
  suffices ∀ (s : Finset κ) (v : κ → m.V), v ∈ y → (∀ i, i ∉ s → v i = 0) → v ∈ z from
    fun _ hv => this Finset.univ _ hv (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hs
    rw [show v = 0 from funext fun i => hs i (by simp)]
    exact z.zero_mem
  | @insert k s _ ih =>
    intro v hv hs
    obtain ⟨ι, _, e, x, _, hk, a, b, le⟩ := h k
    let w := m.play (fwd A e) (fun i => v (e i))
    have hw : w ∈ y := a.extend (a.restrict hv)
    have hw' : w ∈ z := b.extend (le (a.restrict hv))
    rw [← sub_add_cancel v w]
    refine z.add_mem (ih _ (y.sub_mem hv hw) ?_) hw'
    intro j hj
    rw [Pi.sub_apply, sub_eq_zero]
    by_cases t : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := t
      exact (m.play_fwd e a.inj (fun i => v (e i)) i).symm
    · rw [hs j (by simp [show j ≠ k by rintro rfl; exact t hk, hj])]
      exact (m.play_fwd_off e _ _ t).symm

lemma slice_cancel [Fintype τ] {e : ι → κ} {f : κ → τ} {x y z}
    (k : m.Slice f y z) :
    m.Slice (fun i => f (e i)) x z ↔ m.Slice e x y := by
  classical
  refine ⟨fun h => ⟨fun _ _ hij => h.inj (congrArg f hij), ?_, ?_⟩, fun h => h.trans k⟩
  · have t := (Submodule.map_mono h.up).trans k.down
    rwa [← Submodule.map_comp, ← m.play_mul, ← fwd_comp e f,
      ← Matrix.mul_assoc, back_fwd _ k.inj, Matrix.one_mul] at t
  · rw [← k.down_eq, ← Submodule.map_comp, ← m.play_mul, back_comp]
    exact h.down

lemma slice_sandwich {e : ι → κ} {x y z w}
    (h : m.Slice e x y) (k : m.Slice e x z) (a : y ≤ w) (b : w ≤ z) : m.Slice e x w :=
  ⟨h.inj, h.up.trans a, (Submodule.map_mono b).trans k.down⟩

variable {I J K : Slots} (e : K × I ≃ J)
open Row

private lemma inj_row (k : K) : Function.Injective (fun i => e (k,i)) :=
  fun _ _ h => congrArg Prod.snd (e.injective h)

private lemma off_row {k j : K} (h : j ≠ k) (i) :
    e (j,i) ∉ Set.range (fun i => e (k,i)) := by
  rintro ⟨_,hi⟩
  exact h (congrArg Prod.fst (e.injective hi.symm))

lemma slice_lay (x : K → SlotPane W A d I) (k : K) :
    m.Slice (fun i => e (k,i)) (m.read (x k)) (m.read (layPane e x)) where
  inj := inj_row e k
  up := by
    intro _ hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    rw [mem_layPane]
    intro j
    by_cases h : j = k
    · subst j
      simpa only [m.play_fwd _ (inj_row e k)] using hu
    · simp only [m.play_fwd_off _ u _ (off_row e h _)]
      exact (m.read (x j)).zero_mem
  down := by
    intro _ hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    rw [mem_layPane] at hv
    rw [show m.play (back A (fun i => e (k,i))) v = (fun i => v (e (k,i))) from
      funext (m.play_back _ v)]
    exact hv k

lemma lay_sandwich (k : K) (x : SlotPane W A d I) {y : SlotPane W A d J}
    (h : m.Slice (fun i => e (k,i)) (m.read x) (m.read y)) :
    layPane e (K.only k x ⊥) ≤ y ∧ y ≤ layPane e (K.only k x ⊤) := by
  classical
  rw [← m.read_le, ← m.read_le]
  constructor
  · intro v hv
    rw [mem_layPane] at hv
    apply h.up
    rw [Submodule.mem_map]
    refine ⟨fun i => v (e (k,i)), by simpa [Slots.only] using hv k, ?_⟩
    funext l
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective l
    by_cases hj : j = k
    · subst j
      exact m.play_fwd _ h.inj (fun i => v (e (k,i))) i
    · specialize hv j
      rw [Slots.only, ite_eq_right hj, m.read_bot, Submodule.mem_bot] at hv
      rw [m.play_fwd_off _ _ _ (off_row e hj _)]
      exact (congrFun hv i).symm
  · intro v hv
    rw [mem_layPane]
    intro j
    rw [Slots.only]
    split
    · subst j; exact h.restrict hv
    · rw [m.read_top]; trivial

end OAI.NumberTheory.BSD.RADCOM.C02.Glass
