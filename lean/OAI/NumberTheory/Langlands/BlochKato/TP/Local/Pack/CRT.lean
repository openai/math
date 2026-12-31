module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Sweep
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Packing isolated centers

Basic algebra for interpolation via simultaneous kernel complements.
Used when:
* each read `r i` is a projection onto a first prefix piece;
* restriction is to a larger prefix piece (projection `a`);
* ghost vanishing: within this larger prefix, joint vanishing of readings
  implies zero;
* isolation property: for each i and each initial input, can find
  a representative in the larger prefix killed by all reads except
  i, and read at i the same as input.

Gives witness sections with defining equations, thus a form transferable
to other windows by operator action. Also utilities for working with CRT
on a concrete window.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v

namespace Pack

variable {ι : Type}

/-- Equations for interpolation operators b, given projection a and reads r.
Typically also a and r are idempotent. -/
structure Inverse [Fintype ι] {S : Type u} [Ring S]
    (a : S) (r b : ι → S) : Prop where
  place (i) : a * b i = b i
  read (i) : r i * b i = r i
  other {i j} : i ≠ j → r i * b j = 0
  reconstruct : ∑ i, (b i * r i) * a = a

namespace Inverse
variable [Fintype ι] {S : Type u} [Ring S] {a : S} {r b : ι → S}

theorem map (h : Inverse a r b) {T : Type v} [Ring T] (f : S →+* T) :
    Inverse (f a) (fun i => f (r i)) (fun i => f (b i)) where
  place _ := by rw [← map_mul,h.place]
  read _ := by rw [← map_mul,h.read]
  other ne := by rw [← map_mul,h.other ne,map_zero]
  reconstruct := by simpa only [map_sum,map_mul] using congrArg f h.reconstruct

theorem of_maps {κ : Type*} {T : κ → Type v} [∀ k, Ring (T k)]
    (f : ∀ k, S →+* T k)
    (hf : ∀ {x y}, (∀ k, f k x = f k y) → x = y)
    (h : ∀ k, Inverse (f k a) (fun i => f k (r i)) (fun i => f k (b i))) :
    Inverse a r b where
  place i := hf fun k => by rw [map_mul]; exact (h k).place i
  read i := hf fun k => by rw [map_mul]; exact (h k).read i
  other ne := hf fun k => by rw [map_mul,map_zero]; exact (h k).other ne
  reconstruct := hf fun k => by simpa only [map_sum,map_mul] using (h k).reconstruct

/-- Anything commuting with the projection and reads commutes with b too. -/
theorem commute (h : Inverse a r b) (i : ι) {x : S}
    (ha : Commute x a) (hr : ∀ j, Commute x (r j)) :
    Commute x (b i) := by
  have h1 : a * (x * b i) = x * b i := by rw [← mul_assoc, ← ha.eq, mul_assoc,h.place]
  have h2 : a * (b i * x) = b i * x := by rw [← mul_assoc,h.place]
  have he (j : ι) : r j * (x * b i) = r j * (b i * x) := by
    rw [← mul_assoc, ← (hr j).eq, mul_assoc, ← mul_assoc (r j)]
    by_cases e : j = i
    · rw [e,h.read]
      exact hr i
    · rw [h.other e,mul_zero,zero_mul]
  show _ * _ = _
  rw [← h1, ← h2, ← h.reconstruct,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc _ a,mul_assoc (b j * r j),h1,h2,mul_assoc,mul_assoc,he]

end Inverse

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

/-- A possible isolating vector at i, input w. -/
def Rep (a : Module.End R V) (r : ι → Module.End R V) (i : ι) (w v : V) : Prop :=
  a v = v ∧ r i v = r i w ∧ ∀ j, j ≠ i → r j v = 0

/-- Sufficient criterion for packing. -/
structure Ready (a : Module.End R V) (r : ι → Module.End R V) : Prop where
  proj (v) : a (a v) = a v
  idem (i v) : r i (r i v) = r i v
  detect (v) : a v = v → (∀ i, r i v = 0) → v = 0
  rep (i w) : ∃ v, Rep a r i w v

variable {a : Module.End R V} {r b : ι → Module.End R V}

theorem Inverse.rep [Fintype ι] (h : Inverse a r b) (i w) : Rep a r i w (b i w) :=
  ⟨LinearMap.congr_fun (h.place i) w,LinearMap.congr_fun (h.read i) w,
    fun _ ne => LinearMap.congr_fun (h.other ne) w⟩

private theorem sum_place [Fintype ι] {f g : ι → V} (hg : ∀ i, Rep a r i (f i) (g i)) :
    a (∑ i, g i) = ∑ i, g i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (hg i).1

private theorem sum_read [Fintype ι] {f g : ι → V} (hg : ∀ i, Rep a r i (f i) (g i))
    (j : ι) : r j (∑ i, g i) = r j (f j) := by
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ ne => (hg i).2.2 j (Ne.symm ne))]
  exact (hg j).2.1

theorem Inverse.interpolate [Fintype ι] (h : Inverse a r b)
    (f : ι → V) (hf : ∀ i, r i (f i) = f i) :
    ∃! v, a v = v ∧ ∀ i, r i v = f i := by
  have hrep := fun i => h.rep i (f i)
  refine ⟨_, ⟨sum_place hrep, fun i => (sum_read hrep i).trans (hf i)⟩, ?_⟩
  rintro v ⟨hv,hr⟩
  have he := LinearMap.congr_fun h.reconstruct v
  simp only [LinearMap.sum_apply,Module.End.mul_apply,hv,hr] at he
  exact he.symm

namespace Ready
variable (h : Ready a r)
include h

theorem eq {v w : V} (hv : a v = v) (hw : a w = w)
    (he : ∀ i, r i v = r i w) : v = w :=
  sub_eq_zero.mp (h.detect _ (by rw [map_sub,hv,hw])
    (fun i => by rw [map_sub,he,sub_self]))

theorem unique {i : ι} {x v w : V} (hv : Rep a r i x v) (hw : Rep a r i x w) : v = w := by
  refine h.eq hv.1 hw.1 fun j => ?_
  by_cases e : j = i
  · rw [e,hv.2.1,hw.2.1]
  · rw [hv.2.2 j e,hw.2.2 j e]

/-- Isolate center i. -/
def isolate (i : ι) : Module.End R V where
  toFun v := (h.rep i v).choose
  map_add' v w := by
    have hv := (h.rep i v).choose_spec
    have hw := (h.rep i w).choose_spec
    refine h.unique (h.rep i _).choose_spec ⟨?_,?_,?_⟩
    · rw [map_add,hv.1,hw.1]
    · rw [map_add,map_add,hv.2.1,hw.2.1]
    · intro j e
      rw [map_add,hv.2.2 j e,hw.2.2 j e,add_zero]
  map_smul' c v := by
    rw [RingHom.id_apply]
    have hv := (h.rep i v).choose_spec
    refine h.unique (h.rep i _).choose_spec ⟨?_,?_,?_⟩
    · rw [map_smul,hv.1]
    · rw [map_smul,map_smul,hv.2.1]
    · intro j e
      rw [map_smul,hv.2.2 j e,smul_zero]

theorem isolate_rep (i w) : Rep a r i w (h.isolate i w) :=
  (h.rep i w).choose_spec

theorem inverse [Fintype ι] : Inverse a r h.isolate where
  place i := LinearMap.ext fun w => (h.isolate_rep i w).1
  read i := LinearMap.ext fun w => (h.isolate_rep i w).2.1
  other ne := LinearMap.ext fun w => (h.isolate_rep _ w).2.2 _ ne
  reconstruct := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply,Module.End.mul_apply]
    have hp := fun i => h.isolate_rep i (r i (a v))
    exact h.eq (sum_place hp) (h.proj v) (fun j => (sum_read hp j).trans (h.idem j _))

/-- Naturality over an intertwinor. -/
theorem natural {R' V' : Type} [Ring R'] [AddCommGroup V'] [Module R' V']
    {a' : Module.End R' V'} {r' : ι → Module.End R' V'} (h' : Ready a' r')
    (f : V → V') (z : f 0 = 0) (ha : ∀ v, f (a v) = a' (f v))
    (hr : ∀ i v, f (r i v) = r' i (f v))
    (i v) : f (h.isolate i v) = h'.isolate i (f v) := by
  have hp := h.isolate_rep i v
  refine h'.unique ⟨?_,?_,?_⟩ (h'.isolate_rep i (f v))
  · rw [← ha,hp.1]
  · rw [← hr,← hr,hp.2.1]
  · intro j e
    rw [← hr,hp.2.2 j e,z]

end Ready

end Pack

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
