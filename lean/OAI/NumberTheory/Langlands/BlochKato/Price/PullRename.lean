module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Renaming positions

Under a bijection of the active extents we simply relabel the local data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {I J : Type} {s : Set I} {t : Set J}

section pre
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]

namespace Base

variable (C : Base O K s) (e : t ≃ s)

@[instance_reducible]
def rename : Base O K t where
  S j := C.S (e j)
  V := C.V
  act j := C.act (e j)
  law j := C.law (e j)
  commute h := C.commute (e.injective.ne h)
  u := C.u
  t := C.t

private theorem rename_op (p : Finset t) (a : C.Maps) :
    (C.rename e).op p (fun j => a (e j)) = C.op (p.image e) a := by
  induction p using Finset.induction_on with
  | empty => rw [Finset.image_empty, op_empty, op_empty]
  | @insert j p hj ih =>
    rw [op_insert _ hj, ih, Finset.image_insert, op_insert _ (by simpa)]
    rfl

private theorem rename_on {p : Finset t} {x} (h : (C.rename e).On p x) :
    C.On (p.image e) x := by
  intro i hi
  obtain ⟨j, rfl⟩ := e.surjective i
  exact h j (fun hj => hi (Finset.mem_image_of_mem _ hj))

private theorem rename_maps (a : (C.rename e).Maps) :
    ∃ b : C.Maps, (fun j => b (e j)) = a :=
  (Equiv.piCongrLeft (fun i => (C.S i).R) e).symm.surjective a

private theorem op_rename (p : Finset t) {a : (C.rename e).Maps} (b : C.Maps)
    (h : ∀ j, a j = b (e j)) :
    (C.rename e).op p a = C.op (p.image e) b := by
  rw [show a = fun j => b (e j) from funext h, rename_op]

theorem rename_valid (v : C.Valid) : (C.rename e).Valid where
  localize x := by
    obtain ⟨p, h⟩ := v.localize x
    refine ⟨p.image e.symm, fun j hj => h (e j) ?_⟩
    intro g
    apply hj
    exact Finset.mem_image.mpr ⟨e j, g, e.symm_apply_apply _⟩
  support j := v.support (e j)
  eu j := v.eu (e j)
  nat j := v.nat (e j)
  left p a {x} h := by
    obtain ⟨a, rfl⟩ := C.rename_maps e a
    rw [op_rename _ _ _ (fun i => (C.S i).L (a i)), rename_op]
    exact v.left _ _ (C.rename_on e h)
    exact fun _ => rfl
  right p a {x} h := by
    obtain ⟨a, rfl⟩ := C.rename_maps e a
    rw [op_rename _ _ _ (fun i => (C.S i).Rho (a i)), rename_op]
    exact v.right _ _ (C.rename_on e h)
    exact fun _ => rfl
  braid p a b {x y} h g := by
    obtain ⟨a, rfl⟩ := C.rename_maps e a
    obtain ⟨b, rfl⟩ := C.rename_maps e b
    rw [op_rename _ _ _ (fun i => (C.S i).B (a i) (b i)), rename_op, rename_op]
    exact v.braid _ _ _ (C.rename_on e h) (C.rename_on e g)
    exact fun _ => rfl
  assoc p a b c {x y z} h g k := by
    obtain ⟨a, rfl⟩ := C.rename_maps e a
    obtain ⟨b, rfl⟩ := C.rename_maps e b
    obtain ⟨c, rfl⟩ := C.rename_maps e c
    rw [op_rename _ _ _ (fun i => (C.S i).A (a i) (b i) (c i)),
      rename_op, rename_op, rename_op]
    exact v.assoc _ _ _ _ (C.rename_on e h) (C.rename_on e g) (C.rename_on e k)
    exact fun _ => rfl

end Base

namespace Pre

variable (C : Pre O K s) {f : J → I} (h : Set.BijOn f t s)

@[instance_reducible]
def rename : Pre O K t where
  toBase := C.toBase.rename (h.equiv f)
  valid := C.toBase.rename_valid (h.equiv f) C.valid
  frame j := C.frame (h.equiv f j)

theorem rename_mark {m : Mark J} {n : Mark I} (e : ∀ j ∈ t, m j = n (f j)) :
    (C.rename h).mark m = C.mark n := by
  simp only [mark, rename]
  rw [Base.op_rename _ _ _ (fun i => (C.frame i).c (n i))]
  · have support : (m.support.subtype (· ∈ t)).image (h.equiv f)
        = n.support.subtype (· ∈ s) := by
      ext i
      obtain ⟨j, rfl⟩ := (h.equiv f).surjective i
      simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
      simp only [Finset.mem_subtype, Finsupp.mem_support_iff, e _ j.property]
      rfl
    rw [support]
    rfl
  · intro j
    rw [e _ j.property]
    rfl

private theorem rename_tag {p} (hp : Active t p) (a : ℕ) (x) :
    (C.rename h).tag p a x = C.tag (p.image f) a x := by
  simp only [tag, label]
  rw [C.rename_mark h (n := .tag (p.image f) a)]
  · rfl
  · intro j hj
    have : f j ∈ p.image f ↔ j ∈ p := by
      refine ⟨?_, Finset.mem_image_of_mem f⟩
      intro g
      obtain ⟨k, hk, e⟩ := Finset.mem_image.mp g
      rwa [← h.2.1 (hp.2 hk) hj e]
    simp only [Mark.tag, Finsupp.onFinset_apply, this]

theorem rename_pair {p} (hp : Active t p) (x y) :
    (C.rename h).pair p x y = C.pair (p.image f) x y := by
  simp only [pair, rename_tag C h hp]

theorem rename_lives {p : Finset J} {x} (hx : (C.rename h).Lives p x) :
    C.Lives (p.image f : Finset I) x := by
  intro i hi
  obtain ⟨j, rfl⟩ := (h.equiv f).surjective i
  exact hx j (fun hp => hi (Finset.mem_image_of_mem f hp))

end Pre
end pre

variable {k : Type} [NormedField k] [IsUltrametricDist k]

namespace Room

variable (C : Room k s) {f : J → I} (h : Set.BijOn f t s)

@[instance_reducible]
def rename : Room k t where
  toPre := C.toPre.rename h
  charge := {
    h := C.h
    nn := C.charge.nn
    zero := C.charge.zero
    unit := C.charge.unit
    prod := C.charge.prod
    act := fun j => C.charge.act (h.equiv f j)
    tag := by
      intro p hp
      have ha : Active s (p.image f) := by
        refine ⟨hp.1.image _, ?_⟩
        rw [Finset.coe_image]
        exact (h.mapsTo.mono_left hp.2).image_subset
      obtain ⟨d, nn, e⟩ := C.charge.tag ha
      refine ⟨d, nn, fun x y hx hy => ?_⟩
      rw [C.toPre.rename_pair h hp]
      exact e _ _ (C.toPre.rename_lives h hx) (C.toPre.rename_lives h hy) }
  ground := C.ground

private theorem eval_rename (P : Pencil k J) (hp : P.On t) (z) :
    (C.rename h).toPre.eval P z = C.toPre.eval (P.push f) z := by
  simp only [Pre.eval, Finsupp.sum, P.support_push, Pre.label]
  rw [Finset.sum_image (P.push_inj f)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [P.push_group f hm]
  change (C.toPre.rename h).t ((C.toPre.rename h).mark m) _ = _
  rw [C.toPre.rename_mark h (n := m.group P.legs f)]
  · rfl
  intro j hj
  have sub := Pencil.legs_subset.mpr hp
  by_cases g : j ∈ P.legs
  · exact (m.group_of_injOn (h.injOn.mono sub) g).symm
  rw [(P.on_legs m hm).vanish g]
  exact Eq.symm (Mark.group_vanish.mpr fun i hi e =>
    False.elim (g ((h.injOn (sub hi) hj e) ▸ hi)))

theorem rename_profile :
    (C.rename h).profile = (C.profile.pull f).cut t := by
  ext u
  by_cases hu : u.On t
  · have hu' : (u.push f).On s := Test.push_on.mpr (hu.mono h.mapsTo)
    rw [Profile.cut_of hu, Profile.pull, profile, ite_eq_left hu, profile, ite_eq_left hu']
    refine iSup_congr fun z => ?_
    rw [ratio, C.eval_rename h _ hu.1, C.eval_rename h _ hu.2]
    rfl
  · rw [Profile.cut_missing hu, profile, ite_eq_right hu]

end Room

theorem Profile.Realized.rename {φ : Profile k I} (r : φ.Realized s)
    {f : J → I} (h : Set.BijOn f t s) :
    ((φ.pull f).cut t).Realized t := by
  obtain ⟨C, rfl⟩ := r
  exact ⟨C.rename h, C.rename_profile h⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
