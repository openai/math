module

public import OAI.NumberTheory.Langlands.AFExact

/-!
# Arrow descent

To descend an arrow between objects already descended along a faithful functor,
the arrow upstairs should intertwine the fixed comparison isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} {X Y Z : C} {x y z : D}

variable (F : AF C D) (i : Mor (F X) x) (j : Mor (F Y) y)

/-- `f` lifts `u` with `i`, `j` the fixed comparison isomorphisms. -/
structure Covers (f : Mor X Y) (u : Mor x y) : Prop where
  src : i.IsIso
  tgt : j.IsIso
  eq : F.map f ≫ₐ j = i ≫ₐ u

/-- This arrow lifts. -/
def Liftable (u : Mor x y) : Prop := ∃ f, F.Covers i j f u

/-- A lift if possible. -/
def liftArrow (u : Mor x y) : Mor X Y :=
  open Classical in if h : F.Liftable i j u then h.choose else 0

variable {F i j}
  {f f' : Mor X Y} {u u' : Mor x y} {k : Mor (F Z) z} {g : Mor Y Z} {v : Mor y z}

theorem Liftable.covers (h : F.Liftable i j u) : F.Covers i j (F.liftArrow i j u) u := by
  rw [liftArrow, dite_eq_left h]
  exact h.choose_spec

namespace Covers

theorem liftable (h : F.Covers i j f u) : F.Liftable i j u := ⟨_,h⟩

theorem refl (hi : i.IsIso) : F.Covers i i (aid X) (aid x) :=
  ⟨hi, hi, by simp⟩

theorem zero (hi : i.IsIso) (hj : j.IsIso) : F.Covers i j 0 0 :=
  ⟨hi, hj, by simp⟩

theorem seq (h : F.Covers i j f u) (h' : F.Covers j k g v) :
    F.Covers i k (f ≫ₐ g) (u ≫ₐ v) :=
  ⟨h.src, h'.tgt, by rw [map_seq, Mor.seq_assoc, h'.eq, ← Mor.seq_assoc, h.eq, Mor.seq_assoc]⟩

theorem unique (h : F.Covers i j f u) (h' : F.Covers i j f' u) (hf : F.Faithful) :
    f = f' :=
  hf (h.tgt.cancel_right.mp (h.eq.trans h'.eq.symm))

theorem congr (h : F.Covers i j f u) (h' : F.Covers i j f' u')
    (hf : F.Faithful) (he : u = u') : f = f' :=
  h.unique (he.symm ▸ h') hf

theorem map (h : F.Covers i j f u) : F.map f = i ≫ₐ u ≫ₐ h.tgt.iso.inv := by
  have e : j ≫ₐ h.tgt.iso.inv = _ := h.tgt.iso.hom_inv
  rw [← Mor.seq_assoc, ← h.eq, Mor.seq_assoc, e, Mor.seq_aid]

theorem inv_eq (h : F.Covers i j f u) : u ≫ₐ h.tgt.iso.inv = h.src.iso.inv ≫ₐ F.map f := by
  have e : h.src.iso.inv ≫ₐ i = _ := h.src.iso.inv_hom
  rw [h.map, ← Mor.seq_assoc, e, Mor.aid_seq]

variable [Abel D]

theorem map_epic (h : F.Covers i j f u) (hu : u.Epic) : (F.map f).Epic := by
  rw [h.map]; exact h.src.epic.seq (hu.seq h.tgt.iso.inv_epic)

theorem map_monic (h : F.Covers i j f u) (hu : u.Monic) : (F.map f).Monic := by
  rw [h.map]; exact h.src.monic.seq (hu.seq h.tgt.iso.inv_monic)

variable [Abel C]

theorem epic (h : F.Covers i j f u) (hf : F.Faithful) (hu : u.Epic) : f.Epic :=
  hf.of_map_epic (h.map_epic hu)

theorem monic (h : F.Covers i j f u) (hf : F.Faithful) (hu : u.Monic) : f.Monic :=
  hf.of_map_monic (h.map_monic hu)

theorem isIso (h : F.Covers i j f u) (hf : F.Faithful) (hu : u.IsIso) : f.IsIso :=
  (h.monic hf hu.monic).isIso (h.epic hf hu.epic)

theorem exact (h : F.Covers i j f u) (h' : F.Covers j k g v)
    (hf : F.Faithful) (he : ExactA u v) : ExactA f g :=
  hf.of_map_exact (he.of_iso h.src.iso.symm h.tgt.iso.symm h'.tgt.iso.symm h.inv_eq h'.inv_eq)

theorem short (h : F.Covers i j f u) (h' : F.Covers j k g v)
    (hf : F.Faithful) (he : ShortExactA u v) : ShortExactA f g :=
  ⟨h.monic hf he.monic, h.exact h' hf he.exact, h'.epic hf he.epic⟩

end Covers

theorem Liftable.seq (h : F.Liftable i j u) (h' : F.Liftable j k v) :
    F.Liftable i k (u ≫ₐ v) :=
  (h.covers.seq h'.covers).liftable

variable [Abel C] [Abel D]

/-- Cancel an epimorphism from a liftability problem. -/
theorem Liftable.of_pre (h : F.Liftable i k (u ≫ₐ v)) (h' : F.Liftable i j u)
    (hf : F.Faithful) (hu : u.Epic) : F.Liftable j k v := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf'⟩ := h'
  have e : F.map f ≫ₐ j ≫ₐ v = F.map g ≫ₐ k := by
    rw [← Mor.seq_assoc, hf'.eq, hg.eq, Mor.seq_assoc]
  have ep := hf'.epic hf hu
  have z : f.ker.incl ≫ₐ g = 0 := by
    apply hf
    apply hg.tgt.cancel_right.mp
    rw [map_seq, map_zero, Mor.zero_seq, Mor.seq_assoc, ← e,
      ← Mor.seq_assoc, ← map_seq]
    rw [f.exact_ker.seq_eq_zero, map_zero, Mor.zero_seq]
  have ⟨p,hp⟩ : ∃ p, f ≫ₐ p = g := ⟨_, f.exact_ker.seq_desc ep g z⟩
  refine ⟨p, hf'.tgt, hg.tgt, (hf'.map_epic hu).cancel.mp ?_⟩
  rw [e, ← Mor.seq_assoc, ← map_seq, hp]

/-- Cancel a monomorphism from a liftability problem. -/
theorem Liftable.of_post (h : F.Liftable i k (u ≫ₐ v)) (h' : F.Liftable j k v)
    (hf : F.Faithful) (hv : v.Monic) : F.Liftable i j u := by
  obtain ⟨f,hh⟩ := h
  obtain ⟨g,hg⟩ := h'
  have e : F.map f = i ≫ₐ u ≫ₐ hg.src.iso.inv ≫ₐ F.map g := by
    rw [← hg.inv_eq, hh.map, Mor.seq_assoc]
  have mg := hg.monic hf hv
  have z : f ≫ₐ g.range.proj = 0 := by
    apply hf
    rw [map_seq, map_zero, e, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, ← map_seq,
      g.exact_range.seq_eq_zero]
    simp
  have ⟨p,hp⟩ : ∃ p, p ≫ₐ g = f := ⟨_, g.exact_range.lift_seq mg f z⟩
  refine ⟨p, hh.src, hg.src, hv.cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← hg.eq, ← Mor.seq_assoc, ← map_seq, hp, hh.eq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.AF
