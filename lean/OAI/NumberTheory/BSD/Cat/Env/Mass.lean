module
public import OAI.NumberTheory.BSD.Cat.Exact

namespace OAI.NumberTheory.BSD.Envelope.Mass

open ShaFiniteness Stage Obj Function

variable {C : Stage} {X Y Z : C.Obj}
variable {ι : Type*} {P : ι → C.Obj}

private theorem through {f : X ⟶ₒ Y} (hf : Injective f) (g : Z ⟶ₒ Y)
    (h : ∀ z, ∃ x, f x = g z) :
    ∃ t : Z ⟶ₒ X, ∀ z, f (t z) = g z := by
  choose t ht using h
  exact ⟨⟨t, IsHom.of_comp_injective f hf ((funext ht).symm ▸ g.isHom)⟩, ht⟩

variable (subobj : ∀ {i} (U : (P i).Cut), ∃ j, Nonempty (P j ≅ₒ U.sub))
variable (cover : ∀ X : C.Obj, ∃ (i : ι) (q : P i ⟶ₒ X), Surjective q)

variable (m : ι → ℝ)
variable (additive : ∀ {i j k} {f : P i ⟶ₒ P j} {g : P j ⟶ₒ P k},
  f.Short g → m j = m i + m k)

/-- A proposed value at the target X of a cover q. -/
private def Score {i} (q : P i ⟶ₒ X) (x : ℝ) : Prop :=
  ∃ (j : ι) (f : P j ⟶ₒ P i), f.Short q ∧ m i = m j + x

include subobj in
private theorem exists_score {i} {q : P i ⟶ₒ X} (h : Surjective q) :
    ∃ x, Score m q x := by
  obtain ⟨j, ⟨e⟩⟩ := subobj q.ker
  refine ⟨m i - m j, j, q.ker.incl ∘ₒ e.hom, ⟨q.ker.incl_injective.comp e.injective, ?_, h⟩, by abel⟩
  rw [Hom.Exact, Hom.range_comp, e.range_hom, Hom.map_top, Cut.range_incl]

variable {m}

include additive in
private theorem score_generator {i j} {q : P i ⟶ₒ P j} {x} (h : Score m q x) :
    x = m j := by
  obtain ⟨k, g, hg, hx⟩ := h
  exact add_left_cancel (hx.symm.trans (additive hg))

private theorem triangle {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Short g)
    {i} {q : P i ⟶ₒ Y} {y z} (hy : Score m q y) (hz : Score m (g ∘ₒ q) z) :
    ∃ (k : ι) (t : P k ⟶ₒ X), Score m t (y - z) := by
  obtain ⟨j, u, hu, hy⟩ := hy
  obtain ⟨k, v, hv, hz⟩ := hz
  obtain ⟨t, ht⟩ := through h.injective (q ∘ₒ v)
    (fun x => h.exact.exists_eq (hv.exact.apply_eq_zero x))
  obtain ⟨s, hs⟩ := through hv.injective u (by
    intro x
    apply hv.exact.exists_eq
    rw [Hom.comp_apply, hu.exact.apply_eq_zero, map_zero])
  refine ⟨k, t, j, s, ⟨?_, ?_, ?_⟩, by linarith⟩
  · intro a b h
    apply hu.injective
    rw [← hs, ← hs, h]
  · rw [Hom.exact_iff]
    intro x
    rw [← h.injective.eq_iff, ht, Hom.comp_apply, map_zero,
      ← (Hom.exact_iff.mp hu.exact) (v x)]
    simp_rw [← hs, hv.injective.eq_iff]
  · intro x
    obtain ⟨y, hy⟩ := hu.surjective (f x)
    obtain ⟨a, ha⟩ := hv.exact.exists_eq (y := y)
      (by rw [Hom.comp_apply, hy, h.exact.apply_eq_zero])
    refine ⟨a, h.injective ?_⟩
    rw [ht, Hom.comp_apply, ha, hy]

include subobj additive in
private theorem score_comp {i j} {g : P i ⟶ₒ X} {q : P j ⟶ₒ P i}
    (hq : Surjective q) {x y} (hx : Score m g x) (hy : Score m (g ∘ₒ q) y) :
    x = y := by
  obtain ⟨k, f, h, hx⟩ := hx
  obtain ⟨z, hz⟩ := exists_score subobj m hq
  obtain ⟨_, _, hs⟩ := triangle h hz hy
  linarith [score_generator additive hz, score_generator additive hs]

include subobj cover additive in
private theorem score_unique {i j} {f : P i ⟶ₒ X} {g : P j ⟶ₒ X}
    {x y} (hx : Score m f x) (hy : Score m g y) : x = y := by
  have hf : Surjective f := by
    obtain ⟨_, _, h, _⟩ := hx
    exact h.surjective
  have hg : Surjective g := by
    obtain ⟨_, _, h, _⟩ := hy
    exact h.surjective
  let a := fst (P i) (P j)
  let b := snd (P i) (P j)
  let K := ((f ∘ₒ a) - (g ∘ₒ b)).ker
  have mem z : z ∈ K ↔ f (a z) = g (b z) := sub_eq_zero
  have ha : Surjective (a ∘ₒ K.incl) := by
    intro u
    obtain ⟨v, hv⟩ := hg (f u)
    exact ⟨⟨(u, v), (mem _).mpr hv.symm⟩, rfl⟩
  have hb : Surjective (b ∘ₒ K.incl) := by
    intro v
    obtain ⟨u, hu⟩ := hf (g v)
    exact ⟨⟨(u, v), (mem _).mpr hu⟩, rfl⟩

  obtain ⟨k, r, hr⟩ := cover K.sub
  let s := (a ∘ₒ K.incl) ∘ₒ r
  let t := (b ∘ₒ K.incl) ∘ₒ r
  have hs : Surjective s := ha.comp hr
  have ht : Surjective t := hb.comp hr
  have eq : f ∘ₒ s = g ∘ₒ t :=
    Hom.ext fun z => (mem _).mp (K.incl_mem (r z))
  obtain ⟨z, hz⟩ := exists_score subobj m (q := f ∘ₒ s) (hf.comp hs)
  have ex := score_comp subobj additive hs hx hz
  rw [eq] at hz
  exact ex.trans (score_comp subobj additive ht hy hz).symm

include subobj cover additive
public theorem extend :
    ∃ d : C.Obj → ℝ, (∀ i, d (P i) = m i) ∧
      (∀ {X Y : C.Obj} (_ : X ≅ₒ Y), d X = d Y) ∧
      (∀ {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z},
        f.Short g → d Y = d X + d Z) := by
  have ex (X : C.Obj) : ∃ x, ∃ (i : ι) (q : P i ⟶ₒ X), Score m q x := by
    obtain ⟨i, q, hq⟩ := cover X
    obtain ⟨x, hx⟩ := exists_score subobj m hq
    exact ⟨_, _, _, hx⟩
  choose d hd using ex
  have hd' {X : C.Obj} {x} {i} {q : P i ⟶ₒ X}
      (h : Score m q x) : d X = x := by
    obtain ⟨_, _, h'⟩ := hd X
    exact score_unique subobj cover additive h' h

  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, h⟩ := hd (P i)
    exact without_expected_type score_generator additive h
  · intro X Y e
    obtain ⟨i, q, j, f, h, hx⟩ := hd X
    symm
    refine hd' (q := e.hom ∘ₒ q)
      ⟨j, f, ⟨h.injective, ?_, e.surjective.comp h.surjective⟩, hx⟩
    rw [Hom.Exact, Hom.ker_comp, e.ker_hom, Hom.comap_bot]
    exact h.exact
  · intro X Y Z f g h
    obtain ⟨i, q, hq⟩ := cover Y
    obtain ⟨y, hy⟩ := exists_score subobj m hq
    obtain ⟨z, hz⟩ := exists_score subobj m (q := g ∘ₒ q) (h.surjective.comp hq)
    obtain ⟨_, _, hx⟩ := triangle h hy hz
    rw [hd' hy, hd' hx, hd' hz, sub_add_cancel]

end OAI.NumberTheory.BSD.Envelope.Mass
