module
public import OAI.NumberTheory.BSD.C11.Mural.Basic
public import OAI.NumberTheory.BSD.Cat.Exact

/-! # Morphisms of framed gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

namespace Mural

variable {φ : Type} [PartialOrder φ] [Finite φ] {X'' Y'' : C.Obj}
variable {m : Mural ι X Y} {n : Mural κ X' Y'} {p : Mural φ X'' Y''}

namespace Tracks

variable {e : ι → κ} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}

theorem refl (m : Mural ι X Y) : m.Tracks m id X.id Y.id := fun _ _ _ h => h

theorem trans (h : m.Tracks n e f g)
    {e' : κ → φ} {f' : X' ⟶ₒ X''} {g' : Y' ⟶ₒ Y''} (h' : n.Tracks p e' f' g') :
    m.Tracks p (e' ∘ e) (f' ∘ₒ f) (g' ∘ₒ g) :=
  fun _ _ _ t => h' (h t)

theorem zero : m.Tracks n e 0 0 := fun _ _ _ _ => n.ink_zero _

theorem add {f' g'} (h : m.Tracks n e f g) (h' : m.Tracks n e f' g') :
    m.Tracks n e (f + f') (g + g') :=
  fun _ _ _ t => (h t).add (h' t)

theorem sub {f' g'} (h : m.Tracks n e f g) (h' : m.Tracks n e f' g') :
    m.Tracks n e (f - f') (g - g') :=
  fun _ _ _ t => (h t).sub (h' t)

theorem unique {g'} (h : m.Tracks n e f g) (h' : m.Tracks n e f g') : g = g' := by
  refine m.ext_piece fun i y hy => ?_
  obtain ⟨x,t⟩ := m.range_ink.mpr hy
  exact (h t).unique (h' t)

variable (h : m.Tracks n e f g)
include h

theorem hi (i : ι) : f.map (m.net.hi i) ≤ n.net.hi (e i) := by
  refine Hom.map_le.mpr fun _ hx => ?_
  obtain ⟨_,t⟩ := m.dom_ink.mpr hx
  exact (h t).mem_hi

theorem lo (i : ι) : f.map (m.net.lo i) ≤ n.net.lo (e i) := by
  refine Hom.map_le.mpr fun _ hx => n.ker_ink.mp ?_
  simpa only [map_zero] using h (m.ker_ink.mpr hx)

theorem net {s : LowerSet ι} {t : LowerSet κ} (he : ∀ i ∈ s, e i ∈ t) :
    f.map (m.net s) ≤ n.net t :=
  (f.gc ..).mpr ((m.net.le_iff s _).mpr fun i hi =>
    (f.gc ..).mp ((h.hi i).trans (n.net.hi_le (he i hi))))

theorem piece (i : ι) : g.map (m.piece i) ≤ n.piece (e i) := by
  refine Hom.map_le.mpr fun _ hy => ?_
  obtain ⟨_,t⟩ := m.range_ink.mpr hy
  exact (h t).mem_piece

theorem map_apply (i : ι) (U) : g.map (m.apply i U) ≤ n.apply (e i) (f.map U) := by
  refine Hom.map_le.mpr fun _ hy => ?_
  obtain ⟨_,hx,t⟩ := m.mem_apply.mp hy
  exact n.mem_apply.mpr ⟨_,f.map_mem hx,h t⟩

theorem map_back (i : ι) (V) : f.map (m.back i V) ≤ n.back (e i) (g.map V) := by
  refine Hom.map_le.mpr fun _ hx => ?_
  obtain ⟨_,hy,t⟩ := m.mem_back.mp hx
  exact n.mem_back.mpr ⟨_,g.map_mem hy,h t⟩

/-- Exact correspondence when source ascends only to this cell. -/
theorem map_apply_of_le {i : ι} {U} (hU : U ≤ m.net.hi i) :
    g.map (m.apply i U) = n.apply (e i) (f.map U) := by
  refine le_antisymm (h.map_apply i _) ?_
  intro z hz
  obtain ⟨_, hz', t⟩ := n.mem_apply.mp hz
  obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hz'
  obtain ⟨y,ty⟩ := m.dom_ink.mpr (hU hx)
  rw [t.unique (h ty)]
  exact g.map_mem (m.mem_apply.mpr ⟨_, hx, ty⟩)

/-- Mapping a component into any split or non-split target is tested by backing up both. -/
theorem map_piece_inf_le (i : ι) (V W) :
    g.map (m.piece i ⊓ V) ≤ W ↔ f.map (m.back i V) ≤ n.back (e i) W := by
  rw [← m.apply_back, h.map_apply_of_le (m.back_le_hi i V), n.apply_le,
    inf_eq_right.mpr ((f.map_mono (m.back_le_hi i V)).trans (h.hi i))]

theorem map_le {V} (hv : m.Split V) (W) :
    g.map V ≤ W ↔ ∀ i, f.map (m.back i V) ≤ n.back (e i) W := by
  let := Fintype.ofFinite ι
  simp only [← h.map_piece_inf_le, ← hv.map_pin]
  refine ⟨fun h i => (g.map_mono (hv i)).trans h, fun h => ?_⟩
  exact (g.gc ..).mpr (Ortho.le_of_map_le m.sum_pin fun i => (g.gc ..).mp (h i))

theorem pin_comm (he : Function.Injective e) (i : ι) :
    n.pin (e i) ∘ₒ g = g ∘ₒ m.pin i := by
  refine m.ext_piece fun j x hx => ?_
  have hy := Hom.map_le.mp (h.piece j) hx
  rw [Hom.comp_apply, Hom.comp_apply]
  rcases eq_or_ne i j with rfl|hij
  · rw [n.pin_of_mem hy, m.pin_of_mem hx]
  · rw [n.pin_of_ne (he.ne hij) hy, m.pin_of_ne hij hx, map_zero]

/-- Split image even when cells identified. Construct by splitting target components
on each source component. -/
theorem split_map {V} (hv : m.Split V) : n.Split (g.map V) := by
  let := Fintype.ofFinite ι
  intro j
  rw [← Hom.comp_map, Hom.gc]
  refine Ortho.le_of_map_le m.sum_pin fun i y hy => ?_
  rw [Hom.mem_comap, Hom.comp_apply]
  rw [hv.map_pin] at hy
  have hz := Hom.map_le.mp (h.piece i) hy.1
  rcases eq_or_ne j (e i) with rfl|hne
  · rw [n.pin_of_mem hz]; exact g.map_mem hy.2
  · rw [n.pin_of_ne hne hz]; exact Cut.zero_mem _

theorem split_comap (he : Function.Injective e) {W} (hw : n.Split W) :
    m.Split (g.comap W) :=
  fun i => (hw.stable _).comap (h.pin_comm he i)

theorem back_comap (i : ι) (W) :
    m.back i (g.comap W) = m.net.hi i ⊓ f.comap (n.back (e i) W) := by
  ext x
  rw [m.mem_back, Cut.mem_inf, Hom.mem_comap, n.mem_back]
  refine ⟨fun ⟨_,hy,t⟩ => ⟨t.mem_hi,_,hy,h t⟩, ?_⟩
  rintro ⟨hx,z,hz,t⟩
  obtain ⟨y,ty⟩ := m.dom_ink.mpr hx
  rw [t.unique (h ty)] at hz
  exact ⟨y,hz,ty⟩

theorem back_map (he : Function.Injective e) {V} (hv : m.Split V) (i : ι) :
    n.back (e i) (g.map V) = n.net.lo (e i) ⊔ f.map (m.back i V) := by
  have heq : n.apply (e i) (n.back (e i) (g.map V)) =
      n.apply (e i) (f.map (m.back i V)) := by
    rw [(h.split_map hv).apply_back, ← Hom.comp_map, h.pin_comm he, Hom.comp_map,
      ← hv.apply_back, h.map_apply_of_le (m.back_le_hi i V)]
  apply congrArg (n.back (e i)) at heq
  rwa [back_apply, inf_eq_right.mpr (n.back_le_hi _ _),
    sup_eq_right.mpr (n.lo_le_back _ _), back_apply,
    inf_eq_right.mpr ((f.map_mono (m.back_le_hi i V)).trans (h.hi i))] at heq

theorem map_pack_le [C.Full] (x y) :
    g.map (m.pack x) ≤ n.pack y ↔ ∀ i, f.map (x i) ≤ y (e i) := by
  rw [h.map_le (m.split_pack _)]
  simp only [back_pack]

theorem map_linear_of_prior [C.Full]
    (he : ∀ i, ∀ j ∈ Net.prior i, e j ∈ Net.prior (e i)) (U) :
    g.map (m.linear U) ≤ n.linear (f.map U) := by
  rw [h.map_le (m.split_linear _)]
  intro i
  rw [back_linear, back_linear]
  refine le_inf ((f.map_mono inf_le_left).trans ?_)
    ((f.map_mono inf_le_right).trans (h.hi i))
  rw [Hom.map_sup]
  exact sup_le_sup (h.net (he i)) le_rfl

omit h in
theorem map_linear [C.Full] {n : Mural ι X' Y'} (h : m.Tracks n id f g) (U) :
    g.map (m.linear U) ≤ n.linear (f.map U) :=
  h.map_linear_of_prior (fun _ _ hx => hx) U

end Tracks

namespace Matches

variable {e : ι ≃o κ} {f : X ≅ₒ X'} {g : Y ≅ₒ Y'}

theorem symm (h : m.Matches n e f g) : n.Matches m e.symm f.symm g.symm :=
  ⟨h.rev, by simpa using h.tracks⟩

theorem trans (h : m.Matches n e f g)
    {e' : κ ≃o φ} {f' : X' ≅ₒ X''} {g' : Y' ≅ₒ Y''}
    (h' : n.Matches p e' f' g') :
    m.Matches p (e.trans e') (f.trans f') (g.trans g') :=
  ⟨h.tracks.trans h'.tracks, by rw [Iso.symm_trans, Iso.symm_trans]; exact h'.rev.trans h.rev⟩

theorem of_ink (h : ∀ i x y, n.Ink (e i) (f x) (g y) ↔ m.Ink i x y) :
    m.Matches n e f g :=
  ⟨fun _ _ _ => (h ..).mpr, fun i x y t => (h ..).mp (by simpa)⟩

theorem refl (m : Mural ι X Y) : m.Matches m (.refl _) (.refl X) (.refl Y) :=
  of_ink fun _ _ _ => Iff.rfl

theorem ink_iff (h : m.Matches n e f g) (i x y) :
    n.Ink (e i) (f x) (g y) ↔ m.Ink i x y :=
  ⟨fun t => by simpa using h.rev t, fun t => h.tracks t⟩

theorem target_unique {n' : Mural κ X' Y'} (h : m.Matches n e f g)
    (h' : m.Matches n' e f g) : n = n' :=
  ext fun _ _ _ => (h.symm.ink_iff ..).symm.trans (h'.symm.ink_iff ..)

theorem eq {n : Mural ι X Y} (h : m.Matches n (.refl _) (.refl X) (.refl Y)) :
    m = n :=
  (refl m).target_unique h

private theorem map_eq_helper {u : X.Cut} {v : X'.Cut} (h : f.hom.map u ≤ v)
    (h' : f.symm.hom.map v ≤ u) : f.hom.map u = v :=
  le_antisymm h ((f.hom_symm_map _).ge.trans (f.hom.map_mono h'))

variable (h : m.Matches n e f g)
include h

theorem hi (i : ι) : f.hom.map (m.net.hi i) = n.net.hi (e i) :=
  map_eq_helper (h.tracks.hi i) (by simpa using h.rev.hi (e i))

theorem lo (i : ι) : f.hom.map (m.net.lo i) = n.net.lo (e i) :=
  map_eq_helper (h.tracks.lo i) (by simpa using h.rev.lo (e i))

theorem net {s : LowerSet ι} {t : LowerSet κ} (he : ∀ i, e i ∈ t ↔ i ∈ s) :
    f.hom.map (m.net s) = n.net t :=
  map_eq_helper (h.tracks.net fun _ => (he _).mpr)
    (h.rev.net fun _ hi => (he _).mp (by simpa))

theorem net_pull (t : LowerSet κ) :
    f.hom.map (m.net (LowerSet.pullAlong e e.monotone t)) = n.net t :=
  h.net fun _ => Iff.rfl

theorem piece (i : ι) : g.hom.map (m.piece i) = n.piece (e i) :=
  map_eq_helper (h.tracks.piece i) (by simpa using h.rev.piece (e i))

theorem map_apply (i : ι) (U) :
    g.hom.map (m.apply i U) = n.apply (e i) (f.hom.map U) :=
  map_eq_helper (h.tracks.map_apply i _) (by simpa using h.rev.map_apply (e i) (f.hom.map U))

theorem map_back (i : ι) (V) :
    f.hom.map (m.back i V) = n.back (e i) (g.hom.map V) :=
  map_eq_helper (h.tracks.map_back i _) (by simpa using h.rev.map_back (e i) (g.hom.map V))

theorem split_iff (V) : n.Split (g.hom.map V) ↔ m.Split V :=
  ⟨fun hv => by simpa using h.rev.split_map hv, h.tracks.split_map⟩

theorem pin_comm (i : ι) : n.pin (e i) ∘ₒ g.hom = g.hom ∘ₒ m.pin i :=
  h.tracks.pin_comm e.injective i

omit h in
theorem map_linear [C.Full] {n : Mural ι X' Y'} (h : m.Matches n (.refl _) f g) (U) :
    g.hom.map (m.linear U) = n.linear (f.hom.map U) :=
  map_eq_helper (Tracks.map_linear h.tracks U) (by
    simpa using Tracks.map_linear h.rev (f.hom.map U))

omit h

/-- Forward tracking along isomorphisms suffices. -/
theorem of_tracks (h : m.Tracks n e f.hom g.hom) : m.Matches n e f g := by
  have q (i : ι) : n.net.hi (e i) ≤ f.hom.map (m.net.hi i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hi := h.back_map e.injective m.split_top i
      rw [Hom.map_top, Iso.range_hom, back_top, back_top] at hi
      rw [hi]
      refine sup_le ((n.net.le_iff ..).mpr fun j hj => ?_) le_rfl
      obtain ⟨j,rfl⟩ := e.surjective j
      have hji := e.lt_iff_lt.mp (LowerSet.mem_Iio_iff.mp hj)
      exact (ih j hji).trans (f.hom.map_mono (m.net.hi_mono hji.le))
  refine of_ink fun i x y => ⟨fun t => ?_, fun t => h t⟩
  obtain ⟨x', hx, he⟩ := Hom.mem_map.mp (q i t.mem_hi)
  have hx' : x' = x := f.injective he
  subst x'
  obtain ⟨y',t'⟩ := m.dom_ink.mpr hx
  have hy' : y' = y := g.injective ((h t').unique t)
  exact hy' ▸ t'

end Matches

end Mural
end OAI.NumberTheory.BSD
