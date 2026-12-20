module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Graph
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# Boxes and binary biproduct exactness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

theorem mem_box_iff_exists : z ∈ X.box Y U V ↔ ∃ x ∈ U, ∃ y ∈ V, X.zip Y x y = z := by
  rw [box, Cut.mem_sup]
  simp only [mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem zip_mem_box_of_mem (X Y : C.Ob) (hx : x ∈ U) (hy : y ∈ V) :
    X.zip Y x y ∈ X.box Y U V :=
  mem_box_iff_exists.mpr ⟨x, hx, y, hy, rfl⟩

theorem mem_box : z ∈ X.box Y U V ↔ z ∈ (X ⊞ Y).full ∧ X.fst Y z ∈ U ∧ X.snd Y z ∈ V := by
  constructor
  · rw [mem_box_iff_exists]
    rintro ⟨x, hx, y, hy, rfl⟩
    rw [fst_zip, snd_zip]
    exact ⟨zip_mem .., X.id_mem_of_mem hx, Y.id_mem_of_mem hy⟩
  · rintro ⟨hz, hx, hy⟩
    exact mem_box_iff_exists.mpr ⟨_, hx, _, hy, unzip hz⟩

theorem zip_mem_box (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ X.box Y U V ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_box, and_iff_right (zip_mem ..), fst_zip, snd_zip, id_apply hx, id_apply hy]

variable (X Y)

theorem box_le_full (U V : C.Cut) : X.box Y U V ≤ (X ⊞ Y).full :=
  fun _ h => (mem_box.mp h).1

theorem box_eq (U V : C.Cut) :
    X.box Y U V = (X.fst Y).comap U ⊓ (X.snd Y).comap V := by
  ext z
  rw [mem_box, Cut.mem_inf, mem_comap, mem_comap, src_fst, src_snd,
    and_and_and_comm, and_self]

theorem box_mono {U' V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') :
    X.box Y U V ≤ X.box Y U' V' :=
  sup_le_sup (map_mono _ hu) (map_mono _ hv)

theorem box_inf (U U' V V' : C.Cut) :
    X.box Y (U ⊓ U') (V ⊓ V') = X.box Y U V ⊓ X.box Y U' V' := by
  simp only [box_eq, comap_inf]
  exact inf_inf_inf_comm ..

theorem box_sup (U U' V V' : C.Cut) :
    X.box Y (U ⊔ U') (V ⊔ V') = X.box Y U V ⊔ X.box Y U' V' := by
  simp only [box, map_sup]
  exact sup_sup_sup_comm ..

@[simp] theorem box_bot_bot : X.box Y ⊥ ⊥ = ⊥ := by simp [box]

@[simp] theorem box_full_full : X.box Y X.full Y.full = (X ⊞ Y).full := by simp [box_eq]

theorem box_bot_right (U : C.Cut) : X.box Y U ⊥ = (X.inl Y).map U := by simp [box]
theorem box_bot_left (V : C.Cut) : X.box Y ⊥ V = (X.inr Y).map V := by simp [box]

theorem box_full_right (U : C.Cut) : X.box Y U Y.full = (X.fst Y).comap U := by
  rw [box_eq, comap_full, src_snd, inf_eq_left]
  · exact comap_le_full (X.fst Y) _
  · rfl

theorem box_full_left (V : C.Cut) : X.box Y X.full V = (X.snd Y).comap V := by
  rw [box_eq, comap_full, src_fst, inf_eq_right]
  · exact comap_le_full (X.snd Y) _
  · rfl

theorem box_inf_full_left (U V : C.Cut) :
    X.box Y (U ⊓ X.full) V = X.box Y U V := by
  erw [box, box, map_inf_src (X.inl Y)]

theorem map_fst_box (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  simp [box, map_sup, ← map_comp, map_id]

theorem comap_inl_box (U V : C.Cut) :
    (X.inl Y).comap (X.box Y U V) = U ⊓ X.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_inl, snd_inl,
    comap_id, comap_zero_arr, inf_eq_left.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inl : (X.inl Y).Mono := mono_of_left_inv (fst_inl ..)
@[simp] theorem epi_fst : (X.fst Y).Epi := epi_of_right_inv (fst_inl ..)

@[simp] theorem ker_inl : (X.inl Y).ker = ⊥ := mono_inl X Y
@[simp] theorem im_fst : (X.fst Y).im = X.full := epi_fst X Y

theorem box_inf_full_right (U V : C.Cut) :
    X.box Y U (V ⊓ Y.full) = X.box Y U V := by
  erw [box, box, map_inf_src (X.inr Y)]

theorem map_snd_box (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  simp [box, map_sup, ← map_comp, map_id]

theorem comap_inr_box (U V : C.Cut) :
    (X.inr Y).comap (X.box Y U V) = V ⊓ Y.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, snd_inr, fst_inr,
    comap_id, comap_zero_arr, inf_eq_right.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inr : (X.inr Y).Mono := mono_of_left_inv (snd_inr ..)
@[simp] theorem epi_snd : (X.snd Y).Epi := epi_of_right_inv (snd_inr ..)

@[simp] theorem ker_inr : (X.inr Y).ker = ⊥ := mono_inr X Y
@[simp] theorem im_snd : (X.snd Y).im = Y.full := epi_snd X Y

theorem im_inl : (X.inl Y).im = X.box Y X.full ⊥ := (box_bot_right ..).symm
theorem ker_snd : (X.snd Y).ker = X.box Y X.full ⊥ := (box_full_left ..).symm

theorem shortExact_inl_snd : ShortExact (X.inl Y) (X.snd Y) where
  mid := rfl
  eq := (im_inl ..).trans (ker_snd ..).symm
  mono := mono_inl ..
  epi := epi_snd ..

theorem im_inr : (X.inr Y).im = X.box Y ⊥ Y.full := (box_bot_left ..).symm
theorem ker_fst : (X.fst Y).ker = X.box Y ⊥ Y.full := (box_full_right ..).symm

theorem shortExact_inr_fst : ShortExact (X.inr Y) (X.fst Y) where
  mid := rfl
  eq := (im_inr ..).trans (ker_fst ..).symm
  mono := mono_inr ..
  epi := epi_fst ..

theorem disjoint_im_inl_inr : Disjoint (X.inl Y).im (X.inr Y).im := by
  rw [disjoint_iff, im_inl, im_inr, ← box_inf]
  simp

theorem sup_im_inl_inr : (X.inl Y).im ⊔ (X.inr Y).im = (X ⊞ Y).full :=
  box_full_full ..

variable {X Y}

theorem le_box_iff {W : C.Cut} (hw : W ≤ (X ⊞ Y).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [box_eq, le_inf_iff, map_le_iff_le_comap, map_le_iff_le_comap] <;> exact hw

theorem box_le_iff {W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ W ↔ U ≤ (X.inl Y).comap W ∧ V ≤ (X.inr Y).comap W := by
  rw [box, sup_le_iff, map_le_iff_le_comap, map_le_iff_le_comap]
  · exact hv
  · exact hu

theorem box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [le_box_iff (box_le_full ..), map_fst_box, map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

theorem box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, box_le_box_iff hu hv, box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

end Ob

namespace Arr

theorem comap_pair_box (hf : f.tgt = X) (hg : g.tgt = Y) (h : f.src = g.src)
    (U V : C.Cut) :
    (f.pair g).comap (X.box Y U V) = f.comap U ⊓ g.comap V := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_comp_pair, snd_comp_pair]
  all_goals first | assumption | rfl

theorem ker_pair (h : f.src = g.src) : (f.pair g).ker = f.ker ⊓ g.ker := by
  simpa using comap_pair_box rfl rfl h ⊥ ⊥

theorem map_copair_box (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [box, map_sup, ← map_comp, ← map_comp, copair_inl hf hg, copair_inr hf hg h]

theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  rw [im, src_copair, ← box_full_full, map_copair_box rfl rfl h]
  rfl

theorem map_plus_box (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    (f ⊞ g).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [box, map_sup, ← map_comp, ← map_comp, plus_inl hf hg, plus_inr hf hg,
    map_comp, map_comp, box]

theorem comap_plus_box (hf : f.tgt = X) (hg : g.tgt = Y) (U V : C.Cut) :
    (f ⊞ g).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_plus, snd_plus,
    comap_comp, comap_comp, box_eq] <;> rfl

theorem On.map_plus_box {W : C.Ob} (hf : f :ₒ X ⟶ Z) (hg : g :ₒ Y ⟶ W) (U V : C.Cut) :
    (f ⊞ g).map (X.box Y U V) = Z.box W (f.map U) (g.map V) := by
  rw [Arr.map_plus_box hf.src hg.src, hf.tgt, hg.tgt]

theorem On.comap_plus_box {W : C.Ob} (hf : f :ₒ X ⟶ Z) (hg : g :ₒ Y ⟶ W) (U V : C.Cut) :
    (f ⊞ g).comap (Z.box W U V) = X.box Y (f.comap U) (g.comap V) := by
  rw [Arr.comap_plus_box hf.tgt hg.tgt, hf.src, hg.src]

theorem im_plus (f g : C.Arr) : (f ⊞ g).im = f.tgt.box g.tgt f.im g.im := by
  rw [im, src_plus, ← box_full_full, map_plus_box rfl rfl]
  rfl

theorem ker_plus (f g : C.Arr) : (f ⊞ g).ker = f.src.box g.src f.ker g.ker := by
  rw [ker, ← box_bot_bot f.tgt g.tgt, comap_plus_box rfl rfl]
  rfl

@[simp] theorem mono_plus : (f ⊞ g).Mono ↔ f.Mono ∧ g.Mono := by
  rw [Mono, ker_plus, ← box_bot_bot f.src g.src,
    box_inj f.ker_le_full g.ker_le_full bot_le bot_le]
  rfl

@[simp] theorem epi_plus : (f ⊞ g).Epi ↔ f.Epi ∧ g.Epi := by
  rw [Epi, im_plus, tgt_plus, ← box_full_full,
    box_inj f.im_le_full g.im_le_full le_rfl le_rfl]
  rfl

@[simp] theorem iso_plus : (f ⊞ g).Iso ↔ f.Iso ∧ g.Iso := by
  rw [Iso, mono_plus, epi_plus, and_and_and_comm]
  rfl

theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : (f ⊞ g).Mono := mono_plus.mpr ⟨hf, hg⟩
theorem Epi.plus (hf : f.Epi) (hg : g.Epi) : (f ⊞ g).Epi := epi_plus.mpr ⟨hf, hg⟩
theorem Iso.plus (hf : f.Iso) (hg : g.Iso) : (f ⊞ g).Iso := iso_plus.mpr ⟨hf, hg⟩

theorem Mono.pair_left (hf : f.Mono) (g : C.Arr) : (f.pair g).Mono :=
  Mono.of_comp (g := f.tgt.fst g.tgt) (by simpa)

theorem Mono.pair_right (hg : g.Mono) (h : f.src = g.src) : (f.pair g).Mono := by
  rw [Mono, ker_pair h, hg.ker, inf_bot_eq]

theorem Epi.copair_left (hf : f.Epi) (g : C.Arr) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inl g.src) (by simpa)

theorem Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inr g.src) (by rwa [copair_inr rfl rfl h])

end Arr

theorem Exact.plus (p : Exact f a) (q : Exact g b) : Exact (f ⊞ g) (a ⊞ b) where
  mid := by rw [tgt_plus, src_plus, p.mid, q.mid]
  eq := by rw [im_plus, ker_plus, p.eq, q.eq, p.mid, q.mid]

theorem ShortExact.plus (p : ShortExact f a) (q : ShortExact g b) :
    ShortExact (f ⊞ g) (a ⊞ b) :=
  ⟨p.toExact.plus q.toExact, p.mono.plus q.mono, p.epi.plus q.epi⟩

namespace Arr

theorem mono_copair (h : f.tgt = g.tgt) :
    (f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im := by
  constructor
  · intro m
    have hl : f.im = (f.copair g).map (f.src.inl g.src).im := by
      rw [← im_comp, copair_inl rfl rfl]
    have hr : g.im = (f.copair g).map (f.src.inr g.src).im := by
      rw [← im_comp, copair_inr rfl rfl h]
    refine ⟨?_, ?_, ?_⟩
    · simpa using m.comp (mono_inl f.src g.src) rfl
    · simpa only [copair_inr rfl rfl h] using m.comp (mono_inr f.src g.src) rfl
    · rw [disjoint_iff, hl, hr, ← m.map_inf, disjoint_iff.mp (disjoint_im_inl_inr ..), map_bot]
  · rintro ⟨mf, mg, hd⟩
    apply mono_iff.mpr
    intro z hz he
    rw [src_copair] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    rw [copair_zip rfl rfl h] at he
    have hxy : f x ∈ f.im ⊓ g.im := by
      refine ⟨f.apply_mem_im x, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he]
      exact Cut.neg_mem _ (g.apply_mem_im y)
    rw [disjoint_iff.mp hd, Cut.mem_bot] at hxy
    rw [hxy, zero_add] at he
    rw [mono_iff.mp mf hx hxy, mono_iff.mp mg hy he, zip_zero_zero]

theorem epi_pair (h : f.src = g.src) :
    (f.pair g).Epi ↔ f.Epi ∧ g.Epi ∧ f.ker ⊔ g.ker = f.src.full := by
  constructor
  · intro e
    have hl : f.ker = (f.pair g).comap (f.tgt.fst g.tgt).ker := by
      rw [← ker_comp, fst_comp_pair] <;> rfl
    have hr : g.ker = (f.pair g).comap (f.tgt.snd g.tgt).ker := by
      rw [← ker_comp, snd_comp_pair rfl rfl h]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa using (epi_fst f.tgt g.tgt).comp e rfl
    · simpa only [snd_comp_pair rfl rfl h] using (epi_snd f.tgt g.tgt).comp e rfl
    · rw [hl, hr, ← e.comap_sup, ker_fst, ker_snd, ← box_sup, bot_sup_eq, sup_bot_eq,
        box_full_full, comap_full, src_pair]
      rfl
  · rintro ⟨ef, eg, he⟩
    apply epi_iff.mpr
    intro z hz
    rw [tgt_pair] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    obtain ⟨s, hs, rfl⟩ := ef.surj hx
    obtain ⟨t, ht, rfl⟩ := eg.surj hy
    have : s - t ∈ f.ker ⊔ g.ker := he.symm ▸ Cut.sub_mem _ hs (h.symm ▸ ht)
    obtain ⟨u, hu, v, hv, hst⟩ := Cut.mem_sup.mp this
    obtain ⟨hu, hfu⟩ := mem_ker.mp hu
    obtain ⟨_, hgv⟩ := mem_ker.mp hv

    have heq : s - u = v + t := by
      rw [sub_eq_iff_eq_add, add_comm _ u, ← add_assoc, hst, sub_add_cancel]
    refine ⟨s-u, Cut.sub_mem _ hs hu, ?_⟩
    rw [pair_apply h, map_sub, hfu, sub_zero, heq, map_add, hgv, zero_add]

/-- Transport along a commutative square. -/
theorem map_graph_le_iff (ha : a :ₒ f.src ⟶ g.src) (hb : b :ₒ f.tgt ⟶ g.tgt) :
    (a ⊞ b).map f.graph ≤ g.graph ↔ b ⊚ f = g ⊚ a := by
  constructor
  · intro h
    refine Arr.ext ha.src.symm hb.tgt fun x => ?_
    have hxy := h (mem_map_of_mem (a ⊞ b) (f.mem_graph_apply x))
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _)] at hxy
    exact hxy.symm
  · intro h
    rw [map_le_iff]
    intro z hz
    obtain ⟨x, _, y, hy, rfl⟩ := exists_zip (f.graph_le_full hz)
    rw [zip_mem_graph hy] at hz
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _), ← hz]
    exact congr_apply h.symm x


/-- Read forward and backward image as lattice operations on graph. -/
theorem map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map (f.graph ⊓ (f.src.fst f.tgt).comap U) := by

  rw [graph, ← map_comap, ← map_comp, ← comap_comp, snd_comp_pair, fst_comp_pair, comap_id,
    map_inf_src] <;> rfl

theorem comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map (f.graph ⊓ (f.src.snd f.tgt).comap V) := by
  rw [graph, ← map_comap, ← map_comp, ← comap_comp, snd_comp_pair, fst_comp_pair, map_id,
    inf_eq_left.mpr (comap_le_full ..)] <;> rfl

theorem im_via_graph (f : C.Arr) : f.im = (f.src.snd f.tgt).map f.graph := by
  rw [graph, ← im_comp, snd_comp_pair] <;> rfl

theorem ker_via_graph (f : C.Arr) : f.ker = (f.src.inl f.tgt).comap f.graph := by
  ext x
  rw [mem_ker, mem_comap, src_inl, ← zip_zero_right, zip_mem_graph (Cut.zero_mem _)]

theorem graph_eq_ker (f : C.Arr) : f.graph = (f.copair (-f.tgt.id)).ker := by
  ext z
  rw [mem_graph, mem_ker, copair_apply]
  · simp [← sub_eq_add_neg, sub_eq_zero]
  · rfl

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
