module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Diagram lemmas for pencil cuts

Compare the Koszul complexes across a pencil hom, at a single pencil.
These results also apply on grids.

In the two-row three-column diagram, consider the cut of the top
middle object going by the top row into the kernel on the right.
A key condition is that this cut equals the join of the middle
kernel and the top-row incoming image (`gapEq`). Dually it means
the image from the left vertical image to the bottom middle is
the intersection of the middle vertical image with the rightward
kernel there.

This condition can several ways be read as an exactness or cut
property. See below.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Arr

variable {T : Tower} {C : Sheet} {F G : Pen T C}
  {X : HMat ℕ → C.Cut} {u d : HMat ℕ} {s t : T.A}

private lemma exchange {b : C.Arr} {U : C.Cut} (hu : U ≤ b.src.full) (V : C.Cut) :
    b.ker ⊔ U = b.comap V ↔ b.map U = b.im ⊓ V := by
  constructor
  · intro h; rw [← map_comap, ← h, Arr.map_sup, map_ker, bot_sup_eq]
  · intro h
    have e := congrArg b.comap h
    rwa [comap_map, inf_eq_left.mpr hu, Arr.comap_inf, comap_im,
      inf_eq_right.mpr (comap_le_full ..)] at e

/-! ## Detect and generate via box -/

lemma comap_col_box (Y Z : C.Cut) :
    (F.col u d s t).comap ((F.obj (u+d)).box (F.obj (u+d)) Y Z) =
      (F.map u (u+d) s).comap Y ⊓ (F.map u (u+d) t).comap Z := by
  rw [col, comap_pair_box (by simp) (by simp) (by simp)]

lemma detect_iff_col :
    F.Detect X u (u+d) s t ↔
    (F.col u d s t).comap ((F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d))) ≤ X u := by
  rw [comap_col_box]; rfl

lemma map_row_box (Y Z : C.Cut) :
    (F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) Y Z) =
      (F.map (u+d) (u+d+d) s).map Z ⊔ (F.map (u+d) (u+d+d) t).map Y := by
  rw [row, map_copair_box (by simp) (by simp) (by simp), map_neg_arr, sup_comm]

lemma generate_iff_row :
    F.Generate X (u+d) (u+d+d) s t ↔
    X (u+d+d) ≤ (F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d))) := by
  rw [map_row_box]; rfl

lemma Stable.map_col (hx : F.Stable X) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hp : T.Pencil d s t) :
    (F.col u d s t).map (X u) ≤
      (F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d)) := by
  rw [map_le_iff_le_comap (by rw [src_col]; exact hx.le hu), comap_col_box, le_inf_iff]
  exact ⟨(map_le_iff_le_comap (by rw [src_map]; exact hx.le hu)).mp
      (hx.action hu hv (hp.left_at u)),
    (map_le_iff_le_comap (by rw [src_map]; exact hx.le hu)).mp
      (hx.action hu hv (hp.right_at u))⟩

lemma Stable.comap_col (hx : F.Stable X) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hp : T.Pencil d s t) :
    X u ≤ (F.col u d s t).comap ((F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d))) :=
  (map_le_iff_le_comap (by rw [src_col]; exact hx.le hu)).mp (hx.map_col hu hv hp)

lemma Stable.map_row (hx : F.Stable X) (hv : u+d ∈ F.dom) (hw : u+d+d ∈ F.dom)
    (hp : T.Pencil d s t) :
    (F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d))) ≤ X (u+d+d) := by
  rw [map_row_box]
  exact sup_le (hx.action hv hw (hp.left_at _)) (hx.action hv hw (hp.right_at _))

lemma Stable.detect_iff (hx : F.Stable X) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hp : T.Pencil d s t) :
    F.Detect X u (u+d) s t ↔
      (F.col u d s t).comap ((F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d))) = X u := by
  rw [detect_iff_col, le_antisymm_iff, and_iff_left (hx.comap_col hu hv hp)]

lemma Stable.generate_iff (hx : F.Stable X) (hv : u+d ∈ F.dom) (hw : u+d+d ∈ F.dom)
    (hp : T.Pencil d s t) :
    F.Generate X (u+d) (u+d+d) s t ↔
      (F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) (X (u+d)) (X (u+d))) = X (u+d+d) := by
  rw [generate_iff_row, le_antisymm_iff, and_iff_right (hx.map_row hv hw hp)]

lemma detect_bot_iff : F.Detect ⊥ u (u+d) s t ↔ (F.col u d s t).Mono := by
  simp [detect_iff_col, Mono]

lemma generate_full_iff : F.Generate F.full (u+d) (u+d+d) s t ↔ (F.row u d s t).Epi := by
  rw [generate_iff_row, Epi, le_antisymm_iff, and_iff_right (im_le_full _)]
  simp [full]

variable {D : Set (HMat ℕ)} {a : HMat ℕ → C.Arr}

lemma HomOn.stable_ker (ha : F.HomOn G a F.dom) :
    F.Stable (fun u => (a u).ker) :=
  (stable_bot (G.over F.dom)).comap (fun _ hu => hu)
    ⟨ha.on, ha.natural⟩

lemma HomOn.stable_im (ha : F.HomOn G a G.dom) :
    G.Stable (fun u => (a u).im) where
  le hu := (ha.on hu).tgt ▸ im_le_full _
  action hu hv hs := by rw [← im_comp, ha.natural hu hv hs]; exact im_comp_le_im ..

variable (ha : F.HomOn G a D)

include ha in
lemma HomOn.detect_ker_iff (hu : u ∈ D) (hv : u+d ∈ D) (hp : T.Pencil d s t) :
    F.Detect (fun u => (a u).ker) u (u+d) s t ↔
      (a u).comap (G.col u d s t).ker ≤ (a u).ker := by
  rw [detect_iff_col, ← ker_comp (by simp [(ha.on hu).tgt]), ha.col hu hv hp,
    ker_comp (by simp [(ha.on hv).src]), ker_plus, (ha.on hv).src]

include ha in
lemma HomOn.generate_im_iff (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t) :
    G.Generate (fun u => (a u).im) (u+d) (u+d+d) s t ↔
      (a (u+d+d)).im ≤ (a (u+d+d)).map (F.row u d s t).im := by
  rw [generate_iff_row, ← im_comp, ← ha.row hv hw hp, im_comp, im_plus, (ha.on hv).tgt]

namespace HomOn

include ha

lemma detect_ker (hu : u ∈ D) (hv : u+d ∈ D) (hp : T.Pencil d s t)
    (hm : (G.col u d s t).Mono) :
    F.Detect (fun u => (a u).ker) u (u+d) s t := by
  rw [ha.detect_ker_iff hu hv hp, hm.ker, comap_bot]

lemma generate_im (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t)
    (he : (F.row u d s t).Epi) :
    G.Generate (fun u => (a u).im) (u+d) (u+d+d) s t := by
  rw [ha.generate_im_iff hv hw hp, he.im, tgt_row, map_full (ha.on hw).src]

lemma detect_ker_iff_mono (hu : u ∈ D) (hv : u+d ∈ D) (hp : T.Pencil d s t)
    (he : (a u).Epi) :
    F.Detect (fun u => (a u).ker) u (u+d) s t ↔ (G.col u d s t).Mono := by
  rw [ha.detect_ker_iff hu hv hp, ← comap_bot (a u), he.comap_le_comap_iff, le_bot_iff, Mono]
  rw [(ha.on hu).tgt, ← G.src_col u d s t]
  exact ker_le_full _

lemma generate_im_iff_epi (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t)
    (hm : (a (u+d+d)).Mono) :
    G.Generate (fun u => (a u).im) (u+d) (u+d+d) s t ↔ (F.row u d s t).Epi := by
  rw [ha.generate_im_iff hv hw hp, ← map_full rfl, hm.map_le_map_iff le_rfl, Epi,
    le_antisymm_iff, and_iff_right (im_le_full _), (ha.on hw).src, tgt_row]

lemma mono_col (hu : u ∈ D) (hv : u+d ∈ D) (hp : T.Pencil d s t)
    (hm : (a u).Mono) (hm' : (G.col u d s t).Mono) : (F.col u d s t).Mono :=
  Mono.of_comp ((ha.col hu hv hp) ▸ hm'.comp hm (by simp [(ha.on hu).tgt]))

lemma epi_row (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t)
    (he : (a (u+d+d)).Epi) (he' : (F.row u d s t).Epi) : (G.row u d s t).Epi :=
  Epi.of_comp ((ha.row hv hw hp).symm ▸ he.comp he' (by simp [(ha.on hw).src]))

end HomOn

/-! ## The diagram gap condition -/

private def gapEq (F : Pen T C) (a : HMat ℕ → C.Arr) (u d : HMat ℕ) (s t : T.A) : Prop :=
  (a (u+d) ⊞ a (u+d)).ker ⊔ (F.col u d s t).im =
    (F.row u d s t).comap (a (u+d+d)).ker

private lemma exact_iff :
    Exact (F.col u d s t) (F.row u d s t) ↔ (F.col u d s t).im = (F.row u d s t).ker :=
  ⟨Exact.eq, fun h => ⟨by simp, h⟩⟩

private lemma gap_top (hv : (a (u+d)).Mono) (hw : (a (u+d+d)).Mono) :
    gapEq F a u d s t ↔ Exact (F.col u d s t) (F.row u d s t) := by
  rw [gapEq, (hv.plus hv).ker, bot_sup_eq, hw.ker, comap_bot, exact_iff]

namespace HomOn

variable (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t)

include ha hu hv hw hp

private lemma gap_dual :
    gapEq F a u d s t ↔
      (G.col u d s t).map (a u).im = (a (u+d) ⊞ a (u+d)).im ⊓ (G.row u d s t).ker := by
  rw [gapEq, ← ker_comp (by simp [(ha.on hw).src]), ← ha.row hv hw hp,
    ker_comp (by simp [(ha.on hv).tgt]), exchange, ← im_comp, ← ha.col hu hv hp, im_comp]
  simpa [(ha.on hv).src] using (F.col u d s t).im_le_full

private lemma gap_bot (he : (a u).Epi) (hf : (a (u+d)).Epi) :
    gapEq F a u d s t ↔ Exact (G.col u d s t) (G.row u d s t) := by
  rw [ha.gap_dual hu hv hw hp, he.im, (hf.plus hf).im, map_full (by simp [(ha.on hu).tgt]),
    inf_eq_right.mpr _, exact_iff]
  simpa [(ha.on hv).tgt] using (G.row u d s t).ker_le_full

private lemma gap_detect (hg : G.LexAt u d s t) :
    gapEq F a u d s t ↔ G.Detect (fun v => (a v).im) u (u+d) s t := by
  have him : (a u).im ≤ (G.col u d s t).src.full := by
    simpa [(ha.on hu).tgt] using (a u).im_le_full
  have hx := stable_im (G := G.over D) (F := F) (a := a) ⟨ha.on, ha.natural⟩
  rw [ha.gap_dual hu hv hw hp, ← hg.exact.eq, inf_comm, ← exchange him,
    hg.mono.ker, bot_sup_eq, im_plus, (ha.on hv).tgt, eq_comm]
  exact (hx.detect_iff hu hv hp).symm

omit hu hw hp in
private lemma gap_generate_aux (hf : F.LexAt u d s t) :
    gapEq F a u d s t ↔
      (F.row u d s t).map
        ((F.obj (u+d)).box (F.obj (u+d)) (a (u+d)).ker (a (u+d)).ker) =
      (F.row u d s t).im ⊓ (a (u+d+d)).ker := by
  rw [gapEq, hf.exact.eq, ker_plus, (ha.on hv).src, sup_comm, exchange]
  rw [src_row]
  exact Ob.box_le_full ..

omit hu in
private lemma gap_of_generate (hf : F.LexAt u d s t)
    (h : F.Generate (fun v => (a v).ker) (u+d) (u+d+d) s t) :
    gapEq F a u d s t := by
  have hx := stable_ker (F := F.over D) (G := G) (a := a) ⟨ha.on, ha.natural⟩
  rw [ha.gap_generate_aux hv hf]
  exact le_antisymm
    (le_inf (map_le_im ..) (hx.map_row hv hw hp))
    (le_trans inf_le_right (generate_iff_row.mp h))

omit hu hp in
private lemma generate_of_gap (hf : F.ExAt u d s t)
    (h : gapEq F a u d s t) :
    F.Generate (fun v => (a v).ker) (u+d) (u+d+d) s t := by
  rw [generate_iff_row, (ha.gap_generate_aux hv hf.lexAt).mp h, hf.epi.im]
  exact le_inf
    (by simpa [(ha.on hw).src] using (a (u+d+d)).ker_le_full)
    le_rfl

/-! ## Conclusions -/

/-- Bridge across an arbitrary hom. -/
lemma detect_im (hf : F.LexAt u d s t) (hg : G.LexAt u d s t)
    (h : F.Generate (fun v => (a v).ker) (u+d) (u+d+d) s t) :
    G.Detect (fun v => (a v).im) u (u+d) s t :=
  (ha.gap_detect hu hv hw hp hg).mp (ha.gap_of_generate hv hw hp hf h)

lemma generate_ker (hf : F.ExAt u d s t) (hg : G.LexAt u d s t)
    (h : G.Detect (fun v => (a v).im) u (u+d) s t) :
    F.Generate (fun v => (a v).ker) (u+d) (u+d+d) s t :=
  ha.generate_of_gap hv hw hf ((ha.gap_detect hu hv hw hp hg).mpr h)

/-- For a mono hom into lex: lex at source iff detection for the image. -/
lemma lexAt_iff_detect_im (hg : G.LexAt u d s t)
    (hm : (a u).Mono) (hm' : (a (u+d)).Mono) (hm'' : (a (u+d+d)).Mono) :
    F.LexAt u d s t ↔ G.Detect (fun v => (a v).im) u (u+d) s t := by
  rw [← ha.gap_detect hu hv hw hp hg, gap_top hm' hm'']
  exact ⟨LexAt.exact, fun h => ⟨ha.mono_col hu hv hp hm hg.mono, h⟩⟩

/-- For an epi hom from lex: lex at target follows from kernel detection and generation. -/
lemma lexAt_of_ker (hf : F.LexAt u d s t)
    (he : (a u).Epi) (he' : (a (u+d)).Epi)
    (hd : F.Detect (fun v => (a v).ker) u (u+d) s t)
    (hg : F.Generate (fun v => (a v).ker) (u+d) (u+d+d) s t) :
    G.LexAt u d s t :=
  ⟨(ha.detect_ker_iff_mono hu hv hp he).mp hd,
    (ha.gap_bot hu hv hw hp he he').mp (ha.gap_of_generate hv hw hp hf hg)⟩

lemma generate_ker_of_lexAt (hf : F.ExAt u d s t)
    (he : (a u).Epi) (he' : (a (u+d)).Epi)
    (hg : G.LexAt u d s t) :
    F.Generate (fun v => (a v).ker) (u+d) (u+d+d) s t :=
  ha.generate_of_gap hv hw hf ((ha.gap_bot hu hv hw hp he he').mpr hg.exact)

end HomOn

end OAI.NumberTheory.BSD.RADCOM.Pen
