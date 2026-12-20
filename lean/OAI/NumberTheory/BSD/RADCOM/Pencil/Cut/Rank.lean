module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.RankDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.MonoBin
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects

/-!
# Rank variation in pencil modules

* Monotonicity in any separated module (via `Separated.expands`,
  also used for calls).
* Square convexity in a lex module, affinity in an ex module.
* Applications to cuts.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {u d : HMat ℕ} {s t : T.A}

lemma Separated.expands (h : F.Separated)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    Expands (F.obj u) (F.map u (u+d) s) (F.map u (u+d) t) := by
  let σ : F.dom → F.dom := fun i => ⟨i+d, h.add_step i.2 hon hd⟩
  have b : MonoBin (fun i : F.dom => F.obj i) σ
      (fun i => F.map i (i+d) s) (fun i => F.map i (i+d) t) := by
    refine ⟨fun i => F.map_on .., fun i => F.map_on .., fun i => ?_, fun i => ?_⟩
    · rw [h.map_comp i.2 (σ i).2 (σ (σ i)).2 (hp.right_at _) (hp.left_at _),
        h.map_comp i.2 (σ i).2 (σ (σ i)).2 (hp.left_at _) (hp.right_at _), mul_comm]
    · exact (col_mono_iff).mp (h.mono i.2 hon hd hp) _
  exact b.expands ⟨u, hu⟩

lemma Separated.rank_le [T.Laws] (h : F.Separated) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    ℓ.obj (F.obj u) ≤ ℓ.obj (F.obj (u+d)) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  exact (h.expands hu hon hd hp).obj_le (F.map_on ..) (F.map_on ..)
    (hl hu) (hl (h.add_step hu hon hd))

lemma Separated.rank_mono [Steps] [T.Laws] (h : F.Separated) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ.obj (F.obj u)) F.dom :=
  fun _ hu _ hv huv => h.walk (P := fun x => _ ≤ ℓ.obj (F.obj x)) hu hv huv le_rfl
    (fun _ hw _ hon hd ih => ih.trans (h.rank_le hl (h.add_step hw hon hd) hon hd))

lemma IsLocal.rank_nonneg (hl : F.IsLocal ℓ) (hu : u ∈ F.dom) :
    0 ≤ ℓ.obj (F.obj u) := ℓ.nonneg (hl hu)

lemma LexAt.rank (h : F.LexAt u d s t) (hl : ℓ.Local (F.obj (u+d)).full) :
    ℓ.obj (F.obj u) + ℓ.arr (F.row u d s t) = 2 * ℓ.obj (F.obj (u+d)) := by
  have eq := ℓ.exact h.exact (by simpa using hl.plus hl)
  rw [ℓ.arr_of_mono h.mono (ℓ.local_of_mono h.mono (by simpa using hl.plus hl)), src_col,
    src_row, ℓ.obj_plus hl hl, ← two_mul] at eq
  exact eq

lemma LexAt.rank_le (h : F.LexAt u d s t) (hl : ℓ.Local (F.obj (u+d)).full)
    (hr : ℓ.Local (F.obj (u+d+d)).full) :
    2 * ℓ.obj (F.obj (u+d)) ≤ ℓ.obj (F.obj u) + ℓ.obj (F.obj (u+d+d)) := by
  rw [← h.rank hl, ← F.tgt_row u d s t]
  exact add_le_add le_rfl (ℓ.arr_le_tgt (by simpa using hr))

lemma LexAt.ex_of_rank [ℓ.Strict] (h : F.LexAt u d s t)
    (hl : ℓ.Local (F.obj (u+d)).full) (hr : ℓ.Local (F.obj (u+d+d)).full)
    (he : ℓ.obj (F.obj u) + ℓ.obj (F.obj (u+d+d)) ≤ 2 * ℓ.obj (F.obj (u+d))) :
    F.ExAt u d s t := by
  refine ⟨h.exact, h.mono, ℓ.epi_of_le (by simpa using hr) ?_⟩
  rw [F.tgt_row, ← add_le_add_iff_left (ℓ.obj (F.obj u)), h.rank hl]
  exact he

lemma ExAt.rank (h : F.ExAt u d s t) (hl : ℓ.Local (F.obj (u+d)).full) :
    ℓ.obj (F.obj u) + ℓ.obj (F.obj (u+d+d)) = 2 * ℓ.obj (F.obj (u+d)) := by
  simpa only [two_mul, src_col, tgt_row, src_row, ℓ.obj_plus hl hl] using
    ℓ.shortExact h (by simpa using hl.plus hl)

lemma Lex.rank_convex [T.Laws] (h : F.Lex) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    2 * ℓ.obj (F.obj (u+d)) ≤ ℓ.obj (F.obj u) + ℓ.obj (F.obj (u+d+d)) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  have hv := h.add_step hu hon hd
  exact (h.lexAt hu hon hd hp).rank_le (hl hv) (hl (h.add_step hv hon hd))

lemma Ex.rank_affine [T.Laws] (h : F.Ex) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    ℓ.obj (F.obj u) + ℓ.obj (F.obj (u+d+d)) = 2 * ℓ.obj (F.obj (u+d)) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  exact ExAt.rank (h.exAt hu hon hd hp) (hl (h.add_step hu hon hd))

lemma Lex.ex_of_rank [ℓ.Strict] (h : F.Lex) (hl : F.IsLocal ℓ)
    (he : ∀ u ∈ F.dom, ∀ d : HMat ℕ, d.On F.supp → d.Step →
      ℓ.obj (F.obj u) + ℓ.obj (F.obj (u+d+d)) ≤ 2 * ℓ.obj (F.obj (u+d))) :
    F.Ex := by
  refine ⟨h, ?_⟩
  intro u d s t hu hon hd hp
  have hv := h.add_step hu hon hd
  exact ((h.lexAt hu hon hd hp).ex_of_rank (hl hv) (hl (h.add_step hv hon hd))
    (he u hu d hon hd)).epi

variable {X Y : HMat ℕ → C.Cut}

namespace IsLocal

variable (hl : F.IsLocal ℓ)
include hl

lemma over {D} (hD : D ⊆ F.dom) : (F.over D).IsLocal ℓ :=
  fun _ hu => hl (hD hu)

lemma slice (S) (d) : (F.slice S d).IsLocal ℓ :=
  fun _ hu => hl hu.2

lemma shift (d) : (F.shift d).IsLocal ℓ :=
  hl.slice ..

lemma pull (S P b) : (F.pull S P b).IsLocal ℓ :=
  fun _ hu => hl hu.2

lemma sub [C.Reg] (X) : (F.sub X).IsLocal ℓ := fun u hu => (hl hu).sub (X u)

lemma quot [C.Coker] (X) : (F.quot X).IsLocal ℓ := fun u hu => (hl hu).quot (X u)

lemma cell [C.Ab] (X Y) : (F.cell X Y).IsLocal ℓ := fun u hu => (hl hu).cell (X u) (Y u)

lemma cut (hx : F.Stable X) (hu : u ∈ F.dom) : ℓ.Local (X u) :=
  (hl hu).of_le (hx.le hu)

lemma cut_nonneg (hx : F.Stable X) (hu : u ∈ F.dom) : 0 ≤ ℓ (X u) :=
  ℓ.nonneg (hl.cut hx hu)

lemma cut_le (hx : F.Stable X) (hu : u ∈ F.dom) : ℓ (X u) ≤ ℓ.obj (F.obj u) :=
  ℓ.mono (hl hu) (hx.le hu)

lemma rank_sub [C.Reg] (hx : F.Stable X) (hu : u ∈ F.dom) :
    ℓ.obj ((F.sub X).obj u) = ℓ (X u) :=
  ℓ.obj_sub (hl.cut hx hu) (hx.le hu)

lemma rank_quot [C.Coker] (hx : F.Stable X) (hu : u ∈ F.dom) :
    ℓ.obj ((F.quot X).obj u) = ℓ.obj (F.obj u) - ℓ (X u) :=
  ℓ.obj_quot (hl hu) (hx.le hu)

lemma cell_gap [C.Ab] (hy : F.Stable Y) (hu : u ∈ F.dom) :
    ℓ.obj ((F.cell X Y).obj u) = ℓ.gap (Y u) (X u) :=
  ℓ.cell_gap _ (hl.cut hy hu) (hy.le hu)

lemma rank_cell [C.Ab] (hy : F.Stable Y) (hu : u ∈ F.dom) (hle : X u ≤ Y u) :
    ℓ.obj ((F.cell X Y).obj u) = ℓ (Y u) - ℓ (X u) :=
  ℓ.obj_cell hle (hl.cut hy hu) (hy.le hu)

end IsLocal

section Monotone

variable [Steps] [T.Laws]

lemma Stable.rank_mono (hx : F.Stable X) (hf : F.Separated) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ (X u)) F.dom := by
  intro u hu v hv huv
  apply hf.walk (P := fun v => ℓ (X u) ≤ ℓ (X v)) hu hv huv le_rfl
  intro w hw d hon hd ih
  replace hw := hf.add_step hw hon hd
  have hv' := hf.add_step hw hon hd
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  exact ih.trans ((hf.expands hw hon hd hp ℓ (hl.cut hx hw) (hx.le hw)).trans
    (ℓ.mono (hl.cut hx hv') (sup_le (hx.action hw hv' (hp.left_at _))
      (hx.action hw hv' (hp.right_at _)))))

lemma LexCut.corank_mono [C.Coker]
    (hx : F.LexCut X) (hf : F.Separated) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ.obj (F.obj u) - ℓ (X u)) F.dom := by
  intro u hu v hv huv
  simp only [← hl.rank_quot hx.toStable hu, ← hl.rank_quot hx.toStable hv]
  exact (hx.quot hf).rank_mono (hl.quot X) hu hv huv

lemma LexCut.gap_mono [C.Ab] (hx : F.LexCut X) (hy : F.Stable Y)
    (hf : F.Separated) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ.gap (Y u) (X u)) F.dom := by
  intro u hu v hv huv
  dsimp
  rw [← hl.cell_gap hy hu, ← hl.cell_gap hy hv]
  exact (hx.cell hy hf).rank_mono (hl.cell X Y) hu hv huv

lemma LexCut.distance_mono [C.Ab] (hx : F.LexCut X) (hy : F.LexCut Y)
    (hf : F.Separated) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ.d1 (X u) (Y u)) F.dom :=
  fun _ hu _ hv huv => add_le_add (hy.gap_mono hx.toStable hf hl hu hv huv)
    (hx.gap_mono hy.toStable hf hl hu hv huv)

end Monotone

lemma LexCut.rank_convex [C.Reg] [T.Laws]
    (h : F.LexCut X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    2 * ℓ (X (u+d)) ≤ ℓ (X u) + ℓ (X (u+d+d)) := by
  have hv := hf.add_step hu hon hd
  rw [← hl.rank_sub h.toStable hu, ← hl.rank_sub h.toStable hv,
    ← hl.rank_sub h.toStable (hf.add_step hv hon hd)]
  exact (h.sub hf).rank_convex (hl.sub X) hu hon hd

lemma FlatCut.rank_affine [C.Reg] [T.Laws]
    (h : F.FlatCut X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    ℓ (X u) + ℓ (X (u+d+d)) = 2 * ℓ (X (u+d)) := by
  have hv := hf.add_step hu hon hd
  rw [← hl.rank_sub h.toStable hu, ← hl.rank_sub h.toStable hv,
    ← hl.rank_sub h.toStable (hf.add_step hv hon hd)]
  exact (h.sub hf).rank_affine (hl.sub X) hu hon hd

lemma LexCut.flatCut_of_rank [C.Reg] [T.BasicLaws] [ℓ.Strict]
    (hx : F.LexCut X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (he : ∀ u ∈ F.dom, ∀ d : HMat ℕ, d.On F.supp → d.Step →
      ℓ (X u) + ℓ (X (u+d+d)) ≤ 2 * ℓ (X (u+d))) :
    F.FlatCut X := by
  apply hf.flatCut_of_sub hx.toStable
  apply (hx.sub hf).ex_of_rank (hl.sub X)
  intro u hu d hon hd
  have hv := hf.add_step hu hon hd
  rw [hl.rank_sub hx.toStable hu, hl.rank_sub hx.toStable hv,
    hl.rank_sub hx.toStable (hf.add_step hv hon hd)]
  exact he u hu d hon hd

namespace HomOn

variable {G : Pen T C} {a : HMat ℕ → C.Arr} (ha : F.HomOn G a F.dom)
include ha

lemma image_rank (hl : F.IsLocal ℓ) (hu : u ∈ F.dom) :
    ℓ.arr (a u) = ℓ.obj (F.obj u) - ℓ (a u).ker := by
  rw [← (ha.on hu).src, eq_sub_iff_add_eq]
  exact ℓ.arr_add_ker _ (by rw [(ha.on hu).src]; exact hl hu)

variable [T.Laws]

lemma image_concave [C.Reg]
    (hf : F.Ex) (hg : G.Separated) (hD : F.dom ⊆ G.dom) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) :
    ℓ.arr (a u) + ℓ.arr (a (u+d+d)) ≤ 2 * ℓ.arr (a (u+d)) := by
  have hv := hf.add_step hu hon hd
  rw [ha.image_rank hl hu, ha.image_rank hl (hf.add_step hv hon hd), ha.image_rank hl hv,
    sub_add_sub_comm, hf.rank_affine hl hu hon hd, mul_sub]
  exact sub_le_sub le_rfl ((ha.lexCut_ker hg hD).rank_convex hf.toLex hl hu hon hd)

variable [Steps]

lemma ker_mono (hf : F.Separated) (hg : G.Separated) (hD : F.dom ⊆ G.dom) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ (a u).ker) F.dom :=
  (ha.lexCut_ker hg hD).rank_mono hf hl

lemma image_mono [C.Coker]
    (hf : F.Separated) (hg : G.Separated) (hD : F.dom ⊆ G.dom) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ.arr (a u)) F.dom := by
  intro u hu v hv huv
  dsimp
  rw [ha.image_rank hl hu, ha.image_rank hl hv]
  exact (ha.lexCut_ker hg hD).corank_mono hf hl hu hv huv

end HomOn

end OAI.NumberTheory.BSD.RADCOM.Pen
