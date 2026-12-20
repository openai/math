module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Pattern
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Rect
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.C07.A.RectBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul

/-!
# Packet plots

Abstract nets on positive diagonal widths, in a pencil over a sheet.
Packets compatible with pencil maps; column detection on axis of motion
at rational depths below width. We obtain PEC patterns for rectangles.

Designed for both generic slot pencils and their reductions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint
open Sheet Pen HMat Cones

abbrev Axis := ℕ ⊕ ℕ

abbrev inc (i : Axis) := diagId {sumAxis i}

abbrev shape (y z : Finset ℕ) (D : HMat ℕ) : Shape :=
  .diag y z (.diagOn y D.diagonal) (.diagOn z D.diagonal)

variable {Λ : Type} {T : Tower} {C : Sheet} [C.Linear KB]

section

variable (y z : Finset ℕ) (ℓ : C.LocLen) (c : ℝ) (m : Pairing Λ)
  (F : Box → Pen T C) (ρ : Box → Box → HMat ℕ → C.Arr)
  (n : Box → HMat ℕ → Net Λ C.Cut)

structure Plot : Prop where
  disj : Disjoint y z
  pairs : m.Valid y z

  pd (B) : (F B).PD (y ∪ z)
  loc (B) : (F B).IsLocal ℓ

  hom {A B} : A ≤ B → (F B).Hom (F A) (ρ B A)
  epi {A B} : A ≤ B → ∀ D, (ρ B A D).Epi
  comp {R A B} : R ≤ A → A ≤ B → ∀ D, ρ A R D ⊚ ρ B A D = ρ B R D

  law {D : HMat ℕ} : D.DP (y ∪ z) → ∀ B,
    (n B D).Law B (shape y z D) ℓ (c * ∏ i ∈ y ∪ z, D.diagonal i) m
  lo {D : HMat ℕ} : D.DP (y ∪ z) → ∀ B, (n B D).lo = ⊥
  hi {D : HMat ℕ} : D.DP (y ∪ z) → ∀ B, (n B D).hi = ((F B).obj D).full
  box {A B} {D : HMat ℕ} : D.DP (y ∪ z) → A ≤ B →
    (n B D).box A = (ρ B A D).ker

  res {A B j} {D : HMat ℕ} : D.DP (y ∪ z) → A ≤ B → j ∈ y.disjSum z →
    ∀ g b, (ρ B A D).map ((n B D).packet j g b) ≤ (n A D).packet j g b
  axis {i j} {D : HMat ℕ} {q : ℚ} {a} : D.DP (y ∪ z) → i ∈ y.disjSum z →
    0 < q → a ∈ T.H (q • inc i) → j ∈ y.disjSum z → ∀ B g b,
    ((F B).map D (D + q • inc i) a).map ((n B D).packet j g b) ≤
      (n B (D + q • inc i)).packet j g b
  detect {i} {D : HMat ℕ} {a b} {q : ℚ} : D.DP (y ∪ z) → i ∈ y.disjSum z →
    T.Pencil (inc i) a b → 0 < q → q < D.diagonal (sumAxis i) → ∀ B g,
    (F B).Detect (fun E => (n B E).packet i g q) D (D + inc i) a b

end

variable {y z : Finset ℕ} {ℓ : C.LocLen} {c : ℝ} {m : Pairing Λ}
  {F : Box → Pen T C} {ρ : Box → Box → HMat ℕ → C.Arr}
  {n : Box → HMat ℕ → Net Λ C.Cut}
variable {A B : Box} {D E : HMat ℕ} {r : Rect Λ}
variable {i j : Axis} {a b : T.A}

theorem width (D : HMat ℕ) (hi : i ∈ y.disjSum z) :
    (shape y z D).width i = D.diagonal (sumAxis i) := by
  cases i <;> simp [shape, Shape.width, Shape.diag, sumAxis] at *
  all_goals simp [diagonal_diagOn, hi]

theorem axis_exists {k} (hk : k ∈ y ∪ z) :
    ∃ i ∈ y.disjSum z, k = sumAxis i := by
  rcases Finset.mem_union.mp hk with h|h
  · exact ⟨.inl k, by simpa, rfl⟩
  · exact ⟨.inr k, by simpa, rfl⟩

theorem dp_inc (hd : D.DP (y ∪ z)) (hi : i ∈ y.disjSum z) :
    (D + inc i).DP (y ∪ z) := by
  simpa using hd.step (axis_mem hi) zero_le_one

namespace Plot

variable (p : Plot y z ℓ c m F ρ n)
include p

theorem on_res (hb : A ≤ B) (hd : D.DP (y ∪ z)) :
    ρ B A D :ₒ (F B).obj D ⟶ (F A).obj D :=
  (p.hom hb).on ⟨diag_sub (p.pd B) hd,diag_sub (p.pd A) hd⟩

private theorem fans (hd : D.DP (y ∪ z)) (B) :
    IsFanFam ⊥ ((F B).obj D).full (y.disjSum z) (shape y z D).width (n B D).packet :=
  p.lo hd B ▸ p.hi hd B ▸ (p.law hd B).fans

private theorem bound (hd : D.DP (y ∪ z)) (hr : r.Valid B (y.disjSum z)) :
    (n B D).anyRect r ≤ ((F B).obj D).full :=
  p.hi hd B ▸ ((p.law hd B).anyRect_mem hr).2

variable [Infinite Λ]

/-- Pullback of a rectangle from another box. -/
theorem comap_rect (hd : D.DP (y ∪ z)) (hab : A ≤ B) (hr : r.Valid A (y.disjSum z)) :
    (ρ B A D).comap ((n A D).anyRect r) = (n B D).anyRect r := by
  have on := p.on_res hab hd
  have ff : FanFamMap _ _ _ _ _ _ _ :=
    ⟨on, p.fans hd B, p.fans hd A, p.res hd hab⟩
  have st := (p.law hd A).stable hr.sub
  rw [p.lo hd, p.hi hd] at st
  rw [Net.anyRect, ff.comap_packetRect_base st hr.axes, p.box hd hr.sub,
    ← Arr.ker_comp (on.tgt.trans (p.on_res hr.sub hd).src.symm), p.comp hr.sub hab,
    ← p.box hd (hr.sub.trans hab)]
  rfl

/-- Transfer a pencil-comap test to the rectangle's own box. -/
private theorem transfer (hd : D.DP (y ∪ z)) (he : E.DP (y ∪ z))
    (ha : a ∈ T.H (E-D)) (hr : r.Valid B (y.disjSum z)) :
    ((F B).map D E a).comap ((n B E).anyRect r) =
      (ρ B r.b D).comap (((F r.b).map D E a).comap ((n r.b E).anyRect r)) := by
  have h := (p.hom hr.sub).natural
    ⟨diag_sub (p.pd _) hd,diag_sub (p.pd _) hd⟩
    ⟨diag_sub (p.pd _) he,diag_sub (p.pd _) he⟩ ha
  have on := p.on_res hr.sub hd
  have on' := p.on_res hr.sub he
  rwₒ [← p.comap_rect he hr.sub (show r.Valid r.b _ from { hr with sub := le_rfl }),
    ← Arr.comap_comp, ← h, Arr.comap_comp]

private theorem carry {q : ℚ} (hd : D.DP (y ∪ z)) (hi : i ∈ y.disjSum z)
    (hq : 0 < q) (ha : a ∈ T.H (q • inc i)) (hr : r.Valid B (y.disjSum z)) :
    ((F B).map D (D + q • inc i) a).map ((n B D).anyRect r) ≤
      (n B (D + q • inc i)).anyRect r := by
  let he : (D + q • inc i).DP (y ∪ z) := hd.step (axis_mem hi) hq.le
  rw [Arr.map_le_iff_le_comap (by rw [src_map]; exact p.bound hd hr),
    p.transfer hd he (by simpa using ha) hr,
    ← p.comap_rect hd hr.sub (show r.Valid r.b _ from { hr with sub := le_rfl })]
  apply Arr.comap_mono
  refine Net.anyRect_le_iff.mpr ⟨?_,fun j hj => ?_⟩
  · rw [(p.law hd _).grid.root, p.lo hd]
    exact bot_le
  · have le := ((p.fans hd r.b).fan (hr.axes hj)).le_hi (r.g j) (r.d j)
    rw [← Arr.map_le_iff_le_comap (by rwa [src_map])]
    exact (p.axis hd hi hq ha (hr.axes hj) ..).trans (Net.le_anyRect hj)

/-! ## Detection -/

variable (hd : D.DP (y ∪ z)) (hi : i ∈ y.disjSum z) (hp : T.Pencil (inc i) a b)
include hd hi hp

/-- Test at every shallower rational depth: no ceiling on detection. -/
private theorem deep (B) (g : Λ) (t : ℝ) :
    (F B).Detect (fun E => (n B E).packet i g t) D (D + inc i) a b := by
  have law := p.law hd B
  dsimp only [Detect]
  refine (law.fan hi).le_packet_of_rat law.isRank.toIsStrictOn ?_ ?_
  · rw [p.hi hd]
    exact inf_le_left.trans (by wt)
  · rintro _ hq ⟨q,rfl⟩ hqt
    rw [width D hi] at hq
    apply le_trans _ (p.detect hd hi hp (q := q) (by exact_mod_cast hq.1) hq.2 B g)
    have anti := ((p.law (dp_inc hd hi) B).fan hi).anti g hqt.le
    exact inf_le_inf (Arr.comap_mono _ anti) (Arr.comap_mono _ anti)

omit hp [Infinite Λ] in
private theorem fixed (ha : a ∈ T.H (inc i))
    (hj : j ∈ y.disjSum z) (hne : j ≠ i) (B) :
    FanMap ((F B).obj D) ((F B).obj (D + inc i)) ((F B).map D (D + inc i) a)
      ((shape y z (D + inc i)).width j)
      ((n B D).packet j) ((n B (D + inc i)).packet j) where
  typed := (F B).map_on ..
  source := by
    have same : (shape y z (D + inc i)).width j = (shape y z D).width j := by
      have ne : sumAxis j ≠ sumAxis i := fun h => hne (axis_inj p.disj hj hi h)
      rw [width _ hj, width _ hj]
      simp [inc, diagonal_diagId, ne]
    rw [same]
    exact (p.fans hd B).fan hj
  target := (p.fans (dp_inc hd hi) B).fan hj
  map_le g t := by
    simpa using p.axis hd hi one_pos (a := a) (by simpa) hj B g t

/-- Two-arrow version of `IsFanFam.comap_packetRect_shorten`, for
the packet rectangle on its own box (no box term). -/
private theorem packet_test (B) (s : Finset Axis) (hs : s ⊆ y.disjSum z)
    (g : Axis → Λ) (t : Axis → ℝ) :
    (F B).Detect (fun E => packetRect ⊥ (n B E).packet s g t) D (D + inc i) a b := by
  dsimp only [Detect]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : s ⊆ {i}
    · rcases Finset.subset_singleton_iff.mp small with rfl|rfl
      · rw [packetRect_empty, packetRect_empty]
        apply le_trans _ (((p.fans hd B).fan hi).full (g i)).le
        apply le_trans _ (p.deep hd hi hp B ..)
        exact inf_le_inf (Arr.comap_mono _ bot_le) (Arr.comap_mono _ bot_le)
      · simp only [packetRect_singleton, sup_bot_eq]
        exact p.deep hd hi hp B ..
    obtain ⟨j,hj,hne⟩ := Finset.not_subset.mp small
    have sub := Finset.erase_ssubset hj
    have fy := p.fans (dp_inc hd hi) B
    have st := fy.packetRect_stable (hs hj) (fy.stable_lo.stable (hs hj))
      (sub.1.trans hs) (s.notMem_erase j) g t
    have r := p.fixed hd hi hp.left (hs hj) (by simpa using hne) B
    have r' := p.fixed hd hi hp.right (hs hj) (by simpa using hne) B
    rw [← Finset.insert_erase hj, packetRect_insert, packetRect_insert,
      sup_comm ((n B (D + inc i)).packet ..), sup_comm ((n B D).packet ..),
      r.comap_sup st, r'.comap_sup st,
      ← r.source.inf_sup (r.comap_stable st) (r'.comap_stable st)]
    exact sup_le_sup (ih _ sub (sub.1.trans hs)) le_rfl

private theorem detect_rect (hr : r.Valid B (y.disjSum z)) :
    (F B).Detect (fun E => (n B E).anyRect r) D (D + inc i) a b := by
  have he := dp_inc hd hi
  dsimp only [Detect]
  rw [p.transfer hd he (a := a) (by simpa using hp.left) hr,
    p.transfer hd he (a := b) (by simpa using hp.right) hr, ← Arr.comap_inf,
    ← p.comap_rect hd hr.sub (show r.Valid r.b _ from { hr with sub := le_rfl })]
  apply Arr.comap_mono
  rw [Net.anyRect, Net.anyRect, (p.law hd _).grid.root, (p.law he _).grid.root,
    p.lo hd, p.lo he]
  exact p.packet_test hd hi hp _ _ hr.axes ..

omit hd hi hp

theorem rect (hr : r.Valid B (y.disjSum z)) :
    Pattern (y ∪ z) (F B) ℓ r.Legal (fun D => (n B D).anyRect r) where
  pd := p.pd B
  loc := p.loc B
  valid := r.pdOpen_legal _
  legal := rect_nonempty hr
  le h := p.bound h hr
  axis h hk hq ha := by
    obtain ⟨_,hi,rfl⟩ := axis_exists hk
    exact p.carry h hi hq ha hr
  detect h hk hp := by
    obtain ⟨_,hi,rfl⟩ := axis_exists hk
    exact p.detect_rect h hi hp hr
  separate := separate_rect c p.disj hr fun D hd => by
    rw [LocLen.obj, ← p.hi hd, (p.law hd B).rank_anyRect hr]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [width D (hr.axes hj)]

end Plot
end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
