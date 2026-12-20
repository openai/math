module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Gear
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Pencil row and column internalized

A width-dependent matrix gear on a pencil makes it possible to fit
a row or column operator internally on its objects. For an invariant
flat cut X we compute both images exactly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen

/-- Data set for one probe. -/
structure Turn (T : Tower) (C : Sheet) where
  d : HMat ℕ
  s : T.A
  t : T.A
  g : HMat ℕ → Gear C

namespace Turn

variable {T : Tower} {C : Sheet} (p : Turn T C) (F : Pen T C)

/-- The internal row arrow. -/
def row (u : HMat ℕ) : C.Arr :=
  -(F.map u (u+p.d) p.t ⊚ (p.g u).e false false) +
    (F.map u (u+p.d) p.s ⊚ (p.g u).e false true)

/-- The internal column arrow. -/
def col (u : HMat ℕ) : C.Arr :=
  (F.map u (u+p.d) p.s ⊚ (p.g u).e false false) +
    (F.map u (u+p.d) p.t ⊚ (p.g u).e true false)

/-- The plus event: primal kernel. -/
def plus (u : HMat ℕ) : C.Cut :=
  (p.row F u).ker

structure Valid : Prop where
  step : p.d.Step
  on : p.d.On F.supp
  pencil : T.Pencil p.d p.s p.t
  gear {u} : u ∈ F.dom → (p.g u).On (F.obj u)
  square {u v r} : u ∈ F.dom → v ∈ F.dom → r ∈ T.H (v-u) →
    (p.g u).Square (p.g v) (F.map u v r)

def Stable (X : HMat ℕ → C.Cut) : Prop :=
  ∀ ⦃u⦄, u ∈ F.dom → (p.g u).Stable (X u)

namespace Valid

open Arr

variable {p F} {u v : HMat ℕ} {X : HMat ℕ → C.Cut}

theorem over (k : p.Valid F) {D} (h : D ⊆ F.dom) : p.Valid (F.over D) where
  step := k.step
  on := k.on
  pencil := k.pencil
  gear hu := k.gear (h hu)
  square hu hv := k.square (h hu) (h hv)

variable (k : p.Valid F) (hf : F.Ex)
include k

theorem full : p.Stable F F.full := fun _ hu => (k.gear hu).stable

theorem width : p.d.Width F.supp := k.step.width k.on

include hf in
theorem add (hu : u ∈ F.dom) : u+p.d ∈ F.dom := hf.add_step hu k.on k.step

theorem row_on (hu : u ∈ F.dom) :
    p.row F u :ₒ F.obj u ⟶ F.obj (u+p.d) := by simp [Turn.row, (k.gear hu).src]

theorem col_on (hu : u ∈ F.dom) :
    p.col F u :ₒ F.obj u ⟶ F.obj (u+p.d) := by simp [Turn.col, (k.gear hu).src]

theorem row_apply (hu : u ∈ F.dom) (x) : p.row F u x =
    -(F.map u (u+p.d) p.t ((p.g u).e false false x)) +
     F.map u (u+p.d) p.s ((p.g u).e false true x) := by
  rw [Turn.row, add_apply]
  · rfl
  · simp [(k.gear hu).src]

theorem col_apply (hu : u ∈ F.dom) (x) : p.col F u x =
    F.map u (u+p.d) p.s ((p.g u).e false false x) +
    F.map u (u+p.d) p.t ((p.g u).e true false x) := by
  rw [Turn.col, add_apply]
  · rfl
  · simp [(k.gear hu).src]

theorem s_mem (u) : p.s ∈ T.H (u+p.d-u) := by simpa using k.pencil.left

theorem t_mem (u) : p.t ∈ T.H (u+p.d-u) := by simpa using k.pencil.right

include hf

theorem sq_s (hu : u ∈ F.dom) :
    (p.g u).Square (p.g (u+p.d)) (F.map u (u+p.d) p.s) :=
  k.square hu (k.add hf hu) (k.s_mem u)

theorem sq_t (hu : u ∈ F.dom) :
    (p.g u).Square (p.g (u+p.d)) (F.map u (u+p.d) p.t) :=
  k.square hu (k.add hf hu) (k.t_mem u)

theorem row_fix (hu : u ∈ F.dom) (x) :
    (p.g (u+p.d)).e false false (p.row F u x) = p.row F u x := by
  rw [k.row_apply hu, map_add, map_neg, (k.sq_t hf hu).apply_eq,
    (k.sq_s hf hu).apply_eq, (k.gear hu).comp_apply, (k.gear hu).comp_apply]

theorem row_le (h : F.Stable X) (a : p.Stable F X)
    (hu : u ∈ F.dom) :
    (p.row F u).map (X u) ≤ X (u+p.d) := by
  refine map_le_iff.mpr fun x hx => ?_
  rw [k.row_apply hu]
  have hu' := k.add hf hu
  exact Cut.add_mem _ (Cut.neg_mem _ (h.maps hu hu' (k.t_mem u) ((a hu).act hx ..)))
    (h.maps hu hu' (k.s_mem u) ((a hu).act hx ..))

theorem col_le (h : F.Stable X) (a : p.Stable F X)
    (hu : u ∈ F.dom) :
    (p.col F u).map (X u) ≤ X (u+p.d) := by
  refine map_le_iff.mpr fun x hx => ?_
  rw [k.col_apply hu]
  have hu' := k.add hf hu
  exact Cut.add_mem _ (h.maps hu hu' (k.s_mem u) ((a hu).act hx ..))
    (h.maps hu hu' (k.t_mem u) ((a hu).act hx ..))

theorem col_e11 (hu : u ∈ F.dom) (x) :
    (p.g (u+p.d)).e false false (p.col F u x) =
      F.map u (u+p.d) p.s ((p.g u).e false false x) := by
  rw [k.col_apply hu, map_add, (k.sq_s hf hu).apply_eq, (k.sq_t hf hu).apply_eq,
    (k.gear hu).comp_apply, (k.gear hu).cross0, map_zero, add_zero]

theorem col_e12 (hu : u ∈ F.dom) (x) :
    (p.g (u+p.d)).e false true (p.col F u x) =
      F.map u (u+p.d) p.t ((p.g u).e false false x) := by
  rw [k.col_apply hu, map_add, (k.sq_s hf hu).apply_eq, (k.sq_t hf hu).apply_eq,
    (k.gear hu).cross1, map_zero, zero_add, (k.gear hu).comp_apply]

theorem row_col (hu : u ∈ F.dom) (x) :
    p.row F (u+p.d) (p.col F u x) = 0 := by
  rw [k.row_apply (k.add hf hu), k.col_e11 hf hu, k.col_e12 hf hu,
    (hf.lexAt hu k.on k.step k.pencil).comm, neg_add_cancel]

theorem col_le_plus (hu : u ∈ F.dom) (U) :
    (p.col F u).map U ≤ p.plus F (u+p.d) := by
  refine map_le_iff.mpr fun x _ => mem_ker.mpr ⟨?_, k.row_col hf hu x⟩
  rw [(k.row_on (k.add hf hu)).src]
  exact (k.col_on hu).apply_mem x

theorem col_map (h : F.LexCut X) (a : p.Stable F X)
    (hu : u ∈ F.dom) :
    (p.col F u).map (X u) = X (u+p.d) ⊓ p.plus F (u+p.d) := by
  apply le_antisymm (le_inf (k.col_le hf h.toStable a hu) (k.col_le_plus hf hu _))
  intro x hx
  obtain ⟨hx, hz⟩ := Cut.mem_inf.mp hx
  have hu' := k.add hf hu
  have e := (mem_ker.mp hz).2
  rw [k.row_apply hu', neg_add_eq_zero] at e
  have h1 := (a hu').act hx false false
  have h2 := (a hu').act hx false true
  obtain ⟨z, hz, hzs, hzt⟩ :=
    (hf.lexAt hu k.on k.step k.pencil).lift (h.le hu' h1) (h.le hu' h2) e
  refine mem_map.mpr ⟨z, detect_iff.mp (h.detect hu hu' k.step k.pencil) z hz
    (by rwa [hzs]) (by rwa [hzt]), ?_⟩
  rw [k.col_apply hu, ← (k.sq_s hf hu).apply_eq, ← (k.sq_t hf hu).apply_eq,
    hzs, hzt, (k.gear hu').comp_apply, (k.gear hu').comp_apply]
  exact (k.gear hu').sum (h.le hu' hx)

theorem im_col (hu : u ∈ F.dom) :
    (p.col F u).im = p.plus F (u+p.d) := by
  rw [im, (k.col_on hu).src, ← Pen.full, k.col_map hf F.lexCut_full k.full hu, inf_eq_right]
  simpa [plus, Pen.full, (k.row_on (k.add hf hu)).src] using ker_le_full (p.row F (u+p.d))

theorem row_map (h : F.FlatCut X) (a : p.Stable F X)
    (hu' : u-p.d ∈ F.dom) :
    (p.row F u).map (X u) = ((p.g (u+p.d)).e false false).map (X (u+p.d)) := by
  have hu := k.add hf hu'
  rw [sub_add_cancel] at hu
  apply le_antisymm
  · exact map_le_iff.mpr fun x hx =>
      mem_map.mpr ⟨_, map_le_iff.mp (k.row_le hf h.toStable a hu) x hx, k.row_fix hf hu x⟩
  refine map_le_iff.mpr fun z hz => ?_
  have hg : F.Generate X u (u+p.d) p.s p.t := by
    have := h.generate hu' (k.add hf hu') (k.add hf (k.add hf hu')) k.step k.pencil
    rwa [sub_add_cancel] at this
  obtain ⟨x, hx, y, hy, rfl⟩ := generate_iff.mp hg z hz
  refine mem_map.mpr ⟨_, Cut.sub_mem _ ((a hu).act hx true false) ((a hu).act hy false false), ?_⟩
  have g := k.gear hu
  rw [map_add, (k.sq_s hf hu).apply_eq, (k.sq_t hf hu).apply_eq, map_sub, k.row_apply hu,
    k.row_apply hu, g.cross0, g.cross1, g.comp_apply, g.comp_apply, map_zero, map_zero]
  abel

theorem row_comap (h : F.FlatCut X) (a : p.Stable F X)
    (hu' : u-p.d ∈ F.dom) :
    (p.row F u).comap (X (u+p.d)) = p.plus F u ⊔ X u := by
  have hu : u ∈ F.dom := by simpa using k.add hf hu'
  have eq := comap_map (p.row F u) (X u)
  rw [(k.row_on hu).src, inf_eq_left.mpr (h.le hu)] at eq
  rw [plus, ← eq]
  apply le_antisymm _ (comap_mono _ (k.row_le hf h.toStable a hu))
  rw [k.row_map hf h a hu']
  intro x hx
  obtain ⟨hx1,hx2⟩ := mem_comap.mp hx
  exact mem_comap.mpr ⟨hx1, mem_map.mpr ⟨_,hx2,k.row_fix hf hu x⟩⟩

open OAI.NumberTheory.HeckeWeil.AR in
/-- Colength for an intersection event with Plus. -/
theorem plus_half [C.Length] (h : F.FlatCut X) (a : p.Stable F X)
    (hu' : u-p.d ∈ F.dom) :
    (F.obj u).rk - len (p.plus F u ⊔ X u) =
      ((F.obj (u+p.d)).rk - len (X (u+p.d))) / 2 := by
  have hu : u ∈ F.dom := by simpa using k.add hf hu'
  have hv := k.add hf hu
  have h1 := len_map_add (p.row F u) (U := X u) (by rw [(k.row_on hu).src]; exact h.le hu)
  rw [k.row_map hf h a hu', (k.gear hv).half (a hv) (h.le hv)] at h1
  have h2 := len_map_add (p.row F u) (U := F.full u) (by rw [(k.row_on hu).src]; exact le_rfl)
  rw [k.row_map hf hf.flatCut_full k.full hu', (k.gear hv).half (k.full hv) le_rfl,
    inf_eq_right.mpr (by
      rw [Pen.full, ← (k.row_on hu).src]; exact ker_le_full _)] at h2
  change len (F.full u) - len ((p.row F u).ker ⊔ _) = (len (F.full (u+p.d)) - _) / 2
  rw [sup_comm]
  linarith [len_val (X u) (p.row F u).ker]

omit hf in
theorem le (hu : u ∈ F.dom) : p.plus F u ≤ (F.obj u).full := by
  rw [plus, ← (k.row_on hu).src]; exact ker_le_full _

private theorem square_aux (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    {r m} (hr : r ∈ T.H (v-u)) (hm : m ∈ T.H p.d) (i j x) :
    F.map v (v+p.d) m ((p.g v).e i j (F.map u v r x)) =
      F.map (u+p.d) (v+p.d) r (F.map u (u+p.d) m ((p.g u).e i j x)) := by
  rw [(k.square hu hv hr).apply_eq, ← comp_apply, ← comp_apply (F.map (u+p.d) _ _),
    hf.map_comp hu hv (k.add hf hv) hr (by simpa),
    hf.map_comp hu (k.add hf hu) (k.add hf hv) (by simpa) (by simpa),
    mul_comm m r]

theorem row_square (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    {r} (hr : r ∈ T.H (v-u)) (x) :
    p.row F v (F.map u v r x) =
      F.map (u+p.d) (v+p.d) r (p.row F u x) := by
  rw [k.row_apply hu, k.row_apply hv, map_add, map_neg,
    k.square_aux hf hu hv hr k.pencil.right, k.square_aux hf hu hv hr k.pencil.left]

theorem col_square (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    {r} (hr : r ∈ T.H (v-u)) (x) :
    p.col F v (F.map u v r x) =
      F.map (u+p.d) (v+p.d) r (p.col F u x) := by
  rw [k.col_apply hu, k.col_apply hv, map_add,
    k.square_aux hf hu hv hr k.pencil.left, k.square_aux hf hu hv hr k.pencil.right]

theorem plus_stable : F.Stable (p.plus F) where
  le := k.le
  action {u v r} hu hv hr := by
    refine map_le_iff.mpr fun x hx => mem_ker.mpr ⟨?_, ?_⟩
    · rw [(k.row_on hv).src]; exact (F.map_on ..).apply_mem x
    · rw [k.row_square hf hu hv hr, (mem_ker.mp hx).2, map_zero]

theorem stable_plus {q : Turn T C} (hq : q.Valid F)
    (a : ∀ u ∈ F.dom, (p.g u).Comm (q.g u)) :
    q.Stable F (p.plus F) := by
  intro u hu i j
  refine map_le_iff.mpr fun x hx => mem_ker.mpr ⟨?_, ?_⟩
  · rw [(k.row_on hu).src]; exact ((hq.gear hu).atObj i j).apply_mem x
  · have eq (i' j') : (p.g u).e i' j' ((q.g u).e i j x) =
        (q.g u).e i j ((p.g u).e i' j' x) := by
      rw [← comp_apply, a u hu, comp_apply]
    rw [k.row_apply hu, eq, eq, ← (hq.square hu (k.add hf hu) (k.t_mem u)).apply_eq,
      ← (hq.square hu (k.add hf hu) (k.s_mem u)).apply_eq,
      ← map_neg, ← map_add, ← k.row_apply hu, (mem_ker.mp hx).2, map_zero]

end Valid

section push

variable {D : Sheet} (η : C.Map D)

def push : Turn T D where
  d := p.d
  s := p.s
  t := p.t
  g u := (p.g u).push η

@[simp] theorem push_d : (p.push η).d = p.d := rfl

variable {p F} [η.Total]

theorem Valid.push (k : p.Valid F) :
    (p.push η).Valid (F.push η) where
  step := k.step
  on := k.on
  pencil := k.pencil
  gear hu := (k.gear hu).push η
  square hu hv hr := (k.square hu hv hr).push η (k.gear hu) (k.gear hv) (F.map_on ..)

theorem Valid.row_push (k : p.Valid F) {u} (hu : u ∈ F.dom) :
    (p.push η).row (F.push η) u = η.arr (p.row F u) := by
  rw [row, row, η.arr_addT, η.arr_negT, η.arr_compT, η.arr_compT]
  · rfl
  all_goals simp [(k.gear hu).src, (k.gear hu).tgt]

theorem Valid.col_push (k : p.Valid F) {u} (hu : u ∈ F.dom) :
    (p.push η).col (F.push η) u = η.arr (p.col F u) := by
  rw [col, col, η.arr_addT, η.arr_compT, η.arr_compT]
  · rfl
  all_goals simp [(k.gear hu).src, (k.gear hu).tgt]

end push
end Turn
end OAI.NumberTheory.BSD.RADCOM.Trials
