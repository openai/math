module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Narrow
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-! Objects semistable for a charge form a wide subcategory. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Charge
variable {C : Sheet}

/-- Semistable with total zero. -/
structure Balanced (q : C.Charge) (A : C.Ob) : Prop where
  obj : q.obj A = 0
  le {U} : U ≤ A.full → q U ≤ 0

variable {q : C.Charge} {A B : C.Ob} {f g : C.Arr} {U : C.Cut}

theorem balanced_zero (q : C.Charge) : q.Balanced 0 :=
  ⟨q.obj_zero, fun h => by simp at h; simp [h]⟩

namespace Balanced

theorem mono (h : q.Balanced f.tgt) (m : f.Mono) (e : q.obj f.src = 0) :
    q.Balanced f.src :=
  ⟨e, fun le => by rw [← q.map_mono_arr m le]; exact h.le (f.map_le_full _)⟩

theorem epi (h : q.Balanced f.src) (m : f.Epi) (e : q.obj f.tgt = 0) :
    q.Balanced f.tgt := by
  have p := q.arr_add_ker f
  rw [h.obj, q.arr_epi m, e, zero_add] at p
  refine ⟨e, ?_⟩
  intro U hu
  simpa [q.comap, m.im, inf_eq_right.mpr hu, p] using h.le (f.comap_le_full U)

theorem iso (h : q.Balanced f.src) (i : f.Iso) :
    q.Balanced f.tgt :=
  h.epi i.epi ((q.obj_iso i).symm.trans h.obj)

theorem ses (h : q.Balanced f.src) (k : q.Balanced g.tgt) (s : ShortExact f g) :
    q.Balanced f.tgt := by
  refine ⟨by rw [q.shortExact s, h.obj, k.obj, add_zero], ?_⟩
  intro U hu
  rw [← q.map g (s.mid ▸ hu), ← s.eq]
  refine add_nonpos (k.le (g.map_le_full U)) ?_
  rw [inf_comm, ← q.comap_mono_arr s.mono]
  exact h.le (f.comap_le_full _)

theorem plus (h : q.Balanced A) (k : q.Balanced B) :
    q.Balanced (A ⊞ B) :=
  h.ses k (A.shortExact_inl_snd B)

theorem im_ker (h : q.Balanced f.src) (k : q.Balanced f.tgt) :
    q f.im = 0 ∧ q f.ker = 0 := by
  have p := q.arr_add_ker f
  rw [h.obj, arr] at p
  constructor <;> linarith [h.le f.ker_le_full, k.le f.im_le_full]

theorem sub_iff [C.Reg] (h : q.Balanced A) (hu : U ≤ A.full) :
    q.Balanced (A.sub U) ↔ q U = 0 :=
  ⟨fun p => (q.obj_sub hu).symm.trans p.obj,
    fun e => mono (by simpa) (A.mono_incl U) ((q.obj_sub hu).trans e)⟩

theorem quot_iff [C.Coker] (h : q.Balanced A) (hu : U ≤ A.full) :
    q.Balanced (A.quot U) ↔ q U = 0 := by
  have e : q.obj (A.quot U) = 0 ↔ q U = 0 := by rw [q.obj_quot hu, h.obj, sub_eq_zero, eq_comm]
  exact ⟨fun p => e.mp p.obj, fun p => epi (by simpa) (A.epi_proj U) (e.mpr p)⟩

end Balanced

instance [C.Ab] (q : C.Charge) : Wide q.Balanced where
  zero := q.balanced_zero
  plus := Balanced.plus
  kernel f h k := (h.sub_iff f.ker_le_full).mpr (h.im_ker k).2
  cokernel f h k := (k.quot_iff f.im_le_full).mpr (h.im_ker k).1

end OAI.NumberTheory.BSD.RADCOM.Sheet.Charge
