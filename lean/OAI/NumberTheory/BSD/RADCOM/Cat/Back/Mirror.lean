module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-! Consequences of core mirror laws. Used in both proof and applications of BackAPI. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Mirror.Laws

variable {C : Sheet} {m : C.Mirror} (L : m.Laws)
include L

theorem src_back (f) : (m.arr f).src = m.ob f.tgt := (L.arr_on f).src
theorem tgt_back (f) : (m.arr f).tgt = m.ob f.src := (L.arr_on f).tgt

theorem back_par (f g) : (m.arr f).Par (m.arr g) ↔ f.Par g := by
  simp only [Arr.par_iff, L.src_back, L.tgt_back, EmbeddingLike.apply_eq_iff_eq]
  exact and_comm

theorem perp_orth_eq {X V} (h : V ≤ (m.ob X).full) :
    m.perp X (m.orth X V) = V :=
  (L.perp_orth ..).trans (inf_of_le_left h)
theorem orth_perp_eq {X U} (h : U ≤ X.full) :
    m.orth X (m.perp X U) = U :=
  (L.orth_perp ..).trans (inf_of_le_left h)

theorem perp_inf_full (X U) : m.perp X (U ⊓ X.full) = m.perp X U := by
  rw [← L.orth_perp, L.perp_orth_eq (L.perp_le ..)]
theorem orth_inf_full (X V) :
    m.orth X (V ⊓ (m.ob X).full) = m.orth X V := by
  rw [← L.perp_orth, L.orth_perp_eq (L.orth_le ..)]

theorem perp_le_iff {X U V} : m.perp X U ≤ V ↔ m.orth X V ≤ U :=
  ⟨fun h => le_trans (L.orth_anti _ h) ((L.orth_perp ..).trans_le inf_le_left),
   fun h => le_trans (L.perp_anti _ h) ((L.perp_orth ..).trans_le inf_le_left)⟩

theorem le_perp_iff {X U V} (hu : U ≤ X.full) (hv : V ≤ (m.ob X).full) :
    V ≤ m.perp X U ↔ U ≤ m.orth X V :=
  ⟨fun h => (L.orth_perp_eq hu).symm.trans_le (L.orth_anti _ h),
   fun h => (L.perp_orth_eq hv).symm.trans_le (L.perp_anti _ h)⟩

theorem perp_le_perp_iff {X U U'} (hu : U' ≤ X.full) :
    m.perp X U ≤ m.perp X U' ↔ U' ≤ U := by rw [L.perp_le_iff, L.orth_perp_eq hu]
theorem orth_le_orth_iff {X V V'} (hv : V' ≤ (m.ob X).full) :
    m.orth X V ≤ m.orth X V' ↔ V' ≤ V := by rw [← L.perp_le_iff, L.perp_orth_eq hv]

theorem perp_inj {X U U'} (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    m.perp X U = m.perp X U' ↔ U = U' :=
  ⟨fun e => by rw [← L.orth_perp_eq hu, e, L.orth_perp_eq hu'], congrArg _⟩
theorem orth_inj {X V V'} (hv : V ≤ (m.ob X).full) (hv' : V' ≤ (m.ob X).full) :
    m.orth X V = m.orth X V' ↔ V = V' :=
  ⟨fun e => by rw [← L.perp_orth_eq hv, e, L.perp_orth_eq hv'], congrArg _⟩

theorem perp_full (X) : m.perp X X.full = ⊥ :=
  le_bot_iff.mp (L.perp_le_iff.mpr (L.orth_le ..))
theorem orth_full (X) : m.orth X (m.ob X).full = ⊥ :=
  le_bot_iff.mp (L.perp_le_iff.mp (L.perp_le ..))
theorem perp_bot (X) : m.perp X ⊥ = (m.ob X).full := by
  rw [← L.orth_full X, L.perp_orth_eq le_rfl]
theorem orth_bot (X) : m.orth X ⊥ = X.full := by
  rw [← L.perp_full X, L.orth_perp_eq le_rfl]

theorem perp_inf (X U U') :
    m.perp X (U ⊓ U') = m.perp X U ⊔ m.perp X U' := by
  refine eq_of_forall_ge_iff fun V => ?_
  rw [sup_le_iff, L.perp_le_iff, L.perp_le_iff, L.perp_le_iff, le_inf_iff]
theorem orth_inf (X V V') :
    m.orth X (V ⊓ V') = m.orth X V ⊔ m.orth X V' := by
  refine eq_of_forall_ge_iff fun U => ?_
  rw [sup_le_iff, ← L.perp_le_iff, ← L.perp_le_iff, ← L.perp_le_iff, le_inf_iff]

theorem perp_sup (X U U') :
    m.perp X (U ⊔ U') = m.perp X U ⊓ m.perp X U' := by
  refine (L.orth_inj (L.perp_le ..) (inf_le_of_left_le (L.perp_le ..))).mp ?_
  rw [L.orth_inf, L.orth_perp, L.orth_perp, L.orth_perp, Cut.sup_inf_full_distrib]
theorem orth_sup (X V V') :
    m.orth X (V ⊔ V') = m.orth X V ⊓ m.orth X V' := by
  refine (L.perp_inj (L.orth_le ..) (inf_le_of_left_le (L.orth_le ..))).mp ?_
  rw [L.perp_inf, L.perp_orth, L.perp_orth, L.perp_orth, Cut.sup_inf_full_distrib]

theorem perp_comap_all (f : C.Arr) (U) :
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U) := by
  rw [← f.comap_inf_tgt, L.perp_comap f inf_le_right, L.perp_inf_full]
theorem orth_map (f : C.Arr) (V) :
    m.orth f.src ((m.arr f).map V) = f.comap (m.orth f.tgt V) := by
  refine (L.perp_inj (L.orth_le ..) (f.comap_le_full _)).mp ?_
  rw [L.perp_comap_all, L.perp_orth, L.perp_orth, ← L.tgt_back, ← L.src_back,
    Arr.map_inf_src, inf_of_le_left (Arr.map_le_full ..)]

theorem perp_map (f : C.Arr) (U) :
    m.perp f.tgt (f.map U) = (m.arr f).comap (m.perp f.src U) := by
  suffices e : ∀ V ≤ (m.ob f.tgt).full, V ≤ m.perp f.tgt (f.map U) ↔
      V ≤ (m.arr f).comap (m.perp f.src U) by
    exact le_antisymm ((e _ (L.perp_le ..)).mp le_rfl)
      ((e _ (by rw [← L.src_back]; exact Arr.comap_le_full ..)).mpr le_rfl)
  intro V hV
  rw [L.le_perp_iff (f.map_le_full _) hV, Arr.map_le_iff_inf_le_comap,
    ← (m.arr f).map_le_iff_le_comap (by rwa [L.src_back]),
    ← L.perp_inf_full f.src U, L.le_perp_iff inf_le_right, L.orth_map]
  rw [← L.tgt_back]; exact Arr.map_le_full ..

theorem orth_comap (f : C.Arr) (V) :
    m.orth f.tgt ((m.arr f).comap V) = f.map (m.orth f.src V) := by
  refine (L.perp_inj (L.orth_le ..) (f.map_le_full _)).mp ?_
  rw [L.perp_map, L.perp_orth, L.perp_orth, ← L.src_back, ← L.tgt_back,
    Arr.comap_inf_tgt, inf_of_le_left (Arr.comap_le_full ..)]

theorem perp_im (f : C.Arr) : m.perp f.tgt f.im = (m.arr f).ker := by
  rw [Arr.im, L.perp_map, L.perp_full]; rfl
theorem perp_ker (f : C.Arr) : m.perp f.src f.ker = (m.arr f).im := by
  rw [Arr.ker, L.perp_comap_all, L.perp_bot, ← L.src_back]; rfl
theorem orth_im (f : C.Arr) : m.orth f.src (m.arr f).im = f.ker := by
  rw [← L.perp_ker, L.orth_perp_eq f.ker_le_full]
theorem orth_ker (f : C.Arr) : m.orth f.tgt (m.arr f).ker = f.im := by
  rw [← L.perp_im, L.orth_perp_eq f.im_le_full]

theorem mono_back (f : C.Arr) : (m.arr f).Mono ↔ f.Epi := by
  rw [Arr.Mono, Arr.Epi, ← L.perp_im, ← L.perp_full f.tgt, L.perp_inj f.im_le_full le_rfl]
theorem epi_back (f : C.Arr) : (m.arr f).Epi ↔ f.Mono := by
  rw [Arr.Mono, Arr.Epi, ← L.perp_ker, L.tgt_back, ← L.perp_bot, L.perp_inj f.ker_le_full bot_le]

theorem exact_back (f g : C.Arr) : Exact (m.arr g) (m.arr f) ↔ Exact f g := by
  constructor
  · intro e
    have mid : f.tgt = g.src := m.ob.injective (by rw [← L.src_back, ← L.tgt_back, e.mid])
    exact ⟨mid, by rw [← L.orth_ker, mid, ← e.eq, L.orth_im]⟩
  · intro e
    exact ⟨by rw [L.src_back, L.tgt_back, e.mid],
      by rw [← L.perp_im, e.mid, e.eq, L.perp_ker]⟩

theorem back_zero_arr (X Y : C.Ob) :
    m.arr (X.zero Y) = (m.ob Y).zero (m.ob X) := by
  apply (Arr.eq_zero_iff_im (L.arr_on (X.zero Y))).mpr
  rw [ ← L.perp_ker]
  rw [Ob.ker_zero, Ob.src_zero, L.perp_full]

theorem back_comp (g f : C.Arr) : m.arr (g ⊚ f) = m.arr f ⊚ m.arr g := by
  by_cases e : g.src = f.tgt
  · exact L.arr_comp e.symm
  rw [Arr.comp_of_ne e, L.back_zero_arr, Arr.comp_of_ne, L.src_back, L.tgt_back]
  rw [L.src_back, L.tgt_back]
  exact m.ob.injective.ne (Ne.symm e)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Mirror.Laws
