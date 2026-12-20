module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus

/-!
# Filtered isomorphisms and graded degrees
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {γ : Type} [Finite γ] {f g f' g' : C.Fil γ}
    {x y x' y' : C.Arr} {U V : C.Cut}

structure EquivOver (f g : C.Fil γ) (x y : C.Arr) : Prop extends f.Over g x y where
  iso_base : x.Iso
  map_lo (i) : x.map (f.lo i) = g.lo i
  map_hi (i) : x.map (f.hi i) = g.hi i

namespace EquivOver
variable (h : f.EquivOver g x y)
include h

theorem iso_gr : y.Iso := h.iso h.iso_base.mono h.map_lo h.map_hi

theorem pull_map_eq (U : C.Cut) (i : γ) :
    g.pull i (y.map U) = x.map (f.pull i U) := by
  rw [h.pull_map, ← h.map_lo]
  exact sup_eq_left.mpr (x.map_mono (f.lo_le_pull ..))

theorem split_map_iff (hu : U ≤ f.gr.full) :
    g.stack.Split (y.map U) ↔ f.stack.Split U := by
  refine ⟨fun hs => ?_, h.split_map⟩
  have hz := h.split_comap hs
  rwa [h.iso_gr.mono.comap_map (h.gr.src ▸ hu)] at hz

section
variable [C.Length] {A : Type*} [AddCommGroup A] [Module ℝ A] {d e : Deg C.Cut A}

theorem gradeFil_reg_map_iff (s : γ → A)
    (hr : ∀ Z, Z ≤ f.base.full → (e.Reg (x.map Z) ↔ d.Reg Z))
    (hu : U ≤ f.gr.full) :
    (e.gradeFil g s).Reg (y.map U) ↔ (d.gradeFil f s).Reg U := by
  rw [Deg.gradeFil_reg, Deg.gradeFil_reg, h.split_map_iff hu]
  exact and_congr_right' (forall_congr' fun i => by
    rw [h.pull_map_eq]; exact hr _ (h.src.pull_le ..))

theorem gradeFil_deg_map (hf : d.Filters f)
    (he : ∀ Z, d.Reg Z → e.deg (x.map Z) = d.deg Z)
    {s : γ → A} (hu : (d.gradeFil f s).Reg U) :
    (e.gradeFil g s).deg (y.map U) = (d.gradeFil f s).deg U := by
  let := Fintype.ofFinite γ
  rw [Deg.gradeFil_deg, Deg.gradeFil_deg]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.pull_map_eq, ← h.map_lo, he _ (hu.2 i), he _ (hf.lo i),
      h.iso_base.mono.len_map (h.arr.src ▸ h.src.pull_le ..),
      h.iso_base.mono.len_map (h.arr.src ▸ h.src.lo_le i)]

end

theorem plus (h' : f'.EquivOver g' x' y') :
    (f ⊞ f').EquivOver (g ⊞ g') (x ⊞ x') (y ⊞ y') where
  toOver := h.toOver.plus h'.toOver
  iso_base := h.iso_base.plus h'.iso_base
  map_lo i := by
    rw [h.src.plus_lo h'.src, Arr.map_plus_box h.arr.src h'.arr.src,
        h.map_lo, h'.map_lo, h.tgt.plus_lo h'.tgt, h.arr.tgt, h'.arr.tgt]
  map_hi i := by
    rw [h.src.plus_hi h'.src, Arr.map_plus_box h.arr.src h'.arr.src,
        h.map_hi, h'.map_hi, h.tgt.plus_hi h'.tgt, h.arr.tgt, h'.arr.tgt]

end EquivOver

theorem Valid.equiv_id (hf : f.Valid) : f.EquivOver f f.base.id f.gr.id where
  toOver := hf.over_id
  iso_base := Ob.iso_id _
  map_lo i := by rw [Ob.map_id, inf_eq_left.mpr (hf.lo_le i)]
  map_hi i := by rw [Ob.map_id, inf_eq_left.mpr (hf.hi_le i)]

theorem Valid.equiv_plusSwap (hf : f.Valid) (hg : g.Valid) :
    (f ⊞ g).EquivOver (g ⊞ f) (f.base.plusSwap g.base) (f.gr.plusSwap g.gr) where
  toOver := (hf.over_snd hg).pair (hf.over_fst hg)
  iso_base := Ob.iso_plusSwap ..
  map_lo i := by rw [hf.plus_lo hg, hg.plus_lo hf, Ob.map_plusSwap_box]
  map_hi i := by rw [hf.plus_hi hg, hg.plus_hi hf, Ob.map_plusSwap_box]

theorem Valid.equiv_plusAssoc (hf : f.Valid) (hg : g.Valid) (hh : f'.Valid) :
    ((f ⊞ g) ⊞ f').EquivOver (f ⊞ (g ⊞ f'))
      (f.base.plusAssoc g.base f'.base) (f.gr.plusAssoc g.gr f'.gr) where
  toOver := ((hf.over_fst hg).comp ((hf.plus hg).over_fst hh)).pair
    (((hf.over_snd hg).comp ((hf.plus hg).over_fst hh)).pair ((hf.plus hg).over_snd hh))
  iso_base := Ob.iso_plusAssoc ..
  map_lo i := by
    rw [(hf.plus hg).plus_lo hh, hf.plus_lo hg, hf.plus_lo (hg.plus hh), hg.plus_lo hh,
        plus_base, plus_base, Ob.map_plusAssoc_box]
  map_hi i := by
    rw [(hf.plus hg).plus_hi hh, hf.plus_hi hg, hf.plus_hi (hg.plus hh), hg.plus_hi hh,
        plus_base, plus_base, Ob.map_plusAssoc_box]

theorem Bundle.equiv_compare {ι : Type*} [Finite ι]
    {m : ι → C.Fil γ} {a b a' b' : C.Stack ι}
    (h : Bundle m f a b) (h' : Bundle m g a' b') :
    f.EquivOver g (a.compare a') (b.compare b') := by
  have e : a.part = a'.part := funext fun i =>
    (h.base_part i).trans (h'.base_part i).symm
  refine ⟨h.over_compare h', a.iso_compare a' e, fun i => ?_, fun i => ?_⟩
  · rw [h.lo, h'.lo, a.map_compare_box a' e]
  · rw [h.hi, h'.hi, a.map_compare_box a' e]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
