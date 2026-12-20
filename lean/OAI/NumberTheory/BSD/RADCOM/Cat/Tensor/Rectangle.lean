module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Elementary rectangle laws

`open Ob Arr Cut`. Cut inequalities via `mul_le_mul'`. For multiplication
through joins, action on products, use `sup_mul_cut`, `mul_sup_cut`,
`map_mul_cut` (suffix for disambiguation from root lemmas).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {f g : C.Arr} {U V W : C.Cut}

theorem Ob.full_one : (1 : C.Ob).full = 1 := Rectangle.full_one
theorem Ob.full_mul (X Y : C.Ob) : (X*Y).full = X.full * Y.full :=
  Rectangle.full_mul ..

namespace Cut

@[simp] theorem bot_mul_cut (U : C.Cut) : ⊥ * U = ⊥ := Rectangle.bot_mul _
@[simp] theorem mul_bot_cut (U : C.Cut) : U * ⊥ = ⊥ := Rectangle.mul_bot _

theorem sup_mul_cut (U V W : C.Cut) :
    (U ⊔ V) * W = U * W ⊔ V * W := Rectangle.sup_mul ..

theorem mul_sup_cut (U V W : C.Cut) :
    U * (V ⊔ W) = U * V ⊔ U * W := Rectangle.mul_sup ..

instance : MulLeftMono C.Cut :=
  ⟨fun U _ _ h => sup_eq_right.mp ((mul_sup_cut U _ _).symm.trans
    (congrArg (U * ·) (sup_of_le_right h)))⟩

instance : MulRightMono C.Cut :=
  ⟨fun W _ _ h => sup_eq_right.mp ((sup_mul_cut _ _ W).symm.trans
    (congrArg (· * W) (sup_of_le_right h)))⟩

theorem mul_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) : U*V ≤ (X*Y).full :=
  (mul_le_mul' hu hv).trans (full_mul ..).ge

theorem one_le_full : (1 : C.Cut) ≤ (1 : C.Ob).full := full_one.ge

theorem finset_sup_mul {ι : Type*} (s : Finset ι) (U : ι → C.Cut) (V : C.Cut) :
    s.sup U * V = s.sup fun i => U i * V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, sup_mul_cut, ih, Finset.sup_insert]

theorem mul_finset_sup {ι : Type*} (U : C.Cut) (s : Finset ι) (V : ι → C.Cut) :
    U * s.sup V = s.sup fun i => U * V i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, mul_sup_cut, ih, Finset.sup_insert]

end Cut

namespace Arr

theorem map_mul_cut (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (U*V) = f.map U * g.map V :=
  Rectangle.map_mul hu hv

theorem map_mul_id (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    (f * Y.id).map (U*V) = f.map U * V := by
  rw [map_mul_cut hu hv, map_id, inf_of_le_left hv]

theorem map_id_mul (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    (X.id * g).map (U*V) = U * g.map V := by
  rw [map_mul_cut hu hv, map_id, inf_of_le_left hu]

theorem mul_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.comap U * g.comap V ≤ (f*g).comap (U*V) := by
  rw [← map_le_iff_le_comap, map_mul_cut (comap_le_full ..) (comap_le_full ..),
      map_comap, map_comap]
  · exact mul_le_mul' inf_le_right inf_le_right
  rw [src_mul]
  exact mul_le_full (comap_le_full ..) (comap_le_full ..)

theorem im_mul (f g : C.Arr) : (f*g).im = f.im * g.im := by
  rw [im, src_mul, full_mul]
  exact map_mul_cut le_rfl le_rfl

theorem Epi.mul_of_rectangle (hf : f.Epi) (hg : g.Epi) : (f*g).Epi := by
  rw [Epi, im_mul, hf.im, hg.im, tgt_mul, full_mul]

end Arr

namespace Ob

omit [C.Rectangle] in
theorem comap_swap (X Y : C.Ob) (U : C.Cut) :
    (X.swap Y).comap U = (Y.swap X).map U := by
  apply ((mono_swap X Y).map_inj (comap_le_full ..)
    ((map_le_full ..).trans (by simp))).mp
  rw [map_comap, ← map_comp, swap_swap, map_id, (epi_swap ..).im, tgt_swap, inf_comm]

theorem map_swap_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (U*V) = V*U :=
  Rectangle.map_swap hu hv

theorem comap_swap_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (V*U) = U*V := by
  rw [comap_swap, map_swap_mul hv hu]

theorem Apart.commute_cut (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Commute U V := by
  have h := map_swap_mul hu hv
  rwa [p.swap, map_id, inf_of_le_left (mul_le_full hu hv)] at h

end Ob

namespace Arr

omit [C.Rectangle] in
theorem swap_map_comap_mul (f g : C.Arr) (U : C.Cut) :
    (f.src.swap g.src).map ((f*g).comap U) =
      (g*f).comap ((f.tgt.swap g.tgt).map U) := by
  rw [← comap_swap, ← comap_swap, ← comap_comp (by simp), ← comap_comp (by simp),
      swap_nat]

omit [C.Rectangle] in
theorem swap_map_ker_mul (f g : C.Arr) :
    (f.src.swap g.src).map (f*g).ker = (g*f).ker := by
  rw [ker, swap_map_comap_mul, map_bot, comap_bot]

end Arr

/-! ### Flat rectangle API -/

section
variable [C.FlatRects]

theorem Cut.inf_mul_cut (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V)*W = U*W ⊓ V*W :=
  FlatRects.inf_mul hu hv hw

theorem Cut.mul_inf_cut (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    U*(V ⊓ W) = U*V ⊓ U*W := by
  rw [← map_swap_mul (inf_le_left.trans hv) hu, inf_mul_cut hv hw hu,
      (mono_swap ..).map_inf, map_swap_mul hv hu, map_swap_mul hw hu]

namespace Arr

theorem comap_mul_cut (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U*V) :=
  FlatRects.comap_mul hu hv

theorem mul_comap_cut (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    U * g.comap V = U * g.src.full ⊓ (X.id * g).comap (U*V) := by
  rw [← map_swap_mul (comap_le_full ..) hu, comap_mul_cut hv hu,
      (mono_swap ..).map_inf, map_swap_mul le_rfl hu]
  have h := swap_map_comap_mul g X.id (V*U)
  rw [src_id, tgt_id, map_swap_mul hv hu] at h
  rw [h]

theorem comap_mul_id (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [comap_mul_cut hu le_rfl, inf_of_le_right]
  exact (comap_le_full ..).trans (by rw [src_mul, src_id, full_mul])

theorem comap_id_mul (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [mul_comap_cut le_rfl hv, inf_of_le_right]
  exact (comap_le_full ..).trans (by rw [src_mul, src_id, full_mul])

theorem ker_mul_id (f : C.Arr) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  rw [ker, ker, ← comap_mul_id bot_le, bot_mul_cut]

theorem ker_id_mul (X : C.Ob) (g : C.Arr) :
    (X.id * g).ker = X.full * g.ker := by
  rw [ker, ker, ← comap_id_mul _ bot_le, mul_bot_cut]

end Arr

/-- Biexactness follows from flat rectangles. Not an instance. -/
theorem biexact_of_flatRects : C.Biexact where
  flat Y _ _ h :=
    ⟨by rw [tgt_mul, src_mul, tgt_id, src_id, h.mid],
     by rw [im_mul, im_id, h.eq, ker_mul_id]⟩

end

section
variable [C.PureRects]

theorem Cut.exchange (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * Y.full ⊓ X.full * V = U*V :=
  PureRects.exchange hu hv

theorem Cut.mul_inf_mul_cut {U' V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ U'*V' = (U ⊓ U') * (V ⊓ V') := by
  rw [← exchange hu hv, ← exchange hu' hv',
      ← exchange (inf_le_left.trans hu) (inf_le_left.trans hv),
      inf_mul_cut hu hu' le_rfl, mul_inf_cut le_rfl hv hv', inf_inf_inf_comm]

theorem Arr.comap_mul_mul (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) = (f*g).ker ⊔ f.comap U * g.comap V := by
  have h : (f*g).map ((f*g).comap (U*V)) =
      (f*g).map (f.comap U * g.comap V) := by
    rw [map_mul_cut (comap_le_full ..) (comap_le_full ..),
        map_comap, map_comap, map_comap, im_mul,
        mul_inf_mul_cut (im_le_full _) hu (im_le_full _) hv]
  have hh : f.comap U * g.comap V ≤ (f*g).src.full := by
    rw [src_mul]; exact mul_le_full (comap_le_full ..) (comap_le_full ..)
  simpa only [comap_map_of_le (ker_le_comap ..) (comap_le_full ..), comap_map,
      inf_of_le_left hh] using congrArg (f*g).comap h

end

/-- A local binary meet law implies nonempty finite meet law. -/
theorem inf'_of_local_inf {α β ι : Type*} [SemilatticeInf α] [SemilatticeInf β]
    {T : α} (F : α → β) (h : ∀ x y, x ≤ T → y ≤ T → F (x ⊓ y) = F x ⊓ F y)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α} (hf : ∀ i ∈ s, f i ≤ T) :
    F (s.inf' hs f) = s.inf' hs (fun i => F (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.inf'_singleton, Finset.inf'_singleton]
  | cons i s _ hs ih =>
    have hf' (j) (hj : j ∈ s) := hf j (Finset.mem_cons.mpr (.inr hj))
    rw [Finset.inf'_cons hs, h _ _ (hf i (by simp)), ih hf', Finset.inf'_cons hs]
    obtain ⟨j,hj⟩ := hs
    exact (Finset.inf'_le f hj).trans (hf' j hj)

namespace Cut

variable [C.FlatRects] {ι : Type*} {s : Finset ι}

theorem finset_inf'_mul {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    s.inf' hs U * V = s.inf' hs (fun i => U i * V) :=
  inf'_of_local_inf (· * V) (fun _ _ h k => inf_mul_cut h k hv) hs hu

theorem mul_finset_inf' {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    U * s.inf' hs V = s.inf' hs (fun i => U * V i) :=
  inf'_of_local_inf (U * ·) (fun _ _ h k => mul_inf_cut hu h k) hs hv

end Cut
end OAI.NumberTheory.BSD.RADCOM.Sheet
