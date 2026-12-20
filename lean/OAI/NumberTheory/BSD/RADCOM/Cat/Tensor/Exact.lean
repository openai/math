module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Exactness and flatness of tensor

`open Ob Arr`. `Biexact` supplies `RightExact` and object flatness.
`Flat` is closed under tensor, retracts, finite sums.
In the Reg case, under right exactness it suffices to test preservation
of monos.

This file also defines the enough-flat hypothesis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Cut

variable {C : Sheet}
  {f g f' g' u v w : C.Arr} {X Y Z : C.Ob}

/-- Transfer exactness along vertical arrows, the first two epic, last one monic. -/
theorem Exact.of_epi_epi_mono (p : Exact f g)
    (eu : u.Epi) (ev : v.Epi) (mw : w.Mono)
    (sf : v ⊚ f = f' ⊚ u) (sg : w ⊚ g = g' ⊚ v)
    (hu : u.tgt = f'.src)
    (hv : v.tgt = g'.src)
    (hw : g.tgt = w.src) :
    Exact f' g' := by
  refine ⟨?_, ?_⟩
  · simpa only [tgt_comp,hv] using congrArg Arr.tgt sf.symm
  rw [← eu.im_comp hu, ← sf, im_comp, p.eq, ← mw.ker_comp hw, sg,
      ker_comp hv, ev.map_comap (by wt)]

variable [C.Tensor]

namespace Arr

theorem Epi.mul_flip (e : (f*g).Epi) : (g*f).Epi := by
  rw [← swap_conj]
  exact (epi_swap ..).comp (e.comp (epi_swap ..) (by wt)) (by wt)

theorem Mono.mul_flip (m : (f*g).Mono) : (g*f).Mono := by
  rw [← swap_conj]
  exact (mono_swap ..).comp (m.comp (mono_swap ..) (by wt)) (by wt)

end Arr

theorem Exact.mul_flip (p : Exact (f*f') (g*g'))
    (e : f.tgt = g.src) (e' : f'.tgt = g'.src) :
    Exact (f'*f) (g'*g) :=
  p.of_epi_epi_mono (epi_swap ..) (epi_swap ..) (mono_swap ..)
    (swap_nat ..) (swap_nat_of_src e.symm e'.symm)
    (by wt) (by wt) (by wt)

namespace Ob.Flat

theorem exact_mul_id (h : X.Flat) (p : Exact f g) :
    Exact (f * X.id) (g * X.id) :=
  h p

theorem exact_id_mul (h : X.Flat) (p : Exact f g) :
    Exact (X.id * f) (X.id * g) :=
  (h p).mul_flip p.mid rfl

theorem mono_mul_id (h : X.Flat) (m : f.Mono) : (f * X.id).Mono := by
  have p : Exact ((0 : C.Ob).zero f.src) f := ⟨rfl,by rw [im_zero,m.ker]⟩
  rw [Mono, ← (h p).eq, zero_mul_arr, im_zero]

theorem epi_mul_id (h : X.Flat) (e : f.Epi) : (f * X.id).Epi := by
  have p : Exact f (f.tgt.zero 0) := ⟨rfl,by rw [ker_zero,e.im]⟩
  rw [Epi, (h p).eq, zero_mul_arr, ker_zero, src_id, tgt_mul, tgt_id]

theorem mono_id_mul (h : X.Flat) (m : f.Mono) : (X.id * f).Mono :=
  (h.mono_mul_id m).mul_flip

theorem epi_id_mul (h : X.Flat) (e : f.Epi) : (X.id * f).Epi :=
  (h.epi_mul_id e).mul_flip

theorem shortExact_mul_id (h : X.Flat) (p : ShortExact f g) :
    ShortExact (f * X.id) (g * X.id) :=
  ⟨h p.toExact, h.mono_mul_id p.mono, h.epi_mul_id p.epi⟩

theorem shortExact_id_mul (h : X.Flat) (p : ShortExact f g) :
    ShortExact (X.id * f) (X.id * g) :=
  ⟨h.exact_id_mul p.toExact, h.mono_id_mul p.mono, h.epi_id_mul p.epi⟩

end Ob.Flat

section
variable [C.Biexact]

@[wt] theorem Ob.flat (X : C.Ob) : X.Flat := Biexact.flat X

instance : C.RightExact where
  epi X _ e := X.flat.epi_mul_id e
  exact X _ _ p _ := X.flat p

theorem Exact.mul_id (p : Exact f g) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  X.flat p

theorem Exact.id_mul (p : Exact f g) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  X.flat.exact_id_mul p

theorem ShortExact.mul_id (p : ShortExact f g) (X : C.Ob) :
    ShortExact (f * X.id) (g * X.id) :=
  X.flat.shortExact_mul_id p

theorem ShortExact.id_mul (p : ShortExact f g) (X : C.Ob) :
    ShortExact (X.id * f) (X.id * g) :=
  X.flat.shortExact_id_mul p

@[wt] theorem Arr.Mono.mul (mf : f.Mono) (mg : g.Mono) : (f*g).Mono := by
  rw [mul_eq_comp]
  exact (g.tgt.flat.mono_mul_id mf).comp (f.src.flat.mono_id_mul mg) (by wt)

end

section
variable [C.RightExact]

theorem Arr.Epi.mul_id (e : f.Epi) (X : C.Ob) : (f * X.id).Epi :=
  RightExact.epi X e

theorem Arr.Epi.id_mul (e : f.Epi) (X : C.Ob) : (X.id * f).Epi :=
  (e.mul_id X).mul_flip

@[wt] theorem Arr.Epi.mul (ef : f.Epi) (eg : g.Epi) : (f*g).Epi := by
  rw [mul_eq_comp]
  exact (ef.mul_id _).comp (eg.id_mul _) (by wt)

theorem Exact.mul_id_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  RightExact.exact X p e

theorem Exact.id_mul_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  (p.mul_id_of_epi e X).mul_flip p.mid rfl

end

attribute [wt 500] Ob.Flat.mono_mul_id Ob.Flat.mono_id_mul
  Ob.Flat.epi_mul_id Ob.Flat.epi_id_mul

namespace Ob

@[simp, wt] theorem flat_one : (1 : C.Ob).Flat := by
  intro f g p
  rw [id_one, mul_one, mul_one]
  exact p

@[wt] theorem Flat.mul (h : X.Flat) (k : Y.Flat) : (X*Y).Flat := by
  intro f g p
  rw [id_mul, ← mul_assoc, ← mul_assoc]
  exact k (h p)

end Ob

theorem Exact.im_le_ker_mul_id (p : Exact f g) (X : C.Ob) :
    (f * X.id).im ≤ (g * X.id).ker := by
  have m : (f * X.id).tgt = (g * X.id).src := by simp [p.mid]
  rw [← comp_eq_zero_iff m, ← comp_mul_id p.mid, p.comp, zero_mul_arr]
  simp

theorem Arr.cylinder_comm (f u : C.Arr) :
    f * u.tgt.id ⊚ f.src.id * u = f.tgt.id * u ⊚ f * u.src.id :=
  (mul_eq_comp ..).symm.trans (mul_eq_comp' ..)

theorem Arr.cylinder_comm_on (hf : f :ₒ X ⟶ Y) {W : C.Ob} (hu : u :ₒ Z ⟶ W) :
    f * W.id ⊚ X.id * u = Y.id * u ⊚ f * Z.id := by
  rw [← hu.tgt, ← hu.src, ← hf.src, ← hf.tgt, cylinder_comm]

theorem Arr.map_cylinder_ker_le (f u : C.Arr) :
    (f.src.id * u).map (f * u.src.id).ker ≤ (f * u.tgt.id).ker := by
  rwₒ [map_le_iff_le_comap, ← ker_comp, cylinder_comm]
  exact ker_le_ker_comp ..

theorem Arr.map_cylinder_im_le (f u : C.Arr) :
    (f.tgt.id * u).map (f * u.src.id).im ≤ (f * u.tgt.id).im := by
  rw [← im_comp, ← cylinder_comm]
  exact im_comp_le_im ..

namespace Ob

theorem Flat.retract (h : Y.Flat)
    (hu : u :ₒ X ⟶ Y) (hv : v :ₒ Y ⟶ X) (e : v ⊚ u = X.id) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], le_antisymm (p.im_le_ker_mul_id X) ?_⟩
  have hk := map_cylinder_ker_le g u
  rw [hu.src, hu.tgt, ← (h p).eq] at hk
  have hi := map_cylinder_im_le f v
  rw [hv.src, hv.tgt, p.mid] at hi
  refine le_trans ?_ (((g.src.id * v).map_mono hk).trans hi)
  rwₒ [← map_comp, ← id_mul_comp, e, ← id_mul, map_id]
  exact le_inf le_rfl (by wt)

theorem Flat.iso (h : X.Flat) (hf : f :ₒ X ⟶ Y) (i : f.Iso) : Y.Flat :=
  h.retract (u := f.inv) (by wt) hf (by rw [i.comp_inv, hf.tgt])

theorem flat_iff_of_iso (hf : f :ₒ X ⟶ Y) (i : f.Iso) : X.Flat ↔ Y.Flat :=
  ⟨fun h => h.iso hf i, fun k => k.iso (by wt) i.inv⟩

theorem Flat.mul_flip (h : (X*Y).Flat) : (Y*X).Flat :=
  h.iso (swap_on ..) (iso_swap ..)

theorem flat_of_full_bot (h : X.full = ⊥) : X.Flat := by
  refine flat_one.retract (u := X.zero 1) (v := (1 : C.Ob).zero X) (by wt) (by wt) ?_
  rw [zero_comp, src_zero]
  exact ((eq_zero_iff_im (by wt)).mpr (by rw [im_id,h])).symm

@[simp, wt] theorem flat_zero : (0 : C.Ob).Flat := flat_of_full_bot full_zero

@[simp] theorem flat_tag [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.tag r).Flat ↔ X.Flat :=
  (flat_iff_of_iso (enter_on ..) (iso_enter ..)).symm

end Ob

omit [C.Tensor] in
/-- Reflect exactness along vertical arrows, the first epic, last two monic. -/
theorem Exact.of_epi_mono_mono (p : Exact f' g')
    (eu : u.Epi) (mv : v.Mono) (mw : w.Mono)
    (sf : v ⊚ f = f' ⊚ u) (sg : w ⊚ g = g' ⊚ v)
    (hu : u.tgt = f'.src)
    (hv : f.tgt = v.src)
    (hw : g.tgt = w.src) :
    Exact f g := by
  have mid : v.tgt = g'.src := by
    simpa only [tgt_comp,p.mid] using congrArg Arr.tgt sf
  refine ⟨?_, ?_⟩
  · simpa only [src_comp, ← hv] using congrArg Arr.src sg.symm
  rw [← mw.ker_comp hw, sg, ker_comp mid, ← p.eq, ← eu.im_comp hu, ← sf,
      im_comp, mv.comap_map (by wt)]

theorem Ob.mulPlus_nat_id (f : C.Arr) (X Y : C.Ob) :
    mulPlus f.tgt X Y ⊚ f * (X ⊞ Y).id =
      (f * X.id ⊞ f * Y.id) ⊚ mulPlus f.src X Y := by
  simpa only [src_id,tgt_id,id_plus_id] using mulPlus_nat f X.id Y.id

theorem Ob.plusMul_nat_id (X Y : C.Ob) (f : C.Arr) :
    plusMul X Y f.tgt ⊚ (X ⊞ Y).id * f =
      (X.id * f ⊞ Y.id * f) ⊚ plusMul X Y f.src := by
  simpa only [src_id,tgt_id,id_plus_id] using plusMul_nat X.id Y.id f

@[wt] theorem Ob.Flat.plus (h : X.Flat) (k : Y.Flat) : (X ⊞ Y).Flat := by
  intro f g p
  apply ((h p).plus (k p)).of_epi_mono_mono
    (epi_mulPlus ..) (mono_mulPlus ..) (mono_mulPlus g.tgt X Y)
    (mulPlus_nat_id ..) _ (by wt) (by wt) (by wt)
  rw [p.mid, mulPlus_nat_id]

@[simp] theorem Ob.flat_plus :
    (X ⊞ Y).Flat ↔ X.Flat ∧ Y.Flat := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.plus h.2⟩
  · exact h.retract (by wt) (by wt) (fst_inl X Y)
  · exact h.retract (by wt) (by wt) (snd_inr X Y)

/-- Every object has an epi from a flat object. -/
class EnoughFlat (C : Sheet) [C.Tensor] : Prop where
  cover (X : C.Ob) : ∃ p : C.Arr, p.tgt = X ∧ p.Epi ∧ p.src.Flat

instance [C.Biexact] : C.EnoughFlat where
  cover X := ⟨X.id, rfl, epi_id _, X.flat⟩

omit [C.Tensor] in
theorem Arr.Mono.exists_epi_over (m : g.Mono) (t : f.tgt = g.tgt) (e : f.im = g.im) :
    ∃ u : C.Arr, u.tgt = g.src ∧ u.Epi ∧ g ⊚ u = f := by
  obtain ⟨u,h,rfl⟩ := (exists_comp_eq_iff m t).mpr e.le
  refine ⟨u,h.tgt,?_,rfl⟩
  rw [Epi,h.tgt]
  apply (m.map_inj (by wt) le_rfl).mp
  rw [map_full rfl, ← im_comp, e]

omit [C.Tensor] in
theorem Arr.exists_epi_mono_fact [C.Reg] (f : C.Arr) :
    ∃ u v : C.Arr, u.tgt = v.src ∧ u.Epi ∧ v.Mono ∧ v ⊚ u = f := by
  obtain ⟨u,tu,e,c⟩ := (mono_incl f.tgt f.im).exists_epi_over (f := f) (by wt)
    (im_incl f.im_le_full).symm
  exact ⟨u, _, tu, e, mono_incl .., c⟩

theorem Ob.flat_iff_mono [C.Reg] [C.RightExact] :
    X.Flat ↔ ∀ f : C.Arr, f.Mono → (f * X.id).Mono := by
  refine ⟨fun h _ => h.mono_mul_id, ?_⟩
  intro h f g p
  obtain ⟨u,v,t,e,m,rfl⟩ := g.exists_epi_mono_fact
  have q : Exact f u := ⟨p.mid, p.eq.trans (m.ker_comp t)⟩
  rw [comp_mul_id t]
  exact (q.mul_id_of_epi e X).post (h v m) (by wt)

/-- Construct right exact tensor by testing on epis and one kernel per epi. -/
theorem rightExact_of_kernels
    (epi : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).Epi)
    (test : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, ∃ f : C.Arr, Exact f g ∧ f.Mono ∧
      Exact (f * X.id) (g * X.id)) :
    C.RightExact where
  epi X g e := epi g e X
  exact X f g p e := by
    obtain ⟨v,q,m,h⟩ := test g e X
    obtain ⟨u,t,d,rfl⟩ :=
      m.exists_epi_over (p.mid.trans q.mid.symm) (p.eq.trans q.eq.symm)
    rw [comp_mul_id t]
    exact h.pre (epi _ d _) (by wt)

/-- Also try splitting a cut-product typing problem further along
the object factors. -/
@[wt 100] theorem Cut.wt_mul_rotation [C.Rectangle] {U V : C.Cut}
    (h : U*V ≤ (X*Y*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rwa [← mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.Sheet
