module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Algebra
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.PreFun
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Localization

/-!
# Descent through a rank ultraproduct
-/

public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

open Sheet.Arr

/-! ## Denominators -/

theorem tendsto_ker (hf : FitsArr U f) :
    Tendsto (fun i => len (f i).ker) U (𝓝 (len (arr U f).ker)) := by
  rw [← cut_ker hf]
  exact cut_len hf.ker

theorem tendsto_coker (hf : FitsArr U f) :
    Tendsto (fun i => (f i).tgt.rk - len (f i).im) U
      (𝓝 ((arr U f).tgt.rk - len (arr U f))) := by
  rw [tgt_arr]
  exact (ob_rk hf.tgt).sub (arr_len hf)

theorem arr_mono_iff (hf : FitsArr U f) :
    (arr U f).Mono ↔ Tendsto (fun i => len (f i).ker) U (𝓝 0) := by
  rw [Arr.Mono, ← Cut.len_eq_zero]
  exact ⟨fun e => e ▸ tendsto_ker hf, tendsto_nhds_unique (tendsto_ker hf)⟩

theorem arr_epi_iff (hf : FitsArr U f) :
    (arr U f).Epi ↔ Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0) := by
  rw [epi_iff_len, eq_comm, ← sub_eq_zero]
  exact ⟨fun e => e ▸ tendsto_coker hf, tendsto_nhds_unique (tendsto_coker hf)⟩

theorem Denom.iso (h : Denom U f) : (arr U f).Iso :=
  ⟨(arr_mono_iff h.fits).mpr h.ker, (arr_epi_iff h.fits).mpr h.coker⟩

theorem denom_of_iso (hf : FitsArr U f) (hi : (arr U f).Iso) : Denom U f :=
  ⟨hf, (arr_mono_iff hf).mp hi.1, (arr_epi_iff hf).mp hi.2⟩

theorem arr_iso_iff (hf : FitsArr U f) : (arr U f).Iso ↔ Denom U f :=
  ⟨denom_of_iso hf, Denom.iso⟩

variable [∀ i, (C i).Reg]

/-! ## Clearing denominators -/

omit [UPTheory] in
private theorem fraction_aux {D : Sheet} [D.Length] [D.Ranked]
    {a b : D.Arr} {x y} (ha : a :ₒ x ⟶ y) (hm : b.Mono) (he : b.im = a.graph) :
    (x.fst y ⊚ b).Iso ∧ a ⊚ x.fst y ⊚ b = x.snd y ⊚ b := by
  constructor
  · apply Epi.iso_of_le
    · rw [epi_iff]
      intro v hv
      change v ∈ x.full at hv
      obtain ⟨z, hz, e⟩ := mem_im.mp (he.symm ▸ ha.mem_graph_apply v)
      exact ⟨z, hz, by rw [comp_apply, e, Ob.fst_zip, Ob.id_apply hv]⟩
    · change b.src.rk ≤ x.rk
      rw [← hm.len_eq, ← Arr.len_im, he, Arr.len_graph, ha.src]
  · refine Arr.ext rfl ha.tgt fun v => ?_
    exact (ha.mem_graph.mp (he ▸ b.apply_mem_im v)).2

/-- Every arrow has a one-sided fraction presentation. -/
theorem exists_fraction (a : (UP U C).Arr) :
    ∃ s f, Denom U s ∧ FitsArr U f ∧ (arr U s).tgt = a.src ∧ a ⊚ arr U s = arr U f := by
  obtain ⟨X, hx, ex⟩ := ob_lift a.src
  obtain ⟨Y, hy, ey⟩ := ob_lift a.tgt
  have ha : a :ₒ ob U X ⟶ ob U Y := ⟨ex.symm, ey.symm⟩
  let Z := fun i => X i ⊞ Y i
  have hz : Fits U Z := hx.plus hy
  obtain ⟨A, hA, eA⟩ := cut_lift_on hz (a := a.graph)
    (by unfold Z; rw [ob_plus hx hy]; exact ha.graph_le_full)
  let b := fun i => (Z i).incl (A i)
  have hb : FitsArr U b := hz.incl
  have hm := arr_mono hb (.of_forall fun _ => Ob.mono_incl ..)
  obtain ⟨hi, he⟩ := fraction_aux ha hm
    ((im_arr_incl hz (.of_forall hA)).trans eA)
  refine ⟨_, _, denom_of_iso ((hx.fst hy).comp hb) ?_,
    (hx.snd hy).comp hb, ?_, ?_⟩
  · rw [arr_comp (hx.fst hy) hb, arr_fst hx hy]
    exact hi
  · rw [tgt_arr]
    exact ex
  · rw [arr_comp (hx.fst hy) hb, arr_comp (hx.snd hy) hb,
      arr_fst hx hy, arr_snd hx hy]
    exact he

omit [UPTheory] in
private theorem equalizer_aux {D : Sheet} [D.Reg] {a b : D.Arr} (h : a.Par b) :
    a ⊚ (a-b).src.incl (a-b).ker = b ⊚ (a-b).src.incl (a-b).ker := by
  refine Arr.ext rfl h.tgt fun v => ?_
  have e := (mem_ker.mp (Ob.incl_apply_mem (a-b).src (a-b).ker v)).2
  rw [Arr.sub_apply h, sub_eq_zero] at e
  exact e

/-- Equal germs in UP agree after a further denominator. -/
theorem exists_equalizer (hf : FitsArr U f) (hg : FitsArr U g)
    (h : arr U f = arr U g) :
    ∃ s, Denom U s ∧ ∀ᶠ i in (U : Filter ι),
      (s i).tgt = (f i).src ∧ f i ⊚ s i = g i ⊚ s i := by
  let d := fun i => f i - g i
  have hd : FitsArr U d := hf.sub
  have e : (arr U d).ker = (arr U d).src.full := by
    unfold d
    rw [arr_sub hf hg, h]
    change (_ + -arr U g).ker = (arr U g).src.full
    rw [Arr.add_neg_arr, Ob.ker_zero]
  let s := fun i => (d i).src.incl (d i).ker
  have hs : FitsArr U s := hd.src.incl
  refine ⟨s, denom_of_iso hs ⟨arr_mono hs (.of_forall fun _ => Ob.mono_incl ..), ?_⟩, ?_⟩
  · have e' : (arr U s).tgt = (arr U d).src := by
      rw [src_arr]
      exact arr_tgt (.of_forall fun _ => Ob.tgt_incl ..)
    rw [Arr.Epi, e', ← e, ← cut_ker hd]
    exact im_arr_incl hd.src (.of_forall fun _ => Arr.ker_le_full _)
  · exact ((arr_par_iff hf hg).mp (h ▸ .refl _)).mono fun i hi =>
      ⟨Ob.tgt_incl (d i).src _, equalizer_aux hi⟩

/-! ## Descent -/

section

omit [∀ i, (C i).Reg]

/-- A fixed choice of representatives for object labels. -/
def rep (x : (UP U C).Ob) : ∀ i, (C i).Ob := (ob_lift x).choose

theorem fits_rep (x : (UP U C).Ob) : Fits U (rep x) :=
  (ob_lift x).choose_spec.1

@[simp] theorem ob_rep (x : (UP U C).Ob) : ob U (rep x) = x :=
  (ob_lift x).choose_spec.2

theorem rep_ob (hx : Fits U X) :
    ∀ᶠ i in (U : Filter ι), rep (ob U X) i = X i :=
  ob_reflect (fits_rep _) hx (ob_rep _)

end

namespace PreFun

variable {D : Sheet} (p : PreFun U C D) [p.Inverts]

theorem arr_eq_of_eq (hf : FitsArr U f) (hg : FitsArr U g) (e : UP.arr U f = UP.arr U g) :
    p.arr f = p.arr g := by
  obtain ⟨s, hs, h⟩ := exists_equalizer hf hg e
  have hi : (p.arr s).Iso := Inverts.iso hs
  have mf := h.mono fun _ hi => hi.1
  have mg := (mf.and ((arr_par_iff hf hg).mp (e ▸ .refl _))).mono fun _ ⟨hh, hp⟩ =>
    hh.trans hp.src
  apply hi.2.cancel
  · rw [(p.arr_on hs.fits).tgt, (p.arr_on hf).src]
    exact p.ob_congr hs.fits.tgt mf
  · rw [(p.arr_on hs.fits).tgt, (p.arr_on hg).src]
    exact p.ob_congr hs.fits.tgt mg
  · rw [← p.arr_comp hf hs.fits mf, ← p.arr_comp hg hs.fits mg]
    exact p.arr_congr (hf.comp hs.fits) (h.mono fun _ hi => hi.2)

private theorem exists_desc :
    ∃ F : (UP U C).Map D, F.Total ∧
      (∀ X, Fits U X → F.ob (UP.ob U X) = p.ob X) ∧
      ∀ f, FitsArr U f → F.arr (UP.arr U f) = p.arr f := by
  let q := fun x : (UP U C).Ob => p.ob (rep x)
  have hq X (hx : Fits U X) : q (UP.ob U X) = p.ob X :=
    p.ob_congr (fits_rep _) (rep_ob hx)
  let Good := fun a : (UP U C).Arr => ∃ f, FitsArr U f ∧ UP.arr U f = a
  have ex (a : (UP U C).Arr) : ∃ b,
      ∀ f, FitsArr U f → UP.arr U f = a → b = p.arr f := by
    by_cases h : Good a
    · obtain ⟨g, hg, rfl⟩ := h
      exact ⟨p.arr g, fun _ hf e => p.arr_eq_of_eq hg hf e.symm⟩
    exact ⟨(0 : D.Ob).id, fun f hf e => (h ⟨f, hf, e⟩).elim⟩
  let r a := (ex a).choose
  have hr f (hf : FitsArr U f) : r (UP.arr U f) = p.arr f :=
    (ex _).choose_spec f hf rfl
  let R : ExtensionData (UP U C) D := {
    Good := Good
    id x := by
      obtain ⟨X, hx, rfl⟩ := ob_lift x
      exact ⟨_, hx.id, UP.arr_id hx⟩
    add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ -
      exact ⟨_, hf.add, UP.arr_add hf hg⟩
    comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ -
      exact ⟨_, hg.comp hf, UP.arr_comp hg hf⟩
    clear a := by
      obtain ⟨s, f, hs, hf, em, e⟩ := exists_fraction a
      exact ⟨_, ⟨_, hs.fits, rfl⟩, hs.iso, em, ⟨_, hf, e.symm⟩⟩
    ob := q
    arr := r
    src_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, src_arr, hq _ hf.src]
      exact (p.arr_on hf).src
    tgt_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, tgt_arr, hq _ hf.tgt]
      exact (p.arr_on hf).tgt
    arr_id x := by
      obtain ⟨X, hx, rfl⟩ := ob_lift x
      rw [← UP.arr_id hx, hr _ hx.id, hq _ hx]
      exact p.arr_id hx
    arr_add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hp
      rw [hr _ hf, hr _ hg, ← UP.arr_add hf hg, hr _ hf.add]
      exact p.arr_add hf hg ((arr_par_iff hf hg).mp hp)
    arr_comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ e
      rw [tgt_arr, src_arr] at e
      rw [hr _ hf, hr _ hg, ← UP.arr_comp hg hf, hr _ (hg.comp hf)]
      exact p.arr_comp hg hf (ob_reflect hf.tgt hg.src e)
    arr_iso := by
      rintro _ ⟨f, hf, rfl⟩ hi
      rw [hr _ hf]
      exact Inverts.iso (denom_of_iso hf hi) }
  obtain ⟨F, ht, ho, ha⟩ := R.extend
  exact ⟨F, ht, fun X hx => (congrFun ho _).trans (hq X hx),
    fun f hf => (ha _ ⟨f, hf, rfl⟩).trans (hr f hf)⟩

/-- Descend through the rank ultraproduct. -/
def desc : (UP U C).Map D := p.exists_desc.choose

instance : p.desc.Total := p.exists_desc.choose_spec.1

theorem desc_ob (hx : Fits U X) : p.desc.ob (UP.ob U X) = p.ob X :=
  p.exists_desc.choose_spec.2.1 _ hx

theorem desc_arr (hf : FitsArr U f) : p.desc.arr (UP.arr U f) = p.arr f :=
  p.exists_desc.choose_spec.2.2 _ hf

end PreFun

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
