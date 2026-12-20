module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSelect
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Subquotients on ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
open Ob Sheet.Arr

variable [F.Total] [F.PP]

theorem exists_mono (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), f i :ₒ X i ⟶ l.src i)
    (ha : a :ₒ x ⟶ l.tgt)
    (ef : ∀ᶠ i in (U : Filter _), (f i).Mono) (ea : a.Mono)
    (im : l.cut (fun i => (f i).im) = a.im) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ m.Arr l f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_le)
  have fits := FitsArr.of_on hx l.fits hf
  have onF : UP.arr U f :ₒ UP.ob U X ⟶ l.toLink.src := UP.arr_on hf
  rw [l.cut_eq_of_fits fits.im, UP.cut_im fits] at im
  obtain ⟨m,s,t,e⟩ := l.toLink.exists_link_mono onF.tgt ha.tgt (UP.arr_mono fits ef) ea
    im (F.dom_all _)
  refine ⟨ofLink m hx (s.trans onF.src).symm, rfl, t.trans ha.src, arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact e

theorem exists_epi (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), f i :ₒ l.src i ⟶ X i)
    (ha : a :ₒ l.tgt ⟶ x)
    (ef : ∀ᶠ i in (U : Filter _), (f i).Epi) (ea : a.Epi)
    (ker : l.cut (fun i => (f i).ker) = a.ker) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ l.Arr m f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_le)
  have fits := FitsArr.of_on l.fits hx hf
  have onF : UP.arr U f :ₒ l.toLink.src ⟶ UP.ob U X := UP.arr_on hf
  rw [l.cut_eq_of_fits fits.ker, UP.cut_ker fits] at ker
  obtain ⟨m,s,t,e⟩ := l.toLink.exists_link_epi onF.src ha.src (UP.arr_epi fits ef) ea
    ker (F.dom_all _)
  refine ⟨ofLink m hx (s.trans onF.tgt).symm, rfl, t.trans ha.tgt, arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact e

section
variable [∀ i, (C i).Reg] [D.Reg]

theorem exists_sub (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    ∃ m : F.UPLink,
      m.src = (fun i => (l.src i).sub (A i)) ∧ m.tgt = l.tgt.sub (l.cut A) ∧
      m.Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A)) := by
  apply exists_mono _ (.of_forall fun _ => incl_on ..) (incl_on ..)
    (.of_forall fun _ => mono_incl ..) (mono_incl ..)
  simp only [im_incl_inf, cut_inf, cut_full]

def sub (l : F.UPLink) (A : ∀ i, (C i).Cut) : F.UPLink :=
  select (exists_sub l A)

@[simp, wt] theorem src_sub (l : F.UPLink) (A) :
    (l.sub A).src = fun i => (l.src i).sub (A i) := rfl

@[simp, wt] theorem tgt_sub (l : F.UPLink) (A) :
    (l.sub A).tgt = l.tgt.sub (l.cut A) := rfl

theorem Arr.incl (l : F.UPLink) (A) :
    (l.sub A).Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A)) :=
  select_spec (exists_sub l A)

theorem eq_sub (h : m.src = fun i => (l.src i).sub (A i))
    (e : m.Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A))) :
    m = l.sub A :=
  eq_of_mono h e (Arr.incl ..) (by wt)

@[simp] theorem sub_inf (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.sub (fun i => A i ⊓ (l.src i).full) = l.sub A := by
  apply eq_sub
  · simp
  · simpa only [incl_inf, cut_inf, cut_full] using
      (Arr.incl l (fun i => A i ⊓ (l.src i).full))

end

section
variable [∀ i, (C i).Coker] [D.Coker]

theorem exists_quot (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    ∃ m : F.UPLink,
      m.src = (fun i => (l.src i).quot (A i)) ∧ m.tgt = l.tgt.quot (l.cut A) ∧
      l.Arr m (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A)) := by
  apply exists_epi _ (.of_forall fun _ => proj_on ..) (proj_on ..)
    (.of_forall fun _ => epi_proj ..) (epi_proj ..)
  simp only [ker_proj_inf, cut_inf, cut_full]

def quot (l : F.UPLink) (A : ∀ i, (C i).Cut) : F.UPLink :=
  select (exists_quot l A)

@[simp, wt] theorem src_quot (l : F.UPLink) (A) :
    (l.quot A).src = fun i => (l.src i).quot (A i) := rfl

@[simp, wt] theorem tgt_quot (l : F.UPLink) (A) :
    (l.quot A).tgt = l.tgt.quot (l.cut A) := rfl

theorem Arr.proj (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.Arr (l.quot A) (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A)) :=
  select_spec (exists_quot l A)

theorem eq_quot (h : m.src = fun i => (l.src i).quot (A i))
    (e : l.Arr m (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A))) :
    m = l.quot A :=
  eq_of_epi h e (Arr.proj ..) (by wt)

@[simp] theorem quot_inf (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.quot (fun i => A i ⊓ (l.src i).full) = l.quot A := by
  apply eq_quot
  · simp
  · simpa only [proj_inf, cut_inf, cut_full] using
      (Arr.proj l (fun i => A i ⊓ (l.src i).full))

end

theorem Arr.subMap [∀ i, (C i).Reg] [D.Reg] (h : l.Arr m f a)
    (e : ∀ᶠ i in (U : Filter _), (f i).map (A i) ≤ B i) :
    (l.sub A).Arr (m.sub B) (fun i => (f i).subMap (A i) (B i)) (a.subMap (l.cut A) (m.cut B)) := by
  have t := arr_self (l.sub A) (m.sub B) (f := fun i => (f i).subMap (A i) (B i))
    (h.host.mono fun i hi => by simp only [src_sub]; wt)
  have ha := h.on
  refine ⟨t.host, (subMap_eq (by wt) ?_).symm⟩
  rw [ha.src, ha.tgt]
  exact (((Arr.incl m B).comp t).congr ((h.host.and e).mono fun _ r =>
    r.1.incl_subMap r.2)).unique (h.comp (Arr.incl l A))

theorem Arr.quotMap [∀ i, (C i).Coker] [D.Coker] (h : l.Arr m f a)
    (e : ∀ᶠ i in (U : Filter _), (f i).map (A i) ≤ B i) :
    (l.quot A).Arr (m.quot B) (fun i => (f i).quotMap (A i) (B i)) (a.quotMap (l.cut A) (m.cut B)) := by
  have t := arr_self (l.quot A) (m.quot B) (f := fun i => (f i).quotMap (A i) (B i))
    (h.host.mono fun i hi => by simp only [src_quot]; wt)
  have ha := h.on
  refine ⟨t.host, (quotMap_eq (by wt) ?_).symm⟩
  rw [ha.src, ha.tgt]
  exact ((t.comp (Arr.proj l A)).congr ((h.host.and e).mono fun _ r =>
    r.1.quotMap_proj r.2)).unique ((Arr.proj m B).comp h)

variable [∀ i, (C i).Ab] [D.Ab]

def cell (l : F.UPLink) (A B : ∀ i, (C i).Cut) : F.UPLink :=
  (l.sub B).quot (fun i => ((l.src i).incl (B i)).comap (A i))

@[simp, wt] theorem src_cell (l : F.UPLink) (A B) :
    (l.cell A B).src = fun i => (l.src i).cell (A i) (B i) := rfl

@[simp, wt] theorem tgt_cell (l : F.UPLink) (A B) :
    (l.cell A B).tgt = l.tgt.cell (l.cut A) (l.cut B) := by
  rw [cell, tgt_quot, (Arr.incl l B).cut_comap]
  rfl

theorem Arr.cls (l : F.UPLink) (A B) :
    (l.sub B).Arr (l.cell A B) (fun i => (l.src i).cls (A i) (B i))
      (l.tgt.cls (l.cut A) (l.cut B)) := by
  have h := Arr.proj (l.sub B) (fun i => ((l.src i).incl (B i)).comap (A i))
  rw [(Arr.incl l B).cut_comap] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
