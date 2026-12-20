module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.AtlasDesc
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Bind
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Atlas bindings realize all UP links
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP
open Filter Topology

universe v
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet} [D.Length]

namespace Atlas
variable (A : Atlas U C D)

section

omit [Small.{1} ι] [UPTheory]

theorem reverse {X X' : ∀ i, (C i).Ob} {Y Y'}
    {a : A.Bind X Y} {b : A.Bind X' Y'} {j}
    (h : A.Arr a b (fun i => (X i).id) j) :
    j.Iso ∧ A.Arr b a (fun i => (X' i).id) j.inv := by
  have t := A.on h
  obtain ⟨k,r⟩ := A.total b a (f := fun i => (X' i).id) ((A.host h).mono fun _ e => ⟨rfl,e.tgt.symm⟩)
  have u := A.on r
  have l : k ⊚ j = j.src.id := by
    rw [t.src]
    exact A.unique (A.congr (A.comp r h)
      ((A.host h).mono fun _ e => Sheet.Arr.id_comp e.tgt)) (A.id a)
  have m : j ⊚ k = j.tgt.id := by
    rw [t.tgt]
    exact A.unique (A.congr (A.comp h r)
      ((A.host r).mono fun _ e => Sheet.Arr.id_comp e.tgt)) (A.id b)
  have iso : j.Iso := ⟨Sheet.Arr.mono_of_left_inv l, Sheet.Arr.epi_of_right_inv m⟩
  exact ⟨iso, (iso.inv_eq_of_left (t.tgt.trans u.src.symm) l).symm ▸ r⟩

end

variable [∀ i, (C i).Reg] [D.Ranked] [A.Torsor]

theorem label_exists (l : A.functor.UPLink) :
    ∃ b : A.Bind l.src l.tgt,
      A.Arr (A.point (ob U l.src)) b (fun i => (rep (ob U l.src) i).id) l.iso :=
  Torsor.move _ (rep_ob l.fits) ((A.ob_functor _).symm ▸ l.iso_on) l.isIso

def label (l : A.functor.UPLink) : A.Bind l.src l.tgt :=
  (A.label_exists l).choose

theorem label_arr (l : A.functor.UPLink) :
    A.Arr (A.point (ob U l.src)) (A.label l) (fun i => (rep (ob U l.src) i).id) l.iso :=
  (A.label_exists l).choose_spec

theorem label_eq {l : A.functor.UPLink} {b : A.Bind l.src l.tgt}
    (h : A.Arr (A.point (ob U l.src)) b (fun i => (rep (ob U l.src) i).id) l.iso) :
    A.label l = b := by
  apply Torsor.ext
  have t := A.comp h (A.reverse (A.label_arr l)).2
  rw [l.isIso.comp_inv,l.iso_on.tgt] at t
  exact A.congr t ((rep_ob l.fits).mono fun _ e => Sheet.Arr.id_comp e.symm)

theorem label_surjective {X Y} (a : A.Bind X Y) :
    ∃ l : A.functor.Bind X Y, A.label l.link = a := by
  have hx := A.fits a
  obtain ⟨j,h⟩ := A.total (A.point (ob U X)) a (f := fun i => (rep (ob U X) i).id)
    ((rep_ob hx).mono fun _ e => ⟨rfl,e⟩)
  refine ⟨⟨hx, Map.dom_all .., j, ?_, (A.reverse h).1⟩, A.label_eq h⟩
  rw [A.ob_functor]
  exact A.on h

variable {l m : A.functor.UPLink} {f : ∀ i, (C i).Arr} {g : D.Arr}

theorem label_linked (h : l.Arr m f g) :
    A.Arr (A.label l) (A.label m) f g := by
  rw [← h.eq, Map.UPLink.arr,A.arr_functor h.fits]
  apply A.congr (A.comp (A.label_arr m) (A.comp
    (A.pass_of l.fits m.fits h.host)
    (A.reverse (A.label_arr l)).2))
  filter_upwards [h.host,rep_ob m.fits] with i t e
  rw [Sheet.Arr.comp_id t.src,Sheet.Arr.id_comp (t.tgt.trans e.symm)]

theorem label_linked_iff :
    A.Arr (A.label l) (A.label m) f g ↔ l.Arr m f g :=
  ⟨fun h => ⟨A.host h, A.unique (A.label_linked ⟨A.host h,rfl⟩) h⟩, A.label_linked⟩

theorem label_bind_injective {X Y} {a b : A.functor.Bind X Y}
    (e : A.label a.link = A.label b.link) : a = b := by
  have h := A.label_arr a.link
  rw [e] at h
  have k : a.iso = b.iso := A.unique h (A.label_arr b.link)
  rcases a; rcases b; cases k; rfl

end Atlas
end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
