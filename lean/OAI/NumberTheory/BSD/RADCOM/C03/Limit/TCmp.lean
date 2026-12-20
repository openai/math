module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TArr

/-!
# Changing torsion links

`x.Same y` says the identity passes as an arrow from x to y;
thus sources agree ae, targets agree and arrows and cuts
pass at x iff at y. It needn't mean the presentations are the same!
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace TLink
open Sheet.Arr
variable [L.FractionLaws]
variable {x y z w : L.TLink} {a b : L.BLink}
variable {f : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

/-- Comparison for links with ae-equal sources. -/
def cmp (x y : L.TLink) : V.C.Arr :=
  x.arr y (fun i => (x.src i).id)

/-- Same link, up to presentation and ae changes. -/
structure Same (x y : L.TLink) : Prop where
  id : x.Arr y (fun i => (x.src i).id) x.tgt.id

theorem Same.src (h : x.Same y) : ∀ᶠ i in U, x.src i = y.src i :=
  h.id.host.mono fun _ hi => hi.tgt

theorem Same.tgt (h : x.Same y) : x.tgt = y.tgt := h.id.tgt

section
variable [L.ArrowLaws] (h : ∀ᶠ i in U, x.src i = y.src i)
include h

theorem arr_cmp : x.Arr y (fun i => (x.src i).id) (x.cmp y) :=
  x.arr_self y (h.mono fun _ hi => ⟨rfl,hi⟩)

theorem cmp_on : x.cmp y :ₒ x.tgt ⟶ y.tgt := (arr_cmp h).on

variable [L.CutLaws]

theorem iso_cmp : (x.cmp y).Iso := (arr_cmp h).iso (.of_forall fun _ => Ob.iso_id _)

theorem cmp_cmp (k : ∀ᶠ i in U, y.src i = z.src i) :
    y.cmp z ⊚ x.cmp y = x.cmp z :=
  ((arr_cmp k).comp (arr_cmp h)).eq_of
    (arr_cmp ((h.and k).mono fun _ ⟨hi,ki⟩ => hi.trans ki))
    (h.mono fun _ hi => by simp [hi])

end

variable [L.CutLaws]

@[simp] theorem cmp_self (x : L.TLink) : x.cmp x = x.tgt.id := (Arr.id x).eq

theorem Same.cmp (h : x.Same y) : x.cmp y = x.tgt.id := h.id.eq

theorem Same.refl (x : L.TLink) : x.Same x := ⟨Arr.id x⟩

/-- Changing presentation data up to ae equality. -/
theorem Same.of_pres (num : x.num.Same y.num)
    (p : ∀ᶠ i in U, x.p i = y.p i) (q : x.q = y.q) :
    x.Same y := by
  have k := (BLink.Arr.id x.num).same (.refl _) num
  have tx := x.q_on
  have ty := y.q_on
  rw [← q] at ty
  refine ⟨Arr.square k ?_ ⟨rfl, tx.tgt.symm.trans ty.tgt⟩ ?_⟩
  · filter_upwards [x.p_on,y.p_on,p] with i hx hy hi
    rw [← hi] at hy ⊢
    exact ⟨⟨rfl, hx.tgt.symm.trans hy.tgt⟩, by rw [id_comp hx.tgt, comp_id hx.src]⟩
  · rw [← q, id_comp tx.tgt, comp_id tx.src]

variable [L.ArrowLaws]

theorem inv_cmp (h : ∀ᶠ i in U, x.src i = y.src i) :
    (x.cmp y).inv = y.cmp x := by
  have k := h.mono fun _ hi => hi.symm
  apply (iso_cmp h).epi.cancel (by simp) ((cmp_on h).tgt.trans (cmp_on k).src.symm)
  rw [(iso_cmp h).inv_comp, cmp_cmp h k, cmp_self, (cmp_on h).src]

theorem Arr.cmp (h : x.Arr y f f') (k : z.Arr w f g') :
    g' ⊚ x.cmp z = y.cmp w ⊚ f' := by
  have e := h.host.and k.host
  have s := e.mono fun _ ⟨hi,ki⟩ => hi.src.symm.trans ki.src
  have t := e.mono fun _ ⟨hi,ki⟩ => hi.tgt.symm.trans ki.tgt
  exact (k.comp (arr_cmp s)).eq_of ((arr_cmp t).comp h)
    (h.host.mono fun _ hi => by rw [comp_id hi.src, id_comp hi.tgt])

namespace Same

theorem trans (h : x.Same y) (k : y.Same z) : x.Same z := by
  have t := k.id.comp h.id
  rw [← h.tgt] at t
  rw [id_comp (show x.tgt.id.tgt = x.tgt from rfl)] at t
  exact ⟨t.congr (h.src.mono fun _ hi => by simp [hi])⟩

theorem symm (h : x.Same y) : y.Same x := by
  constructor
  refine h.id.of_epi (Ob.iso_id _).epi (h.src.mono fun _ hi => ⟨rfl, hi.symm⟩)
    ⟨rfl, h.tgt.symm⟩ ?_
  rw [← h.tgt, id_comp (show x.tgt.id.tgt = x.tgt from rfl)]
  exact (Arr.id x).congr (h.src.mono fun _ hi => by simp [hi])

omit [L.CutLaws]

theorem plus (h : x.Same z) (k : y.Same w) : (x.plus y).Same (z.plus w) :=
  ⟨by simpa only [src_plus,tgt_plus,id_plus_id] using h.id.plus k.id⟩

theorem mul (h : x.Same z) (k : y.Same w) : (x * y).Same (z * w) :=
  ⟨by simpa only [src_mul,tgt_mul,Pi.mul_apply,Ob.id_mul] using h.id.mul k.id⟩

theorem mulLeft (h : x.Same y) (k : a.Same b) :
    (x.mulLeft a).Same (y.mulLeft b) :=
  ⟨by simpa only [src_mulLeft,tgt_mulLeft,Pi.mul_apply,Ob.id_mul]
      using h.id.mulLeft ((BLink.Arr.id a).same (.refl _) k)⟩

theorem mulRight (h : x.Same y) (k : a.Same b) :
    (x.mulRight a).Same (y.mulRight b) :=
  ⟨by simpa only [src_mulRight,tgt_mulRight,Pi.mul_apply,Ob.id_mul]
      using h.id.mulRight ((BLink.Arr.id a).same (.refl _) k)⟩

end Same

theorem Arr.same (h : x.Arr y f f') (s : x.Same z) (t : y.Same w) :
    z.Arr w f f' := by
  have p := t.id.comp (h.comp s.symm.id)
  rw [comp_id (h.src.trans s.tgt), id_comp h.tgt] at p
  exact p.congr ((h.host.and s.src).mono fun _ ⟨hi,si⟩ => by
    rw [comp_id (hi.src.trans si), id_comp hi.tgt])

variable {A : ∀ i, (W i).C.Cut} {B : V.C.Cut}

theorem Cut.map_cmp (h : x.Cut A B) (s : ∀ᶠ i in U, x.src i = y.src i) :
    y.Cut A ((x.cmp y).map B) :=
  ((arr_cmp s).map h).congr
    (h.host.mono fun _ hi => by rw [Ob.map_id, inf_eq_left.mpr hi])

theorem Cut.same (h : x.Cut A B) (s : x.Same y) : y.Cut A B := by
  have p := h.map_cmp s.src
  rwa [s.cmp, Ob.map_id, inf_eq_left.mpr h.le] at p

theorem Same.cut (s : x.Same y) : x.cut = y.cut := funext fun A =>
  ((x.cut_restrict A).same s).eq_of (y.cut_restrict A)
    (s.src.mono fun _ hi => by rw [hi])

end TLink
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
