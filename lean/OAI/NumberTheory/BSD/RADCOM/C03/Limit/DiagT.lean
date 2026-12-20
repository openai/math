module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinkOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Diagonal links on torsion

Present a torsion object of Z as a quotient of a bundle.
The diagonal data on the presentation form a TLink. Then
all cuts and arrows from Z pass, even using different presentations
for source and target.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace Diag

variable {Z : Coh} [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
variable {F : ∀ i, Z.Strong (W i)} (D : L.Diag F)

/-- Diagonal bundle link up to ae equality on sources. -/
structure IsB (a : L.BLink) (A : Z.C.Ob) : Prop where
  bundle : Z.Bundle A
  src : ∀ᶠ i in U, a.src i = (F i).c.ob A
  tgt : a.tgt = D.c.ob A
  g : a.g = D.link (Z.η.ob A)

/-- Diagonal torsion link. -/
structure IsT (x : L.TLink) (X : Z.C.Ob) : Prop where
  tor : Z.Tor X
  src : ∀ᶠ i in U, x.src i = (F i).c.ob X
  tgt : x.tgt = D.c.ob X
  pres : ∃ A f, (f :ₒ A ⟶ X) ∧ D.IsB x.num A ∧
    (∀ᶠ i in U, x.p i = (F i).c.arr f) ∧ x.q = D.c.arr f

variable {a b : L.BLink} {x y : L.TLink} {A B X Y : Z.C.Ob} {J : Z.C.Cut} {f : Z.C.Arr}

theorem isB_blink (h : Z.Bundle A) : D.IsB (D.blink h) A :=
  ⟨h, .of_forall fun _ => rfl, rfl, rfl⟩

variable {D}
namespace IsB

theorem arr (ha : D.IsB a A) (hb : D.IsB b B) (hf : f :ₒ A ⟶ B) :
    a.Arr b (fun i => (F i).c.arr f) (D.c.arr f) where
  host := by
    filter_upwards [ha.src,hb.src] with i h k
    rw [h,k]
    exact (F i).c.arr_on hf
  on := by rw [ha.tgt,hb.tgt]; exact D.c.arr_on hf
  eta := by rw [ha.g,hb.g]; exact (D.blink_arr ha.bundle hb.bundle hf).eta

theorem plus (ha : D.IsB a A) (hb : D.IsB b B) :
    D.IsB (a.plus b) (A ⊞ B) where
  bundle := ha.bundle.plus hb.bundle
  src := by
    filter_upwards [ha.src,hb.src] with i h k
    simp only [BLink.src_plus, h, k, (F i).c.ob_plusT]
  tgt := by rw [BLink.tgt_plus, ha.tgt, hb.tgt, D.c.ob_plusT]
  g := by rw [BLink.g_plus, ha.g, hb.g, Z.η.ob_plusT, D.link_plus]

theorem mul (ha : D.IsB a A) (hb : D.IsB b B) :
    D.IsB (a * b) (A * B) where
  bundle := ha.bundle.mul hb.bundle
  src := by
    filter_upwards [ha.src,hb.src] with i h k
    simp only [BLink.src_mul, Pi.mul_apply, h, k, (F i).c.ob_mulT]
  tgt := by rw [BLink.tgt_mul, ha.tgt, hb.tgt, D.c.ob_mulT]
  g := by rw [BLink.g_mul, ha.g, hb.g, Z.η.ob_mulT, D.link_mul]

variable [L.BundleLaws]

theorem fullCut (ha : D.IsB a A) (h : J ≤ A.full)
    (e : Z.η.cut J = (Z.η.ob A).full) :
    a.FullCut (fun i => (F i).c.cut J) (D.c.cut J) where
  host := by
    filter_upwards [ha.src] with i hi
    rw [hi]
    exact (F i).c.cut_le_fullT h
  le := by rw [ha.tgt]; exact D.c.cut_le_fullT h
  pass := by
    have e' : Z.η.ob (A.sub J) = Z.η.ob A := by rw [Z.η.ob_subT h,e,Ob.sub_full]
    rw [ha.tgt, ha.g, ← D.c.ob_subT h, ← e']
    apply (D.blink (ha.bundle.sub J)).pass.congr
    filter_upwards [ha.src] with i hi
    rw [hi]
    exact (F i).c.ob_subT h

theorem fullCut_comap (ha : D.IsB a A) (hf : f :ₒ A ⟶ X)
    (hx : Z.Tor X) (h : J ≤ X.full) :
    a.FullCut (fun i => (F i).c.cut (f.comap J)) (D.c.cut (f.comap J)) := by
  apply ha.fullCut
  · rw [← hf.src]; exact f.comap_le_full _
  · rw [Z.η.cut_comapT (f := f) (by rwa [hf.tgt]), hx.cut h, ← Z.tor_iff.mp hx,
      Sheet.Arr.comap_full (Z.η.arr_on hf).tgt, (Z.η.arr_on hf).src]

end IsB

namespace IsT

theorem cut [L.BundleLaws] (hx : D.IsT x X) (h : J ≤ X.full) :
    x.Cut (fun i => (F i).c.cut J) (D.c.cut J) where
  host := by
    filter_upwards [hx.src] with i hi
    rw [hi]
    exact (F i).c.cut_le_fullT h
  le := by rw [hx.tgt]; exact D.c.cut_le_fullT h
  lift := by
    have ⟨A,f,hf,ha,hp,hq⟩ := hx.pres
    have hj : J ≤ f.tgt.full := by rwa [hf.tgt]
    rw [hq, ← D.c.cut_comapT hj]
    apply (ha.fullCut_comap hf hx.tor h).congr
    filter_upwards [hp] with i hi
    rw [hi,(F i).c.cut_comapT hj]

theorem plus [L.FractionLaws] (hx : D.IsT x X) (hy : D.IsT y Y) :
    D.IsT (x.plus y) (X ⊞ Y) where
  tor := hx.tor.plus hy.tor
  src := by
    filter_upwards [hx.src,hy.src] with i h k
    simp only [TLink.src_plus, h, k, (F i).c.ob_plusT]
  tgt := by rw [TLink.tgt_plus,hx.tgt,hy.tgt,D.c.ob_plusT]
  pres := by
    have ⟨A,f,hf,ha,hp,hq⟩ := hx.pres
    have ⟨B,g,hg,hb,kp,kq⟩ := hy.pres
    refine ⟨A ⊞ B, f ⊞ g, hf.plus hg, ha.plus hb, ?_, ?_⟩
    · filter_upwards [hp,kp] with i h k
      simp only [TLink.p_plus, h, k, (F i).c.arr_plusT]
    · rw [TLink.q_plus,hq,kq,D.c.arr_plusT]

theorem arr [L.BundleLaws] [L.FractionLaws] (hx : D.IsT x X) (hy : D.IsT y Y)
    (hf : f :ₒ X ⟶ Y) :
    x.Arr y (fun i => (F i).c.arr f) (D.c.arr f) where
  host := by
    filter_upwards [hx.src,hy.src] with i h k
    rw [h,k]
    exact (F i).c.arr_on hf
  on := by rw [hx.tgt,hy.tgt]; exact D.c.arr_on hf
  graph := by
    simpa only [Sheet.Map.cut_graphT] using
      (hx.plus hy).cut (show f.graph ≤ (X ⊞ Y).full from hf.graph_le_full)

end IsT

variable (D) [L.BundleLaws]

theorem fraction (ha : Z.Bundle A) (hf : f :ₒ A ⟶ X) (e : f.Epi) (hx : Z.Tor X) :
    L.Fraction (D.blink ha) (fun i => (F i).c.ob X) (D.c.ob X)
      (fun i => (F i).c.arr f) (D.c.arr f) where
  host := .of_forall fun i => ⟨(F i).tor hx, (F i).c.arr_on hf, (F i).c.epi_arrT e⟩
  tor := D.tor hx
  on := D.c.arr_on hf
  epi := D.c.epi_arrT e
  ker := by
    simpa only [Sheet.Arr.comap_bot, Sheet.Map.cut_kerT] using
      (D.isB_blink ha).fullCut_comap hf hx bot_le

/-- One choice of torsion link. -/
def tlink (hx : Z.Tor X) : L.TLink :=
  ⟨_,_,_,_,_, D.fraction (Strict.roof_src X)
    ⟨rfl, Strict.roof_tgt X⟩ (Strict.roof_epi X) hx⟩

theorem isT_tlink (hx : Z.Tor X) : D.IsT (D.tlink hx) X where
  tor := hx
  src := .of_forall fun _ => rfl
  tgt := rfl
  pres := ⟨_, Z.roof X, ⟨rfl, Strict.roof_tgt X⟩, D.isB_blink (Strict.roof_src X),
    .of_forall fun _ => rfl, rfl⟩

@[simp] theorem src_tlink (hx : Z.Tor X) :
    (D.tlink hx).src = fun i => (F i).c.ob X := rfl

@[simp] theorem tgt_tlink (hx : Z.Tor X) :
    (D.tlink hx).tgt = D.c.ob X := rfl

theorem tlink_arr [L.FractionLaws] (hx : Z.Tor X) (hy : Z.Tor Y) (hf : f :ₒ X ⟶ Y) :
    (D.tlink hx).Arr (D.tlink hy) (fun i => (F i).c.arr f) (D.c.arr f) :=
  (D.isT_tlink hx).arr (D.isT_tlink hy) hf

theorem tlink_cut (hx : Z.Tor X) (h : J ≤ X.full) :
    (D.tlink hx).Cut (fun i => (F i).c.cut J) (D.c.cut J) :=
  (D.isT_tlink hx).cut h

variable {v : ∀ i, (W i).Place} {w : V.Place} {z : Z.Place}

theorem places (p : L.Lines v w) (h : ∀ᶠ i in U, (F i).Places z (v i)) :
    D.Places z w where
  line t := by
    apply BLink.tgt_eq (a := D.blink (z.isLine t).bundle) (b := p.line t)
    · exact h.mono fun _ hi => hi.line t
    · simp [(z.isLine t).eta]

theorem isB_line (p : L.Lines v w) (h : ∀ᶠ i in U, (F i).Places z (v i)) (t : ℝ) :
    D.IsB (p.line t) (z.line t) where
  bundle := (z.isLine t).bundle
  src := h.mono fun _ hi => (hi.line t).symm
  tgt := ((D.places p h).line t).symm
  g := by simp [(z.isLine t).eta]

variable {D} in
theorem IsB.shift (ha : D.IsB a A) (p : L.Lines v w)
    (h : ∀ᶠ i in U, (F i).Places z (v i)) (t : ℝ) :
    D.IsB (p.shift t a) (z.shift t A) :=
  (D.isB_line p h t).mul ha

end Diag
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
