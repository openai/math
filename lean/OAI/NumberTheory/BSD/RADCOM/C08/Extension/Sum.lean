module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Lift
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Display
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Boost
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Graph
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Structural
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Lift
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-!
# Lifts under sums

Handles the left distributivity for slot alignment.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u

/-! ## Sums under hats -/
section
variable {W : Coh} [W.Here] {G : QGroup}
variable {Φ : CoreAction W G} [Φ.Basic]
variable {S : W.C.Ob} {ρ : ℝ} {P : Profile G} {hat : Hat W}
variable (h : Induces Φ S ρ P hat)
include h

lemma hat_box {A B : W.C.Ob} {X Y : W.G.Cut}
    (x : Φ.Code A X) (y : Φ.Code B Y) :
    hat (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) =
      ((W.η.ob S).mulPlus (W.η.ob A) (W.η.ob B)).inv.map
        ((W.η.ob (S*A)).box (W.η.ob (S*B)) (hat A X) (hat B Y)) := by
  have n := x.neutral.plus y.neutral
  have l := W.integral_inl x.neutral.bundle y.neutral.bundle
  have r := W.integral_inr x.neutral.bundle y.neutral.bundle
  rwₒ [W.η.ob_mul, W.η.ob_mul]
  rw [Ob.inv_mulPlus, Arr.map_copair_box (by wt) (by wt) (by wt)]
  rw [Ob.box, h.sup (x.map l n) (y.map r n), h.map x n l, h.map y n r]

lemma hatted_sum {s s' t t' : W.C.Slice} (x : Coded Φ s) (y : Coded Φ s')
    (m : Hatted S hat s t) (n : Hatted S hat s' t') :
    let f := (S.mulPlus s.host s'.host).inv
    let u := (t ⊞ t').postHost f
    Hatted S hat (s ⊞ s') u ∧
      W.η.slice u =
        (W.η.slice t ⊞ W.η.slice t').postHost
          ((W.η.ob S).mulPlus (W.η.ob s.host) (W.η.ob s'.host)).inv := by
  intro f u
  have r := m.sat.plus n.sat
  have src : f.src = (t ⊞ t').host := by simp [f, m.host, n.host]
  have eq : W.η.slice u =
        (W.η.slice t ⊞ W.η.slice t').postHost
          ((W.η.ob S).mulPlus (W.η.ob s.host) (W.η.ob s'.host)).inv := by
    rw [r.eta_postHost src, m.sat.eta_plus n.sat]
    rwₒ [W.η.arr_inv, W.η.arr_mulPlus]
  refine ⟨⟨r.postHost_iso src (by unfold f; wt), by simp [u, f], ?_, ?_⟩, eq⟩
  · rw [eq, Slice.lo_postHost, x.sat.eta_plus y.sat, x.sat.eta.lo_plus y.sat.eta,
      m.sat.eta.lo_plus n.sat.eta, m.lo, n.lo,
      Map.host_slice, Map.host_slice, m.host, n.host]
    exact (hat_box h x.lo y.lo).symm
  · rw [eq, Slice.hi_postHost, x.sat.eta_plus y.sat, x.sat.eta.hi_plus y.sat.eta,
      m.sat.eta.hi_plus n.sat.eta, m.hi, n.hi,
      Map.host_slice, Map.host_slice, m.host, n.host]
    exact (hat_box h x.hi y.hi).symm

end

/-! ## Rehosting alignments -/
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh}
variable {G : QGroup} {L : Joint U W D}

structure Rehost {C : Sheet} (s t : C.Slice) (f g : C.Arr) : Prop where
  over : s.Over t f g
  iso : g.Iso
  hi : f.map s.hi = t.hi

omit [UPTheory] in
lemma rehost_sum (Z : W.G.Ob) {s t : W.G.Slice} (x : s.Valid) (y : t.Valid) :
    Rehost (Z.whole * s ⊞ Z.whole * t) (Z.whole * (s ⊞ t))
      (Z.mulPlus s.host t.host).inv (Z.mulPlus s.obj t.obj).inv := by
  have z := Z.valid_whole
  have a := z.mul (x.plus y)
  have b := (z.mul x).plus (z.mul y)
  obtain ⟨o,hi⟩ := x.over_mulPlus_of_valid y z a b
  refine ⟨o.inv (by wt) (by wt) hi, by wt, ?_⟩
  change (Ob.mulPlus Z s.host t.host).map _ = _ at hi
  rw [(Ob.iso_mulPlus ..).map_inv, ← hi, (Ob.iso_mulPlus ..).mono.comap_map]
  rw [Ob.src_mulPlus]
  exact a.hi_le

lemma rehost_align {l m n k : L.g.UPLink} {s t u v : ι → W.G.Slice}
    {f g r : ι → W.G.Arr} {d : D.G.Arr}
    (h : Endpt.Align l s m t)
    (o : ∀ᶠ i in U, Rehost (s i) (u i) (r i) (f i))
    (b : ∀ᶠ i in U, Rehost (t i) (v i) (r i) (g i))
    (p : l.Arr n f d) (q : m.Arr k g d) :
    Endpt.Align n u k v :=
  h.image (o.mono fun _ x => x.over) (b.mono fun _ x => x.over)
    (o.mono fun _ x => x.iso) (b.mono fun _ x => x.iso)
    (o.mono fun _ x => x.hi) (b.mono fun _ x => x.hi) p q

lemma link_sum (a b c : L.g.UPLink) :
    ((a*b).plus (a*c)).Arr (a * b.plus c)
      (fun i => ((a.src i).mulPlus (b.src i) (c.src i)).inv)
      (a.tgt.mulPlus b.tgt c.tgt).inv := by
  simp only [Ob.inv_mulPlus]
  have t := Map.UPLink.Arr.id a
  exact (t.mul (.inl b c)).copair (t.mul (.inr b c))

lemma relink [D.Here] (j : L.BLink) (d : D.G.Arr)
    (on : d.src = j.g.tgt) (iso : d.Iso) :
    ∃ k : L.BLink, k.src = j.src ∧ D.Isom j.tgt k.tgt d ∧
      j.g.Arr k.g (fun i => (j.g.src i).id) d := by
  let l := j.g.post ⟨on,rfl⟩ iso
  let k := L.mkBLink j.adm l j.eta_src
  refine ⟨k,rfl,?_,j.g.arr_post ⟨on,rfl⟩ iso⟩
  have e : j.g.cmp k.g = d := j.g.cmp_post ⟨on,rfl⟩ iso
  rw [← e]
  exact Ultra.BLink.isom_cmp (Eventually.of_forall fun _ => rfl)

/-! ## Lift of a sum -/

variable [W.Here] [D.Here]
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
variable {A A' : Part L} {B B' : ZSeq G ι → D.C.Ob} {X X' : D.C.Ob}
variable [Φ.Basic] [SlideOps (Strong.id W) L Φ]

public theorem Spool.Lifts.sum (hp : p.Valid Φ c S ρ P)
    (hx : p.Lifts Φ c A B X) (hy : p.Lifts Φ c A' B' X') :
    ∃ Z, p.Lifts Φ c (A+A') (fun z => B z ⊞ B' z) Z ∧
      D.Isom Z (X ⊞ X') ((D.η.ob S).mulPlus A.base A'.base) := by
  obtain ⟨s,t,j,h⟩ := hx
  obtain ⟨s',t',j',h'⟩ := hy
  have disp : Displays (s+s') Φ c (A+A') (fun z => B z ⊞ B' z) :=
    ⟨h.toShows.plus h'.toShows,
      h.boosted.plus h'.boosted (h.sat 1) (h'.sat 1)⟩

  -- Slot link for sum: postcompose with inverse distributivity.
  let d := p.g.tgt.mulPlus s.shadow.g.tgt s'.shadow.g.tgt
  have e : d.inv.src = (j.plus j').g.tgt := by
    simp [d, h.thread.align.eq, h'.thread.align.eq]
  have iso : d.Iso := Ob.iso_mulPlus ..
  obtain ⟨k,src,equiv,arr⟩ := relink (j.plus j') _ e iso.inv
  refine ⟨k.tgt,?_,?_⟩
  swap
  · have eq : d = (D.η.ob S).mulPlus A.base A'.base := by
      rw [hp.eta_tgt, ← h.shadow_same.base, ← h'.shadow_same.base]
      unfold Pack.base Pack.tgt
      rw [s.shadow.b.eta_tgt, s'.shadow.b.eta_tgt]
    rw [← h.target, ← h'.target, ← eq, ← iso.inv_inv]
    exact equiv.inv

  -- Slot intervals: change host along inverse distributivity.
  let f i := ((p.src i).mulPlus (s.slice 1 i).host (s'.slice 1 i).host).inv
  let u i := (t i ⊞ t' i).postHost (f i)
  let r i := ((W.η.ob (p.src i)).mulPlus
    (W.η.ob (s.slice 1 i).host) (W.η.ob (s'.slice 1 i).host)).inv
  have hats : ∀ᶠ i in U,
      Hatted (p.src i) (p.hat i) ((s+s').slice 1 i) (u i) ∧
      W.η.slice (u i) = (W.η.slice (t i) ⊞ W.η.slice (t' i)).postHost (r i) := by
    filter_upwards [h.toDisplays.coded 1, h'.toDisplays.coded 1, h.thread.hat, h'.thread.hat]
      with i a b g g'
    exact hatted_sum (hp.indu i) a b g g'
  refine ⟨s+s', u, k, disp, ⟨hats.mono (fun _ v => v.1), ?_, ?_⟩, rfl⟩
  · rw [src, Ultra.BLink.src_plus]
    filter_upwards [h.thread.src, h'.thread.src] with i a b
    rw [a, b]
    rfl

  -- Transport alignment via this rehosting.
  have align := h.thread.align.plus h'.thread.align
  refine rehost_align (r := r) align ?_ ?_ arr (link_sum p.g s.shadow.g s'.shadow.g)
  · filter_upwards [hats, h.thread.hat, h'.thread.hat,
      align.src.valid, align.src.eq] with i hat g g' val eq
    have dsrc : (r i).src = (W.η.slice (t i) ⊞ W.η.slice (t' i)).host := by
      simp [r,g.host,g'.host]
      rwₒ [W.η.ob_mul, W.η.ob_mul]
    have mono : (r i).Mono := by unfold r; wt
    change (j.plus j').g.src i = _ at eq
    rw [hat.2, eq]
    exact ⟨val.over_postHost dsrc mono, Ob.iso_id _, (Slice.hi_postHost ..).symm⟩
  · filter_upwards [h.clear_sat, h'.clear_sat, hp.eta_src,
      (h.toDisplays.aligned 1).tgt.eq, (h'.toDisplays.aligned 1).tgt.eq,
      h.toDisplays.host_eq 1, h'.toDisplays.host_eq 1]
      with i a b eqs eq eq' host host'
    unfold r
    rw [show (s+s').clear i = s.clear i ⊞ s'.clear i from rfl,
      a.eta_plus b, ← eqs, eq, eq', host, host']
    exact rehost_sum _ a.eta b.eta

end OAI.NumberTheory.BSD.RADCOM.Renew
