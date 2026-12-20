module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FullOps
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinkOps
import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Shear
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Torsion cut limits
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

open BLink.FullCut

section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}



variable {x y : L.TLink} {F H : ∀ i, (W i).C.Cut} {G K : V.C.Cut}

private theorem bound (h : x.Cut F G) :
    ∀ᶠ i in U, F i ≤ (x.p i).tgt.full := by
  filter_upwards [h.host, x.frac.host] with i l e; rwa [e.2.1.tgt]

private theorem le_q (h : x.Cut F G) : G ≤ x.q.tgt.full := x.frac.on.tgt.symm ▸ h.le

private theorem ker_le (x : L.TLink) (F : ∀ i, (W i).C.Cut) :
    ∀ᶠ i in U, (x.p i).ker ≤ (x.p i).comap (F i) :=
  .of_forall fun _ => Arr.ker_le_comap ..

variable [L.BundleLaws]

private theorem cutCharge (h : x.Cut F G) :
    Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G)) := by
  have aux {S : Coh} {p : S.C.Arr} {X} (e : p.Epi) (l : X ≤ p.tgt.full) :
      S.charge (p.comap X) - S.charge p.ker = S.charge X := by
    rw [Charge.comap, e.im, inf_eq_right.mpr l, add_sub_cancel_right]
  rw [← aux x.frac.epi (le_q h)]
  exact (h.lift.charge.sub x.frac.ker.charge).congr'
    ((x.frac.host.and (bound h)).mono fun _ p => aux p.1.2.2 p.2)

variable [∀ i, (W i).Core] [V.Core]

private theorem cutTotal (x : L.TLink) (l : ∀ᶠ i in U, F i ≤ (x.src i).full) :
    ∃ G, x.Cut F G := by
  obtain ⟨K, k⟩ := x.frac.ker.total (ker_le x F) (by
    filter_upwards [x.frac.host] with i e
    rw [← e.2.1.src]
    exact Arr.comap_le_full ..)
  refine ⟨x.q.map K, l, x.frac.on.tgt ▸ x.q.map_le_full K, ?_⟩
  rw [Arr.comap_map, x.frac.on.src, inf_eq_left.mpr k.le,
    sup_eq_right.mpr (x.frac.ker.mono k (ker_le x F))]
  exact k

private theorem cutFull (x : L.TLink) :
    x.Cut (fun i => (x.src i).full) x.tgt.full where
  host := .of_forall fun _ => le_rfl
  le := le_rfl
  lift := by
    refine (full x.num).congr₂ ?_ ?_
    · filter_upwards [x.frac.host] with i e; rw [Arr.comap_full e.2.1.tgt, e.2.1.src]
    · rw [Arr.comap_full x.frac.on.tgt, x.frac.on.src]

/-- Carry full cuts through an isomorphism of bundles. -/
private theorem transportFull {a b : L.BLink} {f g}
    (u : a.Arr b f g) (iso : ∀ᶠ i in U, (f i).Iso) (h : a.FullCut F G) :
    b.FullCut (fun i => (f i).map (F i)) (g.map G) := by
  refine (image (u.comp h.incl) ?_ ?_).congr₂ ?_ ?_
  · filter_upwards [u.host, iso] with i on e
    exact e.mono.comp (by wt) (by wt)
  · filter_upwards [u.host, iso, h.full_src] with i on e z
    rw [Sheet.Map.arr_compT _ (by wt), z.eta_incl, Arr.comp_id (by wt)]
    wt
  · filter_upwards [h.host, u.host] with i hi f
    rw [Arr.im_comp, Ob.im_incl hi]
  · rw [Arr.im_comp, Ob.im_incl h.le]

variable [L.FractionLaws]

private theorem cutBox (h : x.Cut F G) (k : y.Cut H K) :
    (x.plus y).Cut
      (fun i => (x.src i).box (y.src i) (F i) (H i)) (x.tgt.box y.tgt G K) where
  host := .of_forall fun _ => Ob.box_le_full ..
  le := Ob.box_le_full ..
  lift := (h.lift.box k.lift).congr₂
    ((x.frac.host.and y.frac.host).mono fun _ p =>
      (p.1.2.1.comap_plus_box p.2.2.1 ..).symm)
    (x.frac.on.comap_plus_box y.frac.on ..).symm

private theorem cutMul (h : x.Cut F G) (k : y.Cut H K) :
    (x * y).Cut (F * H) (G * K) where
  host := (h.host.and k.host).mono fun _ p => Cut.mul_le_full p.1 p.2
  le := Cut.mul_le_full h.le k.le
  lift := by
    refine ((x*y).frac.ker.sup (h.lift.mul k.lift)
      (x.frac.ker.mul y.frac.ker) ?_ ?_).congr₂ ?_ ?_
    · exact .of_forall fun _ =>
        (mul_le_mul_right (Arr.ker_le_full _) _).trans (Arr.ker_mul_le ..)
    · exact .of_forall fun _ =>
        mul_le_mul' (Arr.ker_le_comap ..) (Arr.ker_le_comap ..)
    · filter_upwards [x.frac.host, y.frac.host, bound h, bound k] with i p q l m
      exact (p.2.2.comap_mul_mul q.2.2 l m).symm
    · exact (x.frac.epi.comap_mul_mul y.frac.epi (le_q h) (le_q k)).symm

omit [UPTheory] in
private theorem liftGraph {S : Sheet} {a b c d : S.Ob} {p q f g : S.Arr}
    (hp : p :ₒ a ⟶ c) (hq : q :ₒ b ⟶ d)
    (hf : f :ₒ a ⟶ b) (hg : g :ₒ c ⟶ d)
    (e : g ⊚ p = q ⊚ f) :
    f.shear.map (a.box b a.full q.ker) = (p ⊞ q).comap g.graph := by
  rw [← f.iso_shear.epi.map_comap (U := (p ⊞ q).comap g.graph) (by wt)]
  congr 1
  rwₒ [← Arr.comap_comp, Arr.shear_square _ _ e.symm, Arr.comap_comp,
      ← hg.map_shear, g.iso_shear.mono.comap_map, hp.comap_plus_box hq,
      Arr.comap_full, hp.src, Arr.comap_bot]

private theorem cutSquare {f f' g g'}
    (u : x.num.Arr y.num f f')
    (s : ∀ᶠ i in U, (g i :ₒ x.src i ⟶ y.src i) ∧ g i ⊚ x.p i = y.p i ⊚ f i)
    (on : g' :ₒ x.tgt ⟶ y.tgt) (comm : g' ⊚ x.q = y.q ⊚ f') :
    x.Arr y g g' where
  host := s.mono fun _ p => p.1
  on := on
  graph := by
    have sh : (x.num.plus y.num).Arr (x.num.plus y.num)
        (fun i => (f i).shear) f'.shear := by
      rw [Arr.shear, u.src, u.tgt]
      refine ((BLink.Arr.fst x.num y.num).pair (u.copair (BLink.Arr.id y.num))).congr ?_
      filter_upwards [u.host] with i h
      rw [Arr.shear, h.src, h.tgt]
    refine ⟨?_, ?_, (transportFull sh (.of_forall fun _ => Arr.iso_shear _)
      ((full x.num).box y.frac.ker)).congr₂ ?_ ?_⟩
    · filter_upwards [s] with i h
      simp only [TLink.src_plus, ← h.1.src, ← h.1.tgt]
      exact Arr.graph_le_full _
    · rw [TLink.tgt_plus, ← on.src, ← on.tgt]
      exact Arr.graph_le_full _
    · filter_upwards [x.frac.host, y.frac.host, u.host, s] with i p q h t
      exact liftGraph p.2.1 q.2.1 h t.1 t.2
    · exact liftGraph x.frac.on y.frac.on u.on on comm

private theorem cuts : L.CutLaws where
  total x := cutTotal x
  mono {x _ _ _ _} h k e := by
    have m := h.lift.mono k.lift (e.mono fun _ p => Arr.comap_mono _ p)
    rw [← x.frac.epi.map_comap (le_q h), ← x.frac.epi.map_comap (le_q k)]
    exact Arr.map_mono _ m
  charge := cutCharge
  bot x := ⟨.of_forall fun _ => bot_le, bot_le, x.frac.ker⟩
  full := cutFull
  sup {x F H _ _} h k := {
    host := (h.host.and k.host).mono fun _ p => sup_le p.1 p.2
    le := sup_le h.le k.le
    lift := (h.lift.sup k.lift x.frac.ker (ker_le x F) (ker_le x H)).congr₂
      (x.frac.host.mono fun _ p => (p.2.2.comap_sup ..).symm) (x.frac.epi.comap_sup ..).symm
  }
  inf {x F H _ _} h k := {
    host := h.host.mono fun _ p => inf_le_left.trans p
    le := inf_le_left.trans h.le
    lift := (h.lift.inf k.lift x.frac.ker (ker_le x F) (ker_le x H)).congr₂
      (.of_forall fun _ => (Arr.comap_inf ..).symm) (Arr.comap_inf ..).symm
  }
  box := cutBox
  mul := cutMul
  mul_left a {x _ _} h := {
    host := h.host.mono fun _ p => Cut.mul_le_full le_rfl p
    le := Cut.mul_le_full le_rfl h.le
    lift := ((full a).mul h.lift).congr₂
      ((x.frac.host.and (bound h)).mono fun _ p => (p.1.2.2.comap_id_mul _ p.2).symm)
      (x.frac.epi.comap_id_mul _ (le_q h)).symm
  }
  mul_right a {x _ _} h := {
    host := h.host.mono fun _ p => Cut.mul_le_full p le_rfl
    le := Cut.mul_le_full h.le le_rfl
    lift := (h.lift.mul (full a)).congr₂
      ((x.frac.host.and (bound h)).mono fun _ p => (p.1.2.2.comap_mul_id p.2 _).symm)
      (x.frac.epi.comap_mul_id (le_q h) _).symm
  }
  square := cutSquare

end

public theorem cutTheory : CutTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact cuts

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
