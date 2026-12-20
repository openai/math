module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Object
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Move
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Cover
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.AtlasLink
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

/-!
# The RF ultraproduct functor from covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet Filter Topology

universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V : Coh} [W.Here] [V.Here] {P : GoodSet} [W.RRegular P] [V.RRegular P]
  {L : Limit U (fun _ => W) V}

variable (k : L.HasCovers P)

abbrev RCover (L : Limit U (fun _ => W) V)
    (X : ι → (W.R P).Ob) (Y : (V.R P).Ob) :=
  L.Cover (fun i => W.rf (X i)) (V.rf Y)

structure CArr {X X' Y Y'} (a : L.RCover (P := P) X Y) (b : L.RCover (P := P) X' Y')
    (f : ι → (W.R P).Arr) (g : (V.R P).Arr) : Prop where
  host : ∀ᶠ i in U, f i :ₒ X i ⟶ X' i
  on : g :ₒ Y ⟶ Y'
  vertex (j) : (a.pt j).Arr (b.pt j) (fun i => (W.vertex P j).arr (f i)) ((V.vertex P j).arr g)

include k in
def atlas : UP.Atlas U (fun _ => W.R P) (V.R P) where
  Bind := L.RCover
  Arr := CArr
  source h := k h
  host := CArr.host
  on := CArr.on
  rk {X Y} a := by
    have r : Tendsto (fun i => (W.rf (X i)).ρ) U (𝓝 (V.rf Y).ρ) :=
      (a.pt (.tape 1)).g.rk
    simpa only [rho_rf] using r
  total a b f t := by
    have u := t.mono fun _ e => (W.rack P).isHom_raw_of_on e
    obtain ⟨g,hg,eq⟩ := (V.rack P).full (a.isHom_hom b u)
    exact ⟨g,t,hg,fun j => (eq j).symm ▸ a.arr_hom b u j⟩
  unique h s := (V.rack P).faithful (h.on.par s.on) fun j => (h.vertex j).unique (s.vertex j)
  congr h e :=
    ⟨(h.host.and e).mono (fun _ t => t.2 ▸ t.1),h.on,
      fun j => (h.vertex j).congr (e.mono fun _ x => congrArg _ x)⟩
  id a := by
    refine ⟨.of_forall (fun _ => ⟨rfl,rfl⟩),⟨rfl,rfl⟩,fun j => ?_⟩
    rw [Sheet.Map.arr_idT]
    exact (Ultra.BLink.Arr.id _).congr (.of_forall fun _ => (Sheet.Map.arr_idT ..).symm)
  comp h s := by
    refine ⟨(h.host.and s.host).mono (fun _ t => t.1.comp t.2),h.on.comp s.on,fun j => ?_⟩
    rw [Sheet.Map.arr_compT _ (s.on.tgt.trans h.on.src.symm)]
    exact ((h.vertex j).comp (s.vertex j)).congr
      ((h.host.and s.host).mono fun _ t => (Sheet.Map.arr_compT _ (t.2.tgt.trans t.1.src.symm)).symm)
  add h s := by
    refine ⟨h.host.mono (fun _ t => ⟨t.src,t.tgt⟩),⟨h.on.src,h.on.tgt⟩,fun j => ?_⟩
    rw [Sheet.Map.arr_addT _ (h.on.par s.on)]
    exact ((h.vertex j).add (s.vertex j)).congr
      ((h.host.and s.host).mono fun _ t => (Sheet.Map.arr_addT _ (t.1.par t.2)).symm)
  exact_of h s e := by
    have := V.reflects_gv P (i := .tape 1) (by simp)
    apply ((V.gv P (.tape 1)).exact_arr_iffT (h.on.tgt.trans s.on.src.symm)).mp
    exact (h.vertex (.tape 1)).eta.exact_of (s.vertex _).eta
      (e.mono fun _ t => (W.gv P (.tape 1)).exact_arrT t)

instance : (atlas k).Torsor where
  ext {X Y a b} h := by
    change CArr a b _ _ at h
    apply Ultra.Cover.ext
    intro j
    have t := h.vertex j
    rw [Sheet.Map.arr_idT] at t
    have eq := Ultra.BBind.eq_of_id (t.congr (.of_forall fun _ => Sheet.Map.arr_idT ..))
    exact congrArg (fun z => z.link.g) eq
  move {X Y} a {X' Y' g} e t iso := by
    change L.RCover X Y at a
    obtain ⟨b,h⟩ := a.move (X' := fun i => W.rf (X' i))
      (e.mono fun _ s => congrArg _ s) (V.isRF Y').valid
      ((V.rack P).isHom_raw_of_on t) (fun j => (V.vertex P j).iso_arrT iso)
    exact ⟨b,e.mono (fun _ s => ⟨rfl,s⟩), t, fun j =>
      (h j).congr (.of_forall fun _ => (Sheet.Map.arr_idT ..).symm)⟩

def package (k : L.HasCovers P) : L.RFPackage P where
  functor := (atlas k).functor
  cover := (atlas k).label
  arr h j := CArr.vertex ((atlas k).label_linked h) j
  surj := (atlas k).label_surjective

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
