module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Transport of flags by arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {X Y Z : C.Ob} {f g : C.Arr}

/-- Pushing flags along an epi. `(e.via h).cut` computes the cuts; see
`Via` API for further methods (e.g. `.simple`, `.map_dil`, `.dist_map_le`). -/
theorem Epi.via (e : f.Epi) (h : f :ₒ X ⟶ Y) :
    Via 1 f.map (f.pushFlag Y : X.Flag → Y.Flag) where
  nonneg := zero_le_one
  bot := map_bot _
  top := (map_full h.src).trans (e.trans (congrArg Ob.full h.tgt))
  gap_f _ _ := by rw [one_mul]; exact gap_map_le ..
  eq _ := rfl

theorem Mono.via (m : f.Mono) (h : f :ₒ X ⟶ Y) :
    Via 1 f.comap (f.pullFlag X : Y.Flag → X.Flag) where
  nonneg := zero_le_one
  bot := m
  top := (comap_full h.tgt).trans (congrArg Ob.full h.src)
  gap_f _ _ := by rw [one_mul]; exact gap_comap_le ..
  eq _ := rfl

theorem Iso.via (i : f.Iso) (h : f :ₒ X ⟶ Y) :
    ViaEmbed 1 f.map (f.pushFlag Y : X.Flag → Y.Flag) where
  toVia := i.epi.via h
  len_f ha := by rw [one_mul]; apply i.mono.len_map; rwa [h.src]
  inf_f _ _ := i.mono.map_inf ..

theorem Iso.via_pull (i : f.Iso) (h : f :ₒ X ⟶ Y) :
    ViaEmbed 1 f.comap (f.pullFlag X : Y.Flag → X.Flag) where
  toVia := i.mono.via h
  len_f ha := by
    rw [one_mul, i.mono.len_comap, show f.im = Y.full from i.epi.trans
      (congrArg Ob.full h.tgt), inf_eq_right.mpr ha]
  inf_f _ _ := comap_inf ..

theorem Iso.pullFlag_pushFlag (i : f.Iso) (h : f :ₒ X ⟶ Y) (x : X.Flag) :
    f.pullFlag X (f.pushFlag Y x) = x :=
  atCut_ext fun t => by
    rw [(i.via_pull h).cut, (i.via h).cut]
    exact i.mono.comap_map (by rw [h.src]; exact x.atCut_le t)

theorem Iso.pushFlag_pullFlag (i : f.Iso) (h : f :ₒ X ⟶ Y) (x : Y.Flag) :
    f.pushFlag Y (f.pullFlag X x) = x :=
  atCut_ext fun t => by
    rw [(i.via h).cut, (i.via_pull h).cut]
    exact i.epi.map_comap (by rw [h.tgt]; exact x.atCut_le t)

@[simp] theorem pushFlag_id (x : X.Flag) : X.id.pushFlag X x = x :=
  Ob.ofCuts_eq fun t => by rw [Ob.map_id, inf_eq_left.mpr (x.atCut_le t)]

@[simp] theorem pullFlag_id (x : X.Flag) : X.id.pullFlag X x = x :=
  Ob.ofCuts_eq fun t => by rw [Ob.comap_id, inf_eq_left.mpr (x.atCut_le t)]

theorem pushFlag_comp (hf : f :ₒ X ⟶ Y) (e : f.Epi) (x : X.Flag) :
    (g ⊚ f).pushFlag Z x = g.pushFlag Z (f.pushFlag Y x) := by
  rw [pushFlag, pushFlag]
  apply congrArg
  funext t
  rw [map_comp, (e.via hf).cut]

theorem pullFlag_comp (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z) (m : g.Mono) (x : Z.Flag) :
    (g ⊚ f).pullFlag X x = f.pullFlag X (g.pullFlag Y x) := by
  rw [pullFlag, pullFlag]
  apply congrArg
  funext t
  rw [comap_comp, (m.via hg).cut]
  exact hf.tgt.trans hg.src.symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
