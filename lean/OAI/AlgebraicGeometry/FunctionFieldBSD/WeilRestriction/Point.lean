module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition

/-! Point projection of a Weil restriction. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y : Scheme.{0}} {f : Y ⟶ X} {R : AGp X} {G : AGp Y}
  (r : WeilRes f R G)
  {T U T' U' : Type} [CommRing T] [CommRing U] [CommRing T'] [CommRing U']
  {t : X.pt T} {u : Y.pt U}
  {t' : X.pt T'} {u' : Y.pt U'}

def pt (g : T →+* U) (h : t.map g = f.pt u) : R.pt t →+ G.pt u :=
  Sec.toPt.toAddMonoidHom.comp
    ((r.proj (Sp.map g) (congrArg Scheme.pt.hom h)).comp Sec.ofPt.toAddMonoidHom)

lemma bijective_pt {g : T →+* U} (h : IsPullback (Sp.map g) u.hom t.hom f) :
    Function.Bijective (r.pt g (Scheme.pt.ext h.w)) :=
  Sec.toPt.bijective.comp ((r.bijective h).comp Sec.ofPt.bijective)

lemma pt_congr {g g' : T →+* U} (e : g = g') {h : t.map g = f.pt u} :
    r.pt g h = r.pt g' (e ▸ h) := by subst g'; rfl

lemma ofPt_pt (g : T →+* U) (h : t.map g = f.pt u) (x : R.pt t) :
    Sec.ofPt (r.pt g h x) =
      r.proj (Sp.map g) (congrArg Scheme.pt.hom h) (Sec.ofPt x) := rfl

lemma natural_pt {g : T →+* U} {g' : T' →+* U'}
    (h : t.map g = f.pt u) (h' : t'.map g' = f.pt u')
    {a : T →+* T'} {b : U →+* U'}
    (ha : t.map a = t') (hb : u.map b = u') (w : g'.comp a = b.comp g)
    (x : R.pt t) :
    r.pt g' h' (R.map a ha x) = G.map b hb (r.pt g h x) :=
  congrArg Sec.toPt <| r.natural
    (g := Sp.map g) (g' := Sp.map g') (a := Sp.map a) (b := Sp.map b)
    (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h')
    (congrArg Scheme.pt.hom ha) (congrArg Scheme.pt.hom hb)
    (by rw [← Sp.map_comp, ← Sp.map_comp, w]) (Sec.ofPt x)

lemma pt_map (g : T' →+* U) (h : t'.map g = f.pt u)
    (a : T →+* T') (ha : t.map a = t') (x : R.pt t) :
    r.pt g h (R.map a ha x) =
      r.pt (g.comp a) (by rw [← Scheme.pt.map_map, ha, h]) x := by
  rw [r.natural_pt _ h ha u.map_id (RingHom.id_comp _).symm, AGp.map_id]

lemma map_pt (g : T →+* U) (h : t.map g = f.pt u)
    (b : U →+* U') (hb : u.map b = u') (x : R.pt t) :
    G.map b hb (r.pt g h x) =
      r.pt (b.comp g) (by rw [← Scheme.pt.map_map, h, ← Scheme.pt.pt_map, hb]) x := by
  rw [← r.natural_pt h _ t.map_id hb (RingHom.comp_id _), AGp.map_id]

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
