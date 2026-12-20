module

public import OAI.NumberTheory.BSD.C03.Strong.Link
public import OAI.NumberTheory.BSD.C03.Sat
public import OAI.NumberTheory.BSD.Cat.LinkCoherence
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import OAI.NumberTheory.BSD.Cat.Zero

/-!
# Saturation preserved by arithmetic maps

For `F : Map A A'`, `F.C` always sends torsion to torsion and preserves free
objects; so preserves forming torsion parts and closing. The bundle image of
a saturated filtration is a saturated filtration.

Degree law on prices, and faithfulness criteria.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} (F : Map A A')

instance : (id A).G.Vol := inferInstanceAs (AddFun.id _).Vol

instance (H : Map A' A'') [F.G.Vol] [H.G.Vol] : (H.comp F).G.Vol :=
  inferInstanceAs (H.G.comp F.G).Vol

instance (priority := low) [F.G.Vol] : F.G.Faithful := F.G.faithful_of_vol

section

variable {X : A.C.Obj} {x : A'.C.Obj} (l : F.C.Link X x)

include l in
theorem vol_link : x.vol = (F.G.obj (A.η.obj X)).vol :=
  l.iso.vol_eq.symm.trans
    ((A'.vol_η _).symm.trans (F.sq.app X).vol_eq)

theorem scalesC {r} (h : F.G.Scales r) : F.C.Scales r :=
  ⟨h.nonneg, fun X => by rw [F.vol_link (F.C.root X), h.vol_obj, A.vol_η]⟩

include l

theorem torsion (h : X.vol = 0) : x.vol = 0 := by
  rw [F.vol_link l, Obj.vol_eq_zero]
  exact F.G.subsingleton (Obj.vol_eq_zero.mp ((A.vol_η _).trans h))

theorem free_link (h : TF X) : TF x :=
  (F.free h).iso l.iso

theorem free_quot {U u} (hu : l.relCut U u) (h : TF U.quot) : TF u.quot :=
  F.free_link (l.quot hu) h

theorem cut_torsion : l.cut (A.torsion X) = A'.torsion x := by
  apply le_antisymm
  · apply A'.le_torsion.mpr
    rw [← Cut.vol_sub]
    apply F.torsion (l.sub (l.rel_cut _))
    rw [Cut.vol_sub, A.len_torsion]
  · exact (F.free_quot l (l.rel_cut _) (A.free_quot_torsion X)).le_of_len_zero
      (A'.len_torsion x)

theorem rel_torsion : l.relCut (A.torsion X) (A'.torsion x) :=
  F.cut_torsion l

theorem rel_close {U u} (h : l.relCut U u) :
    l.relCut (A.close U) (A'.close u) :=
  (l.rel_proj h).comap (F.rel_torsion (l.quot h))

theorem free_iff [F.C.Faithful] : TF x ↔ TF X := by
  rw [← A'.torsion_eq_bot, ← A.torsion_eq_bot,
    ← F.cut_torsion l, ← l.cut_bot, l.injective_cut.eq_iff]

theorem torsion_iff [F.G.Faithful] : x.vol = 0 ↔ X.vol = 0 := by
  refine ⟨?_, F.torsion l⟩
  rw [F.vol_link l, ← A.vol_η X, Obj.vol_eq_zero, Obj.vol_eq_zero]
  intro h
  apply Obj.id_eq_zero.mp
  apply F.G.injective_map
  exact Subsingleton.elim ..

theorem degree_link [F.PresDegree] : A'.degree x = A.degree X :=
  (A'.degree_iso l.iso).symm.trans (F.degree_obj _)

theorem dlen [F.PresDegree] {U u} (h : l.relCut U u) : A'.dlen u = A.dlen U :=
  F.degree_link (l.sub h)

theorem ddist [F.PresDegree] {U V u v} (h : l.relCut U u) (k : l.relCut V v) :
    A'.ddist u v = A.ddist U V := by
  rw [AC.ddist, F.dlen l (h.sup k), F.dlen l (h.inf k)]; rfl

end

namespace Degree

variable {F} {c t : ℝ} (h : F.Degree c t)
include h

section

variable {X : A.C.Obj} {x : A'.C.Obj} (l : F.C.Link X x)
include l

theorem degree : A'.degree x = c * A.degree X + t * X.vol :=
  (A'.degree_iso l.iso).symm.trans (h.degree_obj _)

theorem dlen {U u} (k : l.relCut U u) :
    A'.dlen u = c * A.dlen U + t * len U :=
  by simpa only [degree_sub, Cut.vol_sub] using h.degree (l.sub k)

end

theorem faithful [F.G.Faithful] (hc : c ≠ 0) : F.C.Faithful where
  injective_map {X Y} := by
    change Function.Injective (F.C.mapAdd X Y)
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    change F.C.map f = 0 at hf
    have k : (F.C.root Y).relCut f.range ⊥ := by
      simpa only [hf, Hom.range_zero] using (F.C.root_rel_map f).range
    have e : len f.range = 0 := by
      rw [← Cut.vol_sub]
      apply (F.torsion_iff ((F.C.root Y).sub k)).mp
      rw [Cut.vol_sub, Cut.len_bot]
    have d := h.dlen (F.C.root Y) k
    rw [A'.dlen_bot, e, mul_zero, add_zero] at d
    exact (Hom.range_bot_iff _).mp
      ((A.dlen_zero_iff e).mp ((mul_eq_zero.mp d.symm).resolve_left hc))

end Degree

instance (priority := low) [F.G.Faithful] [F.PresDegree] : F.C.Faithful :=
  F.degree.faithful one_ne_zero

namespace Link

variable {F}
variable {X Y : A.Bundle} {x y : A'.Bundle} (l : F.Link X x) (m : F.Link Y y)

theorem relHom.strict {l : F.Link X x} {m : F.Link Y y} {f f'}
    (h : l.relHom m f f') (hf : f.IsStrict) : f'.IsStrict :=
  F.free_quot m.obj h.obj.range hf

theorem cut_generic (U : X.obj.Cut) :
    l.fiber.cut (X.generic U) = x.generic (l.obj.cut U) :=
  (l.comm.cut U).symm

theorem rel_generic {U u} (h : l.obj.relCut U u) :
    l.fiber.relCut (X.generic U) (x.generic u) := by
  rw [← h.eq]; exact l.cut_generic _

variable {S : X.Cut} {s : x.Cut}

theorem good (h : X.Good S) : x.Good (l.fiber.cut S) := by
  obtain ⟨U, rfl⟩ := X.good_iff.mp h
  rw [l.cut_generic]
  exact x.good_generic _

theorem cut_sat (h : X.Good S) :
    l.obj.cut (X.sat S) = x.sat (l.fiber.cut S) :=
  (x.sat_eq
    (F.free_quot l.obj (l.obj.rel_cut _) (X.free_quot_sat S))
    (by rw [← l.cut_generic, h.generic_sat])).symm

theorem rel_sat (k : l.fiber.relCut S s) (h : X.Good S) :
    l.obj.relCut (X.sat S) (x.sat s) := by
  rw [← k.eq]; exact l.cut_sat h

theorem price_degree {c t} (d : F.Degree c t) (h : X.Good S) :
    x.price (l.fiber.cut S) = c * X.price S + t * len S := by
  rw [x.price_def, X.price_def, d.dlen l.obj (l.rel_sat (l.fiber.rel_cut _) h), h.len_sat]

theorem price_of_good [F.PresDegree] (h : X.Good S) :
    x.price (l.fiber.cut S) = X.price S := by
  simpa using l.price_degree F.degree h

theorem deg_of_good [F.PresDegree] (h : X.Good S) :
    x.deg (l.fiber.cut S) = X.deg S := by
  rw [(l.good h).deg_eq, h.deg_eq, l.price_of_good h]

theorem deg_le [F.PresDegree] (S : X.Cut) : X.deg S ≤ x.deg (l.fiber.cut S) := by
  by_cases h : X.Good S
  · exact (l.deg_of_good h).ge
  · rw [X.deg_of_not_good h]
    exact bot_le

@[simp] theorem id_cut (U : X.Cut) : (id X).fiber.cut U = U :=
  AddFun.Link.id_cut _

theorem comp_cut {H : Map A' A''} {y : A''.Bundle} (k : H.Link x y)
    (l : F.Link X x) (U : X.Cut) :
    (k.comp l).fiber.cut U = k.fiber.cut (l.fiber.cut U) :=
  k.fiber.comp_cut l.fiber U

@[simp] theorem change_cut {y : A'.Bundle} (m : F.Link X y) (U : X.Cut) :
    (l.change m).fiber.hom.map (l.fiber.cut U) = m.fiber.cut U :=
  l.fiber.change_cut m.fiber U

theorem relink_cut {y : A'.Bundle} (e : x ≅ᵦ y) (U : X.Cut) :
    (l.relink e).fiber.cut U = e.fiber.hom.map (l.fiber.cut U) := by
  rw [← l.change_cut, l.change_relink]

include l in
theorem reflect_neutral {k} (d : F.Degree k 0) (hk : 0 < k) (hx : x.Neutral) :
    X.Neutral := by
  constructor
  · apply mul_left_cancel₀ hk.ne'
    simpa [l.mass_degree d] using hx.1
  · intro S
    apply X.deg_le_coe.mpr
    intro h
    apply (mul_le_mul_iff_right₀ hk).mp
    have p := x.deg_le_coe.mp (hx.2 _) (l.good h)
    rw [l.price_degree d h] at p
    simpa using p

end Link

end OAI.NumberTheory.BSD.AC.Map
