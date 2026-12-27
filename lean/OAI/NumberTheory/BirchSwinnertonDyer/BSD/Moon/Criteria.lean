module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.CompactPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.ZMT

/-! Compactification criteria: quasi-finite; separating coordinates.
In particular étale separated, affine source, charts. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
namespace BSD.Moon
open Land

variable {X Y Z : Land} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma LQF.compact (hf : LQF f) (ht : Ft f) (hs : SepMap f) : Compact f := by
  obtain ⟨W, j, p, hj, hp, rfl⟩ := open_finite hs ht hf
  exact hp.proper.compact.pre_op hj

lemma Et.compact (hf : Et f) (hs : SepMap f) : Compact f :=
  hf.lqf.compact hf.ft hs

lemma Compact.pre_lqf (hg : Compact g) (hf : LQF f) (ht : Ft f) (hs : SepMap f) :
    Compact (f ≫ g) := by
  obtain ⟨D, j, p, hj, hp, rfl⟩ := hg
  exact ((hf.comp hj.lqf).compact (ht.comp hj.ft) (hs.comp hj.sepMap)).post_proper hp

lemma Sight.compact (h : Sight f) (hf : Ft f) (hs : SepMap f) : Compact f := by
  obtain ⟨s, n⟩ := h.finite hf
  obtain ⟨P, v, p, rfl, hp, cs⟩ := Beam.pack f s
  apply hp.proper.compact.pre_lqf _ hf.of_comp hs.of_comp
  have inj : Function.Injective v := by
    intro a b e
    by_contra ne
    obtain ⟨c, hc, nc⟩ := n a b ne (congrArg p e)
    obtain ⟨d, rfl⟩ := cs c hc
    exact nc (congrArg d e)
  rw [hf.of_comp.qf_iff]
  exact fun _ => (Set.finite_singleton _).preimage inj.injOn

lemma Compact.affine (hf : Ft f) [IsAffine X.scm] : Compact f :=
  (Sight.affine f).compact hf (by infer_instance)

variable (I : Type) [Finite I]

lemma axis_sight (Y : Land) : Sight (axis I Y) := by
  rintro ⟨a, f⟩ ⟨b, g⟩ w h
  change Pt.mk a (f ≫ axis I Y) = Pt.mk b (g ≫ axis I Y) at w
  obtain rfl : a = b := congrArg Pt.color w
  refine congrArg _ (affine_ext (by injection w) (fun i => ?_))
  let s := spot I Y i
  have e : f ≫ ofSection s = g ≫ ofSection s := by
    specialize h (ofSection s)
    change Pt.mk a (f ≫ ofSection s) = Pt.mk a (g ≫ ofSection s) at h
    injection h
  rw [comp_ofSection, comp_ofSection] at e
  exact ofSection_injective e

lemma axis_compact (Y : Land) : Compact (axis I Y) :=
  (axis_sight I Y).compact (axis_sm I Y).ft (axis_sepMap I Y)

lemma Frame.compact {I : Type} [Finite I] {s : I → X.Sec} (h : Frame f s) :
    Compact f := by
  rw [← coord_axis f s]
  exact (axis_compact I Y).pre_lqf h.et_coord.lqf h.et_coord.ft h.sepMap_coord

lemma Chart.compact {d : ℕ} (h : Chart d f) : Compact f := by
  obtain ⟨_, h⟩ := h
  exact h.compact

lemma Compact.pre_axis (hf : Compact f) : Compact (axis I X ≫ f) :=
  hf.prod (axis_compact I Y) (affineMap_pb I f).flip

lemma Compact.pre_chart (hg : Compact g) {d : ℕ} (hf : Chart d f) :
    Compact (f ≫ g) := by
  obtain ⟨s, h⟩ := hf
  rw [← coord_axis f s, Category.assoc]
  exact (hg.pre_axis _).pre_lqf h.et_coord.lqf h.et_coord.ft h.sepMap_coord

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
