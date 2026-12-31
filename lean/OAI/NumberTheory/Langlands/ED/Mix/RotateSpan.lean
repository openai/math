module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.MoverRotate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Compatibility of mover rotation with whiskering rational relations -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

private theorem as_span {C : Ac} [Abel C] {X Y : C} (r : RelA X Y) :
    r = (r.sb.incl ≫ₐ bip.fst).asRel.flip ≫ᵣ (r.sb.incl ≫ₐ bip.snd).asRel := by
  ext x y
  simp only [RelA.seq_rel, RelA.flip_rel, RelA.asRel_rel, Mor.seq_apply]
  constructor
  · intro h
    have k : bip.pair x y ∈ r.sb.incl.range := by rwa [Sb.range_incl, RelA.pair_mem_sb]
    obtain ⟨z,e⟩ := k
    exact ⟨z, by simp [e]⟩
  · rintro ⟨z,rfl,rfl⟩
    exact r.sb.incl_mem _

variable {R S : Arith}

theorem rational_span (X Y : R.Bundle) (r : RelA X.gen Y.gen) (h : (X.bip Y).Rational r.sb) :
    ∃ (Z : R.Bundle) (f : Mor Z.obj X.obj) (g : Mor Z.obj Y.obj),
      r = (Z.map X f).asRel.flip ≫ᵣ (Z.map Y g).asRel := by
  let i := ((X.bip Y).sat r.sb).incl
  refine ⟨h.subbundle,i ≫ₐ bip.fst, i ≫ₐ bip.snd, ?_⟩
  rw [Bundle.map_seq _ (X.bip Y), Bundle.map_seq _ (X.bip Y), Bundle.map_fst, Bundle.map_snd,
    h.subbundle_map]
  exact as_span r

variable {W : Ac.{0}} [Tensor W] {F : TFun W R.B} {G : TFun W S.B}
  {m : AddMap R S} {M : m.Mover F G}
  (h : M.Valid) (P : W)
include h

private theorem rotate_whisker_graph (Z X : R.Bundle) (f : Mor Z.obj X.obj) :
    M.rotate Z X P P
      ((tRight (F.bundle P).gen).relMap (Z.map X f).asRel) =
      (tRight (G.bundle P).gen).relMap (m.g.relMap (Z.map X f).asRel) := by
  have eq := h.rotate_tensor Z X P P f (aid _)
  rw [Bundle.map_tensor, Bundle.map_tensor, AF.map_aid, AF.map_aid, AF.map_aid, AF.map_aid] at eq
  erw [Bundle.map_aid, Bundle.map_aid] at eq
  rw [AF.relMap_asRel, AF.relMap_asRel, AF.relMap_asRel, ← m.bundle_map]
  exact eq

theorem rotate_whisker (X Y : R.Bundle) (r : RelA X.gen Y.gen)
    (hr : (X.bip Y).Rational r.sb) :
    M.rotate X Y P P ((tRight (F.bundle P).gen).relMap r) =
      (tRight (G.bundle P).gen).relMap (m.g.relMap r) := by
  obtain ⟨Z,f,g,rfl⟩ := rational_span X Y r hr
  rw [(tRight_exact _).relMap_seq, m.exactG.relMap_seq, (tRight_exact _).relMap_seq,
    AF.relMap_flip, AF.relMap_flip, AF.relMap_flip, h.rotate_seq _ Z _ _ P,
    M.rotate_flip, rotate_whisker_graph h, rotate_whisker_graph h]

end OAI.NumberTheory.Langlands.ED.Mix
