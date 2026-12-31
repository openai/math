module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.MirrorProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Check
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForgeProduct

/-!
# Tests combine on disjoint wires

Use the iterated filter, so any frequent subfamily of twin tests
contains a finite spanning subfamily in the tensor product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open scoped Pointwise

variable {S : Space} {P Q : Palette S} {g : Sym} {s t : Set Wire}

open _root_.Filter

namespace Check

variable {M : Mirror P g s} {N : Mirror Q g t}
variable (j : Joint g s t)

private theorem right {c : ℝ} (A : Check M c) :
    ∀ᶠ e in A.filt, (g • P.base).Has (A.y e) ∧ Supports (g • s) (A.y e) := by
  filter_upwards [A.test] with e he
  obtain ⟨-,-,-,-,h,k,-⟩ := he
  exact ⟨h,k⟩

include j in
private theorem span_product {c d : ℝ} (A : Check M c) (B : Check N d)
    (p : A.E × B.E → Prop)
    (hp : ∃ᶠ z in A.filt.curry B.filt, p z) :
    let I := g • P.base
    let J := g • Q.base
    ∃ u : Finset (A.E × B.E), (∀ z ∈ u, p z) ∧
      (I ⊗ᵥ J).hi ≤ (I ⊗ᵥ J).lo ⊔ u.sup (fun z => I.rect J (A.y z.1) (B.y z.2)) := by
  classical
  intro I J
  let y (z : A.E × B.E) := I.rect J (A.y z.1) (B.y z.2)
  rw [frequently_curry_iff] at hp
  obtain ⟨v,hv,sv⟩ := A.span _ (hp.and_eventually A.right)
  choose! w hw sw using fun e he => B.span _ ((hv e he).1.and_eventually B.right)
  let u := v.biUnion (fun e => (w e).image (Prod.mk e))

  have i : Supports (g • s) I := M.bound.base.smul g
  have k : Supports (g • t) J := N.bound.base.smul g
  refine ⟨u,?_,?_⟩
  · intro z hz
    obtain ⟨e,he,hh⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
    exact (hw e he b hb).1
  · rw [← Ivl.rect_hi_hi]
    refine Forge.tile_span J.has_hi (N.bound.bare.smul g) (j.cd.apart i k.hiK).symm
      le_sup_left sv ?_
    intro e he
    obtain ⟨h,r⟩ := (hv e he).2
    refine ⟨(j.cd.apart r k.hiK).symm,?_⟩
    rw [Ivl.rect_comm]
    refine Forge.tile_span h (M.bound.bare.smul g) (j.cd.apart r k)
      (by rw [Ivl.tensor_comm]; exact le_sup_left) (sw e he) ?_
    intro b hb
    rw [Ivl.rect_comm]
    have hmem : (e,b) ∈ u :=
      Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image_of_mem _ hb⟩
    exact ⟨j.cd.apart r (hw e he b hb).2.2,
      le_sup_of_le_right (Finset.le_sup (f := y) hmem)⟩

def product {c d : ℝ} (A : Check M c) (B : Check N d) (hd : 0 ≤ d) :
    Check (M.product N j) (c * d) where
  E := A.E × B.E
  filt := A.filt.curry B.filt
  ne := by
    constructor
    rw [Ne, ← empty_mem_iff_bot]
    intro h
    change ∀ᶠ _ in A.filt, ∀ᶠ _ in B.filt, False at h
    obtain ⟨_,k⟩ := h.exists
    exact k.exists.choose_spec
  x z := P.base.rect Q.base (A.x z.1) (B.x z.2)
  y z := (g • P.base).rect (g • Q.base) (A.y z.1) (B.y z.2)
  span p hp := by
    rw [base_product,Ivl.smul_tensor]
    exact span_product j A B p hp
  test := by
    rw [eventually_curry_iff]
    filter_upwards [A.test] with u hu
    filter_upwards [B.test] with v hv
    obtain ⟨gu,lu,ru,iu,ky,sy,ey⟩ := hu
    obtain ⟨gv,lv,rv,iv,kz,sz,ez⟩ := hv
    have hx : P.base.Has (A.x u) := gu.has
    have hy : Q.base.Has (B.x v) := gv.has
    have a := M.bound.base.prod (M.bound.gen gu)
    have b := N.bound.base.prod (N.bound.gen gv)
    have c := (M.bound.base.smul g).prod sy
    have d := (N.bound.base.smul g).prod sz
    rw [base_product,Ivl.smul_tensor,Set.smul_set_union,Mirror.mass_product,
      Ivl.size_rect hx hy N.bound.bare (j.apart a b).symm]
    refine ⟨M.bound.rect N.bound j.disj gu gv, ?_, ?_, ?_, ky.rect kz, ?_, ?_⟩
    · rw [mul_mul_mul_comm]
      exact mul_le_mul lu lv (mul_nonneg hd N.mass_nonneg) hx.size_nonneg
    · exact mul_le_mul ru rv hy.size_nonneg M.mass_nonneg
    · rw [Mirror.foot_product,
        Ivl.rect_inf_corect hx hy M.quotient.within.has_lo N.quotient.within.has_lo
          N.bound.bare (j.apart
            (M.bound.base.prod ((M.bound.gen gu).prod M.supp.loK))
            (N.bound.base.prod ((N.bound.gen gv).prod N.supp.loK))).symm,
        iu, iv, Ivl.rect_lo_left _ hy, Ivl.rect_lo_right hx, sup_idem]
    · exact ((M.bound.base.smul g).mono Set.subset_union_left).rectK
        ((N.bound.base.smul g).mono Set.subset_union_right)
        (sy.mono Set.subset_union_left) (sz.mono Set.subset_union_right)
    · rw [Ivl.rect_exchange hx hy ky kz
        N.bound.bare (M.bound.bare.smul g) (N.bound.bare.smul g)
        (j.apart a b) (j.ac.apart a c) (j.ad.apart a d)
        (j.bc.apart b c) (j.bd.apart b d) (j.cd.apart c d)]
      exact Ivl.rect_mono _ _ ey ez

end Check
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
