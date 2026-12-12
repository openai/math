module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainMap
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ArithTransport

/-!
# Closed Sat of morphism image
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain.Hom
variable {m n : PointedDomain} (f : n.Hom m) {K : m.Level}

def post (g : m.Gamma K) : n.Hom m :=
  (shift (m.Gamma_moves K g.property) (m.Gamma_rat K g.property)).comp f

lemma post_apply (g : m.Gamma K) (x) :
    (f.post g).onDom x = m.act g.val (f.onDom x) :=
  shift_act (m.Gamma_moves K g.property) (m.Gamma_rat K g.property) (f.onDom x)

lemma finite_image {C} (c : IsCompact C) :
    (range fun g : {g : m.Gamma K // ∃ x, m.act g.val (f.onDom x) ∈ C} =>
      (f.post g.val).φ.im).Finite := by
  refine m.arithTransport K f.φ.im (fun g => g.val.val) (fun g => g.val.property)
    (isCompact_singleton (x := f.onDom n.pt)) c ?_ _ ?_
  · rintro ⟨g,x,h⟩
    obtain ⟨b,hb,rfl⟩ := n.spring_transitive n.pt x
    refine ⟨f.φ b,?_,f.moves (n.spring_moves hb),_,rfl, ?_⟩
    · have e : f.φ.im.inside = (⊤ : Subgroup n.P).map f.φ.hom := by
        ext y
        rw [f.φ.mem_im,← MonoidHom.range_eq_map]
        rfl
      rw [e,← Subgroup.map_commutator]
      exact ⟨_,hb.2,rfl⟩
    · rw [act_mul (m.Gamma_moves K g.property) (f.moves (n.spring_moves hb)),
        ← f.act (n.spring_moves hb)]
      exact h
  · rintro ⟨g,_⟩ ⟨h,_⟩ ⟨s,hs,k⟩
    obtain ⟨t,rfl⟩ := (f.φ.mem_im s).mp hs
    have eq (y) : (f.post g).φ ((MulAut.conj t) y) = (f.post h).φ y := by
      change (MulAut.conj g.val) (f.φ (t*y*t⁻¹)) = (MulAut.conj h.val) (f.φ y)
      let z := (f.φ t)⁻¹ * (g.val⁻¹ * h.val)
      have eh : h.val = g.val * (f.φ t * z) := by simp [z]
      have kz : (MulAut.conj z) (f.φ y) = f.φ y :=
        mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_center_iff.mp k) _).symm
      rw [map_mul f.φ.hom,map_mul f.φ.hom,map_inv,eh,map_mul MulAut.conj,map_mul MulAut.conj,
        MulAut.mul_apply,MulAut.mul_apply,kz]
      rfl
    change (f.post g).φ.im = (f.post h).φ.im
    refine QSub.ext_mem _ _ fun y => ?_
    rw [QGrp.Hom.mem_im,QGrp.Hom.mem_im,(MulAut.conj t).surjective.exists]
    exact exists_congr fun _ => by rw [eq]

lemma closed_sat (K : m.Level) :
    IsClosed {y | ∃ x g, g ∈ m.Gamma K ∧ m.act g (f.onDom x) = y} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨C,c,hc⟩ := m.compact_near y
  have v := (eventually_all_finite (f.finite_image (K := K) c)).mpr
    (fun S _ => m.stride_leaf' S y)
  obtain ⟨_,⟨⟨r,a⟩,b⟩,x,g,hg,rfl⟩ :=
    mem_closure_iff_nhds.mp hy _ ((v.and hc).and (stride_act y))
  let γ : m.Gamma K := ⟨g,hg⟩
  have k := r (f.post γ).φ.im ⟨⟨γ,x,a⟩,rfl⟩
  have e := f.post_apply γ x
  change _ = m.act g (f.onDom x) at e
  rw [← e] at k b
  have h : y ∈ range (f.post γ).onDom := by
    rw [(f.post γ).range_eq x]
    exact trail_symm (m.breeze_moves _) ⟨_,(k ((f.post γ).mem_grove x)).2,b⟩
  obtain ⟨z,hz⟩ := h
  exact ⟨z,g,hg,(f.post_apply γ z).symm.trans hz⟩
