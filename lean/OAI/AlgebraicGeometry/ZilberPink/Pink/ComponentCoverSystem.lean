module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentCover
public import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt

/-!
# Comparison of specials and pane cover with adelic coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp.Level
variable {G : QGrp} (K : G.Level) (a : G.af)

def turn : G.Level := ⟨_, K.property.conj a⁻¹⟩

lemma turn_iff (k) : k ∈ (K.turn a).val ↔ a⁻¹ * k * a ∈ K.val := by
  change a⁻¹ * k * a⁻¹⁻¹ ∈ K.val ↔ _
  rw [inv_inv]

lemma forward : ∀ k ∈ (K.turn a).val, a⁻¹ * k * a ∈ K.val := fun _ => (turn_iff ..).mp

lemma back : ∀ k ∈ K.val, a⁻¹⁻¹ * k * a⁻¹ ∈ (K.turn a).val := by
  intro k hk
  simpa [turn_iff, mul_assoc]

end QGrp.Level

lemma FromSub.proj {D : Datum} {K : D.Level} (s : System) (e : FromSub D K) (b z) :
    e.map s ((s.S e.D e.K).proj b z) =
      (s.S D K).proj (e.f.φ.af b * e.r) (e.f.map z) := by
  rw [FromSub.map,Function.comp_apply,s.map_proj,s.hecke_proj]

namespace System
open PointedDomain
variable (s : System)

lemma special_zi (D : Datum) (K) (A) (h : s.Special D K A) : ZI A := by
  obtain ⟨e,z,rfl⟩ := h
  exact (zi_connectedComponent_of_domain (fun x => ((s.S e.D e.K).normal x).1) z).image
    ((s.morph_hecke ..).comp (s.morph_map ..))

variable (m : PointedDomain) (K : m.Level) (a : m.P.af)

abbrev lane : m.dom → s.S m.D K := (s.S m.D K).proj a ∘ Subtype.val

lemma lane_range : range (s.lane m K a) = connectedComponent ((s.S m.D K).proj a m.p) := by
  rw [lane,range_comp,Subtype.range_val,Space.component]

variable {m}

lemma lane_special {n : PointedDomain} (f : n.Hom m) (i : f.Emb) :
    s.Special m.D K (range (s.lane m K a ∘ f.onDom)) ∧
      (n.P.Tor → range (s.lane m K a ∘ f.onDom) ⊆ s.cm m.D K) := by
  obtain ⟨L⟩ : Nonempty n.Level := inferInstance
  let e : FromSub m.D K := ⟨_,L.cut f.φ (K.turn a),K.turn a,
    f.toHom,i,a,fun _ h => h.2,K.forward a⟩
  have h : s.lane m K a ∘ f.onDom = e.map s ∘ s.lane n e.K 1 := by
    funext x
    change _ = e.map s ((s.S e.D e.K).proj 1 x.val)
    rw [e.proj,QGrp.Hom.af_one,one_mul]
    rfl
  rw [h,range_comp,lane_range]
  exact ⟨⟨e,_,rfl⟩, fun t _ hy => ⟨e,t,image_subset_range _ _ hy⟩⟩

lemma lane_of_special {A} (h : s.Special m.D K A)
    (sub : A ⊆ range (s.lane m K a)) :
    ∃ (n : PointedDomain) (f : n.Hom m), A = range (s.lane m K a ∘ f.onDom) := by
  obtain ⟨e,z,rfl⟩ := h
  obtain ⟨⟨b,y⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective z
  let n := PointedDomain.mk e.D y
  rw [show Function.uncurry _ (b,y) = (s.S e.D e.K).proj b y from rfl,
    ← s.lane_range n e.K b, ← range_comp] at sub ⊢
  obtain ⟨x,p⟩ := sub ⟨n.pt,rfl⟩
  change (s.S m.D K).proj a x.val = e.map s ((s.S e.D e.K).proj b y) at p
  rw [e.proj] at p
  obtain ⟨g,r,k⟩ := ((s.S m.D K).proj_eq ..).mp p.symm
  let f : n.Hom m := ((Datum.Hom.shift g).comp e.f).toPointedDomain n.pt
    (r.symm.ndrec x.property (motive := fun z => z ∈ connectedComponent m.p))
  refine ⟨n,f,congrArg range ?_⟩
  funext w
  change e.map s ((s.S e.D e.K).proj b w.val) = _
  rw [e.proj]
  exact ((s.S m.D K).proj_eq ..).mpr ⟨g,rfl,k⟩

variable (m)

lemma lane_pane {i : m.Base s (K.turn a) → s.S m.D K} (imm : Imm i)
    (e : i ∘ m.proj s (K.turn a) = s.lane m K a) :
    ClopenPiece (s.Special m.D K) (m.chunk s (K.turn a)) i := by
  have k : range i = range (s.lane m K a) := by
    rw [← e,range_comp,range_eq_univ.mpr (m.proj_surj s _),image_univ]
  let p := m.chunk s (K.turn a)
  have w {n : PointedDomain} (f : n.Hom m) : i '' p.camp f = range (s.lane m K a ∘ f.onDom) := by
    rw [QuotientComponent.camp, ← range_comp, ← e]; rfl
  refine ⟨imm.closedImm (by rw [k,lane_range]; exact zc_connectedComponent _),
    by rw [k,lane_range]; exact zo_connectedComponent _, fun W => ?_⟩
  constructor
  · intro h
    obtain ⟨n,f,t⟩ := s.lane_of_special K a h (by rw [← k]; exact image_subset_range ..)
    exact ⟨n,f, image_injective.mpr imm.injective ((w f).trans t.symm)⟩
  · intro h
    obtain ⟨n,f,g,rfl⟩ := h.emb
    rw [w]
    exact (s.lane_special K a f g).1

lemma exists_lane_pane :
    ∃ i, ClopenPiece (s.Special m.D K) (m.chunk s (K.turn a)) i ∧
      i ∘ m.proj s (K.turn a) = s.lane m K a := by
  let f := s.hecke m.D _ _ _ (K.forward a)
  let g := s.hecke m.D _ _ _ (K.back a)
  have r : Imm f := Imm.of_comp (g := g) (s.morph_hecke ..) (s.morph_hecke ..)
    (Imm.id.congr (by
      intro z
      obtain ⟨⟨b,y⟩,rfl⟩ := (s.S _ _).quotient.surjective z
      simp only [g,f,Function.uncurry,s.hecke_proj,mul_inv_cancel_right]))
  have h : (f ∘ Subtype.val) ∘ m.proj s (K.turn a) = s.lane m K a := by
    funext x
    simp only [f, Function.comp_apply, PointedDomain.proj,s.hecke_proj, one_mul]
  exact ⟨_, s.lane_pane m K a (r.comp imm_val) h,h⟩

lemma lane_cm (x : m.dom) (t : s.Special m.D K {s.lane m K a x}) :
    s.lane m K a x ∈ s.cm m.D K := by
  obtain ⟨i,p,r⟩ := s.exists_lane_pane m K a
  rw [← r,Function.comp_apply, ← image_singleton,p.sp] at t
  obtain ⟨n,f,e,h,rfl⟩ := shoot_toric (m := m) (((m.chunk s _).cm x).mp t)
  exact (s.lane_special K a f e).2 h ⟨_,rfl⟩

lemma house (D) (L) : ComponentCover s (s.Special D L) (s.cm D L) where
  zi := s.special_zi D L
  point x := by
    constructor
    · rintro ⟨e,t,z,rfl⟩
      refine ⟨e,z,?_⟩
      obtain ⟨⟨b,y⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective z
      let n := PointedDomain.mk e.D y
      have := subsingleton_tor (m := n) t
      have hh : connectedComponent ((s.S e.D e.K).proj b y) = _ := calc
        _ = _ := (s.lane_range n e.K b).symm
        _ = {(s.S e.D e.K).proj b y} := by
          refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨n.pt,rfl⟩)
          rintro _ ⟨z,rfl⟩
          rw [Subsingleton.elim z n.pt]
          exact rfl
      rw [Function.uncurry,hh,image_singleton]
    obtain ⟨⟨b,y⟩,rfl⟩ := (s.S D L).quotient.surjective x
    let n := PointedDomain.mk D y
    exact s.lane_cm n L b n.pt
  panes x := by
    obtain ⟨⟨b,y⟩,rfl⟩ := (s.S D L).quotient.surjective x
    let n := PointedDomain.mk D y
    obtain ⟨i,p,e⟩ := s.exists_lane_pane n L b
    exact ⟨_,_,_,i,p,_, congrFun e n.pt⟩

end System

lemma IsMixed.house {S : Type} [Var S] {special cm} (h : IsMixed S special cm) :
    ∃ s, ComponentCover s special cm := by
  obtain ⟨s,D,K,i,g,c,o,e,rfl⟩ := h
  rw [funext (fun A => propext (e A))]
  exact ⟨_,(s.house D K).shrink g c o⟩
