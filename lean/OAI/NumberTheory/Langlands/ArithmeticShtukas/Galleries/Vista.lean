module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Voyage
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom

/-!
# View the same secant inside the larger ultralimit

E.g., `e` the inclusion of lock-unary in full unary. This then
describes the reading in the *full* unary Step.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {J : Type} [Finite J] {I : Type} {U : UFrame I} {z : I → J → T.Z}
  {S Q : WireSys B.R.N} {e : L.unary.Emb S}

def PlacesIn (z : I → J → T.Z) (e : L.unary.Emb S)
    (r : UL U (fun _ => S) Q) (g : (L.prod J).Emb Q) : Prop :=
  ∀ (j : J) {X} (x : L.unary.pred X), g (L.axis j x) = r.cls (fun i => e (L.shift (z i j) x))

theorem PlacesIn.unique {r : UL U (fun _ => S) Q} {g g' : (L.prod J).Emb Q}
    (h : PlacesIn z e r g) (h' : PlacesIn z e r g') : g = g' :=
  L.product.hom_ext fun j _ x => (h j x).trans (h' j x).symm

open Filter Topology

theorem Places.extend {R} {s : UL U (fun _ => L.unary) R} {g : (L.prod J).Emb R}
    (hg : Places U z s g) (e : L.unary.Emb S) (r : UL U (fun _ => S) Q) :
    ∃ g', PlacesIn z e r g' ∧ ∀ {X} (x : (L.prod J).pred X) (v : I → S.pred X),
      (∃ y, s.cls y = g x ∧ Tendsto (fun i => dist (e (y i)) (v i)) U.f (𝓝 0)) ↔
        r.cls v = g' x := by
  refine ⟨(s.mapEmb r (fun _ => e)).comp g, fun j _ x => ?_, fun {X} x v => ?_⟩
  · rw [Emb.comp_app, hg, UL.mapEmb_cls]
  · rw [Emb.comp_app]
    constructor
    · rintro ⟨y, hy, hv⟩
      rw [← hy, UL.mapEmb_cls]
      exact (r.eq_iff.mpr hv).symm
    · obtain ⟨y, hy⟩ := s.surj (g x)
      rw [← hy, UL.mapEmb_cls]
      exact fun hv => ⟨y, rfl, r.eq_iff.mp hv.symm⟩

theorem Voyage.vista {f : (L.prod J).Junction (fun _ : I => S)} (h : Voyage U z e f)
    (r : UL U (fun _ => S) Q) :
    ∃ g, PlacesIn z e r g ∧ ∀ {X} (x : (L.prod J).pred X) (v : I → S.pred X),
      f.rel x v ↔ r.cls v = g x := by
  obtain ⟨R, ⟨s⟩⟩ := h.hasUL
  obtain ⟨g, hg⟩ := (h.places s).exists
  obtain ⟨_, p, w⟩ := hg.extend e r
  exact ⟨_, p, fun x v => (h.via s g hg x v).trans (w x v)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
