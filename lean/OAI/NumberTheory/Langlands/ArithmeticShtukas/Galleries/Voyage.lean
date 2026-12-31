module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# The secant formula for any anchored specialization

Independent of a particular downstream choice of tower, lock or lag.
Assumption for existence here is attainment in a rank UL of locked
horizontal coefficients; the assumption to discharge in use of this lemma
as well as checking that the specialization really is anchored.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac Topology
open FundamentalCurve WireSys Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {J : Type} [Finite J] {I : Type} {U : UFrame I} {z : I → J → T.Z}
  {S : WireSys B.R.N} {e : L.unary.Emb S}

/-- A secant junction into locked horizontals followed by a fixed expansion
has this property. We authenticate arbitrary anchored junctions by going
the other way. -/
structure Anchored (U : UFrame I) (z : I → J → T.Z) (e : L.unary.Emb S)
    (f : (L.prod J).Junction (fun _ : I => S)) : Prop where
  valid : f.Valid U
  places (j : J) {X} (x : L.unary.pred X) :
    f.rel (L.axis j x) (fun i => e (L.shift (z i j) x))

/-- Rank UL version at the lock itself. -/
def Places (U : UFrame I) (z : I → J → T.Z)
    (r : UL U (fun _ => L.unary) S) (g : (L.prod J).Emb S) : Prop :=
  ∀ (j : J) {X} (x : L.unary.pred X), g (L.axis j x) = r.cls (fun i => L.shift (z i j) x)

/-- The specialization is genuinely the secant reading.

* into locked horizontal rank UL there is exactly one embedding prescribed
  on axes by translation.
* Then **exactly** read the resulting value(s) via that UL and `e`, with
  arbitrary errors tending to zero along the lag filter.
-/
structure Voyage (U : UFrame I) (z : I → J → T.Z) (e : L.unary.Emb S)
    (f : (L.prod J).Junction (fun _ : I => S)) : Prop where
  hasUL : ∃ Q, Nonempty (UL U (fun _ => L.unary) Q)
  places {Q} (r : UL U (fun _ => L.unary) Q) :
    ∃! g, Places U z r g
  via {Q} (r : UL U (fun _ => L.unary) Q) (g : (L.prod J).Emb Q)
    (h : Places U z r g) {X} (x : (L.prod J).pred X) (v : I → S.pred X) :
    f.rel x v ↔ ∃ y, r.cls y = g x ∧ Tendsto (fun i => dist (e (y i)) (v i)) U.f (𝓝 0)

theorem Places.unique {r : UL U (fun _ => L.unary) S} {g g' : (L.prod J).Emb S}
    (h : Places U z r g) (h' : Places U z r g') : g = g' :=
  L.product.hom_ext fun j _ x => (h j x).trans (h' j x).symm

variable [RankQuotients.{0}]

theorem voyage_of_attained {f : (L.prod J).Junction (fun _ : I => S)}
    (ha : ∀ Q, UL U (fun _ => L.unary) Q → Q.Attained)
    (h : Anchored U z e f) : Voyage U z e f := by
  obtain ⟨S',⟨s⟩⟩ := h.valid.bdd.exists_ul
  let t := h.valid.emb s
  let a {Q} (r : UL U (fun _ => L.unary) Q) := r.mapEmb s (fun _ => e)
  have ax {Q} (r : UL U (fun _ => L.unary) Q) (j : J) {X} (x : L.unary.pred X) :
      a r (r.cls (fun i => L.shift (z i j) x)) = t (L.axis j x) := by
    unfold a
    rw [UL.mapEmb_cls]
    exact (h.valid.rel_iff s).mp (h.places _ _)
  refine ⟨(bdd_const U L.unary).exists_ul, ?_, ?_⟩
  · intro Q r
    have := ha Q r
    have hm : ⊤ ≤ t.comap (a r).range := by
      rw [← L.generated J]
      refine Sub.attain_le (iSup_le fun j => Emb.range_le_iff.mpr fun x => ⟨_,ax r j x⟩)
        (t.attainClosed_comap (a r).attainClosed_range)
    refine existsUnique_of_exists_of_unique ?_ (fun _ _ => Places.unique)
    have le : t.range ≤ (a r).range := Emb.range_le_iff.mpr fun _ => hm trivial
    refine ⟨t.liftThrough (a r) le, fun j _ x => (a r).injective ?_⟩
    rw [Emb.app_liftThrough, ax]
  · intro Q r g hg X x v
    have eq : (a r).comp g = t := L.product.hom_ext fun j _ y => by
      change a r (g (L.axis j y)) = t (L.axis j y)
      rw [hg, ax]
    rw [h.valid.rel_iff s, eq_comm]
    change t x = _ ↔ _
    rw [← eq, Emb.comp_app]
    constructor
    · intro hv
      obtain ⟨y,hy⟩ := r.surj (g x)
      refine ⟨y, hy, s.eq_iff.mp ?_⟩
      rw [← hy] at hv
      exact (r.mapEmb_cls ..).symm.trans hv
    · rintro ⟨y,hy,d⟩
      rw [← hy]
      exact (r.mapEmb_cls ..).trans (s.eq_iff.mpr d)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
