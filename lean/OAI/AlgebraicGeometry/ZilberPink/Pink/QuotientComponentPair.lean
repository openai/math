module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PairLevel
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainPair
public import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientComponent
public import OAI.AlgebraicGeometry.ZilberPink.AG.Prod

/-!
# QuotientComponent product
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix AG Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain
variable {m n : PointedDomain}

lemma both_moves {a b} (ha : a ∈ m.moves) (hb : b ∈ n.moves) : both a b ∈ (m.pair n).moves := by
  let u : m.D.plus := ⟨a,m.moves_le ha⟩
  let v : n.D.plus := ⟨b,n.moves_le hb⟩
  let w := m.D.plusBoth n.D u v
  refine ((m.pair n).moves_iff w (m.pair n).pt).mpr ((pair_mem ..).mpr ?_)
  change m.D.plusFst n.D w • m.p ∈ _ ∧ m.D.plusSnd n.D w • n.p ∈ _
  rw [show m.D.plusFst n.D w = u from Subtype.ext (fst_both a b),
    show m.D.plusSnd n.D w = v from Subtype.ext (snd_both a b)]
  exact ⟨(m.moves_iff u m.pt).mp ha,(n.moves_iff v n.pt).mp hb⟩

lemma both_Gamma {K L} {a b} (ha : a ∈ m.Gamma K) (hb : b ∈ n.Gamma L) :
    both a b ∈ (m.pair n).Gamma (K.pair L) := by
  obtain ⟨u,p,k⟩ := (mem_Gamma _).mp ha
  obtain ⟨v,q,l⟩ := (mem_Gamma _).mp hb
  let w := (⟨both a b,both_pts a b p q⟩ : (m.P.pair n.P).pts ℚ)
  refine (mem_Gamma _).mpr ⟨both_moves u v,w.property,?_,?_⟩
  · change fst.af ((m.P.pair n.P).diag w) ∈ K.val
    rw [fst.af_diag,show fst.pts ℚ w = ⟨_,p⟩ from Subtype.ext (fst_both a b)]
    exact k
  · change snd.af ((m.P.pair n.P).diag w) ∈ L.val
    rw [snd.af_diag,show snd.pts ℚ w = ⟨_,q⟩ from Subtype.ext (snd_both a b)]
    exact l

lemma moves_both_act {a b} (ha : a ∈ m.moves) (hb : b ∈ n.moves)
    (x y : (m.pair n).dom)
    (e : m.act a ((m.left n).onDom x) = (m.left n).onDom y)
    (f : n.act b ((m.right n).onDom x) = (m.right n).onDom y) :
    (m.pair n).act (both a b) x = y := by
  refine (m.pairEquiv n).injective (Prod.ext ?_ ?_)
  · exact ((m.left n).act (both_moves ha hb) x).trans
      ((congrArg (fun g => m.act g _) (fst_both a b)).trans e)
  · exact ((m.right n).act (both_moves ha hb) x).trans
      ((congrArg (fun g => n.act g _) (snd_both a b)).trans f)

end PointedDomain
namespace QuotientComponent
variable {s : System} {Y Z : Type} [Var Y] [Var Z]
variable (p : QuotientComponent s Y) (q : QuotientComponent s Z)

@[implicit_reducible]
def pair : QuotientComponent s (Y × Z) where
  m := p.m.pair q.m
  K := p.K.pair q.K
  π x := (p.π ((p.m.left q.m).onDom x), q.π ((p.m.right q.m).onDom x))
  quo := (p.quo.prodMap q.quo).comp (p.m.pairEquiv q.m).isOpenQuotientMap
  fiber x y := by
    rw [Prod.mk.injEq,p.fiber,q.fiber]
    constructor
    · rintro ⟨⟨a,ha,e⟩,⟨b,hb,f⟩⟩
      exact ⟨_,PointedDomain.both_Gamma ha hb,PointedDomain.moves_both_act ha.1 hb.1 x y e f⟩
    · rintro ⟨g,h,rfl⟩
      let A := p.m.left q.m
      let B := p.m.right q.m
      let M := p.K.pair q.K
      exact ⟨⟨_,(A.level M p.K (fun _ h => h.1)).1 g h,(A.act h.1 x).symm⟩,
        ⟨_,(B.level M q.K (fun _ h => h.2)).1 g h,(B.act h.1 x).symm⟩⟩
  factor := by
    obtain ⟨a,u,e⟩ := p.factor_level (p.m.left q.m) (p.K.pair q.K) (fun _ h => h.1)
    obtain ⟨b,v,f⟩ := q.factor_level (p.m.right q.m) (p.K.pair q.K) (fun _ h => h.2)
    exact ⟨_,u.prodMk v,fun x => Prod.ext (e x) (f x)⟩

def left : Arrow (p.pair q) p Prod.fst :=
  ⟨p.m.left q.m,morph_fst,fun _ => rfl⟩

def right : Arrow (p.pair q) q Prod.snd :=
  ⟨p.m.right q.m,morph_snd,fun _ => rfl⟩
