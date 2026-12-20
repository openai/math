module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.MoldPair
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Collect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

def Mold.invoice {F : Frame} {v : V F} {a : Shape F.g} (m : Mold F v a) :
    Oracle.Reader :=
  fun w => (F.reader.table w).cost v m.lock - (F.reader.table w).cost v m.block

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.pair Input.pairShape Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

@[internal] def scenes (v : Mode z) (a : z.sig.Wire) : Obj.{1} :=
  ★[F := z.f,a := a.val](Mold F v a)

/-- Internal mold (plain query and output). -/
abbrev Scene (v : Mode z) (a : z.sig.Wire) : Type 1 := scenes v a

variable {v : Mode z}

namespace Scene

variable (m : Scene v a)

@[internal] def map (f : z.sig.Arr a b) : Scene v b := ★(m.map f)
@[internal] def ker (f : z.sig.Arr a b) : Scene v a := ★(m.ker f)
@[internal] def pair (n : Scene v b) : Scene v (prod a b) := ★(m.pair n)

@[internal] def Same (n : Scene v a) := ★(m.Same n)
@[internal] def invoice : Oracle.Read := ★(m.invoice)

end Scene

@[internal] def rawShoot {x : Bed z} (p : Firing x) (v : Mode z)
    (g : Guard (abc z)) (u : Expr (socket a)) : Scene v a :=
  ★(p.mold v g u)

namespace Plan

def foot (E : Plan a) := root E.g ⊔ E.x.support

theorem fits_foot (E : Plan a) : (stock z).Fits E.foot :=
  (stock z).fits_sup (fits_root E.ok) E.good.1

def shoot (E : Plan a) {x : Bed z} (p : Firing x) (v : Mode z) : Scene v a :=
  rawShoot p v E.g E.x

end Plan

/-- Scene depicts a plan by firing it on a free assignment. -/
def Depicts (ω : Oracle.Eye) (m : Scene v a) (E : Plan a) :=
  ∃ (x : Bed z) (p : Firing x), p.Free ω v E.foot ∧ (E.shoot p v).Same m

namespace Depicts

variable {ω : Oracle.Eye} {m n : Scene v a} {E : Plan a}

theorem shoot {x : Bed z} {p : Firing x}
    (h : p.Free ω v E.foot) : Depicts ω (E.shoot p v) E :=
  ⟨_,_,h,by standardize; exact .refl _⟩

theorem same (h : Depicts ω m E) (s : m.Same n) : Depicts ω n E := by
  obtain ⟨x,p,d,t⟩ := h
  exact ⟨_,_,d,by standardize with t s; exact t.trans s⟩

theorem map (h : Depicts ω m E) (f : z.sig.Arr a b) :
    Depicts ω (m.map f) (E.map f) := by
  obtain ⟨x,p,d,t⟩ := h
  refine ⟨x,p,d.down (sup_le_sup_left (E.x.support_map (patch f)) _),?_⟩
  unfold Plan.shoot at t ⊢
  change (rawShoot p v E.g ((patch f).map E.x)).Same (m.map f)
  standardize with t
  rw [Assign.mold_map]
  exact t.map _

theorem ker (h : Depicts ω m E) (f : z.sig.Arr a b) :
    Depicts ω (m.ker f) (E.ker f) := by
  obtain ⟨x,p,d,t⟩ := h
  refine ⟨x,p,d.down ?_,?_⟩
  · change root (E.g ⊔ {see (seeAll b) 0 ((patch f).map E.x)}) ⊔ E.x.support ≤
      root E.g ⊔ E.x.support
    rw [root_sup,root_see]
    exact sup_le (sup_le le_sup_left ((E.x.support_map _).trans le_sup_right)) le_sup_right
  · unfold Plan.shoot at t ⊢
    change (rawShoot p v (E.g ⊔ {see (seeAll b) 0 ((patch f).map E.x)}) E.x).Same (m.ker f)
    standardize with t
    exact (p.mold_ker _ _ _ _).trans (t.ker _)

/-- Juxtapose scenes using combined free assignment. -/
theorem pair {n : Scene v b} {F : Plan b} (h : Depicts ω m E) (k : Depicts ω n F) :
    Depicts ω (m.pair n) (E.pair F) := by
  obtain ⟨x,p,d,s⟩ := h; obtain ⟨y,q,e,t⟩ := k
  let i := L (abc z)
  let j := R (abc z)
  have l : i.Apart j := LR
  let g := plug i ▷ E.g ⊔ plug j ▷ F.g
  let r := (patch (inl a b)).map (plug i ⋆ₑ E.x) + (patch (inr a b)).map (plug j ⋆ₑ F.x)
  refine ⟨_,_,(d.stitch e l).down ?_,?_⟩
  · change root g ⊔ r.support ≤ _
    refine sup_le ?_ ?_
    · rw [root_sup]
      exact sup_le_sup ((root_plug _ _).trans (printFoot_mono _ le_sup_left))
        ((root_plug _ _).trans (printFoot_mono _ le_sup_left))
    · exact (Expr.support_add _ _).trans (sup_le_sup
        ((Expr.support_map _ _).trans ((support_plug _ _).trans (printFoot_mono _ le_sup_right)))
        ((Expr.support_map _ _).trans ((support_plug _ _).trans (printFoot_mono _ le_sup_right))))
  · change (rawShoot (Firing.stitch i j p q) v g r).Same _
    unfold Plan.shoot at s t
    unfold g r
    generalize i = i, j = j at l
    standardize with s t l
    exact (Assign.mold_pair _ _ _ _ _ l _ _ _ _).trans (s.pair t)
