module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Cycle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Dogleg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Lane.Extension

/-!
# Two edges for insertion

Finish the geometry of the readable factorization.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I K : Type} [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}


variable {δ X : Duration b.bump} {F : Edge b.bump.u}
    (cyc : Cycle (rate₀ b) E e δ X)

include cyc in
lemma Pt.cycle (i : N.Pt) :
    Cycle i.v (i.ed E) (i.amt e) (i.dur δ) (i.dur X) :=
  ⟨i.amt_small cyc.small, i.amt_small cyc.short, fun _ => cyc.nonneg _, fun _ => cyc.near _, fun _ => cyc.gap _⟩

variable {d u d' : N.Weft I}

lemma entry {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {δ X : Duration b.bump} (cyc : Cycle (rate₀ b) E e δ X) {d : N.Weft I}
    (h : ∀ i, Dawn i.v x (d i) (i.profile m) (i.dur δ)) :
    Entry E x d (extra m x e) := by
  intro i
  rw [Pt.profile_extra]
  exact (i.cycle cyc).gate (h i)

structure Daylight (s : Audience N) (x : I) (m : Cost b I)
    (d u d' : N.Weft I)
    (δ X : Duration b.bump) : Prop where
  first : UpBy d u (iarch x δ)
  second : UpBy u d' (iarch x δ)
  day (i) : Dawn i.v x (d i) (i.profile m) (i.dur δ)
  lit (i) : Dawn i.v x (u i) (i.profile m) (i.dur δ)
  end_ (i) : Dawn i.v x (d' i) (i.profile m) (i.dur δ)
  viewed (i) (_ : s i) : Dawn i.v x (u i - i.pin (iarch x X).val) (i.profile m) (i.dur δ)


include cyc in
lemma Daylight.leg (h : Daylight s x m d u d' δ X)
    (g : Strand s C t c x w m p e E) :
    Dogleg g d u d' δ X :=
  ⟨h.first,h.second,entry cyc h.day,entry cyc h.lit,entry cyc h.end_,
    cyc.small,cyc.short,cyc.near⟩

namespace Dogleg

variable {g : Strand s C t c x w m p e E}
    (k : Dogleg g d u d' δ X)
    (Z : E.Pad F.mist)

def residual :=
  ((k.lower Z).up (iarch new (bell δ X)).val).down ((ends x).cut E).val

include cyc in
lemma lane :
    Lane (ends x) ((ends x).cut E) (δ+δ) (bell δ X) X
      (k.lower Z) (k.upper Z) (k.residual Z) k.spot := by
  refine ⟨rfl,cyc.bell_small,Focus.tidy_fixed cyc.short,k.shift _ rfl,(fun _ => rfl),?_⟩
  refine .of_rule ?_
  intro i _
  rw [Pt.pinCut_edge]
  exact Guides.rule (ends x) (i.cycle cyc).guides

lemma residual_val {α I K : Type} [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}
    {δ X : Duration b.bump} {F : Edge b.bump.u} {d u d' : N.Weft I}
    {g : Strand s C t c x w m p e E}
    (k : Dogleg g d u d' δ X) (Z : E.Pad F.mist) (i) :
    k.residual Z i = (i.pad Z).rem x (u i) (i.dur δ) (i.dur X) := by
  change k.low i - (i.pinCut ((ends x).pad Z)).val +
    (i.pinCut (iarch new (bell δ X))).val - (i.pinCut ((ends x).cut E)).val = _
  rw [low,Weft.hang_val,Pt.pinCut_pad,Pt.pinCut_iarch,iarch_eq,Pt.pinCut_edge,Edge.Pad.formula]
  rfl


include cyc

lemma runway (h : Daylight s x m d u d' δ X)
    (fe : F.ε ≤ E.ε) :
    Runway x k.spot m e (k.residual Z) F (Z.noon δ X) := by
  refine ⟨cyc.overlap Z fe,cyc.noon_small Z,fun i => ?_,fun i a => ?_⟩
  · rw [k.residual_val]
    exact (i.cycle cyc).transit (F:=i.ed F) (h.lit i) (i.pad Z) (fun _ => fe _)
  · rw [k.residual_val]
    change Transit _ _ (_ - (iarch (old x) (i.dur X)).val) _ _ _
    rw [iarch_eq,Edge.Pad.sub_rem]
    refine (i.cycle cyc).transit (F:=i.ed F) ?_ (i.pad Z) (fun _ => fe _)
    rw [← iarch_eq]
    exact h.viewed i a


end Dogleg

/-- Seeds for the last spare block, requested at specified widths. -/
def NoonSeeds (Φ : Drapery R) (C : Catalog R M n) (p : N.Ferry) (S : Walls α Unit)
    (e : Amount b) (δ X : Duration b.bump) :=
  ∀ v, Cycle.Time X e (bell δ X) v → SpareSeed Φ C S p v (bell δ X) X

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

def Manageable (t : Tier N Φ T B) :=
  ExpLin b.bump.u (fun i => (t.n i : ℝ))

lemma Strand.manageable {α I K : Type} [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}
    (g : Strand s C t c x w m p e E)
    (h : Manageable t) : Manageable g.next :=
  (h.mul E.small).congr (fun _ => (Nat.cast_mul ..).symm)


namespace Daylight

variable {sign : α × ℕ → Bool} {S : Walls α Unit}

lemma solved (h : Daylight s x m d u d' δ X)
    (g : Strand s C t c x w m p e E)
    (ht : Manageable t)
    (hp : Paddable b E)
    (send : CanSend b.bump.u sign p.word)
    (space : Space M D S)
    (seed : NoonSeeds Φ C p S e δ X) :
    (h.leg cyc g).Solved (bell δ X) := by
  let v := (bell δ X).val
  obtain ⟨_,⟨F,rfl,deal,near,_⟩,fe⟩ :=
    ((send.deal R (g.manageable ht) (v+2*v+1)).and (tiny.le E.ε_unit)).exists
  obtain ⟨Z⟩ := hp F.mist (F.ε_unit.mul F.unit)
  have k := h.leg cyc g
  apply k.solved Z (F.fee_mild _) (k.lane cyc Z)
  exact (k.lane cyc Z).extension _ ⟨_,g.ready⟩ k.pinned _
    g.paid g.rate
    (fun i => (k.above' Z (F.fee_mild _) i).hot.room)
    space deal (near.mono (add_le_add (add_le_add (cyc.day Z) le_rfl) le_rfl))
    (k.runway cyc Z h fe)
    (seed _ (cyc.noon Z))

end Daylight




variable {sign : α × ℕ → Bool} {S : Walls α Unit}

theorem sunrise (t : Tier N Φ T B) (c : Cabin M B Y A D)
    (h : Daylight s x m d u d' δ X)
    (space : Space M D S)
    (ht : Manageable t)
    (small : Small (rate₀ b) δ.val)
    (short : Small (rate₀ b) X.val)
    (gap : UnitScale b.bump.u (δ.val-e : Amount b))
    (ready : Ready C A w)
    (keys : w.keys ⊆ ∅)
    (paid : PaidFor M w m)
    (rate : p.Rate e)
    (send : CanSend b.bump.u sign p.word)
    (spare : NoonSeeds Φ C p S e δ X) :
    ∃ (E : Edge b.bump.u)
      (g : Strand s C t c x w m p e E) (k : Dogleg g d u d' δ X),
      Cycle.Time 0 e (bell δ X) (E.w+δ.val) ∧ k.Solved (bell δ X) := by
  obtain ⟨_,⟨E,rfl,deal,near,hp⟩,hε⟩ :=
    ((send.deal R ht (X.val+δ.val+1)).and
      (tiny.mul_le (ExpLin.const _ 5) gap)).exists
  have cyc : Cycle (rate₀ b) E e δ X := by
    refine ⟨small, short, rate.nonneg, near, fun i => ?_⟩
    specialize hε i
    simp at hε ⊢
    linarith
  have g : Strand s C t c x w m p e E :=
    ⟨.none,ready,keys,paid,rate,deal⟩
  exact ⟨E,g,_,cyc.evening,h.solved cyc g ht hp send space spare⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
