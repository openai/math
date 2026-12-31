module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Dry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Budget

/-!
# Gain cap

With one agent at the root (or the same horizontal
coordinate), all racks are vertical. The panel tests have
uniform dry bounds at the old vertical scan. Hence each
parcel together with that agent has a gain cap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Dress
open scoped Ac Topology NNReal

namespace Caps

variable {I : Type} {C : Ac.{0}} [Tensor C] {t : Timer I} {k : Kit C} {c : ℝ≥0}

lemma good_cable (t : Timer I) {P : Ports C} (g : P.Good k.good) (i) :
    k.good (cable t P i) := by
  induction P using Ports.induction with
  | one => exact k.good_unit
  | leaf =>
    obtain ⟨_,u⟩ := g ()
    exact ⟨_,fits_port k t u i⟩
  | pair _ _ a b => exact (a g.left).tensor (b g.right)

/-- Uniform dry bounds (also both racks flat). -/
def Lined (t : Timer I) (k : Kit C) (c : ℝ≥0) (P : Ports C) (x : ℝ) :=
  ∀ ⦃H : Type⦄ [Zero H] {d L} (p : Probe H d L (cable t P)),
    Panel t k P p → p.src.Flat ∧ p.tgt.Flat ∧
      ∀ᶠ i in t.fl, ∀ l, Quiet k c (p.src.dress i) (p.tgt.dress i)
        (cable t P i) d (p.run i l) (t.N i * x)

lemma lined_one : Lined t k c .one 0 := by
  intro _ _ d _ p h
  rw [h.as_one]
  exact ⟨trivial,trivial,.of_forall fun _ _ => by rw [mul_zero]; exact Quiet.one k c d⟩

lemma Lined.pair {P Q : Ports C} {x y} (a : Lined t k c P x) (b : Lined t k c Q y) :
    Lined t k c (P ⊗ₚ Q) (x+y) := by
  intro _ _ _ _ _ h
  obtain ⟨_,_,hp,hq,rfl⟩ := h.as_pair
  obtain ⟨u,v,g⟩ := a _ hp
  obtain ⟨u',v',g'⟩ := b _ hq
  refine ⟨⟨u,u'⟩,⟨v,v'⟩,?_⟩
  filter_upwards [g,g'] with i g g' l
  rw [mul_add]
  exact (g l).pair (g' l)

lemma lined_leaf {X} (gx : k.good X) (s) : Lined t k c (.leaf X s c) 0 := by
  intro _ _ _ _ _ h
  obtain ⟨p,v,rfl⟩ := h.as_leaf
  refine ⟨trivial,trivial,?_⟩
  filter_upwards [h.legal.src.dress,h.legal.tgt.dress,v.free] with i a b g l
  rw [mul_zero]
  obtain ⟨_,r⟩ := gx
  exact Quiet.mono_leaf a b ⟨_,fits_port k t r i⟩ (g l)

lemma lined_same {P : Ports C} (g : P.Good k.good) (e : ∀ i, P.color i = c) :
    Lined t k c P 0 := by
  induction P using Ports.induction with
  | one => exact lined_one
  | leaf X s c' =>
    rw [show c' = c from e ()]
    exact lined_leaf (g ()) s
  | pair _ _ a b =>
    exact add_zero (0:ℝ) ▸ (a g.left fun i => e (.inl i)).pair (b g.right fun i => e (.inr i))

lemma lined_zero (t : Timer I) {P : Ports C} (g : P.Good k.good) :
    ∃ x, Lined t k 0 P x := by
  induction P using Ports.induction with
  | one => exact ⟨_,lined_one⟩
  | pair _ _ a b =>
    obtain ⟨_,u⟩ := a g.left
    obtain ⟨_,v⟩ := b g.right
    exact ⟨_,u.pair v⟩
  | leaf X s c =>
    have gx : k.good X := g ()
    obtain ⟨r,r0,f⟩ := gx.nonneg
    refine ⟨c*r,?_⟩
    intro H _ d L p h
    obtain ⟨a,b,v⟩ := lined_leaf gx s p h
    refine ⟨a,b,?_⟩
    filter_upwards [v] with i v l
    have u := v l
    rw [mul_zero] at u
    have d1 : Band k (.leaf (port t X i) c) (t.N i * (c*r)) := by
      rw [mul_comm (t.N i),mul_assoc]
      exact band_leaf (mul_nonneg r0 (t.N_nonneg i)) (fits_port k t f i) c
    have d2 := band_leaf_zero d1.valid.good
    have e := (k.free_id (port t X i)).pays 0
    have t1 := Dry.ceiling d1 d2 e
    have t2 := Dry.ceiling d2 d1 e
    rw [map_zero,add_zero,add_zero] at t1
    rw [map_zero,add_zero,zero_add] at t2
    exact u.paint t1 t2

variable {P Q : Ports C} {L : Type} [Finite L] {f : L → Mor P.obj Q.obj}

structure Gain (t : Timer I) (k : Kit C) (P Q : Ports C) (f : L → Mor P.obj Q.obj)
    (c : ℝ≥0) (x y z : ℝ) : Prop where
  left : Lined t k c P x
  right : Lined t k c Q z
  dry (i l) :
    Dry k (.leaf _ c) (.leaf _ c) (load t P Q f i l) (t.N i * y)

private def freeGrade (k : Kit C) : Grade k where
  atN _ _ _ := k.Free
  free := id
  zero _ := k.free_zero
  add := Kit.Free.add
  seq := Kit.Free.seq
  tensor := Kit.Free.tensor

lemma gain_free (t : Timer I) (a : P.Good k.good) (b : Q.Good k.good)
    (g : ∀ i, P.color i = c) (g' : ∀ i, Q.color i = c)
    (p : ∀ i, k.Free (f i)) : Gain t k P Q f c 0 0 0 where
  left := lined_same a g
  right := lined_same b g'
  dry i l := by
    rw [mul_zero]
    exact Dry.leaf (good_cable t a _) (good_cable t b _)
      (Bookkeeping.powered (freeGrade k) t P Q f p i l) _

lemma gain (t : Timer I) (a : P.Good k.good) (b : Q.Good k.good)
    (f : L → Mor P.obj Q.obj) :
    ∃ x y z, Gain t k P Q f 0 x y z := by
  obtain ⟨_,p⟩ := lined_zero t a
  obtain ⟨_,q⟩ := lined_zero t b
  obtain ⟨v,h⟩ := budget_load t P Q f k
  refine ⟨_,k.cost v,_,p,q,fun i l => ?_⟩
  simpa only [add_zero,zero_add,map_nsmul,nsmul_eq_mul] using Dry.ceiling
    (band_leaf_zero (good_cable t a i)) (band_leaf_zero (good_cable t b i)) (h i l)

variable [QLinear C] {H : Type} [Zero H] {w : World I C H}

lemma Gain.zero {x y z} (g : Gain w.t w.k P Q f c x y z) {s info}
    {S} {o : Offer C H (S ×ₗ words w.t L)}
    (h : (job w P Q f * agent w (0,s) info).permits o)
    (bal : o.Balance) :
    w.b.call o.src o.tgt o.total (x+(y+z)) = 0 := by
  have safe := ((job w P Q f * agent w (0,s) info).legal h).safe bal
  have d :
      o.src.Flat ∧ o.tgt.Flat ∧
      ∀ᶠ i in w.t.fl, ∀ l, Dry w.k (o.src.dress i) (o.tgt.dress i) (o.run i l)
        (w.t.N i * (x+(y+z))) := by
    obtain ⟨_,_,⟨_,_,a,b,rfl⟩,⟨gate,v,_,rfl⟩,rfl⟩ := h
    obtain ⟨r,t,p⟩ := g.left _ a
    obtain ⟨r',t',q⟩ := g.right _ b
    have lg := v.legal w.k (0,s)
    refine ⟨⟨⟨r,r'⟩,rfl⟩,⟨⟨t,t'⟩,rfl⟩,?_⟩
    filter_upwards [p,q,lg.src.dress,lg.tgt.dress] with i p q u v l
    rw [mul_add,mul_add,← add_zero (w.t.N i * x + _)]
    exact ((p l.1).attach (q l.1) (g.dry i l.2)).tensor
      (Dry.leaf u v (w.k.free_mat ..) _)
  obtain ⟨a,b,h⟩ := d
  have v : ∀ᶠ i in w.t.fl, Dry w.k (o.src.dress i) (o.tgt.dress i)
      (o.total i) (w.t.N i * (x+(y+z))) := by
    filter_upwards [h,safe.src.dress,safe.tgt.dress] with i h a b
    exact Dry.finsum a b h
  apply tendsto_nhds_unique (w.law.scan safe a b _)
  apply tendsto_const_nhds.congr'
  filter_upwards [w.law.observation.tendsto.eventually v] with j hj
  dsimp only
  rw [hj.vanishes (w.law.observation.reads j), mul_zero]

end Caps

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
