module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Troupe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Accord
import OAI.NumberTheory.Langlands.ArithmeticShtukas.LiftOff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Sliding

/-!
# Arrival

Fulfilling the camp claims in an accord delivers the offer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]


open Hall Cache

attribute [local instance] pairStableA pairStableO

omit [Serre.Available] [Db.Law] in
private lemma chain {M : Type} [Semigroup M] {x y z w : M} (e : x*y=z*w) (p : M) :
    p*x*y=p*z*w := by rw [mul_assoc,e,mul_assoc]

omit [Serre.Available] [Db.Law] in
private lemma zone {z : Laureate.Zone F} :
    z.1 ∈ F.cone.tube :=
  fun i => lt_of_lt_of_le zero_lt_one (z.2 i)

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]

private lemma zone_flies
    (aa : (arena a F).Open) (oo : (arena o F).Open)
    {R : Type} [SmallCategory R] [Preadditive R] [Linear ℚ R]
    {K : DGCat.{0}} {X Y : Pier} {w : Wing R K X Y (pairPier e F)}
    {d t S j}
    (h : w.Flies d t S j (center a F) (center o F)) (z : Laureate.Zone F) :
    w.Flies d t S j (Offer.price a z) (Offer.price o z) :=
  h.reprice (full aa _ (mem_mid F)) (full oo _ (mem_mid F))
    (zone_bound aa (mem_mid F) zone) (zone_bound oo (mem_mid F) zone)

namespace Tour

variable (t : Tour c u) {δ : ℝ}

abbrev legsS (m : c.D.Index a → Marker a o g x.F y.F) (q) :=
  (m q).S t.ax.antenna t.wx t.k t.wy

abbrev legsT (m : c.D.Index a → Marker a o g x.F y.F) (q) :=
  (m q).T t.wx t.k

variable {t} (h : t.Good δ)
    {l : t.left.Log} {l' : t.right.Log}
    {b : t.left.HarpS} {b' : t.right.HarpS}
    {f : t.left.HarpT} {f' : t.right.HarpT}

private lemma sources
    (left : h.left.TradedS l b) (right : h.right.TradedS l' b') :
    Offer.Source t.booking t.ax t.wx t.wy :=
  ⟨fun _ t ht => let ⟨_,s,_⟩ := left ⟨t,ht⟩; ⟨s.soul.iso⟩,
   fun _ t ht => let ⟨_,s,_⟩ := right ⟨t,ht⟩; ⟨s.soul.iso⟩⟩

omit [o.U.CI] in
private lemma reports (o : Offer M e g s d x y)
    {w} (r : h.left.Signed c.x₀ w)
    (pay : PaySrc o.cashSA (h.left.feeS c.x₀) (Offer.priceTag o t.booking * w)) :
    o.Reports t.booking t.ax t.ay t.wx t.wy := by
  refine ⟨fun _ q k =>
    ⟨h.left.visibleY t.left.key ⟨q,k⟩,h.left.hotY ⟨q,k⟩⟩,
    fun _ q k => ⟨h.right.visibleY t.right.key ⟨q,k⟩,h.right.hotY ⟨q,k⟩⟩,
    fun _ v k => h.left.hotX v k c.x₀, ?_⟩
  intro _ v k
  obtain ⟨a,f,g,eq⟩ := r.root v k
  obtain ⟨j,m⟩ := slide a (pay.eval (Bill.carrier v))
  refine ⟨(h.left.raw v k c.x₀).2,j,f,g,fun _ => m.trans ?_⟩
  rewrite [map_mul]
  have r := chain eq (vertex (Bill.carrier v) (o.priceTag t.booking))
  exact r

abbrev AccordS (j : Spine c.D e) (t : Tour c u)
    (m : c.D.Index a → Marker a o g x.F y.F) (b : t.left.HarpS) (b' : t.right.HarpS) :=
  Accord (N := (pairPier e y.F).raise (shape ℚ (x.deg s d))) j
    (t.left.stageS b) (t.right.stageS b') (t.legsS m)

abbrev Good.AccordT (j : Spine c.D e)
    (m : c.D.Index a → Marker a o g x.F y.F) (b : t.left.HarpT) (b' : t.right.HarpT) :=
  Accord (N := pairPier e x.F) j (h.left.stageT b) (h.right.stageT b') (t.legsT m)

local instance raStableL {ι : Type} [Finite ι] {d : ι → ℕ} :
    Stable ((pairPier e F).raise (shape ℚ d)).A :=
  inferInstanceAs (Stable (cat ℚ d (home a F)))

local instance raStableR {ι : Type} [Finite ι] {d : ι → ℕ} :
    Stable ((pairPier e F).raise (shape ℚ d)).O :=
  inferInstanceAs (Stable (cat ℚ d (home o F)))

theorem arrival
    {j : Spine c.D e} {m : c.D.Index a → Marker a o g x.F y.F}
    (v : j.Valid c.Ω (h.left.base l) (h.right.base l'))
    (narrow : ∀ q, ‖(m q).displacement‖ < δ)
    (rent : ∃ w, m t.left.key.tag.1 = .rent t.booking.main w)
    (left : h.left.TradedS l b) (right : h.right.TradedS l' b')
    (leftT : h.left.TradedT l f) (rightT : h.right.TradedT l' f')
    (mixS : t.AccordS j m b b')
    (mixT : h.AccordT j m f f') :
    t.Goal δ := by
  obtain ⟨k,bk,tp⟩ := v.one.deploy
  obtain ⟨_,w,lx⟩ := left c.x₀
  obtain ⟨_,_,rx⟩ := right c.x₀
  obtain ⟨_,lt⟩ := leftT
  obtain ⟨_,rt⟩ := rightT
  obtain ⟨wingS,fs,ps,qs,tps,tqs⟩ := liftOff (stop := t.booking.eval s d) v mixS bk lx rx

  obtain ⟨wingT,ft,pt,qt,tpt,tqt⟩ :=
    liftOff (stop := Hall.Leg.refl (pairPier e x.F)) v mixT bk lt rt
  let slip : Slip M _ :=
    { r := c.D.Index a
      K := k.K
      S := k.S
      j := k.j
      κ := k.κ
      mark := m
      q₀ := t.left.key.tag.1 }
  let result : Offer M e g s d x y := ⟨slip,wingS,wingT⟩
  have gv : slip.Valid c.Ω := let ⟨_,h,_⟩ := bk; ⟨h.route,h.src,tp⟩
  exact ⟨result,
    ⟨gv,narrow,rent,
     zone_flies t.wy.top.left t.wy.top.right fs,
     zone_flies t.wx.top.left t.wx.top.right ft⟩,
    ⟨fun _ => ⟨⟨ps.choose⟩,tps⟩,
     fun _ => ⟨⟨qs.choose⟩,tqs⟩,
     fun _ => ⟨⟨pt.choose⟩,tpt⟩,
     fun _ => ⟨⟨qt.choose⟩,tqt⟩⟩,
    sources h left right, reports h result w ps⟩

end Tour
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
