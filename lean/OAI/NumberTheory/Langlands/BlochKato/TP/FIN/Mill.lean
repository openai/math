module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rack
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.RawTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hilt

/-!
## The FIN test diagram as squares of LiftChains

`Mill` is like `RawTest` but with a two-width square at every node.
Get:
* raw test at base widths;
* chaser grammar using wide/hot/stake sections;
* Hilt diagram `blade` using chaser plus output boundary.

This file: assuming MV squares and interpolation, the raw test output
at each level is bounded by the Hilt output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open scoped LiftChain
open Tower

structure Mill (R : Type) [Ring R] {V E : Type} (x y : E → V) where
  v : V → Stop R
  t : V → Stop R
  a : E → Stop R
  b : E → Stop R
  w : E → Stop R
  capA : E → Stop R
  capB : E → Stop R
  capY : E → Stop R
  out : ∀ i, Stop.Map (v i) (t i)
  xa : ∀ i, Stop.Map (v (x i)) (a i)
  yb : ∀ i, Stop.Map (v (y i)) (b i)
  aw : ∀ i, Stop.Map (a i) (w i)
  bw : ∀ i, Stop.Map (b i) (w i)
  ca : ∀ i, Stop.Map (a i) (capA i)
  cb : ∀ i, Stop.Map (b i) (capB i)
  fa : ∀ i, Stop.Map (capA i) (capY i)
  fb : ∀ i, Stop.Map (capB i) (capY i)
  cy : ∀ i, Stop.Map (w i) (capY i)

namespace Mill

variable {R : Type} [Ring R] {V E : Type} {x y : E → V}
variable (D : Mill R x y) (n : ℕ)

@[instance_reducible]
def raw : RawTest R x y where
  v i := (D.v i).D
  t i := (D.t i).D
  a i := (D.a i).D
  b i := (D.b i).D
  w i := (D.w i).D
  capA i := (D.capA i).D
  capB i := (D.capB i).D
  capY i := (D.capY i).D
  out i := (D.out i).d
  xa i := (D.xa i).d
  yb i := (D.yb i).d
  aw i := (D.aw i).d
  bw i := (D.bw i).d
  ca i := (D.ca i).d
  cb i := (D.cb i).d
  fa i := (D.fa i).d
  fb i := (D.fb i).d

@[instance_reducible] def A (i : V) : Tower R := (D.v i).W.cycles 0
@[instance_reducible] def B (i : E) : Tower R := (D.w i).W.cycles 0
@[instance_reducible] def L (i : E) : Tower R := (D.a i).H.cycles 0
@[instance_reducible] def M (i : E) : Tower R := (D.b i).H.cycles 0
@[instance_reducible] def K (i : E) : Tower R := (D.w i).S.cycles 0
@[instance_reducible] def F (i : E) := (D.L i).prod ((D.M i).prod (D.K i))
@[instance_reducible] def T (i : V) := (D.t i).D.H 1

def el (i : E) : D.L i ⟶t D.B i :=
  ((D.w i).hw.cycles 0).comp ((D.aw i).h.cycles 0)

def er (i : E) : D.M i ⟶t D.B i :=
  ((D.w i).hw.cycles 0).comp ((D.bw i).h.cycles 0)

def ek (i : E) : D.K i ⟶t D.B i := (D.w i).sw.cycles 0

def evx (i : E) : D.A (x i) ⟶t D.B i :=
  ((D.aw i).w.cycles 0).comp ((D.xa i).w.cycles 0)

def evy (i : E) : D.A (y i) ⟶t D.B i :=
  ((D.bw i).w.cycles 0).comp ((D.yb i).w.cycles 0)

def sum (i : E) : D.F i ⟶t D.B i :=
  (D.el i).comp (fst _ _) + (D.er i).comp ((fst _ _).comp (snd _ _)) +
    (D.ek i).comp ((snd _ _).comp (snd _ _))

@[instance_reducible]
def rack : Rack R x y where
  v i := (D.A i).X n
  h i := ((D.v i).H.cycles 0).X n
  s i := ((D.v i).S.cycles 0).X n
  e i := (D.B i).X n
  l i := (D.L i).X n
  r i := (D.M i).X n
  k i := (D.K i).X n
  vh i := ((D.v i).hw.cycles 0).f n
  vs i := ((D.v i).sw.cycles 0).f n
  el i := (D.el i).f n
  er i := (D.er i).f n
  ek i := (D.ek i).f n
  evx i := (D.evx i).f n
  evy i := (D.evy i).f n

def cut (g : ∀ i, (D.t i).Cart) (i : V) : D.A i ⟶t D.T i :=
  (g i).bd.comp ((D.out i).w.cycles 0)

@[instance_reducible]
def blade (g : ∀ i, (D.t i).Cart) : Blades R where
  A := pi D.A
  B := pi D.B
  F := pi D.F
  T := pi D.T
  d := Hom.pi fun i => (D.evy i).comp (proj _ _) - (D.evx i).comp (proj _ _)
  f := Hom.pi fun i => (D.sum i).comp (proj _ _)
  o := Hom.pi fun i => (D.cut g i).comp (proj _ _)

/-- The conditions used for `goal_le`. -/
structure Primed : Prop where
  v_cart (i) : (D.v i).Cart
  t_cart (i) : (D.t i).Cart
  a_cart (i) : (D.a i).Cart
  b_cart (i) : (D.b i).Cart
  surjH (i n) : ((D.v i).H.X n).Van 1
  surjS (i n) : ((D.v i).S.X n).Van 1
  out (i) : (D.out i).Nat
  xa (i) : (D.xa i).Nat
  yb (i) : (D.yb i).Nat
  aw (i) : (D.aw i).Nat
  bw (i) : (D.bw i).Nat
  ca (i) : (D.ca i).Nat
  cb (i) : (D.cb i).Nat
  fa (i) : (D.fa i).Nat
  fb (i) : (D.fb i).Nat
  ay (i n x) : ((D.cy i).h.f n).f (((D.aw i).h.f n).f x) =
    ((D.fa i).h.f n).f (((D.ca i).h.f n).f x)
  by' (i n x) : ((D.cy i).h.f n).f (((D.bw i).h.f n).f x) =
    ((D.fb i).h.f n).f (((D.cb i).h.f n).f x)
  lift (i n z α β) :
    ((D.cy i).h.cycles 0).f n z =
      ((D.fa i).h.cycles 0).f n α + ((D.fb i).h.cycles 0).f n β →
    ∃ a b, ((D.aw i).h.cycles 0).f n a + ((D.bw i).h.cycles 0).f n b = z

namespace Primed

variable {D n}

variable (h : D.Primed)

/-- Given sections on two sides with matched boundary,
their discrepancy is in the sum. -/
lemma at_edge (i : E) (X : (D.A (x i)).X n) (Y : (D.A (y i)).X n)
    {a b α β} (m : D.raw.Match n i ((h.v_cart _).step n X) ((h.v_cart _).step n Y) a b α β)
    (pa : ((D.a i).D.X n).p 1 a = a)
    (pb : ((D.b i).D.X n).p 1 b = b)
    (pα : ((D.capA i).D.X n).p 0 α = α)
    (pβ : ((D.capB i).D.X n).p 0 β = β) :
    ∃ f, (D.sum i).f n f = (D.evy i).f n Y - (D.evx i).f n X := by
  obtain ⟨ah, as', ea, pah, pas, dah, das⟩ :=
    (h.a_cart i).split (((D.xa i).w.f n).cycles 0 X) pa m.da
      (((h.v_cart _).step_nat (h.a_cart i) (h.xa i) X).trans m.cls_a.symm)
  obtain ⟨bh, bs, eb, pbh, pbs, dbh, dbs⟩ :=
    (h.b_cart i).split (((D.yb i).w.f n).cycles 0 Y) pb m.db
      (((h.v_cart _).step_nat (h.b_cart i) (h.yb i) Y).trans m.cls_b.symm)
  have match₀ : ((D.aw i).d.f n).f a = ((D.bw i).d.f n).f b := m.main
  have match₁ : ((D.fa i).d.f n).f α = ((D.fb i).d.f n).f β := m.cap
  -- Two discrepancies, both cycles.
  let z : ((D.w i).H.X n).cycles 0 :=
    ⟨((D.bw i).h.f n).f bh - ((D.aw i).h.f n).f ah, by
      rw [DC.mem_cycles]
      constructor
      · rw [map_sub, DC.Hom.p_f, DC.Hom.p_f, pah, pbh]
      · rw [map_sub, DC.Hom.d_f, DC.Hom.d_f, dah, dbh, (h.aw i).dh, (h.bw i).dh,
          match₀, sub_self]⟩
  let k : ((D.w i).S.X n).cycles 0 :=
    ⟨((D.aw i).s.f n).f as' - ((D.bw i).s.f n).f bs, by
      rw [DC.mem_cycles]
      constructor
      · rw [map_sub, DC.Hom.p_f, DC.Hom.p_f, pas, pbs]
      · rw [map_sub, DC.Hom.d_f, DC.Hom.d_f, das, dbs, (h.aw i).ds, (h.bw i).ds,
          match₀, sub_self]⟩
  -- Hot discrepancy splits into two contributions, locally at cap:
  have da : ((D.capA i).D.X n).d α = ((D.ca i).d.f n).f a := m.dα
  have db : ((D.capB i).D.X n).d β = ((D.cb i).d.f n).f b := m.dβ
  let A : ((D.capA i).H.X n).cycles 0 :=
    ⟨((D.capA i).dh.f n).f α - ((D.ca i).h.f n).f ah, by
      rw [DC.mem_cycles]
      constructor
      · rw [map_sub, DC.Hom.p_f, DC.Hom.p_f, pα, pah]
      · rw [map_sub, DC.Hom.d_f, DC.Hom.d_f, dah, da, (h.ca i).dh, sub_self]⟩
  let B : ((D.capB i).H.X n).cycles 0 :=
    ⟨((D.cb i).h.f n).f bh - ((D.capB i).dh.f n).f β, by
      rw [DC.mem_cycles]
      constructor
      · rw [map_sub, DC.Hom.p_f, DC.Hom.p_f, pβ, pbh]
      · rw [map_sub, DC.Hom.d_f, DC.Hom.d_f, dbh, db, (h.cb i).dh, sub_self]⟩
  obtain ⟨l, r, lr⟩ := h.lift i n z A B (by
    refine Subtype.ext ?_
    change ((D.cy i).h.f n).f z.val = ((D.fa i).h.f n).f A.val + ((D.fb i).h.f n).f B.val
    simp only [z, A, B, map_sub]
    rw [h.ay, h.by', (h.fa i).dh, (h.fb i).dh, match₁, add_comm, sub_add_sub_cancel])
  refine ⟨(l, r, k), ?_⟩
  change ((D.w i).hw.cycles 0).f n (((D.aw i).h.cycles 0).f n l) +
    ((D.w i).hw.cycles 0).f n (((D.bw i).h.cycles 0).f n r) + _ = _
  rw [← map_add, lr]
  refine Subtype.ext ?_
  change ((D.w i).hw.f n).f z.val + ((D.w i).sw.f n).f k.val =
    ((D.bw i).w.f n).f ((((D.yb i).w.f n).cycles 0 Y).val) -
    ((D.aw i).w.f n).f ((((D.xa i).w.f n).cycles 0 X).val)
  rw [← ea, ← eb]
  simp only [k, z, map_sub, (h.bw i).hw, (h.aw i).hw, (h.bw i).sw, (h.aw i).sw]
  abel

lemma goal_le (n : ℕ) : D.raw.goal n ≤ ((D.blade h.t_cart).stage n).K := by
  intro z hz
  obtain ⟨u, hu, eq⟩ := (D.raw.mem_goal n).mp hz
  choose v hv using fun i =>
    (h.v_cart i).step_surjective (h.surjH i n) (h.surjS i n) (u i)
  have edges (i) : ∃ f, (D.sum i).f n f =
      (D.evy i).f n (v (y i)) - (D.evx i).f n (v (x i)) := by
    obtain ⟨a, b, α, β, m⟩ := hu i
    rw [← hv, ← hv] at m
    exact h.at_edge _ _ _ m.homog (DC.pp_self ..) (DC.pp_self ..) (DC.pp_self ..) (DC.pp_self ..)
  choose f hf using edges
  refine ⟨v, ⟨f, funext hf⟩, ?_⟩
  funext i
  refine ((h.v_cart i).step_nat (h.t_cart i) (h.out i) (v i)).trans ?_
  rw [hv]; exact eq i

end Primed
end Mill
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
