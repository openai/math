module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Venue
public import OAI.NumberTheory.Langlands.BlochKato.Price.PathAPI

import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Holder
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Images
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict

/-!
# Lines realize routes
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {K : Type} [CommRing K] [Algebra O K]
variable {s : Set ℝ} {P : Pre O K s} {u : A.Frame}

namespace Line.Good
variable {L : Line (mirror u) P} (h : L.Good)

lemma gate_middle {i j k : s} (m : i < j) (n : j < k) (a b c x) :
    P.gate i k a c (P.act j b x) = P.act j b (P.gate i k a c x) :=
  LinearMap.congr_fun
    (((P.commute m.ne _ _).mul_left (P.commute n.ne' _ _)).eq) _

include h

lemma pay_tie {i j k : s} (m : i < j) (n : j < k) {p} (hp : A.Obj p) :
    P.act j (L.tie j p) (P.t (L.ticket i j p) (L.ticket j k p)) =
    P.gate i k ((P.S i).Rinv (L.leave i ((mirror u).send p)))
      ((P.S k).Linv (L.arrive k p)) (L.ticket i k p) := by
  have a := h.pair m
  have b := h.pair n
  have cap := (h.trio m n).cap hp
  have unit_eq : L.leave i ((mirror u).send (A.Rinv p)) =
      (P.S i).Rho (L.leave i ((mirror u).send p)) := a.leave.Rho _
  rw [unit_eq,b.arrive.L,← Pre.gate_apply] at cap
  have oi := a.leave.obj (x := (mirror u).send p) hp
  have ok := b.arrive.obj hp
  have e := (m.trans n).ne
  rw [← cap,P.gate_mul e,(P.S i).right.gf,(P.S k).left.gf,
    (P.S i).idem oi,(P.S k).idem ok,gate_middle m n,P.gate_t,
    Pre.gate_apply,a.lives p k (by simp [Subtype.coe_ne_coe.mpr e.symm,
      Subtype.coe_ne_coe.mpr n.ne']),
    a.put,Pre.gate_apply,b.get,A.idem hp,
    b.lives p i (by simp [Subtype.coe_ne_coe.mpr m.ne,Subtype.coe_ne_coe.mpr e])]

def route : Route (A.venue u) P where
  A _ e := right (h.pair e.choose_spec).arrive
  B _ e := left (h.pair e.choose_spec).leave
  linearA _ _ := right_linear _
  linearB _ _ := left_linear _
  pair e := (h.pair e).routePair e.ne
  cap i _ _ X := L.tie i (spot X)
  cap_fits _ m n X :=
    let c := h.trio m.choose_spec n.choose_spec
    ⟨c.left _,c.right (spot_obj X)⟩
  contract m n X := h.pay_tie m n (spot_obj X)

lemma extends_route {q : Charge P} {r : A.Rate} {b : ℝ} (paid : L.Paid q (weight r) b) :
    h.route.Extends q (r.rank u) b where
  dim m X := (paid m).exact (spot_obj X)
  long h0 h1 _ _ f :=
    (paid (show (⟨0,h0⟩ : s) < ⟨1,h1⟩ from Subtype.mk_lt_mk.mpr zero_lt_one)).whole rfl rfl (stamp f)

end Line.Good

-- Supply pricing data on a larger venue. We stabilize a category with
-- images; by equivalence we can still factor through objects of optimal
-- dimension. Take trims after stabilization.

lemma transfer {C : Venue O} {r : Rank C} (im : Entropy.HasImages r)
    {t : A.Rate} {F : TFun C (A.venue u)} (e : F.IsEquiv)
    (k : r.Keeps (t.rank u) F) : Nonempty (Table (weight t)) := by
  let q := t.rank u
  refine ⟨{
    factor a := ?_
    rate i j := weight (q.trim i j).rate
    obj := ?_
    full := ?_
    holder := ?_
  }⟩
  · obtain ⟨X,f,-,rfl,-⟩ := Corner.double u a a
    obtain ⟨Y,⟨i⟩⟩ := e.essSurj X
    obtain ⟨g,eg⟩ := e.full (i.hom ≫ₐ f ≫ₐ i.inv)
    obtain ⟨Z,p,u',m,-,-,d⟩ := im g
    refine ⟨spot (F Z), spot_obj _, ?_, stamp (F.map u' ≫ₐ i.hom),
      stamp (i.inv ≫ₐ F.map p), ?_⟩
    · change (t.rank u).dim (F Z) = (t.rank u).val f
      rw [k.dim,d,← k]
      apply Rank.same _ i i
      simp [eg]
    · rw [spot_stamp, ← stamp_seq, Mor.seq_assoc, ← Mor.seq_assoc (F.map p),
        ← AF.map_seq, m, eg]
      simp
  · intro a ha i j
    let X : A.venue u := ⟨a,ha⟩
    have eq : (q.trim i j).dim = q.dim := by
      rw [Rank.trim]
      split
      · rename_i h; exact h.choose_spec.dim
      · rfl
    exact ((q.trim i j).pool_eq (aid X)).trans (congrFun eq X)
  · intro a
    obtain ⟨X,f,-,rfl,-⟩ := Corner.double u a a
    rw [Trim.whole]
    exact q.pool_eq f
  · intro i j hi hj hj' a b
    obtain ⟨X,f,g,rfl,rfl⟩ := Corner.double u a b
    rw [← stamp_seq]
    change (q.trim 0 j).pool _ ^ j ≤ (q.trim 0 i).pool _ ^ i * (q.trim i j).pool _ ^ (j-i)
    rw [Rank.pool_eq,Rank.pool_eq,Rank.pool_eq]
    exact Trim.split_prefix q f g hi hj hj'

private theorem upgrade [Stabilization] (C : Venue O) (r : Rank C) :
    ∃ (B : Site O) (v : B.Frame) (t : B.Rate) (F : TFun C (B.venue v)),
      VLinear F ∧ Nonempty (Table (weight t)) ∧ r.Keeps (t.rank v) F := by
  obtain ⟨D,q,F,k,-,im,l,-⟩ := Entropy.venue_scalar_images C r
  obtain ⟨B,v,t,G,l',e,k'⟩ := Stabilization.ranked D q
  exact ⟨B,v,t,F.seq G,l.seq l',transfer im e k', fun _ _ f => (k' _).trans (k f)⟩

public theorem paths [Stabilization] (api : KioskAPI) [InflateAPI] [UltraAPI] : PathAPI where
  finite C r _ hs zero one fin := by
    obtain ⟨B,v,t,F,l,⟨table⟩,e⟩ := upgrade C r
    obtain ⟨P,q,L,h,paid⟩ := finite_line api (deck v) (mirror v) _ (sound t) table
      ⟨zero,one,fun {_} x => hs x⟩ fin
    exact ⟨_,_,_,(h.extends_route paid).before F l e⟩
  ground C r _ hb pay _ hs zero one := by
    obtain ⟨B,v,t,F,l,⟨table⟩,e⟩ := upgrade C r
    have scal := fun a => (congrArg (fun x : NNReal => (x : ℝ))
      (e.scalar l a)).trans (pay a)
    obtain ⟨W,L,h,paid⟩ := Drift.send api v t table hb scal ⟨zero,one,fun {_} x => hs x⟩
    exact ⟨W,_,(h.extends_route paid).before F l e⟩
