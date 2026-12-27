module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Period


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global.Factor

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {m i j k : ℤ}

local notation "row" => S.term b
local notation "δ[" F "](" i "," j ")" => ap (S.d b F i j)
local notation "up[" f "]" => ap (amap _ f)

namespace Period
variable (P : Period σ C b)

abbrev Table (S : Series σ) := ∀ i, El (S.term b P.Z i)

/-- Differential in positive coefficient rows: incoming to column j from total k. -/
def fill (k) (z : P.Table S) (i j) :=
  δ[P.A](i,j) (z i) + alt k (up[P.q] (z j))

/-- Closed in the positive rows. -/
def Stair (k : ℤ) (z : P.Table S) : Prop :=
  ∀ i j : ℤ, i+1=j → j ≤ k → P.fill k z i j = 0

lemma q_edge (x : El (row P.Z i)) :
    up[P.ι] (up[P.edge] x) = up[P.q] x := by rw [← compose,edge_ι]

lemma q_cycle (x : El (row (P.cyc : C) i)) : up[P.q] (up[P.ι] x) = 0 :=
  pr_ext fun _ => by
    rw [pr_amap,pr_amap,map_zero]
    exact (mem_kernelSubobject ..).mp (arrow_mem P.cyc _)

variable {P} {z : P.Table S}

/-- Leading residue is a cycle. -/
lemma Stair.residue (h : P.Stair k z) (hi : i+1=j) (hj : j≤k) (w : P.Table S)
    (hw : z i = P.fill (k-1) w (i-1) i) :
    up[P.q] (z j) = δ[P.A](i,j) (up[P.q] (w i)) := by
  have e := h i j hi hj
  unfold fill at *
  rw [hw,map_add,square P.valid,zero_add,map_alt,alt_step (show k-1+1=k by omega),
    ← sub_eq_add_neg,sub_eq_zero] at e
  rw [← alt_alt (k-1) (up[P.q] (z j)),← e,alt_alt]

section
variable [Uncountable I] [S.Bond C]

lemma Stair.climb (h : P.Stair k z) (ex : S.Exact t.e P.co) (m : ℤ) :
    m < k → ∃ w : P.Table S, ∀ i j : ℤ, i+1=j → j ≤ m → z j = P.fill (k-1) w i j := by
  refine Series.up_induction (S.lo b) ?_ ?_ m
  · intro i hi _
    refine ⟨0,fun l j _ hj => ?_⟩
    rw [low (hj.trans_lt hi) (z j),low (hj.trans_lt hi) (P.fill ..)]
  intro i ih hi
  obtain ⟨w,hw⟩ := ih (by omega)
  let r := z (i+1) - δ[P.A](i,i+1) (w i)
  have cyc : up[P.q] r = 0 := by
    rw [map_sub,natural P.eqv,sub_eq_zero]
    exact h.residue rfl hi.le w (hw _ _ (by omega) le_rfl)
  obtain ⟨y,hy⟩ := turn (x := r) P.ι fun _ =>
    mem_iff.mp ((mem_kernelSubobject ..).mpr (by rw [← pr_amap,cyc,map_zero]))
  obtain ⟨u,v,e⟩ := ex.split P.eqvEdge P.validCyc (show i+1=_ from rfl) rfl
    (-alt k (z (i+1+1))) y (by
      apply injective_ap (amap _ P.ι)
      rw [natural P.inv.arrow,hy,map_sub,square P.valid,sub_zero,
        q_edge,map_neg,map_alt,← add_eq_zero_iff_eq_neg]
      exact h _ _ rfl (by omega))
  have f := congrArg (up[P.ι]) e
  rw [q_edge,map_sub,natural P.inv.arrow,hy] at f
  let w₀ := Function.update w i (w i + up[P.ι] u)
  refine ⟨Function.update w₀ (i+1) (alt (k-1) v), fun l j hl hj => ?_⟩
  rw [fill,Function.update_of_ne (show l ≠ i+1 by omega)]
  rcases hj.eq_or_lt with rfl | lt
  · rw [Function.update_self,show l=i by omega]
    unfold w₀
    rw [Function.update_self,map_add,map_alt,alt_alt,← f]
    dsimp only [r]
    abel
  rw [Function.update_of_ne lt.ne]
  unfold w₀
  rw [Function.update_of_ne (show l≠i by omega),hw l j hl (by omega),fill]
  by_cases eq : j = i
  · rw [eq,Function.update_self,map_add,q_cycle,add_zero]
  · rw [Function.update_of_ne eq]

end

namespace Push

variable {e : P.Z ⟶ X} {N : P.Change S t A e}
variable (U : Push N)

def u : X ⟶ U.Y := N.i ≫ U.k
lemma eu : A.Eqv U.F b.s U.u := N.left.comp U.ek

lemma u_mono : Mono U.u :=
  have := U.mono
  have := N.mono
  inferInstanceAs (Mono (N.i ≫ U.k))

lemma Dk (y : El (row N.Core i)) : up[U.d] (up[U.k] y) = 0 :=
  pr_ext fun _ => by rw [pr_amap,pr_amap,map_zero,U.exact]; exact ⟨_,rfl⟩

lemma Du (y : El (row X i)) : up[U.d] (up[U.u] y) = 0 := by rw [u,compose,Dk]

lemma Dj (z : El (row P.Z i)) : up[U.d] (up[U.j] z) = up[P.q] z :=
  pr_ext fun _ => by rw [pr_amap,pr_amap,pr_amap,U.dj]

lemma Jq (z : El (row P.Z i)) : up[U.j] (up[P.q] z) = up[U.u] (up[e] z) :=
  pr_ext fun _ => by
    rw [pr_amap,pr_amap,pr_amap,pr_amap,← ap_edge,U.compat,
      u,ap_comp,sub_eq_zero.mp (N.kill _)]

/-- `y` in matrix degree k; `z i` in degree i<k; `z k` an auxiliary slot
(any lift of `d y` through `q`; possible since the latter has the
same range by `Push.range`). -/
def Roof (z : P.Table S) (y : El (row U.Y k)) : Prop :=
  up[U.d] y = up[P.q] (z k)

variable {y : El (S.term b U.Y k)}

/-- If differential is zero on positive rows, last outgoing
component lands in cycles. -/
lemma closed (hy : U.Roof z y) (h : P.Stair k z) (m : ℤ) :
    up[U.d] (δ[U.F](k,m) y) = 0 := by
  have q := eq_neg_of_add_eq_zero_right (h (k-1) k (by omega) le_rfl)
  rw [natural U.ed,hy,← alt_alt k (up[P.q] (z k)),q,map_alt,map_neg,
    square P.valid,neg_zero,map_zero]

variable [Uncountable I] [S.Bond C]

/-- If total differential lands in old coefficients, we may move
the element into old coefficients modulo total boundaries. I.e.
the quotient total complex (by the old coefficients) is acyclic. -/
lemma quasi (ex : S.Exact t.e P.co) (hy : U.Roof z y) (h : P.Stair k z)
    (hm : k+1=m) (x : El (row X m)) (hx : δ[U.F](k,m) y = up[U.u] x) :
    ∃ w v s, U.Roof (k := k-1) w v ∧
      y - δ[U.F](k-1,k) v = up[U.u] s ∧
      ∀ i j : ℤ, i+1=j → j ≤ k-1 → z j = P.fill (k-1) w i j := by
  obtain ⟨w,hw⟩ := h.climb ex (k-1) (by omega)
  let r := y - δ[U.F](k-1,k) (up[U.j] (w (k-1)))
  have cyc : up[U.d] r = 0 := by
    rw [map_sub,hy,natural U.ed,Dj,sub_eq_zero]
    exact h.residue (by omega) le_rfl w (hw _ _ (by omega) le_rfl)
  obtain ⟨c,hc⟩ := turn (x := r) U.k (fun _ =>
    (U.exact _).mp (by rw [← pr_amap,cyc,map_zero]))
  have := U.mono
  obtain ⟨a,s,e⟩ := N.ex.split N.left N.valid (show k-1+1=k by omega) hm x c (by
    apply injective_ap (amap _ U.k)
    rw [natural U.ek,hc,map_sub,hx,square U.valid,sub_zero,u,compose])
  refine ⟨w,up[U.j] (w (k-1)) + up[U.k] a,s,?_,?_,hw⟩
  · rw [Roof,map_add,Dj,Dk,add_zero]
  · rw [map_add,← sub_sub,u,compose,← e,map_sub,natural U.ek,hc]

lemma reflect (ex : S.Exact t.e P.co) (hy : U.Roof z y) (h : P.Stair k z)
    (hm : k+1=m) (x : El (row X m)) (hx : δ[U.F](k,m) y = up[U.u] x) :
    ∃ s, δ[A](k,m) s = x := by
  obtain ⟨_,_,s,_,e,_⟩ := U.quasi ex hy h hm x hx
  have := U.u_mono
  exact ⟨s,injective_ap (amap _ U.u) (by
    rw [natural U.eu,← e,map_sub,hx,square U.valid,sub_zero])⟩

end Push

end Period

end BSD.P3.Global.Factor

end OAI.NumberTheory.BirchSwinnertonDyer
