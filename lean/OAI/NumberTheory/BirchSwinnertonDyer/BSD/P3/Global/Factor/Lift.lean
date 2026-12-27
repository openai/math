module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Quasi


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
variable {P : Period σ C b} {e : P.Z ⟶ X}
variable {N : P.Change S t A e} (U : Push N)
variable {r s : ℤ} {D D' : C}

/-- Data of the evaluated factorization, at one source term D. -/
structure Piece (S : Series σ) (P : Period σ C b) (X : C) (r : ℤ) (D : C) where
  T : D ⟶ S.term b X r
  z (i : ℤ) : D ⟶ S.term b P.Z i
  h (i : ℤ) : D ⟶ S.term b X i

def Piece.tab (L : Piece S P X r D) (x : El D) : P.Table S :=
  fun i => ap (L.z i) x

/-- Incidence along the differential, i.e. when r+1=s and dx=y. -/
structure Step (A : Act σ X) (e : P.Z ⟶ X) (m : ℤ)
    (L : Piece S P X r D) (x : El D) (L' : Piece S P X s D') (y : El D') : Prop where
  chain : ap L'.T y = ap (S.d b A r s) (ap L.T x)
  coev (i j : ℤ) : i+1=j → j<m → P.fill r (L.tab x) i j = L'.tab y j
  lift (k : ℤ) : k+1=r → r<m →
    ap L.T x = up[e] (L.tab x r) + (ap (S.d b A k r) (ap (L.h k) x) + ap (L'.h r) y)

/-! ## The lifted homotopy

In matrix degree k=r-1, H. In degrees i<k (positive coefficient degrees),
body. -/

namespace Piece
variable (L : Piece S P X r D)

def body (x : El D) : P.Table S := fun i => alt i (L.tab x i)

def H (k : ℤ) : D ⟶ row U.Y k :=
  alt k (L.z k ≫ amap _ U.j) + (L.h k ≫ amap _ U.u)

lemma roof (k : ℤ) (x) : U.Roof (L.body x) (ap (L.H U k) x) := by
  rw [H,ap_add,ap_comp,ap_alt,ap_comp,Push.Roof,map_add,U.Du,
    add_zero,map_alt,U.Dj,body,map_alt]
  rfl

end Piece

variable {L : Piece S P X r D} {x : El D} {L' : Piece S P X s D'} {y : El D'}

lemma Step.positive (g : Step A e m L x L' y) (hk : k+1=r)
    (hi : i+1=j) (hj : j<m) :
    P.fill k (L.body x) i j + L'.body y j = 0 := by
  unfold Piece.body
  rw [← g.coev i j hi hj,fill,fill,map_alt,map_alt,map_add,alt_step hk]
  rw [map_neg,map_alt,alt_step hi (δ[P.A](i,j) _)]
  abel

lemma Step.bottom (g : Step A e m L x L' y) (hk : k+1=r) (hr : r<m) :
    up[U.u] (ap L.T x) =
      δ[U.F](k,r) (ap (L.H U k) x) + ap (L'.H U r) y := by
  simp only [Piece.H,ap_add,ap_alt,ap_comp]
  change _ = _ + (alt r (up[U.j] (L'.tab y r)) + _)
  rw [g.lift k hk hr,← g.coev _ _ hk hr,fill]
  simp only [map_add,map_alt,alt_alt,U.Jq,natural U.eu,natural U.ej]
  rw [alt_step hk]
  unfold Piece.tab
  abel

lemma through_mono (f : X ⟶ Y) [Mono f] (g : D ⟶ Y)
    (h : ∀ x, ∃ w, ap f w = ap g x) : ∃ p, p ≫ f = g := by
  refine ⟨_, Abelian.monoLift_comp _ _ (ap_ext fun x => ?_)⟩
  obtain ⟨w,hw⟩ := h x
  rw [ap_comp,← hw,← ap_comp,cokernel.condition,ap_zero,ap_zero]

variable [Uncountable I] [S.Bond C]

include U in
lemma last (ex : S.Exact t.e P.co) (hk : k+1=m)
    (K : Piece S P X k D) (M : Piece S P X m D')
    {V L : C} (next : Piece S P X (m+1) V)
    (ρ : D' ⟶ L) [Epi ρ] (fin : t.e.Finite L)
    (step : ∀ x, ap ρ x = 0 → ∃ w, Step A e m K w M x)
    (endcap : ∀ x, Step A e m M x next 0)
    (x) : ∃ s, δ[A](k,m) s = ap M.T x := by
  let f : D' ⟶ row U.Y m :=
    (M.T ≫ amap _ U.u) - (M.H U k ≫ S.d b U.F k m)
  have stair w : P.Stair k (M.body w) := by
    intro i j hi hj
    simpa [Piece.body,Piece.tab] using (endcap w).positive hk hi (by omega)
  have into w : up[U.d] (ap f w) = 0 := by
    rw [ap_sub,ap_comp,ap_comp,map_sub,U.Du,
      U.closed (M.roof U k w) (stair w),sub_zero]
  have zero : f = 0 := by
    have := U.mono
    obtain ⟨p,eq⟩ := through_mono (amap _ U.k) f (fun w => turn _ (fun _ =>
      (U.exact _).mp (by rw [← pr_amap,into,map_zero])))
    rw [← eq,N.solid.power.kill fin ρ p ?_,zero_comp]
    intro y hy
    obtain ⟨w,g⟩ := step y hy
    apply injective_ap (amap _ U.k)
    rw [map_zero,← ap_comp,eq,ap_sub,ap_comp,ap_comp,g.chain,natural U.eu,
      g.bottom U (show k-1+1=k by omega) (by omega),
      map_add,square U.valid,zero_add,sub_self]
  refine U.reflect ex (M.roof U k x) (stair x) hk _ ?_
  have z := ap_congr zero x
  rw [ap_sub,ap_comp,ap_comp,ap_zero,sub_eq_zero] at z
  exact z.symm

end Period

end BSD.P3.Global.Factor

end OAI.NumberTheory.BirchSwinnertonDyer
