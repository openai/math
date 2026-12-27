module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.FiniteImpl.FiniteImpl

/-!
# Integral duality implementation
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

namespace IntegralImpl
open Function _root_.CategoryTheory CategoryTheory Filter

variable {p : Nat.Primes}

private def tl (A : ModuleCat.{0} ℤ_[p]) := alog p (Submodule.torsion ℤ_[p] A)

/-- Record a cohomological degree along an integral tower, including
next-degree contribution to asymptotic lengths. -/
private structure Row (p : Nat.Primes) where
  A : ModuleCat.{0} ℤ_[p]
  B : ℕ → ModuleCat.{0} ℤ_[p]
  r : ∀ n, A →ₗ[ℤ_[p]] B n
  t : ∀ n, B (n+1) →ₗ[ℤ_[p]] B n
  finite : ∀ n, Finite (B n)
  fg : Module.Finite ℤ_[p] A
  red : ∀ n, Exact (fun x => (p : ℤ_[p])^n • x) (r n)
  limit : IsTowerLimit (fun n => t n) (fun n => r n)
  more : ModuleCat.{0} ℤ_[p]
  growth : ∀ᶠ n in atTop, alog p (B n) = n * Module.finrank ℤ_[p] A + tl A + tl more

attribute [local instance] Row.finite

private lemma tl_congr {A B : ModuleCat.{0} ℤ_[p]} (e : A ≃ₗ[ℤ_[p]] B) :
    tl A = tl B := by
  refine alog_congr p (e.toEquiv.subtypeEquiv fun x => ?_)
  rw [Submodule.mem_torsion_iff, Submodule.mem_torsion_iff]
  refine exists_congr fun a => ?_
  change (a : ℤ_[p]) • x = 0 ↔ (a : ℤ_[p]) • e x = 0
  rw [← map_smul, EmbeddingLike.map_eq_zero_iff]

private lemma tl_zero (A : ModuleCat.{0} ℤ_[p]) [Module.IsTorsionFree ℤ_[p] A] :
    tl A = 0 := by
  rw [tl, Submodule.isTorsionFree_iff_torsion_eq_bot.mp (by infer_instance)]
  exact alog_unique ..

private lemma growth_unique {a b c d : ℕ} (h : ∀ᶠ n in atTop, n*a+b = n*c+d) :
    a = c ∧ b = d := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  have h₁ := hn n le_rfl
  have h₂ := hn _ n.le_succ
  rw [Nat.succ_mul, Nat.succ_mul] at h₂
  have e : a = c := by omega
  rw [e] at h₁
  exact ⟨e, Nat.add_left_cancel h₁⟩

namespace Row

private lemma rank_one (D : Row p) (c : ∀ n, CyclicOf (p.val ^ n) (D.B n)) :
    Nonempty (D.A ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  have := D.fg
  have h : Module.finrank ℤ_[p] D.A = 1 ∧ tl D.A + tl D.more = 0 := by
    apply growth_unique
    filter_upwards [D.growth] with n hn
    rw [← add_assoc, ← hn, mul_one, add_zero]
    exact alog_of_card p (c n).card
  have sub := (FGP.alog_zero_iff p _).mp (show tl D.A = 0 by omega)
  have : Module.IsTorsionFree ℤ_[p] D.A :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mpr (eq_bot_iff.mpr fun x hx =>
      show x = 0 from (congrArg Subtype.val (sub.allEq ⟨x, hx⟩ 0)))
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by simpa using h.1)⟩

private lemma cmp (X Y : Row p) (h : ∀ n, Nat.card (X.B n) = Nat.card (Y.B n)) :
    Module.finrank ℤ_[p] X.A = Module.finrank ℤ_[p] Y.A ∧
    tl X.A + tl X.more = tl Y.A + tl Y.more := by
  apply growth_unique
  filter_upwards [X.growth, Y.growth] with n x y
  rw [← add_assoc, ← add_assoc, ← x, ← y, alog, alog, h]

private lemma surj (X Y D : Row p)
    (P : X.A →ₗ[ℤ_[p]] Y.A →ₗ[ℤ_[p]] D.A)
    (Q : ∀ n, X.B n →ₗ[ℤ_[p]] Y.B n →ₗ[ℤ_[p]] D.B n)
    (c : ∀ n, CyclicOf (p.val ^ n) (D.B n))
    (nd : ∀ n, (Q n).Nondegenerate)
    (red : ∀ n x y, Q n (X.r n x) (Y.r n y) = D.r n (P x y))
    (step : ∀ n x y, Q n (X.t n x) (Y.t n y) = D.t n (Q (n+1) x y)) :
    Surjective P := by
  intro f
  let S n := {x : X.B n // ∀ y, Q n x (Y.r n y) = D.r n (f y)}
  have nonempty (n) : Nonempty (S n) := by
    obtain ⟨g, hg⟩ := (c n).factor ((c n).killed_right (nd n))
      (Y.r n).toAddMonoidHom ((D.r n).comp f).toAddMonoidHom (by
        intro y hy
        obtain ⟨y, rfl⟩ := (Y.red n y).mp hy
        change D.r n (f (_ • y)) = 0
        rw [map_smul]; exact (D.red n _).mpr ⟨_, rfl⟩)
    obtain ⟨x, hx⟩ := (c n).exists_left (nd n) g
    exact ⟨x, fun y => (hx _).trans (DFunLike.congr_fun hg y)⟩
  obtain ⟨z, hz⟩ := exists_thread_finite (X := S) fun n x => ⟨X.t n x.1, fun y => by
    rw [← Y.limit.comm n y, step, x.2, D.limit.comm]⟩
  obtain ⟨x, hx⟩ := X.limit.exists_lift (fun n => (z n).1) (fun n => congrArg Subtype.val (hz n))
  exact ⟨x, LinearMap.ext fun y => D.limit.ext fun n => by rw [← red, hx, (z n).2]⟩

private lemma connect (U X Y Z D : Row p)
    (P : X.A →ₗ[ℤ_[p]] Y.A →ₗ[ℤ_[p]] D.A)
    (Q : ∀ n, X.B n →ₗ[ℤ_[p]] Y.B n →ₗ[ℤ_[p]] D.B n)
    (c : ∀ n, CyclicOf (p.val ^ n) (D.B n))
    (nd : ∀ n, (Q n).Nondegenerate)
    (red : ∀ n x y, Q n (X.r n x) (Y.r n y) = D.r n (P x y))
    (step : ∀ n x y, Q n (X.t n x) (Y.t n y) = D.t n (Q (n+1) x y))
    (card : ∀ n, Nat.card (Z.B n) = Nat.card (U.B n))
    (h₁ : tl U.A = 0) (h₂ : tl U.more = tl X.A)
    (h₃ : tl Y.more = tl Z.A) (h₄ : tl Z.more = 0) :
    Link p U.A X.A X.more Y.A Z.A P := by
  obtain ⟨r, t⟩ := Z.cmp U card
  rw [h₄, add_zero, h₁, zero_add, h₂] at t
  obtain ⟨s, a⟩ := X.cmp Y (fun n => (c n).card_pair (nd n))
  rw [h₃, t, add_comm (tl Y.A), add_right_inj] at a
  exact ⟨surj X Y D P Q c nd red step, surj Y X D P.flip (fun n => (Q n).flip)
    c (fun n => ⟨(nd n).2, (nd n).1⟩) (fun n x y => red n y x) (fun n x y => step n y x),
    s.symm, r, a.symm, t⟩

private lemma bijective (X Y : Row p) (i : X.A → Y.A) (j : ∀ n, X.B n → Y.B n)
    (r : ∀ n x, j n (X.r n x) = Y.r n (i x))
    (t : ∀ n x, j n (X.t n x) = Y.t n (j (n+1) x))
    (hj : ∀ n, Bijective (j n)) : Bijective i := by
  refine ⟨fun _ _ e => X.limit.ext fun n => (hj n).1 (by rw [r, r, e]), fun y => ?_⟩
  choose x hx using fun n => (hj n).2 (Y.r n y)
  obtain ⟨a, ha⟩ := X.limit.exists_lift x fun n => (hj n).1 (by rw [t, hx, hx, Y.limit.comm])
  exact ⟨a, Y.limit.ext fun n => by rw [← r, ha, hx]⟩

open _root_.HomologicalComplex HomologicalComplex

private def tower {A : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
    {X : ℕ → CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
    {t : ∀ n, X (n+1) ⟶ X n} {f : ∀ n, A ⟶ X n}
    (h : IsReductionTower t f) (fin : ∀ n i, Finite ((X n).homology i)) (i : ℤ) :
    Row p where
  A := A.homology i
  B n := (X n).homology i
  r n := (homologyMap (f n) i).hom
  t n := (homologyMap (t n) i).hom
  finite n := fin n i
  fg := h.finite i
  red n := (h.reduction n).exact₂ i
  limit := h.homology i
  more := A.homology (i+1)
  growth := by
    have := h.finite i
    have := h.finite (i+1)
    filter_upwards [FGP.eventually_tors p (A.homology i),
      FGP.eventually_tors p (A.homology (i+1))] with n a b
    rw [(h.reduction n).alog i, a, b]
    rfl

private def change (X : Row p) (A : ModuleCat.{0} ℤ_[p]) (B : ℕ → ModuleCat.{0} ℤ_[p])
    (r : ∀ n, A →ₗ[ℤ_[p]] B n) (t : ∀ n, B (n+1) →ₗ[ℤ_[p]] B n)
    (e : X.A ≃ₗ[ℤ_[p]] A) (d : ∀ n, X.B n ≃ₗ[ℤ_[p]] B n)
    (hr : ∀ n x, d n (X.r n x) = r n (e x))
    (ht : ∀ n x, d n (X.t n x) = t n (d (n+1) x)) : Row p where
  A := A
  B := B
  r := r
  t := t
  finite n := Finite.of_equiv _ (d n).toEquiv
  fg := have := X.fg; Module.Finite.equiv e
  more := X.more
  growth := by
    filter_upwards [X.growth] with n h
    rw [← alog_congr p (d n).toEquiv, h, e.finrank_eq, tl_congr e]
  limit := X.limit.of_equiv e.symm.toEquiv (fun n => (d n).symm.toEquiv)
    (by simpa using fun n x => (d n).symm_apply_eq.mpr (hr n (e.symm x)).symm)
    (by simpa using fun n x => (d n).symm_apply_eq.mpr (ht n ((d (n+1)).symm x)).symm)
  red := by
    intro n x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← hr, EmbeddingLike.map_eq_zero_iff, X.red n x]
    simp only [Set.mem_range]
    rw [e.surjective.exists]
    simp only [← map_smul, e.injective.eq_iff]

end Row

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : CRep ℤ_[p] G)
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

private def one (fin : ∀ n i, Finite ((M.modPow n).H i)) : Row p :=
  (Row.tower M.cochains_tower fin 1).change
    (.of _ M.H1) (fun n => .of _ (M.modPow n).H1)
    (fun n => (M.toModPow n).H1)
    (fun n => (M.modPowDesc (Nat.le_succ n)).H1)
    M.h1Equiv (fun n => (M.modPow n).h1Equiv)
    (fun _ => h1Equiv_natural _) (fun _ => h1Equiv_natural _)

omit [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] in
private lemma tf : tl (M.H 0) = 0 :=
  have : Module.IsTorsionFree ℤ_[p] (M.H 0) :=
    Injective.moduleIsTorsionFree _ M.h0Equiv.injective M.h0Equiv.map_smul
  tl_zero _

end

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  {M N T : CRep ℤ_[p] (GalAbs F)}
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
  [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N] [Module.IsTorsionFree ℤ_[p] N]
  [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]

variable (M) in
private def nr := Row.tower M.cochains_tower M.finite_H_modPow_nonarch

lemma two (h : T.IsCyclP) : Nonempty ((T.H 2) ≃ₗ[ℤ_[p]] ℤ_[p]) :=
  (nr T 2).rank_one fun n => (h.modPow n).cyclic_H_two

lemma localPT (P : Pair M N T) (h : T.IsCyclP) (e : Bijective P.map) :
    Link p (M.H 0) M.H1 (M.H 2) N.H1 (N.H 2) P.cup :=
  have := N.subsingleton_H_nonarch (2+1) (by decide)
  have nd := P.nondegenerate_modPow h.rank e
  Row.connect (nr M 0) (one M M.finite_H_modPow_nonarch)
    (one N N.finite_H_modPow_nonarch) (nr N 2) (nr T 2)
    P.cup (fun n => (P.modPow n).cup)
    (fun n => (h.modPow n).cyclic_H_two)
    (fun n => (P.modPow n).nondegenerate_cup (h.modPow n) (nd n))
    P.cup_modPow
    (fun n => (P.modPow _).cup_map _ _ _ _ (P.modPow_desc (Nat.le_succ n)))
    (fun n => (P.modPow n).card_two (h.modPow n) (nd n))
    (tf M) (tl_congr M.h1Equiv) rfl (tl_zero (N.H (2+1)))

private lemma detect (h : T.IsCyclP) (x : T.H 2)
    (hx : ∀ n, (T.toModPow n).H 2 ((2 : ℕ) • x) = 0) : x = 0 := by
  obtain ⟨e⟩ := two h
  apply e.injective
  apply (nsmul_right_injective (M := ℤ_[p]) (show (2 : ℕ) ≠ 0 by decide))
  dsimp only
  rw [← map_nsmul, ← map_nsmul, smul_zero]
  apply congrArg e
  have := T.finite_H_modPow_nonarch
  apply (T.cochains_tower.homology 2).ext
  intro n
  rw [map_zero]
  exact hx n

end Local

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

lemma one_place {T : CRep ℤ_[p] (GalAbs K)}
    [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    (h : T.IsCyclP) (r : Ref K) (v : FPlace K) (x : T.H 2)
    (h0 : ∀ w : FPlace K, w ≠ v → T.restH (r.loc (.finite w)) 2 x = 0) :
    T.restH (r.loc (.finite v)) 2 x = 0 := by
  let U : CRep ℤ_[p] (GalAbs v.Completion) := T.res (r.loc (.finite v))
  have c : U.IsCyclP := h.restLoc r (.finite v)
  apply detect c
  intro n
  let y := (T.toModPow n).H 2 ((2 : ℕ) • x)
  have eq (w : Place K) :
      ((T.toModPow n).res (r.loc w)).H 2 (T.restH (r.loc w) 2 ((2 : ℕ) • x)) =
        (T.modPow n).restH (r.loc w) 2 y := by
    rw [← ConcreteCategory.comp_apply, restH_naturality, ConcreteCategory.comp_apply]
  rw [← map_nsmul]
  refine (eq _).trans ((h.modPow n).one_place r (.finite v) y ?_)
  intro w hw
  rw [← eq, map_nsmul, map_nsmul]
  cases w with
  | finite w => rw [h0 w (fun h => hw (congrArg _ h)), map_zero, smul_zero]
  | infinite w => exact FiniteImpl.arch (v := w) ((h.modPow n).restLoc r (.infinite w)) _

variable {M N T : CRep ℤ_[p] (GalS K S)}
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
  [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N] [Module.IsTorsionFree ℤ_[p] N]
  [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]

variable (M) in
private def compactRow (hp : p ∈ S) (r : Ref K) :=
  Row.tower (M.compact_tower r) (M.isCompactTower r hp).finiteLevel

lemma three (h : T.absGal.IsCyclP) (hp : p ∈ S) (r : Ref K) :
    Nonempty ((T.Hc r 3) ≃ₗ[ℤ_[p]] ℤ_[p]) :=
  (compactRow T hp r 3).rank_one fun n =>
    (h.modPowS n).cyclic_Hc_three ((SupportedOn.prime hp).pow n) r

lemma bijective_toCompactAt (h : T.absGal.IsCyclP) (hp : p ∈ S)
    (r : Ref K) (v : FPlace K) (hv : v.p ∈ S) :
    Bijective (T.toCompactAt r (SPlace.finite v hv) 2) :=
  let w := SPlace.finite v hv
  Row.bijective (nr (F := v.Completion) (T.loc r w) 2)
    (compactRow T hp r (2+1)) _
    (fun n => (T.modPow n).toCompactAt r w 2)
    (fun n x => ConcreteCategory.congr_hom
      (toCompactAt_naturality r (T.toModPow n) w 2) x)
    (fun n x => ConcreteCategory.congr_hom
      (toCompactAt_naturality r (T.modPowDesc (Nat.le_succ n)) w 2) x)
    (fun n => (h.modPowS n).bijective_toCompactAt ((SupportedOn.prime hp).pow n) r v hv)

lemma globalPT (P : Pair M N T) (h : T.absGal.IsCyclP) (hp : p ∈ S)
    (e : Bijective P.map) (r : Ref K) :
    Link p (M.H 0) M.H1 (M.H 2) (N.Hc r 2) (N.Hc r 3) (P.cupC r) :=
  have := N.Hc_support r hp (3+1) (by decide)
  have nd := P.nondegenerate_modPow h.rank e
  have sup := (SupportedOn.prime hp).pow
  Row.connect (Row.tower M.cochains_tower (M.finite_H_modPow_global hp) 0)
    (one M (M.finite_H_modPow_global hp))
    (compactRow N hp r 2) (compactRow N hp r 3) (compactRow T hp r 3)
    (P.cupC r) (fun n => (P.modPow n).cupC r)
    (fun n => (h.modPowS n).cyclic_Hc_three (sup n) r)
    (fun n => (P.modPow n).nondegenerate_cupC (h.modPowS n) (sup n) (nd n) r)
    (P.cupC_modPow r)
    (fun n => (P.modPow _).cupC_map r _ _ _ _ (P.modPow_desc (Nat.le_succ n)))
    (fun n => (P.modPow n).card_three (h.modPowS n) (sup n) (nd n) r)
    (tf M) (tl_congr M.h1Equiv) rfl (tl_zero (N.Hc r (3+1)))

end IntegralImpl

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
