module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MULBraid
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy

/-!
A criterion via plaids for Roll paths implementing movement.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter
open CX Fabric.Op

section

variable {T Λ : Type} [Ring Λ] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {F : Fabric Λ T} {D : Set T} {r s : T}

lemma fee_mul (g f : F.Op F D 0) (hg : 0 ≤ s) (hf : 0 ≤ r) :
    (g.pay hg).comp (f.pay hf) = (g*f).pay (add_nonneg hf hg) := by
  rw [pay_comp, comp_pay, pay_pay, mul_eq, pay_pay]

lemma fee_matrix {J L M : Type} [Fintype L]
    (g : Matrix J L (F.Op F D 0)) (f : Matrix L M (F.Op F D 0))
    (hg : 0 ≤ s) (hf : 0 ≤ r) :
    mcomp (mpay g hg) (mpay f hf) = mpay (g*f) (add_nonneg hf hg) := by
  apply Matrix.ext
  intro i j
  simp only [mcomp_apply, mpay_apply, Matrix.mul_apply, pay_sum, fee_mul]

lemma mid_one {J : Type} [DecidableEq J] :
    mid F D J = 1 := by
  apply Matrix.ext
  intro i j
  rw [mid_apply, Matrix.one_apply]
  rfl

end

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

structure Style (F : Fabric Λ (HD I K)) where
  plaid {D} (P : Patch F D) : Plaid (TimeGroup K) P.T (F.Op F P.L 0)

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

structure Worn (style : Style F) (S : Finset (Place ℚ))
    (X : TimeGroup K → Matrix J J ℝ) (M : Roll F J) where
  wear {D} (P : Patch F D) : (style.plaid P).Wearing X
  cost {x y E r} (e : Envoy S x y E r)
      {D} (h : F.Covers {seam x y E} D) :
    ∀ᶠ P in patches F D,
      mrestrict (M.moveAt x y E r h) P.down =
        mpay ((wear P).along x y) e.fee_nonneg

lemma Hall.check_matrix {J L : Type} (H : Hall F) {D} (bare : Bare (hRoad I K) D)
    {r} {f g : Matrix J L (F.Op F D r)}
    (h : ∀ᶠ P in patches F D, mrestrict f P.down = mrestrict g P.down) : f = g :=
  Matrix.ext fun i j => H.check bare <| h.mono fun _ eq => congrArg (· i j) eq

namespace Worn

variable {S : Finset (Place ℚ)} {style : Style F}
    {X : TimeGroup K → Matrix J J ℝ} {M : Roll F J} (w : Worn style S X M)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma here {x y E r} (e : Envoy S x y E r) :
    ∀ᶠ P in patches F {seam x y E},
      mrestrict (M.move x y E r) P.down =
        mpay ((w.wear P).along x y) e.fee_nonneg := by
  rw [← M.moveAt_refl x y E r (.refl _ _)]
  exact w.cost e _

include w

theorem glides (H : Hall F) : M.Glides (Envoy S) where
  smaller e g _ h p q := by
    apply H.check_matrix (.one g.ne g.nonneg g.short)
    filter_upwards [w.cost e h, w.here g] with P a b
    rw [mrestrict_mpay, mrestrict_mpay, a, b, mpay_mpay, mpay_mpay]
  flip e g h p := by
    apply H.check_matrix (.one e.ne e.nonneg e.short)
    filter_upwards [w.here e, w.cost g h, tile_eventually e.ne] with P a b t
    rw [mrestrict_mcomp _ _ _ P.down, b, a, fee_matrix, mrestrict_mpay, mrestrict_mid,
      (w.wear P).flip t, mid_one]

theorem triangle (H : Hall F) {x y z : ℕ} {D E G : HS I K} (xz : x ≠ z)
    (guard : F.Guard {seam y z E, seam x y D} (seam x z G)) :
    M.Triangle (Envoy S) x y z D E G where
  guard := guard
  eqn e d g h k l p q := by
    apply H.check_matrix ?_
    · filter_upwards [w.cost e h, w.cost d k, w.cost g l, tile_eventually d.ne]
        with P a b c t
      unfold mcompPay
      rw [mrestrict_mpay, mrestrict_mcomp _ _ _ P.down, mrestrict_mpay,
        a, b, c, fee_matrix, (w.wear P).triangle t, mpay_mpay, mpay_mpay]
    · rw [Set.pair_comm]
      exact .fork d.ne d.nonneg d.short e.ne e.nonneg e.short d.ne xz

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma entry {x y E r} (e : Envoy S x y E r) {D}
    (h : F.Covers {seam x y E} D) (i j : J) :
    ∀ᶠ P in patches F D, (M.moveAt x y E r h i j).restrict P.down =
      ((w.wear P).along x y i j).pay e.fee_nonneg :=
  (w.cost e h).mono fun _ eq => congrArg (· i j) eq

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma spot {x y E r} (e : Envoy S x y E r) (i j : J) :
    ∀ᶠ P in patches F {seam x y E}, (M.move x y E r i j).restrict P.down =
      ((w.wear P).along x y i j).pay e.fee_nonneg :=
  (w.here e).mono fun _ eq => congrArg (· i j) eq

theorem pass (H : Hall F) {Y} {N : Roll F L} (v : Worn style S Y N) :
    M.Pass N (Envoy S) := by
  intro x y z t E G r s e g ne h k i j l m
  apply H.check (.two e.ne e.nonneg e.short e.short.turn g.ne g.nonneg g.short ne)
  filter_upwards [w.entry e h i j, v.entry g k l m, tile_eventually e.ne,
    tile_eventually g.ne] with P a b t u
  rw [restrict_comp _ _ _ P.down, restrict_pay, restrict_comp _ _ _ P.down, a, b,
    fee_mul, fee_mul, ((v.wear P).commute (w.wear P) u t l m i j).eq, pay_pay]

theorem factors (H : Hall F)
    {Y} {T : Roll F MonoT} (t : Worn style S Y T)
    {Z} {V : Roll F J} (v : Worn style S Z V)
    (rel : ∀ g i j, Y (g⁻¹) ((),()) ((),()) * X g i j = Z g i j) :
    M.Factors T V (Envoy S) := by
  intro x y E r s fee u e g d h p q i j
  apply H.check (.one e.ne e.nonneg e.short)
  filter_upwards [w.spot e i j, t.entry g h ((),()) ((),()), v.spot d i j,
    tile_eventually e.ne] with P a b c xy
  unfold Roll.atom
  rw [restrict_pay, restrict_comp _ _ _ P.down, restrict_pay, a, b, c, fee_mul,
    (w.wear P).twist (t.wear P) (v.wear P) _ rel xy, pay_pay, pay_pay]

theorem braid (H : Hall F) {Y} {N : Roll F L} (v : Worn style S Y N)
    {C : Matrix J L ℝ} (rel : ∀ g, X g * C = C * Y g)
    {D : Matrix J L (F.Op F ∅ 0)}
    (see : ∀ {U} (P : Patch F U) {x y} (t : Tile P x y),
      ((style.plaid P).atPair t).Shows (fun _ => C) (mcut D (Set.empty_subset _))) :
    M.Braid N (Envoy S) D := by
  intro x y E r e
  apply H.check_matrix (.one e.ne e.nonneg e.short)
  filter_upwards [w.here e, v.here e, tile_eventually e.ne] with P a b xy
  unfold mcompPay mcut
  rw [mrestrict_mpay, mrestrict_mcomp _ _ _ P.down, mrestrict_mpay,
    mrestrict_mcomp _ _ _ P.down, a, b, mrestrict_mrestrict]
  rw [← mpay_refl (mrestrict D _), fee_matrix, fee_matrix,
    (w.wear P).braid (v.wear P) xy rel (see P xy), mpay_mpay, mpay_mpay]

end Worn

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
