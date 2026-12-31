module

public import OAI.NumberTheory.Langlands.Duality.RationalLocal
public import OAI.NumberTheory.Langlands.Duality.GW
public import OAI.GroupTheory.Langlands.Global

/-!
# Rational global duality

Restricted Galois group and finite S. Arithmetic conditions on S recorded
separately: existence of a `GlobalTheory`, and sum of signed absolute
degrees zero (all p-adic and archimedean places included suffices).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands Langlands

open Function Module

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {N : OpenNormalSubgroup (AbsGal F)} {S : Finset (Place F)}
variable (t : GC.GlobalTheory p N S)

variable {χ : GS S → ℚ_[p]} {X Y : FRep ℚ_[p] (GS S)}
variable {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I}

def Split (N : OpenNormalSubgroup (AbsGal F)) (L : Lat X I) : Prop :=
  ∀ n, GC.SplitModP p N (L.red n)

include t in
theorem global_red_finite (hL : Split N L) (n) : Finite ((L.red n).H 1) :=
  (t.finite (L.finiteP n) (hL n)).one

include t in
theorem global_finite (hL : Split N L) : FiniteDimensional ℚ_[p] X.H1 :=
  (slope_one L (global_red_finite t hL)).1

variable (w : Phase χ t.d.down)

include w in
theorem Form.Dual.raw_eq {P : Form χ X Y} (H : P.Dual L M)
    (hL : Split N L) (hM : Split N M) :
    finrank ℚ_[p] X.Z1 = finrank ℚ_[p] (raw (GS.locs S) Y) := by
  have : Nonempty (GS.locs S).I := t.nonempty.to_subtype
  refine (slope_cocEq L (global_red_finite t hL)).2.same
    (slope_compact (GS.locs S) M (fun n =>
      (t.finite_compact (M.finiteP n) (hM n)).one)) (fun n => ?_)
  obtain ⟨e,he,_⟩ := H.finite_pair w n
  apply mul_right_cancel₀ ((slope_zero L).pos n).ne'
  rw [card_cocEq, t.euler e (L.finiteP n) (M.finiteP n) he (hL n), mul_assoc,
    mul_comm (Nat.card ((L.red n).H 0))]
  rfl

def sitePhase (v : Place F) :
    Phase (χ ∘ GS.loc S v) (GC.roots v.Comp p) :=
  (w.restrict (GS.loc S v)).map (GC.rootLocMap t.d v)
    (GC.rootLocMap_bijective ..).injective

def sitePair (P : Form χ X Y) (hX : X.IsContinuous) (hY : Y.IsContinuous) (v : S) :
    (atSite (GS.locs S) X v).H1 →ₗ[ℚ_[p]]
      (atSite (GS.locs S) Y v).H1 →ₗ[ℚ_[p]] ℚ_[p] :=
  (P.restrict (GS.loc S v)).tatePair (sitePhase t w v)
    (hX.comp _ (map_continuous (GS.loc S v))) (hY.comp _ (map_continuous (GS.loc S v))) (t.localTheory v).inv

theorem orth (P : Form χ X Y) (hX : X.IsContinuous) (hY : Y.IsContinuous) (x y) :
    ∑ v : S, sitePair t w P hX hY v
      (locOne (GS.locs S) X x v) (locOne (GS.locs S) Y y v) = 0 := by
  apply fract_inj
  intro c
  rw [mul_zero, map_zero, Finset.mul_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_)
    (t.reciprocity (P.pair w hX hY c) (show 1+1=2 from rfl) (toOne hX x) (toOne hY y))
  intro v _
  rw [toOne_res, toOne_res, sitePair, Form.tatePair_spec]
  rfl

/-- Signed absolute degree used to express local Euler uniformly. -/
def signedDeg (p : ℕ) : Place F → ℤ
  | .finite v => (if (resChar v.Comp).val = p then absDegree v.Comp else 0 : ℕ)
  | .infinite v => -(absDegree v.Comp : ℤ)

variable {P : Form χ X Y}

include w in
theorem Form.Dual.euler_site (H : P.Dual L M) (v : S) :
    (finrank ℚ_[p] (atSite (GS.locs S) X v).H1 : ℤ) =
      (atSite (GS.locs S) X v).h0 + (atSite (GS.locs S) Y v).h0 +
        (X.dim : ℤ) * signedDeg p v.val := by
  have hs := H.restrict (GS.loc S v)
  rcases v with ⟨v,hv⟩
  cases v with
  | finite v =>
    rw [signedDeg]
    rw [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add]
    exact congrArg _ (hs.local_euler (t.localTheory _) (sitePhase t w v))
  | infinite v =>
    rw [signedDeg,mul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq,
      ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact congrArg _ (hs.local_euler_arch (t.localTheory _) (sitePhase t w v))

include w in
theorem Form.Dual.balance (H : P.Dual L M) (bal : ∑ v ∈ S, signedDeg p v = 0) :
    ∑ v : S, finrank ℚ_[p] (atSite (GS.locs S) X v).H1 =
      (∑ v : S, (atSite (GS.locs S) X v).h0) +
      (∑ v : S, (atSite (GS.locs S) Y v).h0) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
  simp_rw [H.euler_site t w]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    show (∑ v : S, signedDeg p v.val) = 0 from (S.sum_attach _).trans bal,
    mul_zero, add_zero, Finset.sum_add_distrib]

/-- Orthogonal local conditions. We formulate orthogonality before applying
the invariant map: the cup vanishes already as a class with rational coefficients. -/
structure Form.Match {G : Type} [Group G] [TopologicalSpace G]
    {χ : G → ℚ_[p]} {X Y : FRep ℚ_[p] G} (P : Form χ X Y)
    (A : Submodule ℚ_[p] X.H1) (B : Submodule ℚ_[p] Y.H1) : Prop where
  dim : finrank ℚ_[p] A + finrank ℚ_[p] B = finrank ℚ_[p] Y.H1
  orth : ∀ x ∈ A, ∀ y ∈ B, ∃ r s, X.mkH1 r = x ∧ Y.mkH1 s = y ∧ P.Primitive r s

include w in
theorem Form.Dual.gw_GS (H : P.Dual L M) (hL : Split N L) (hM : Split N M)
    (bal : ∑ v ∈ S, signedDeg p v = 0)
    (A : Family (GS.locs S) X) (B : Family (GS.locs S) Y)
    (m : ∀ v : S, (P.restrict (GS.loc S v)).Match (A v) (B v)) :
    (finrank ℚ_[p] (sel (GS.locs S) X A) : ℤ) - X.h0 -
      ((finrank ℚ_[p] (sel (GS.locs S) Y B) : ℤ) - Y.h0) =
      ∑ v : S, ((finrank ℚ_[p] (A v) : ℤ) - (atSite (GS.locs S) X v).h0) := by
  have := (slope_cocEq L (global_red_finite t hL)).1
  have := (slope_cocEq M (global_red_finite t hM)).1

  have (v : (GS.locs S).I) : FiniteDimensional ℚ_[p] (atSite (GS.locs S) X v).H1 :=
    local_finite (t.localTheory v) (L.restrict (GS.loc S v.val)).cont
  have (v : (GS.locs S).I) : FiniteDimensional ℚ_[p] (atSite (GS.locs S) Y v).H1 :=
    local_finite (t.localTheory v) (M.restrict (GS.loc S v.val)).cont
  refine gw _ _ _ L.cont M.cont (L.card_eq.symm.trans M.card_eq)
    (H.raw_eq t w hL hM) (H.flip.raw_eq t w hM hL)
    ((H.flip.balance t w bal).trans (add_comm ..))
    (sitePair t w P L.cont M.cont) ?_ (orth t w P L.cont M.cont)
    _ _ ?_ (fun v => (m v).dim)
  · intro v
    exact (H.restrict (GS.loc S v.val)).local_injective
      (t.localTheory v) (sitePhase t w v.val)
  · intro v x hx y hy
    obtain ⟨r,s,rfl,rfl,h⟩ := (m v).orth x hx y hy
    exact Form.tatePair_zero _ _ _ _ _ h

/-- Triviality modulo p holds on some open normal subgroup for all reductions. -/
theorem Lat.exists_split (L : Lat X I) : ∃ N, Split N L := by
  let A := (L.red 1).res (GS.pi S)
  have : Finite A := L.red_finite 1
  have : DiscreteTopology A := L.red_discrete 1
  have op : IsOpen (A.actionHom.ker : Set (AbsGal F)) := by
    rw [show (A.actionHom.ker : Set (AbsGal F)) =
      ⋂ x, (fun g => A.ρ g x) ⁻¹' {x} by
        ext g; rw [Set.mem_iInter]; exact A.mem_ker _]
    exact isOpen_iInter_of_finite fun _ => (isOpen_discrete _).preimage
      (A.continuous_act_comp continuous_id continuous_const)
  refine ⟨⟨⟨A.actionHom.ker,op⟩, A.actionHom.normal_ker⟩, ?_⟩
  intro n g hg x
  obtain ⟨x,rfl⟩ := reduce_surjective x
  have hx : reduce p I 1 (L.full.ρ (GS.pi S g) x - x) = 0 := by
    rw [map_sub,L.reduce_act,sub_eq_zero]
    exact (A.mem_ker g).mp hg _
  rw [reduce_zero,pow_one] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨reduce p I n y, by rw [← map_nsmul,hy,map_sub,L.reduce_act]; rfl⟩

theorem Split.mono (h : Split N L) {N'} (hle : N' ≤ N) : Split N' L :=
  fun n g hg => h n g (hle hg)

theorem Split.restrict (h : Split N L) {T} (hle : S ⊆ T) :
    Split N (L.restrict (GS.restrict hle)) := by
  intro n
  rw [Lat.restrict_red]
  intro g hg x
  rw [GC.GMod.res_act, GS.restrict_pi]
  exact h n g hg x

end OAI.NumberTheory.Langlands.Duality
