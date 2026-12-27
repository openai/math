module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Candle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Specialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.MelodicCube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tray.Setup.Transfer

/-!
# Square: pitching prices on a whole screen
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}

namespace Coord
variable (c : Coord V)
  {R S T : Type}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]
  [NormedCommRing T] [NormedAlgebra ℚ_[p] T] [IsUltrametricDist T]
  {a w : R} {a' w' : S} {a'' w'' : T}
  {I : Tracks}

/-- Map in the finite models compatible with specialization on cube. -/
abbrev Burn (σ : R →A[ℚ_[p]] S) (ha : σ a = a') (hw : σ w = w')
    (X : Candle I (c.cube a w)) (Y : Candle I (c.cube a' w')) : Prop :=
  Nonempty (X.Map Y (c.cubeMap σ.toAlgHom σ.cont ha hw))

lemma burn_horn (σ : R →A[ℚ_[p]] S) (τ : S →A[ℚ_[p]] T) (υ : R →A[ℚ_[p]] T)
    (h : ∀ r, τ (σ r) = υ r)
    {ha hw ha' hw' ha'' hw''}
    {X : Candle I (c.cube a w)} {Y : Candle I (c.cube a' w')} {Z : Candle I (c.cube a'' w'')}
    (i : c.Burn σ ha hw X Y) (j : c.Burn υ ha'' hw'' X Z) :
    c.Burn τ ha' hw' Y Z := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  have : RingHomCompTriple σ.toRingHom τ.toRingHom υ.toRingHom := ⟨RingHom.ext h⟩
  exact ⟨i.compare j _ (c.cubeMap_comp ..)⟩

variable [CompleteSpace R] [CompleteSpace S]

lemma burn (X : Candle I (c.cube a w)) (σ : R →A[ℚ_[p]] S)
    (ha : σ a = a') (hw : σ w = w') :
    ∃ Y, c.Burn σ ha hw X Y :=
  X.baseChange _ (fun i _ e => c.quasi_specialize _ _ _ _ i e X.qi)

variable [IsModuleTopology ℚ_[p] V] [NormOneClass R]

lemma candle (hc : c.Integral) (ha : IsUnit a) (hw : ‖w‖ < 1) :
    ∃ (I : Tracks), Nonempty (Candle I (c.cube a w)) ∧ I.charge = finrank ℚ_[p] V := by
  obtain ⟨I,M,f,hI,qi⟩ := c.cube_melodic hc ha hw
  rw [finrank_eq_card_basis c.b]
  exact ⟨I,⟨⟨M,f,qi⟩⟩,hI⟩

lemma setup (D : ColumnDisc K b) (hc : c.Integral) {a : K} (ha : a ≠ 0) :
    Nonempty (c.tray D a).Setup := by
  obtain ⟨I,⟨X⟩,_⟩ := c.candle hc ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K D.R)) D.small
  obtain ⟨Y,⟨i⟩⟩ := c.burn X D.bot (D.bot_const a) D.bot_w
  obtain ⟨Z,⟨j⟩⟩ := c.burn X D.top (D.top_const a) D.top_w
  exact ⟨(c.tray D a).place i j⟩

lemma field_finite (hc : c.Integral) {a w : K} (ha : a ≠ 0) (hw : ‖w‖ < 1) :
    Module.Finite K (c.cube a w).H1 := by
  obtain ⟨I,⟨X⟩,_⟩ := c.candle hc (isUnit_iff_ne_zero.mpr ha) hw
  exact X.finiteH1

lemma field_rank (hc : c.Integral) {a w : K} (ha : a ≠ 0) (hw : ‖w‖ < 1)
    (h : (c.cube a w).Pure) :
    finrank K (c.cube a w).H1 = finrank ℚ_[p] V := by
  obtain ⟨I,⟨X⟩,e⟩ := c.candle hc (isUnit_iff_ne_zero.mpr ha) hw
  exact_mod_cast (X.finrank_eq_charge h).trans e

end Coord

namespace Screen
variable {h : ℕ} (S : Screen K h b) (c : Coord V)

/-- Crossing models. Any endpoint frames: their row-model price difference
equals intrinsic charge whenever both complexes are pure. -/
structure Meets {I : Tracks}
    (lo : Candle I (c.cube (S.L.a : S.L.R) 0))
    (hi : Candle I (c.cube (S.L.a : S.L.R) (algebraMap K S.L.R b)))
    (a : Pad K h) where
  bot : Candle I (c.cube a.x 0)
  top : Candle I (c.cube a.x b)
  down : c.Burn (S.L.spec a) (S.L.spec_a a) (map_zero _) lo bot
  up : c.Burn (S.L.spec a) (S.L.spec_a a) (S.L.spec_const a b) hi top
  charge {ι κ : Type} (ha : (c.cube a.x 0).Pure) (hb : (c.cube a.x b).Pure)
    (x : Basis ι K (c.cube a.x 0).H1) (y : Basis κ K (c.cube a.x b).H1) :
    c.charge S.D a.x x y = bot.price p x - top.price p y

theorem square [IsModuleTopology ℚ_[p] V] (hc : c.Integral) :
    ∃ (I : Tracks), ∃ lo hi, ∀ a, Nonempty (S.Meets c (I := I) lo hi a) := by
  obtain ⟨I,⟨X⟩,_⟩ := c.candle hc S.a.isUnit S.small
  obtain ⟨lo,l⟩ := c.burn X S.low S.low_a S.low_w
  obtain ⟨hi,r⟩ := c.burn X S.high S.high_a S.high_w
  refine ⟨I,lo,hi,?_⟩
  intro a
  obtain ⟨Y,g⟩ := c.burn X (S.col a) (S.col_a a) (S.col_w a)
  obtain ⟨bot,j⟩ := c.burn X (S.D.bot.comp (S.col a))
    ((congrArg S.D.bot (S.col_a a)).trans (S.D.bot_const a.x))
    ((congrArg S.D.bot (S.col_w a)).trans S.D.bot_w)
  obtain ⟨top,k⟩ := c.burn X (S.D.top.comp (S.col a))
    ((congrArg S.D.top (S.col_a a)).trans (S.D.top_const a.x))
    ((congrArg S.D.top (S.col_w a)).trans S.D.top_w)
  refine ⟨⟨bot,top,?_,?_,?_⟩⟩
  · exact c.burn_horn _ _ _ (S.low_eq a) l j
  · exact c.burn_horn _ _ _ (S.high_eq a) r k
  · obtain ⟨m⟩ : c.Burn S.D.bot (S.D.bot_const a.x) S.D.bot_w Y bot :=
      c.burn_horn _ _ _ (fun _ => rfl) g j
    obtain ⟨n⟩ : c.Burn S.D.top (S.D.top_const a.x) S.D.top_w Y top :=
      c.burn_horn _ _ _ (fun _ => rfl) g k
    intro ι κ ha hb x y
    let A := c.tray S.D a.x
    let v := A.place m n
    exact (v.gap ⟨⟨v⟩,ha,hb⟩ x y).trans (A.balance_place m n x y)

end Screen

namespace Coord

variable (c : Coord V) {R S : Type} {J : Band}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]
  {w : R} {w' : S}

lemma coker_vanish :
    Subsingleton (c.coker w J) ↔ Surjective (c.v w J) := by
  constructor
  · intro h x
    exact (c.qv_eq_zero w).mp (Subsingleton.elim ..)
  · intro h
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := c.qv_surjective w J x
    obtain ⟨y,rfl⟩ := c.qv_surjective w J y
    exact (c.qv_eq w).mpr (h _)

lemma v_iso_specialize [CompleteSpace R] [CompleteSpace S]
    (h : Bijective (c.v w J)) (σ : R →A[ℚ_[p]] S) (hw : σ w = w') :
    Bijective (c.v w' J) := by
  have : Subsingleton (c.coker w J) := c.coker_vanish.mpr h.2
  obtain ⟨i, d, _⟩ := c.coker_specialize σ.toAlgHom σ.cont hw h.1
    (Basis.empty (ι := Empty) _)
  exact ⟨i, c.coker_vanish.mp (d.equivFun.injective.subsingleton)⟩

private lemma cokerMap_identity_glow (x : c.coker w J) :
    c.cokerMap (AlgHom.id ℚ_[p] R) continuous_id rfl x = x := by
  obtain ⟨x,rfl⟩ := c.qv_surjective w J x
  rw [cokerMap_qv]
  congr 1
  induction x using Box.induction with
  | closed => exact isClosed_eq (Box.coeff ..).continuous continuous_id
  | tmul => rw [Box.coeff_tmul, AlgHom.id_apply]
  | add _ _ i j => rw [map_add,i,j]

/-- Good boundary behavior absorbing dependence on the chosen coordinates. -/
structure Bright (b : K) : Prop where
  integral : c.Integral
  small : ‖b‖ < 1
  inj : Injective (c.v b (Band.core p))
  bij : Bijective (c.v b (Band.pt Band.c))

abbrev Vert (b : K) := c.coker b (Band.core p)

lemma cube_pure'
    (i : Injective (c.v w (Band.core p))) (j : Bijective (c.v w (Band.pt Band.c)))
    (a : R) : (c.cube a w).Pure :=
  (c.cube_acyclic_edges j.2 i a).elim Trio.Pure.mk

/-- Top-row unit for a given vertical cokernel basis. -/
lemma high_unit [CompleteSpace R] [CompleteSpace S] [Nontrivial S]
    (i : Injective (c.v w (Band.core p))) (j : Bijective (c.v w (Band.pt Band.c)))
    {a : S} {ι : Type} [Fintype ι] (y : Basis ι R (c.coker w (Band.core p)))
    (σ : R →A[ℚ_[p]] S) (hw : σ w = w')
    {I : Tracks} (hi : Candle I (c.cube a w')) :
    ∃ u : Sˣ, ∀ (τ : S →A[ℚ_[p]] R) (_ : ∀ z, τ (σ z) = z)
      {t : R} (ht : τ a = t) (hs : τ w' = w)
      (Z : Candle I (c.cube t w)), c.Burn τ ht hs hi Z →
      ∀ x : Basis ι R (c.cube t w).H1, (∀ k, c.proj t w (x k) = y k) →
        Z.rawCost x = τ u := by
  obtain ⟨i',d,hd⟩ := c.coker_specialize σ.toAlgHom σ.cont hw i y
  have j' := c.v_iso_specialize j σ hw
  let e := LinearEquiv.ofBijective _ (c.proj_bijective j' a)
  let x := d.map e.symm
  have hx (k) : c.proj _ _ (x k) = d k := by
    rw [Basis.map_apply]; exact e.apply_symm_apply _
  have hp := c.cube_pure' i' j' a
  refine ⟨(hi.rawCost_unit hp x).unit, ?_⟩
  rintro τ h t ht hs Z ⟨g⟩ z hz
  refine (g.rawCost hp (c.cube_pure' i j t) x z ?_).symm
  intro k
  apply (c.proj_bijective j t).1
  rw [proj_cubeMap,hx,←hd,hz]
  exact (c.cokerMap_comp (σ := σ.toAlgHom) σ.cont hw
    (τ := τ.toAlgHom) τ.cont (υ := AlgHom.id _ _) continuous_id h hs rfl _).trans
    (c.cokerMap_identity_glow _)

namespace Bright

variable {c} (h : c.Bright b) {ι : Type}
include h

lemma high_pure (a : K) : (c.cube a b).Pure :=
  c.cube_pure' h.inj h.bij a

def up (a : K) : c.Vert b ≃ₗ[K] (c.cube a b).H1 :=
  (LinearEquiv.ofBijective _ (c.proj_bijective h.bij a)).symm

def high (a : K) (y : Basis ι K (c.Vert b)) : Basis ι K (c.cube a b).H1 :=
  y.map (h.up a)

lemma proj_high (a : K) (y : Basis ι K (c.Vert b)) (i) :
    c.proj a b (h.high a y i) = y i := by
  rw [high, Basis.map_apply]
  exact (h.up a).symm_apply_apply _

lemma proj_bij (a : K) : Bijective (c.proj a b) :=
  c.proj_bijective h.bij a

section
variable [IsModuleTopology ℚ_[p] V]

lemma vert_finite : Module.Finite K (c.Vert b) := by
  have := c.field_finite h.integral one_ne_zero h.small
  exact Module.Finite.equiv (h.up 1).symm

lemma vert_rank : finrank K (c.Vert b) = finrank ℚ_[p] V :=
  (h.up 1).finrank_eq.trans (c.field_rank h.integral one_ne_zero h.small (h.high_pure 1))

lemma vert_basis [Fintype ι] (e : Fintype.card ι = finrank ℚ_[p] V) :
    Nonempty (Basis ι K (c.Vert b)) := by
  have := h.vert_finite
  exact ⟨(Module.finBasis K _).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin,h.vert_rank,e]))⟩

end

/-- Top-row price is affine: vertically all of degree-one cohomology is
visible and constant (on the annulus too, by CP specialization). -/
theorem affine [Fintype ι] {n : ℕ} (L : Loop K n) {I : Tracks}
    (hi : Candle I (c.cube (L.a : L.R) (algebraMap K L.R b)))
    (y : Basis ι K (c.Vert b)) :
    ∃ m t : ℝ, ∀ (a : Pad K n) (Z : Candle I (c.cube a.x b)),
      c.Burn (L.spec a) (L.spec_a a) (L.spec_const a b) hi Z →
      Z.price p (h.high a.x y) = m * pitch p a.x + t := by
  obtain ⟨u,hu⟩ := c.high_unit h.inj h.bij y (L.R.const K) (Keg.const_apply ..) hi
  obtain ⟨m,t,hm⟩ := L.affine u u.isUnit
  refine ⟨m,t,fun a Z hZ => ?_⟩
  rw [← Z.pitch_rawCost p (h.high_pure a.x),
    hu (L.spec a) (L.spec_const a) (L.spec_a a) (L.spec_const a b)
      Z hZ (h.high _ y) (h.proj_high _ y), hm]

end Bright
end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
