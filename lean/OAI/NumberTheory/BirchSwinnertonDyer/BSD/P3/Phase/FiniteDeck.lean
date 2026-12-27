module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action

/-!
# Finite-level deck orbit costs

At a Galois level, an arrow acting on a phase yields an orbit in
the corresponding right-deck chart. If a seam is defined at that level,
the folded value is the deck sum times the period over the inertia size.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory
open scoped ENNReal
namespace BSD.P3.Phase
open P2 WeilGroup

variable {p : Nat.Primes} {F : Level} {q : Phase p} {v : FPlace F}

def deckAt (F : Level) (q : Phase p) : WeilGroup p →ₜ* F.Time where
  toFun w := F.resTime (q.rep * deck w / q.rep)
  map_one' := by simp
  map_mul' _ _ := by simp [div_eq_mul_inv, mul_assoc]
  continuous_toFun := by fun_prop

lemma deckAt_t (F : Level) (q : Phase p) (w : WeilGroup p) :
    (deckAt F q w).t = w.deg * period p := by
  change (q.rep * deck w / q.rep).t = _
  simp

/-- Projection of the absolute Weil chart onto the right-deck chart at a finite place. -/
structure Covers (q : Phase p) (v : FPlace F) : Prop where
  period_eq : period p = Guard.period v
  onto : range (deckAt F q) = Guard.deck v

namespace Covers

lemma image (h : Covers q v) (x : F.Time) :
    range (fun w => x * deckAt F q w) = Guard.orbit v x := by
  ext y
  rw [Guard.mem_orbit, Guard.sameOrbit_def, ← h.onto]
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq.symm

lemma lift_iff (h : Covers q v) (x : TimeAxis) (y : F.Time) :
    y ∈ Guard.orbit v (F.resTime x) ↔
      ∃ z, F.resTime z = y ∧ z • q = x • q := by
  have e (z) : z • q = x • q ↔ ∃ w : WeilGroup p, z = x * (q.rep * deck w / q.rep) := by
    conv => lhs; rw [← of_rep q]
    rw [smul_of,smul_of,eq_comm,of_eq]
    exact exists_congr fun _ => by rw [← mul_div_assoc, div_eq_mul_inv, eq_mul_inv_iff_mul_eq,mul_assoc]
  rw [← h.image]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, map_mul .., (e _).mpr ⟨w,rfl⟩⟩
  · rintro ⟨z,rfl,hz⟩; obtain ⟨w,rfl⟩ := (e _).mp hz
    exact ⟨w,(map_mul ..).symm⟩

lemma volume_fiber_eq {y : F.Time} (hy : y ∈ range (deckAt F q)) :
    volume {w | deckAt F q w = y} = volume {w | deckAt F q w = 1} := by
  obtain ⟨g,rfl⟩ := hy
  rw [← measure_preimage_mul volume g]
  congr 1
  ext
  simp

lemma volume_kernel (h : Covers q v) :
    volume {w | deckAt F q w = 1} = (Guard.index v : ℝ≥0∞)⁻¹ := by
  let pt (g : v.inertiaOver ℚ) : F.Time := ⟨0,g⟩
  have hp (g) : pt g ∈ range (deckAt F q) := by
    rw [h.onto]; exact ⟨0,by simp [pt],by simp [pt]⟩
  let A g := {w | deckAt F q w = pt g}
  have am g : MeasurableSet (A g) := (isClosed_eq (deckAt F q).continuous
    continuous_const).measurableSet
  have ad : Pairwise (Function.onFun Disjoint A) := fun _ _ ne =>
    disjoint_left.mpr fun _ a b => ne (Subtype.ext (congrArg TimeType.g (a.symm.trans b)))
  have hu : {w : WeilGroup p | w.deg = 0} = ⋃ g, A g := by
    ext w
    rw [_root_.Set.mem_ofPred_eq, mem_iUnion]
    have : (deckAt F q w).t = 0 ↔ w.deg = 0 := by
      simp [deckAt_t,(period_pos p).ne']
    rw [← this]
    constructor
    · intro hw
      have o : Guard.SameOrbit v 1 (deckAt F q w) := by
        rw [Guard.sameOrbit_def, inv_one, one_mul, ← h.onto]; exact mem_range_self _
      rw [Guard.sameOrbit_iff_of_eq (by simp [hw]), TimeType.one_g, inv_one,one_mul] at o
      exact ⟨⟨_,o⟩,TimeType.ext hw rfl⟩
    · rintro ⟨g,e⟩; exact congrArg TimeType.t e
  classical
  have e := volume_deg_zero (p := p)
  have eq (g) : volume (A g) = _ := volume_fiber_eq (hp g)
  let := Fintype.ofFinite (v.inertiaOver ℚ)
  rw [hu, measure_iUnion ad am, tsum_fintype] at e
  simp only [eq, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at e
  rw [← mul_one (Guard.index v : ℝ≥0∞)⁻¹, ← e, ← mul_assoc]
  rw [← Guard.index, ENNReal.inv_mul_cancel _ (by simp),one_mul]
  exact Nat.cast_ne_zero.mpr (Guard.index_ne_zero v)

lemma foldAt_eq (h : Covers q v) (f : TimeAxis → ℝ) (g : F.Time → ℝ)
    (hf : DeckInt p f) (hg : ∀ x, g (F.resTime x) = f x) (x : TimeAxis) :
    foldAt f q (x • q) =
      Guard.period v / Guard.index v * (∑' y : Guard.orbit v (F.resTime x), g y) := by
  conv => lhs; rw [← of_rep q, smul_of, foldAt_of, fold_of]
  let O := Guard.orbit v (F.resTime x)
  let A (y : O) := {w | deckAt F q w = (F.resTime x)⁻¹ * y}
  have am y : MeasurableSet (A y) := (isClosed_eq (deckAt F q).continuous
    continuous_const).measurableSet
  have ad : Pairwise (Function.onFun Disjoint A) := fun _ _ ne =>
    disjoint_left.mpr fun _ a b => ne (Subtype.ext (mul_left_cancel (a.symm.trans b)))
  have hu : (⋃ y, A y) = univ := by
    refine eq_univ_of_forall fun w => mem_iUnion.mpr ?_
    have t := show F.resTime x * deckAt F q w ∈ O by
      unfold O; rw [← h.image]; exact mem_range_self _
    exact ⟨⟨_,t⟩,(inv_mul_cancel_left ..).symm⟩
  rw [← setIntegral_univ, ← hu, integral_iUnion am ad (hf _ _).integrableOn, h.period_eq,
    div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro y
  have m : volume (A y) = (Guard.index v : ℝ≥0∞)⁻¹ :=
    (volume_fiber_eq (by rw [h.onto]; exact y.2)).trans h.volume_kernel
  rw [setIntegral_congr_fun (am y) (g := fun _ => g y) ?_, setIntegral_const]
  · simp [measureReal_def,m]
  · intro w hw
    beta_reduce
    rw [← hg, mul_assoc, mul_div_assoc,map_mul]
    change g (F.resTime x * deckAt F q w) = g y
    rw [show deckAt F q w = _ from hw,mul_inv_cancel_left]

end Covers


private lemma color_image_aux (p : Nat.Primes) (F : Level) (v : FPlace F)
    (φ : GalAbs ℚ_[p] →* F.G)
    (hi : (localInertia ℚ_[p]).map φ = v.inertiaOver ℚ)
    (hf : φ (localFrob _) ∈ v.frobCoset ℚ 1)
    (n : ℤ) :
    (fun w => φ (gal w)) '' {w : WeilGroup p | w.deg = n} = v.frobCoset ℚ n := by
  let z := frob p ^ n
  have hz : φ (gal z) ∈ v.frobCoset ℚ n := by
    rw [show z = _ from rfl,map_zpow,gal_frob,map_zpow]
    simpa using v.zpow_mem_frobCoset ℚ hf n
  ext g
  rw [v.mem_frobCoset_iff ℚ hz, ← hi]
  constructor
  · rintro ⟨w,(hw : w.deg = n),rfl⟩
    exact ⟨_, gal_mem (z⁻¹*w) (by simp [z,hw]), by simp⟩
  · rintro ⟨x,hx,e⟩
    refine ⟨z * ofInertia ⟨x,hx⟩, show deg _ = n by simp [z], ?_⟩
    simp [e]

def originAt (p : Nat.Primes) (F : Level) : FPlace F :=
  (ratPlace p).over F.toIntermediateField.val

lemma place_rep (q : Phase p) (F : Level) :
    q.place.1.res F = .finite (F.res q.rep.g • originAt p F) := by
  conv => lhs; rw [← of_rep q]
  rw [place_of,PlaceOver.val_smul,AbsPlace.res_smul]
  rfl

private lemma period_eq (h : q.place.1.res F = .finite v) :
    period p = Guard.period v := by
  have : v.below ℚ = ratPlace p := by
    apply Place.finite.inj
    change (Place.finite v).below ℚ = _
    rw [← h]
    simpa using q.place.2
  unfold period Guard.period
  rw [← FPlace.p_below ℚ, this]
  rfl

private lemma deckAt_g (F : Level) (q : Phase p) (w : WeilGroup p) :
    (deckAt F q w).g = MulAut.conj (F.res q.rep.g) (F.res (deck w).g) := by
  change F.res (q.rep * deck w / q.rep).g = _
  simp [div_eq_mul_inv,MulAut.conj_apply]

lemma color_origin (p : Nat.Primes) (F : Level) (n : ℤ) :
    (fun w => F.res (deck w).g) '' {w : WeilGroup p | w.deg = n} =
      (originAt p F).frobCoset ℚ n := by
  let i := F.toIntermediateField.val
  have e : F.res = (GalAbs.quotient i).toMonoidHom := by
    ext g x
    exact (Level.coe_res g x).trans (GalAbs.quotient_apply i g x).symm
  rw [e]
  refine color_image_aux p F _
    ((GalAbs.quotient i).toMonoidHom.comp (ratPlace p).loc.toMonoidHom) ?_ ?_ n
  · erw [← Subgroup.map_map]
    exact (ratPlace p).map_inertia i
  · apply FPlace.mem_frobCoset_of_isArithFrobAt
    exact (ratPlace p).quotient_arithFrob_spec i

private lemma color_image (h : q.place.1.res F = .finite v) (n : ℤ) :
    (fun w => (deckAt F q w).g) '' {w : WeilGroup p | w.deg = n} = v.frobCoset ℚ n := by
  -- conjugate the canonical image
  have e := Place.finite.inj (h.symm.trans (place_rep ..))
  rw [e,FPlace.frobCoset_smul,← color_origin,image_image]
  congr 1
  ext w : 1
  exact deckAt_g ..

lemma covers (h : q.place.1.res F = .finite v) : Covers q v := by
  have he := period_eq h
  refine ⟨he,?_⟩
  ext x
  rw [Guard.mem_deck]
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w.deg, by rw [deckAt_t,he], ?_⟩
    rw [← color_image h]; exact ⟨w,rfl,rfl⟩
  · rintro ⟨n,ht,hg⟩
    rw [← color_image h] at hg
    obtain ⟨w,(hw : w.deg = n),e⟩ := hg
    exact ⟨w,TimeType.ext (by rw [deckAt_t,hw,he,ht]) e⟩

end BSD.P3.Phase

end OAI.NumberTheory.BirchSwinnertonDyer
