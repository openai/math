module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Rank.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQDenom
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import Mathlib.RingTheory.Localization.FractionRing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorRank


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal

namespace BSD.Log

open SharedCat RatSpan
open scoped ERankMetric

attribute [-simp] End.one_def End.mul_def

variable {A B : Type*} [Ring A] [Ring B]

/-- Integral ring dense after rationalization. -/
structure Melt (i : A →+* B) (r : Rank B) : Prop where
  injective : Function.Injective i
  dense (x : B) : ∃ u : ℕ → B, (∀ j, Cleared i.range (u j)) ∧
    Tendsto (fun j => r.scalar (u j - x)) atTop (𝓝 0)

namespace Melt

variable {m n : Type} [Fintype m] [Fintype n] [Algebra ℚ B]

/-- Multiplying a matrix by a nonzero integer doesn't affect rank. -/
private lemma nmat (r : Rank B) (d : ℕ) (hd : 0 < d) (x : Matrix m n B) :
    r.mat (d • x) = r.mat x := by
  classical
  have k (x : Matrix m n B) (q : ℚ) : r.mat (q • x) ≤ r.mat x := by
    rw [show q • x = (q • (1 : Matrix m m B)) * x by rw [Matrix.smul_mul, Matrix.one_mul]]
    exact r.mul_le_right ..
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact le_antisymm (k ..)
    ((congrArg _ (inv_smul_smul₀ (show (d : ℚ) ≠ 0 from by positivity) x)).symm.le.trans (k ..))

private abbrev box (x : B) := Matrix.of (fun (_ _ : Unit) => x)

private lemma nscalar (r : Rank B) (d : ℕ) (hd : 0 < d) (x : B) :
    r.scalar (d • x) = r.scalar x :=
  nmat r d hd (box x)

variable {r : Rank B} {i : A →+* B}

private lemma extend_matrix (e : Melt i r) (s : Rank B)
    (scalar : ∀ (a : B), r.scalar a = s.scalar a)
    (over : ∀ (y : Matrix m n A), r.mat (y.map i) = s.mat (y.map i)) (x : Matrix m n B) :
    r.mat x = s.mat x := by
  choose u cu tu using fun a b => e.dense (x a b)
  let seq := fun j => Matrix.of (fun a b => u a b j)
  have tr : r.Tends seq atTop x := Rank.Tends.of_entry tu
  have ts : s.Tends seq atTop x := Rank.Tends.of_entry (by simpa only [scalar, seq, Matrix.of_apply] using tu)
  refine tendsto_nhds_unique (tr.rank.congr fun j => ?_) ts.rank
  obtain ⟨d, hd, hm⟩ := cleared_family (fun a : m × n => cu a.1 a.2 j)
  choose y hy using fun a b => hm (a,b)
  rw [← nmat r d hd, ← nmat s d hd, show d • seq j = (Matrix.of y).map i from
    Matrix.ext fun a b => (hy a b).symm]
  exact over _

private lemma rat (h : ∀ d : ℕ, 0 < d → IsUnit (d : A)) :
    Nonempty (Algebra ℚ A) := by
  have reflect (x : Subring.center A) (hx : IsUnit (x : A)) : IsUnit x := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨↑hx.unit⁻¹, Subring.mem_center_iff.mpr fun g =>
        Commute.units_inv_right (u := hx.unit) (Subring.mem_center_iff.mp x.2 g)⟩,
      Subtype.ext hx.unit.mul_inv⟩
  have cnd (z : ℤ) (hz : z ≠ 0) : IsUnit (z : A) := by
    obtain ⟨d, hd|hd⟩ := Int.eq_nat_or_neg z
    · rw [hd, Int.cast_natCast]
      exact h _ (by omega)
    · rw [hd, Int.cast_neg, Int.cast_natCast]
      exact (h _ (by omega)).neg
  let f : ℚ →+* Subring.center A := IsLocalization.lift (M := nonZeroDivisors ℤ)
    (g := Int.castRingHom _) fun y =>
      reflect _ (by simpa using cnd _ (nonZeroDivisors.ne_zero y.2))
  exact ⟨((Subring.center A).subtype.comp f).toAlgebra' fun q x =>
    (Subring.mem_center_iff.mp (f q).2 x).symm⟩

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C] {W : C}

private abbrev core (i : A →+* B) : A →+* RatSpan.span i.range :=
  i.codRestrict _ (fun x => cleared_of_mem ⟨x,rfl⟩)

/-- Extend to the rational span. -/
private lemma rich (e : Melt i r) (ρ : A →+* End W)
    (h : ∀ a, erk (ρ a).coeHom = ENNReal.ofReal (r.scalar (i a))) :
    ∃ σ : RatSpan.span i.range →+* End W, (∀ a, σ (core i a) = ρ a) ∧
      ∀ x, erk (σ x).coeHom = ENNReal.ofReal (r.scalar x.val) := by
  have h1 := h 1
  rw [map_one, End.coeHom_one, erk_id, map_one, Rank.scalar_one, ENNReal.ofReal_one] at h1
  have iso (d : ℕ) (hd : 0 < d) : IsIso (d : End W).coeHom := by
    have ht := h (d • 1)
    rw [map_nsmul,map_one,nsmul_one,map_nsmul,nscalar r d hd,map_one,
        Rank.scalar_one,ENNReal.ofReal_one] at ht
    have ht' : elen W ≤ erk (d : End W).coeHom := by rw [ht,h1]
    have fin : elen W ≠ ∞ := by rw [h1]; simp
    have := mono_of_elen_le_erk ht' fin
    have := epi_of_elen_le_erk ht' fin
    exact isIso_of_mono_of_epi _
  obtain ⟨alg⟩ := rat (A := End W) (fun d hd => End.isUnit_iff _ |>.mpr (iso d hd))
  have S : IsSpan (core i) := by
    refine ⟨fun a b hab => e.injective (congrArg Subtype.val hab), fun x => ?_⟩
    obtain ⟨d,hd,a,ha⟩ := x.2
    exact ⟨d,hd,a,Subtype.ext ha.symm⟩
  refine ⟨S.lift ρ, S.lift_apply ρ, fun x => ?_⟩
  obtain ⟨d,hd,a,ha⟩ := S.clr x
  have := iso d hd
  rw [← erk_comp_mono _ (d : End W).coeHom, ← End.coeHom_mul, ← nsmul_eq_mul,
    ← map_nsmul, ha, IsSpan.lift_apply, h]
  have hx : d • x.val = i a := congrArg Subtype.val ha
  rw [← hx, nscalar _ _ hd]

variable [CompleteSpace (End W)]

private lemma edge (e : Melt i r) (ρ : A →+* End W)
    (h : ∀ a, erk (ρ a).coeHom = ENNReal.ofReal (r.scalar (i a))) :
    ∃ ψ : B →+* End W, (∀ a, ψ (i a) = ρ a) ∧
      ∀ x, erk (ψ x).coeHom = ENNReal.ofReal (r.scalar x) := by
  obtain ⟨σ,k,t⟩ := rich e ρ h
  let D := RatSpan.span i.range
  choose u hu tu using e.dense
  let v (x : B) (j : ℕ) : D := ⟨u x j, hu x j⟩
  have tv (x) : r.Tends (fun j => box (v x j).val) atTop (box x) := tu x
  have close {α : Type} {l : Filter α} {a b : α → D} {x : B}
      (ha : r.Tends (fun j => box (a j).val) l (box x))
      (hb : r.Tends (fun j => box (b j).val) l (box x)) :
      Tendsto (fun j => edist (σ (a j)) (σ (b j))) l (𝓝 0) := by
    have sub : Tendsto (fun j => r.scalar (a j - b j : D)) l (𝓝 0) := by
      simpa only [sub_self, Rank.zero] using! (ha.sub hb).rank
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.tendsto_ofReal sub).congr fun j => ?_
    rw [edist_end_eq_erk]
    change _ = erk (σ (a j) - σ (b j)).coeHom
    rw [← map_sub,t]
  have conv (x) : ∃ y, Tendsto (fun j => σ (v x j)) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    refine EMetric.cauchySeq_iff.mpr fun ε hε => ?_
    have g := close ((tv x).comp tendsto_fst) ((tv x).comp tendsto_snd)
    rw [prod_atTop_atTop_eq] at g
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp (g.eventually (gt_mem_nhds hε))
    exact ⟨N,fun p hp q hq => hN p q hp hq⟩
  choose ψ tp using conv
  have identify (x) {a : ℕ → D} {y}
      (ha : r.Tends (fun j => box (a j).val) atTop (box x))
      (hy : Tendsto (fun j => σ (a j)) atTop (𝓝 y)) : ψ x = y :=
    edist_eq_zero.mp (tendsto_nhds_unique ((tp x).edist hy) (close (tv x) ha))
  have base (x : D) : ψ x = σ x :=
    identify x (a:=fun _ => x) (.const _) tendsto_const_nhds
  let ψ' : B →+* End W := {
    toFun := ψ
    map_one' := (base 1).trans (map_one _)
    map_zero' := (base 0).trans (map_zero _)
    map_add' x y := identify (x+y) (a:=fun j => v x j + v y j) ((tv x).add (tv y))
      (((tp x).add (tp y)).congr fun j => (map_add ..).symm)
    map_mul' x y := by
      refine identify (x*y) (a:=fun j => v x j * v y j) ?_
        (((tp x).mul (tp y)).congr fun j => (map_mul ..).symm)
      have box_mul (a b : B) : box a * box b = box (a*b) := by
        ext; simp [box, Matrix.mul_apply]
      simpa only [box_mul] using! (tv x).mul (tv y)
  }
  refine ⟨ψ',fun a => (base (core i a)).trans (k a),fun x => ?_⟩
  have tc : Continuous (fun z : End W => erk z.coeHom) := continuous_erk
  refine tendsto_nhds_unique ((tc.tendsto _).comp (tp x))
    ((ENNReal.tendsto_ofReal (tv x).rank).congr fun j => (t _).symm)

attribute [local instance] Abelian.hasFiniteBiproducts

open SensorSystem

/-- Extend a raw evaluation from a rationally dense subring, preserving rank. -/
theorem extend
    (e : Melt i r)
    (F : Raw A ⥤ C) [F.Additive] [CompleteSpace (End (F.obj (Raw.unit A)))]
    (ok : ∀ {X Y : Raw A} (f : X ⟶ Y),
      erk (F.map f) = ENNReal.ofReal (r.mat (f.matrix.map i))) :
    ∃ G : Raw B ⥤ C, G.Additive ∧
      Nonempty ((Raw.baseChange i ⋙ G) ≅ F) ∧
      ∀ {X Y : Raw B} (f : X ⟶ Y),
        erk (G.map f) = ENNReal.ofReal (r.raw f) := by
  obtain ⟨ψ,psi,h⟩ := edge e (Raw.unitAction F) (fun a => ok (Raw.scalar A a))
  let G := Raw.realize ψ
  let H := Raw.baseChange i ⋙ G
  let η : H ≅ F :=
    Raw.Frame.natIso (fun _ => Raw.Frame.restrict i (Raw.frame ψ _)) (Raw.ofFunctor F)
      (.refl _) (fun a => by
        rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
        exact psi a) ≪≫ eqToIso (by
          refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
          intro _ _ f
          rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp]
          exact Raw.ofFunctor_map _ f)
  refine ⟨G, inferInstance, ⟨η⟩, ?_⟩
  let l := LengthInf.std C
  have u : (action l ψ).Regular := by
    have h1 := h 1
    rw [map_one, End.coeHom_one, erk_id, Rank.scalar_one, ENNReal.ofReal_one] at h1
    refine regular_action _ _ h1 fun x hx => ?_
    change erk (ψ x).coeHom = 0 at hx
    rw [h, ENNReal.ofReal_eq_zero] at hx
    exact (r.scalar_eq_zero_iff x).mp (hx.antisymm (r.scalar_nonneg _))
  let s := u.rank
  have scalar (x) : r.scalar x = s.scalar x := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (r.scalar_nonneg _) (s.scalar_nonneg _),
      ← h]
    exact u.measures.action_scalar _
  have test {X Y} (f : X ⟶ Y) : erk (G.map f) = ENNReal.ofReal (s.raw f) :=
    (size_action ..).symm.trans (u.measures f)
  have over {X Y : Raw A} (f : X ⟶ Y) : r.mat (f.matrix.map i) = s.mat (f.matrix.map i) := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (r.nonneg _) (s.nonneg _),
      ← ok f, ← erk_epi_comp (η.hom.app X) _, ← η.hom.naturality, erk_comp_mono]
    exact test ((Raw.baseChange i).map f)
  intro X Y f
  rw [test, Rank.raw, Rank.raw, extend_matrix e s scalar]
  intro y
  let g : Raw.free A X.shape ⟶ Raw.free A Y.shape :=
    Raw.hom y (Matrix.mul_one _) (Matrix.one_mul _)
  exact over g

end Melt
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
