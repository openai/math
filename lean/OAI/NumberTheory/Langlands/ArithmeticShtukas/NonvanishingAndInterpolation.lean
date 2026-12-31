module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cusp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.IsRepeating.Diagonal
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# Final steps of P5

* `Construction.Ready.works`: finish the determinant charge argument by interpolation.
* `Construction.Works.forCusps`: apply to the cusp vector.
* `Construction.WorksForCusps.higherRank`: normalized solution from charge.
* `solutions_of_parts`: centering reduction by twisting.
-/

noncomputable section

open OAI.NumberTheory.Langlands.Extensions

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Triple

open SatakeEq Set CategoryTheory

variable {Z V : Type*} [Group Z] {n : ℕ} {t : Triple Z n}

public lemma Good.iso (h : t.Good) {X Y : t.D} (e : X ≅ Y) : t.y X = t.y Y := by
  obtain ⟨_, g, hx⟩ := t.D.cone e.hom
  have hy := t.D.of_iso' e (Iso.refl _) (Iso.refl _) hx
    (f' := 𝟙 Y) (g' := g) (by simp) (by simp)
  exact add_right_cancel ((h.charge ⟨_, _, hx⟩).symm.trans (h.charge ⟨_, _, hy⟩))

variable {w : (Fin n → Z) → ℝ}

public lemma Good.one (h : t.Good) (hw : w 1 = 1) (X : t.D) :
    t.m w X 1 = t.y X := by
  rw [m, reading, hw, Complex.ofReal_one, one_mul, h.iso (h.move_one X).some]

public lemma Good.mul (h : t.Good) (hw : ∀ g k, w (g * k) = w g * w k)
    (X : t.D) (g k) : t.m w X (g * k) = w g * t.m w (t.move X g) k := by
  rw [m, reading, hw, Complex.ofReal_mul, mul_assoc,
    ← h.iso (h.move_mul X g k).some]
  rfl

variable [TopologicalSpace Z]
  (r : V → Multiset ℂ) (p : V → Z → Prop)

def solutions (n : ℕ) : Submodule ℂ ((Fin n → Z) → ℂ) where
  carrier := {f | Continuous f ∧ Identities r p f}
  zero_mem' := ⟨continuous_const, fun _ _ _ _ _ _ => by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun v z hp a ha k => by
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add,
      hf.2 v z hp a ha k, hg.2 v z hp a ha k]⟩
  smul_mem' c _ hf := ⟨continuous_const.smul hf.1, fun v z hp a ha k => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hf.2 v z hp a ha k, mul_left_comm]⟩

variable {d : PlacementData Z V} {r}

public lemma Experiments.equations
    [IsTopologicalGroup Z] [FirstCountableTopology Z]
    [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z]
    (h : t.Experiments w d r) (hw : ∀ g k, w (g * k) = w g * w k) :
    t.Equations w d r := by
  let p v := ChargeIdentity t.y (t.m w) (r v)
  have hi (X) : Identities r p (t.m w X) := by
    intro v z hp a _ k
    simp_rw [h.toGood.mul hw]
    rw [← Finset.mul_sum, hp, mul_left_comm]
    rfl
  refine ⟨h.toGood, p, h.trace, hi, ?_⟩
  intro X T ht
  obtain ⟨I, u, acc, rep⟩ := h.repetition
  obtain ⟨f, ⟨hc, hi⟩, he⟩ := rep.interpolate X ht (solutions r p n) (by
    intro f hf hc
    refine ⟨hc, ?_⟩
    intro v z hp a ha k
    refine EqOn.closure (s := range (t.m w))
      (f := fun f => ∑ i, f (k * Pi.mulSingle i (z ^ a)))
      (g := fun f => (r v).zpowerSum a * f k) ?_
      (continuous_finsetSum _ fun _ _ => continuous_apply _)
      (continuous_const.mul (continuous_apply _)) hf
    rintro _ ⟨X, rfl⟩
    exact hi X v z hp a ha k)
  exact ⟨f, hc, hi, he⟩

public lemma Equations.exists_solution (h : t.Equations w d r) (hw : w 1 = 1) :
    HasSolution d r n := by
  obtain ⟨X, hn⟩ := h.nonzero
  obtain ⟨q, lifts, _, interp⟩ := h.interp
  obtain ⟨f, hc, hi, he⟩ := interp X {1} (finite_singleton _)
  have eq : f 1 = t.y X := (he rfl).trans (h.toGood.one hw _)
  have ok := (solutions r q n).smul_mem (t.y X)⁻¹ (x := f) ⟨hc, hi⟩
  refine ⟨(t.y X)⁻¹ • f, by rw [Pi.smul_apply, eq, smul_eq_mul, inv_mul_cancel₀ hn], ok.1, ?_⟩
  filter_upwards [lifts] with H hH
  filter_upwards [hH] with v hv f0 hf0
  obtain ⟨g, hm, hg⟩ := hv f0 hf0
  exact ⟨g, hm, ok.2 _ _ hg⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Triple

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open SatakeEq _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {n : ℕ}

def pref (s : ℂ) (g : Fin n → ZF K ι) : ℂ :=
  Complex.exp (((∑ i, (g i).1.toAdd) : ℝ) * (-s))

lemma pref_shift (s : ℂ) (g : Fin n → ZF K ι) (i : Fin n)
    {v : FinPlace F} {f : ZF K ι} (hf : f.1.toAdd = Real.log v.q) (a : ℤ) :
    pref s (g * Pi.mulSingle i (f ^ a)) =
      pref s g * ((v.q : ℂ) ^ (-s)) ^ a := by
  have hn : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  rw [pref, pref, Complex.cpow_def_of_ne_zero hn, ← Complex.exp_int_mul,
    ← Complex.exp_add]
  simp only [Pi.mul_apply, Prod.fst_mul, toAdd_mul, Finset.sum_add_distrib]
  have hsum : ∑ j, (Pi.mulSingle (M := fun _ => ZF K ι) i (f ^ a) j).1.toAdd
      = a * Real.log v.q := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj]; rfl)
      (by simp), Pi.mulSingle_eq_same]
    change (f.1 ^ a).toAdd = _
    rw [toAdd_zpow, hf, zsmul_eq_mul]
  rw [hsum, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast, add_mul, mul_assoc]

variable [Stabilizers K]

public lemma HasSolution.twist
    (π : UCusp F n) (h : HasSolution (motionPlacements K ι) π.satake n) (s : ℂ)
    {r : FinPlace F → Multiset ℂ} (hr : r =ᶠ[cofinite] twistRoots π s) :
    HasSolution (motionPlacements K ι) r n := by
  obtain ⟨m, h1, hc, lifts⟩ := h
  refine ⟨fun g => pref s g * m g, by simp [pref, h1], Continuous.mul ?_ hc, ?_⟩
  · unfold pref
    fun_prop
  rw [hasLifts_motion] at lifts ⊢
  filter_upwards [lifts] with q hq
  filter_upwards [hq, hr] with v hv hr f₀ hf₀
  obtain ⟨f, hf, solves⟩ := hv _ hf₀
  refine ⟨f, hf, ?_⟩
  have ht : f.1.toAdd = Real.log v.q :=
    (congrArg (fun x => x.1.toAdd) hf).trans hf₀.1
  intro a ha k
  rw [hr, twistRoots, Multiset.zpowerSum_map_mul]
  simp_rw [pref_shift _ _ _ ht]
  rw [← Finset.mul_sum, solves _ ha]
  ring

public theorem solutions_of_parts (h1 : RankOne K) (h2 : HigherRank K)
    (center : Centering) : HasSolutions K := by
  have base {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (π : UCusp F n) :
      HasSolution (motionPlacements K ι) π.satake n := by
    rcases Nat.eq_or_lt_of_le (NeZero.pos n) with rfl | hn
    · exact h1 ι π
    obtain ⟨ρ, s, hc, hr⟩ := center π
    exact (h2 ι hn ρ hc).twist ρ s hr
  exact ⟨base, fun ι _ _ π s => (base ι π).twist π s EventuallyEq.rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Construction

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {c : Construction K}

lemma Ready.works [SecondCountableTopology K] (h : c.Ready) : c.Works := by
  intro F _ _ ι n b hn hb B
  obtain ⟨t, ht, e⟩ := h ι hn hb B
  refine ⟨t, ht, e.equations fun g k => ?_⟩
  unfold motionWeight weight
  simp only [Pi.mul_apply, Prod.fst_mul, toAdd_mul, Finset.sum_add_distrib, mul_add, Real.exp_add]

variable [HaveVectors]

lemma Works.forCusps (h : c.Works) : c.WorksForCusps := by
  intro F _ _ ι n hn π hc Φ hv
  have : NeZero n := ⟨by omega⟩
  refine ⟨HaveVectors.exists_level π hc hv, ?_⟩
  intro b hb hlevel
  obtain ⟨B, hΦ, hr⟩ := HaveVectors.basic π hc hv hb hlevel
  exact ⟨B, hΦ, hr, by rw [← hr]; exact h ι hn hb B⟩

lemma WorksForCusps.higherRank (h : c.WorksForCusps) : HigherRank K := by
  intro F _ _ ι n hn π hc
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Φ, hv⟩ := HaveVectors.exists_vector π hc
  obtain ⟨⟨b, hb, hl⟩, h⟩ := h ι hn π hc hv
  obtain ⟨_, _, _, _, _, e⟩ := h hb hl
  exact e.exists_solution (by simp [motionWeight, weight])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Construction
