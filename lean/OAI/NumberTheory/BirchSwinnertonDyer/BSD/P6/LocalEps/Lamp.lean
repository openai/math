module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Gradient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Screen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Results
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Large

/-!
# Lamps: boundary parameters and extended limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open Filter Topology

/-- Arbitrary good boundary parameters; no coherence as they vary. -/
structure Lamp (p : Nat.Primes) where
  n : ℕ
  K : Base p
  b : K
  radius : ‖b‖ = B.radX p Band.d n
  large : 1 < ‖ell p b‖
  D : ColumnDisc K b

namespace Lamp

instance : Preorder (Lamp p) := .lift (fun l => (l.n,l.K))

lemma le_iff {s t : Lamp p} : s ≤ t ↔ s.n ≤ t.n ∧ s.K ≤ t.K := Iff.rfl

open IntermediateField


private lemma point (p : Nat.Primes) (n : ℕ) :
    ∃ z : PadicAlgCl p, ‖z‖ = B.radX p Band.d n ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.2.one_lt
  have hpos := p.2.pos
  have hp' : 0 < p.val - 1 := Nat.sub_pos_of_lt p.2.one_lt
  let a := 7*p.val
  let t := 8*(p.val-1)*p.val^n
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : PadicAlgCl p) ^ a) ht
  have h : pitch p z = a/t := by
    rw [eq_div_iff (by positivity : (t:ℝ) ≠ 0), mul_comm, ← pitch_pow, hz, pitch_pow, pitch_p, mul_one]
  have he : B.valX p Band.d n = a/t := by
    simp only [B.valX,B.depth,Band.d,a,t,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ p.val)]
    push_cast
    field_simp
  have hpos : 0 < pitch p z := by rw [h]; positivity
  have hn : z ≠ 0 := fun e => hpos.ne' (e ▸ pitch_zero p)
  refine ⟨z, ?_, norm_pos_iff.mpr hn, ?_⟩
  · rw [norm_eq_pitch p hn,h,B.radX,he]
  · rw [norm_eq_pitch p hn]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hpos)

private lemma extend (K : Base p) (z : PadicAlgCl p) :
    ∃ L : Base p, K ≤ L ∧ ∃ x : L, ‖x‖ = ‖z‖ := by
  have : Module.Finite ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({z} : Set _)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  obtain ⟨L,h,g⟩ := exists_ge_ge K (Base.ofField (IntermediateField.adjoin ℚ_[p] ({z} : Set _)))
  rw [Base.le_iff,Base.range_ofField] at g
  obtain ⟨x,e⟩ := (L.mem_range z).mp (g (mem_adjoin_simple_self _ _))
  exact ⟨L,h,x,by rw [← e,norm_algebraMap']⟩

lemma high (K : Base p) (n : ℕ) : ∃ l : Lamp p, n ≤ l.n ∧ K ≤ l.K := by
  obtain ⟨m,hm,gm⟩ := ((eventually_ge_atTop n).and (large_ell p)).exists
  obtain ⟨z,hz,h0,h1⟩ := point p m
  obtain ⟨L,h,x,e⟩ := extend K z
  rw [← e] at hz h0 h1
  obtain ⟨S⟩ := screen_exists L 0 x (norm_pos_iff.mp h0) h1
  exact ⟨⟨m,L,x,hz,gm L x hz,S.D⟩,hm,h⟩

instance : Nonempty (Lamp p) :=
  let ⟨l,_⟩ := high (base p) 0
  ⟨l⟩

instance : IsDirectedOrder (Lamp p) := by
  constructor
  intro l r
  obtain ⟨K,h,g⟩ := exists_ge_ge l.K r.K
  obtain ⟨s,e,f⟩ := high K (max l.n r.n)
  rw [max_le_iff] at e
  exact ⟨s,le_iff.mpr ⟨e.1,h.trans f⟩,le_iff.mpr ⟨e.2,g.trans f⟩⟩

lemma eventually_incl (K : Base p) :
    ∀ᶠ l : Lamp p in atTop, Nonempty (K →ₐ[ℚ_[p]] l.K) := by
  obtain ⟨s,_,h⟩ := high K 0
  filter_upwards [eventually_ge_atTop s] with l g
  exact ⟨K.inclusion l.K.toEmbedded (h.trans (le_iff.mp g).2)⟩

lemma tendsto (p : Nat.Primes) : Tendsto (Lamp.n (p := p)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  obtain ⟨s,h,_⟩ := high (base p) n
  filter_upwards [eventually_ge_atTop s] with l g
  exact h.trans (le_iff.mp g).1

end Lamp

lemma Coord.eventually_bright [IsModuleTopology ℚ_[p] V] (c : Coord V) (hc : c.Integral) :
    ∀ᶠ l : Lamp p in atTop, c.Bright l.b := by
  filter_upwards [(Lamp.tendsto p).eventually (c.boundary hc 2 (by norm_num))] with l h
  obtain ⟨i,j,_⟩ := h l.K l.b l.radius
  exact ⟨hc,l.D.b_small,i,j⟩

lemma Coord.eventually_shines [IsModuleTopology ℚ_[p] V] (c : Coord V) (hc : c.Integral)
    (h : Positive V) :
    ∀ᶠ l : Lamp p in atTop, c.Shines l.b := by
  filter_upwards [c.eventually_bright hc] with _ g
  exact ⟨g,h⟩

section
variable {ι : Type*} (f : Filter ι)

private def convergers : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∃ a, Tendsto x f (𝓝 a)}
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.add g⟩
  smul_mem' := by rintro c _ ⟨_,h⟩; exact ⟨_,h.const_smul c⟩

lemma linear_limit [f.NeBot] :
    ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ (x : ι → ℝ) (a), Tendsto x f (𝓝 a) → L x = a := by
  have h (x : convergers f) : Tendsto x.val f (𝓝 (f.limUnder x.val)) := by
    obtain ⟨a,ha⟩ := x.property
    rwa [ha.limUnder_eq]
  let g : (convergers f) →ₗ[ℝ] ℝ := {
    toFun x := f.limUnder x.val
    map_add' x y := ((h x).add (h y)).limUnder_eq
    map_smul' c x := ((h x).const_smul c).limUnder_eq
  }
  obtain ⟨L,e⟩ := g.exists_extend
  exact ⟨L, fun x a hx =>
    (DFunLike.congr_fun e ⟨x,a,hx⟩).trans hx.limUnder_eq⟩

end

namespace Lamp

variable (p)

@[no_expose] def limit : (Lamp p → ℝ) →ₗ[ℝ] ℝ :=
  (linear_limit atTop).choose

lemma limit_eq (x : Lamp p → ℝ) (a : ℝ) (h : Tendsto x atTop (𝓝 a)) :
    limit p x = a :=
  (linear_limit atTop).choose_spec x a h

lemma limit_congr (x y : Lamp p → ℝ) (h : x =ᶠ[atTop] y) :
    limit p x = limit p y := by
  rw [← sub_eq_zero, ← map_sub]
  apply limit_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi using (sub_eq_zero.mpr hi).symm


variable {p}

/-- Our boundary correction per unit dimension. -/
def correction (l : Lamp p) : ℝ :=
  Band.d.val * B.depth p - pitch p (ell p l.b)

end Lamp

variable (V)

/-- Boundary-corrected gradient as a function of parameters. -/
def speed (l : Lamp p) : ℝ :=
  gradient V l.D + finrank ℚ_[p] V * l.correction

/-- The slope. -/
def velocity : ℝ :=
  Lamp.limit p (speed V)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
