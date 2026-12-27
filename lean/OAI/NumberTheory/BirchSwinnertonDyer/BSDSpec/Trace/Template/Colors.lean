module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.Native.Augment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Galois colors

Agreement of the sink row to a given precision is a two-sided group
congruence. Together with the cyclotomic character to the same precision,
it reads both rows and columns, and also reads the augmented lattice
coordinates at slightly lower precision. Taking precision M gives
a totally imaginary Galois extension, unramified outside the exceptional
set, of controlled degree. (The cyclotomic precision is ample already; no
extra independent precision needed.) We select dense color sets by fixing
labels at constant low precision on each side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

namespace BSDSpec.Trace.Template

open BSD BSD.P7
open scoped Abelian

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]

open P2

private lemma totally (L : FiniteGaloisIntermediateField ℚ Qbar)
    (h : qbarConj ∉ L.toIntermediateField.fixingSubgroup) :
    IsTotallyComplex L := by
  let : IsGalois ℚ L := L.isGalois
  let : NumberField L := NumberField.of_module_finite ℚ L
  constructor
  intro w
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  let i := (Complex.ofRealHom.comp (InfinitePlace.embedding_of_isReal hw)).toRatAlgHom
  let j := qbarComplex.comp L.val
  obtain ⟨σ,e⟩ := normal_embedding_trans i j
  apply h
  refine (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun x hx => qbarComplex.injective ?_
  refine (qbarComplex_qbarConj x).trans ?_
  change (starRingEnd ℂ) (j ⟨x,hx⟩) = j ⟨x,hx⟩
  specialize e ⟨x,hx⟩
  refine (congrArg (starRingEnd ℂ) e.symm).trans (Eq.trans ?_ e)
  exact Complex.conj_ofReal _

private lemma label_level {X : Type} (f : GQ → X) (hf : IsLocallyConstant f)
    (hm : ∀ {g g' h h'}, f g = f g' → f h = f h' → f (g*h) = f (g'*h'))
    (he : f qbarConj ≠ f 1) :
    ∃ F : Level, ∀ g h, F.res g = F.res h ↔ f g = f h := by
  let c : Con GQ := ⟨Setoid.ker f, @hm⟩
  obtain ⟨L,hker⟩ := GalAbs.exists_quotient_ker_eq c.subgroup (hf {f 1})
  rw [GalAbs.quotient_ker_val] at hker
  let F : Level := ⟨L, totally L (by rw [hker]; exact he)⟩
  have k : F.res.ker = c.subgroup := F.ker_res.trans hker
  refine ⟨F,fun g h => ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, k]
  change f (g * h⁻¹) = f 1 ↔ _
  constructor
  · intro eq
    simpa using hm eq (rfl : f h = _)
  · intro eq
    simpa using hm eq (rfl : f h⁻¹ = _)

namespace Native

variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
local notation "A" => LocalInt v.Completion

variable (m : ℕ)

/-- Information read by a color. -/
def label (g : Γ) :=
  (v.locWord m ∘ d.row g, v.locWord m (d.χ g))

variable {m} {g g' h h' : Γ}

lemma row_congr (e : d.label m g = d.label m g') (i) :
    v.locWord m (d.row g i) = v.locWord m (d.row g' i) :=
  congrFun (congrArg Prod.fst e) i

lemma χ_congr (e : d.label m g = d.label m g') :
    v.locWord m (d.χ g) = v.locWord m (d.χ g') :=
  congrArg Prod.snd e

lemma label_mul (a : d.label m g = d.label m g') (b : d.label m h = d.label m h') :
    d.label m (g*h) = d.label m (g'*h') := by
  unfold label
  rw [map_mul, map_mul, map_mul, map_mul, d.χ_congr a, d.χ_congr b]
  congr 1
  funext i
  simp only [comp_apply]
  trans v.locWord m (d.row (g'*h) i)
  · rw [d.row_mul', d.row_mul' g']
    simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, d.row_congr a]
  · rw [d.row_mul, d.row_mul g' h']
    simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, d.row_congr b]

lemma label_inv (a : d.label m g = d.label m g') :
    d.label m g⁻¹ = d.label m g'⁻¹ := by
  simpa using d.label_mul (d.label_mul (g:=g⁻¹) rfl a.symm) (h:=g'⁻¹) rfl

lemma label_low {k} (l : k ≤ m) (e : d.label m g = d.label m g') :
    d.label k g = d.label k g' := by
  unfold label
  refine Prod.ext (funext fun i => ?_) ?_
  · simpa only [FPlace.red_locWord] using! congrArg (v.rad.red l) (d.row_congr e i)
  · simpa only [FPlace.red_locWord] using! congrArg (v.rad.red l) (d.χ_congr e)

lemma c_congr (e : d.label m g = d.label m g') :
    v.locWord m (d.c g) = v.locWord m (d.c g') := by
  have c (y) : d.c y = d.row y ⬝ᵥ d.col 1 := by rw [pairing, inv_one, one_mul]
  rw [c, c, RingHom.map_dotProduct, RingHom.map_dotProduct,
    show v.locWord m ∘ d.row g = _ from (congrArg Prod.fst e)]
  rfl

lemma col_congr (e : d.label m g = d.label m g') (i) :
    v.locWord m (d.col g i) = v.locWord m (d.col g' i) :=
  d.c_congr (d.label_mul (d.label_inv e) rfl)

lemma coord_congr (u) (e : d.label (d.loss u+1) g = d.label (d.loss u+1) g') (j) :
    v.base ∣ (d.source u).coord g j - (d.source u).coord g' j := by
  apply d.coord_low u
  funext i
  cases i using Fin.addCases
  · simp only [full, comp_apply, Fin.append_left, d.col_congr e]
  · simp only [full, comp_apply, Fin.append_right, aug, map_pow, d.χ_congr (d.label_inv e)]

variable (r : Run (standard ℚ) T) (m)

/-- A finite Galois level reading exactly the label. -/
structure FieldData where
  F : Level
  read (x y) : F.res x = F.res y ↔ d.label m (r.π x) = d.label m (r.π y)

lemma exists_fieldData [IsTopologicalGroup Γ] (hm : (-1 : v.rad.W m) ≠ 1) :
    Nonempty (d.FieldData m r) := by
  let : TopologicalSpace (v.rad.W m) := ⊥
  have : DiscreteTopology (v.rad.W m) := ⟨rfl⟩
  have l := (v.locally_locWord m).continuous
  have c : Continuous (d.label m) :=
    Continuous.prodMk (continuous_pi fun i =>
      l.comp ((continuous_apply i).comp d.continuous_row)) (l.comp d.continuous)
  have h := label_level (d.label m ∘ r.π) (fun s => (isOpen_discrete s).preimage (c.comp r.cont))
    (fun {x y _ _} h h' => by
      simp only [comp_apply, map_mul]
      exact d.label_mul h h') (by
        intro he
        have e := d.χ_congr he
        rw [d.conj, map_one, map_one, map_one, map_neg, map_one] at e
        exact hm e)
  exact ⟨⟨h.choose, h.choose_spec⟩⟩

namespace FieldData

variable {d r m} (L : d.FieldData m r)

lemma exists_hue :
    ∃ H : Γ →* L.F.G, L.F.res = H.comp r.π := by
  refine exists_factor_of_surjective r.π r.onto L.F.res (fun x hx => ?_)
  rw [MonoidHom.mem_ker, ← map_one L.F.res, L.read, map_one, MonoidHom.mem_ker.mp hx]

def hue := L.exists_hue.choose

lemma hue_apply (x) : L.hue (r.π x) = L.F.res x :=
  DFunLike.congr_fun L.exists_hue.choose_spec.symm _

lemma onto : Surjective L.hue := by
  intro i
  obtain ⟨x,rfl⟩ := L.F.surjective_res i
  exact ⟨_,L.hue_apply x⟩

def atHue : L.F.G → Γ := surjInv L.onto

lemma at_hue (i) : L.hue (L.atHue i) = i := rightInverse_surjInv L.onto _

lemma hue_eq (x y) : L.hue x = L.hue y ↔ d.label m x = d.label m y := by
  obtain ⟨x,rfl⟩ := r.onto x
  obtain ⟨y,rfl⟩ := r.onto y
  rw [hue_apply, hue_apply, L.read]

lemma degree : Module.finrank ℚ L.F ≤ (v.rad.q ^ m) ^ (T.rank+1) := by
  have hi : Injective (d.label m ∘ L.atHue) := fun _ _ h => by
    simpa only [at_hue] using (L.hue_eq _ _).mpr h
  have := Nat.card_le_card_of_injective _ hi
  rwa [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, v.rad.card, ← pow_succ] at this

lemma unram (p : Nat.Primes) (hp : p ∉ r.bad) : L.F.Unram p := by
  intro g hg
  have er : d.row (r.π g) = d.row 1 := by
    apply d.row_unique
    intro x
    rw [pairing, pairing, d.central, d.inertia_c r p hp g hg, mul_one]
  rw [MonoidHom.mem_ker, ← map_one L.F.res, L.read, map_one, label,
    label, er, d.inertia_chi r p hp g hg, map_one d.χ]

lemma dot_conj (p : Nat.Primes) (hp : p ∉ r.bad)
    {x y : L.F.G} (h : IsConj (L.F.res (ratPlace p).arithFrob) (x⁻¹*y)) :
    (v.locWord m ∘ d.row (L.atHue y)) ⬝ᵥ (v.locWord m ∘ d.col (L.atHue x)) =
      v.rad.wd _ (d.val r p) := by
  obtain ⟨s,es⟩ := isConj_iff.mp h
  let z := L.atHue s
  have e : d.label m ((L.atHue x)⁻¹ * L.atHue y) =
      d.label m (z * r.π (ratPlace p).arithFrob * z⁻¹) := by
    rw [← L.hue_eq, map_mul, map_inv, at_hue, at_hue, map_mul, map_mul, map_inv,
      at_hue, hue_apply, es]
  rw [← RingHom.map_dotProduct, pairing, d.c_congr e, d.central, inv_mul_cancel_left,
    d.val_frob r p hp, v.locWord_int]

lemma exists_character :
    ∃ c : L.F.G →* (v.rad.W m)ˣ, ∀ g, (c (L.hue g)).val = v.locWord m (d.χ g) := by
  let f := MonoidHom.toHomUnits ((v.locWord m).toMonoidHom.comp d.χ)
  have k : L.hue.ker ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker, ← map_one L.hue, L.hue_eq] at hx
    rw [MonoidHom.mem_ker, ← map_one f]
    exact Units.ext (d.χ_congr hx)
  obtain ⟨c,e⟩ := exists_factor_of_surjective _ L.onto f k
  exact ⟨c, fun x => congrArg Units.val (DFunLike.congr_fun e.symm x)⟩

private lemma fiber {X Y : Type} [Finite X] [Nonempty X] [Finite Y]
    (f : X → Y) :
    ∃ a, Nat.card X ≤ Nat.card Y * Nat.card {x // f x = f a} := by
  let := Fintype.ofFinite Y
  obtain ⟨a,ha⟩ := Finite.exists_max (fun a => Nat.card {x // f x = f a})
  refine ⟨a,?_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Y, Nat.card {x // f x = f a} := Finset.sum_le_sum (fun y _ => by
      cases isEmpty_or_nonempty {x // f x = y} with
      | inl _ => simp
      | inr h => obtain ⟨x,rfl⟩ := h.some; exact ha x)
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- Color sets with label fixed modulo k. -/
lemma sets {k} (hk : k ≤ m) {C : ℝ} (hc : ((v.rad.q : ℝ) ^ k) ^ (T.rank+1) ≤ C)
    {I : Type} (f : I → Γ) :
    ∃ s : Colors L.F I C,
      ∀ i a, d.label k (L.atHue (s.color i a)) = d.label k (f i) := by
  obtain ⟨b,hb⟩ := fiber (d.label k ∘ L.atHue)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, v.rad.card, ← pow_succ] at hb
  refine ⟨{
    idx := {a // d.label k (L.atHue a) = d.label k (L.atHue b)}
    fintype := Fintype.ofFinite _
    color := fun i a => L.hue (f i) * b⁻¹ * a.1
    inj := fun _ _ _ e => Subtype.ext (mul_left_cancel e)
    dense := ?_
  }, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    exact_mod_cast hb
  · rintro i ⟨a,ea⟩
    trans d.label k (f i * (L.atHue b)⁻¹ * L.atHue a)
    · refine d.label_low hk ((L.hue_eq _ _).mp ?_)
      rw [map_mul, map_mul, map_inv, at_hue, at_hue, at_hue]
    · simpa using d.label_mul (g:=f i * (L.atHue b)⁻¹) rfl ea

end FieldData
end Native
end BSDSpec.Trace.Template

end OAI.NumberTheory.BirchSwinnertonDyer
