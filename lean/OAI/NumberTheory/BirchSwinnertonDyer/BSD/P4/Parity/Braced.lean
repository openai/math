module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Origin

/-!
# Admissibility with stabilization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive SharedCat Adic Probe P3.Vol Filter

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)
local notation:max "η" p:max => Frac.ι (some p)

universe u
variable {P : Probe.{u}} {p : ℕ} {X Y : P.RAb}

/-- Uniformly bounded torsion. -/
def Moored (p : ℕ) (X : P.RAb) : Prop :=
  ∃ n : ℕ, p^n • kernel.ι (η p X) = 0

/-- Admissible. -/
structure Braced (p : ℕ) (X : P.RAb) : Prop where
  pc : PCompact p X
  moored : Moored p X

/-- Summable. Applied to graded cohomology. -/
structure Grade (p : ℕ) (A : ℤ → P.RAb) : Prop where
  braced : ∀ i, Braced p (A i)
  tail : ∀ᶠ i in cofinite, IsZero (Q p (A i))
  summable : ∑' i, (kernel (η p (A i))).entropy ≠ ⊤

lemma Moored.bound (h : Moored p X) :
    ∃ n : ℕ, ∀ {Y} (f : Y ⟶ X), f ≫ η p X = 0 → p^n • f = 0 := by
  obtain ⟨n, z⟩ := h
  exact ⟨n, fun f e ↦ by rw [← kernel.lift_ι _ _ e, ← comp_nsmul, z, comp_zero]⟩

lemma Moored.of_killed {n : ℕ} (z : p^n • 𝟙 X = 0) : Moored p X :=
  ⟨n, by rw [← comp_id (kernel.ι _), ← comp_nsmul, z, comp_zero]⟩

lemma Moored.of_tf (hx : TF p X) : Moored p X := by
  have : Mono (η p X) := Frac.mono_ι (fun _ => hx.mono)
  exact ⟨0, by rw [pow_zero, one_smul, ← cancel_mono (η p X), kernel.condition, zero_comp]⟩

lemma Moored.retract (hy : Moored p Y) {k : ℕ}
    (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = p^k • 𝟙 X) : Moored p X := by
  obtain ⟨n, z⟩ := hy.bound
  refine ⟨n+k, ?_⟩
  rw [pow_add, mul_smul, ← comp_id (kernel.ι _), ← comp_nsmul, ← e, ← assoc,
    ← nsmul_comp, z, zero_comp]
  rw [assoc, ← Frac.ι_map, kernel.condition_assoc, zero_comp]

lemma Moored.iso (hx : Moored p X) (e : X ≅ Y) : Moored p Y :=
  hx.retract (k := 0) e.inv e.hom (by simp)

lemma Moored.killed (hx : Moored p X) (z : IsZero (Q p X)) :
    ∃ n : ℕ, p^n • 𝟙 X = 0 := by
  obtain ⟨n, h⟩ := hx.bound
  exact ⟨_, h _ (z.eq_of_tgt _ _)⟩

lemma Braced.iso (hx : Braced p X) (e : X ≅ Y) : Braced p Y :=
  ⟨hx.pc.iso e, hx.moored.iso e⟩

variable [P.Saturated]

lemma Braced.chart (hx : Braced p X) : PChart p (image.ι (η p X)) := by
  have hq := Frac.isLocal_obj (some p) X
  let i := image.ι (η p X)
  let f := factorThruImage (η p X)
  have fi : f ≫ i = η p X := image.fac _
  have : Epi ((F p).map i) := epi_of_epi_fac (show (F p).map f ≫ (F p).map i = _ by
    rw [← Functor.map_comp, fi])
  refine ⟨hx.pc.of_epi f ?_, ⟨hq, isIso_of_mono_of_epi _⟩, inferInstance⟩
  obtain ⟨n, z⟩ := hx.moored.bound
  let s := IsSES.kernel f
  let g := s.desc (p^n • 𝟙 X) (by
    rw [comp_nsmul, comp_id, z]
    rw [← kernel.ι f ≫= fi, kernel.condition_assoc, zero_comp])
  have e : g ≫ f = p^n • 𝟙 _ := by
    rw [← cancel_epi f, s.g_desc_assoc]
    simp
  have := (Frac.isLocal_some_iff _ p).mp hq
  have tf : TF p (Q p X) := inferInstanceAs (Mono _)
  have := ((tf.of_mono i).pow n).mono
  have := mono_of_mono_fac e
  exact hx.pc.separated.of_mono g

lemma Braced.adm (hx : Braced p X) : Adm p X :=
  ⟨⟨hx.pc.compact, hx.pc.kernel_finite, hx.pc.red⟩, hx.chart.lc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
