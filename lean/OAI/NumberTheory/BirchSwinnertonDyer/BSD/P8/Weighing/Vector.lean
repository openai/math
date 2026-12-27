module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LocalBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Forms

/-!
# Non-principal period example: curves, twist and Lie bases
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing

open Module CategoryTheory Common Comparator.Elliptic

abbrev Q := BSD.P6.Three89.E.toAV

/-- Base change of y²+y=x³+x²−2x from ℚ. -/
@[expose] def E : AV K := Q.bc (algebraMap ℚ K)

private lemma e_ram : Q.GoodRam K := by
  intro v
  by_cases h : (v.p : ℕ) = 389
  · exact .inr (unram389 v h)
  · left
    rw [v.below_rat]
    exact P6.Three89.goodE v.p h

lemma e_kills : E.KillsComponents 1 :=
  fun v => Q.kill_bc v (P6.Three89.kills 1 _) (e_ram v)

/-- A local generator (dual to a minimal differential). -/
@[expose] def Generates {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : AV F) (v : A.toGS.Lie) : Prop :=
  A.localLie = Submodule.span (LocalInt F) {v}

private lemma e_aux :
    ∃ b : Basis (Fin 1) K E.toGS.Lie,
      b 0 = Q.toGS.lieExtend K (-Y.dg (P6.Three89.W 1)) ∧
      ∀ v : FPlace K, Generates (E.locAV v) (E.toGS.lieExtend v.Completion (b 0)) := by
  obtain ⟨b, be, h⟩ := basis_global (P6.Three89.minimal 1)
  let bk : Basis Unit K E.toGS.Lie := Q.toGS.lieBasisOver K b
  have eq : bk () = Q.toGS.lieExtend K (b ()) := GS.lieBasisOver_apply ..
  refine ⟨bk.reindex (Equiv.ofUnique Unit (Fin 1)), ?_, ?_⟩
  · simpa [Basis.reindex_apply, be] using eq
  intro v
  have g (p : Nat.Primes) :
      (Q.locAV p).localLie =
        Submodule.span (LocalInt ℚ_[p]) (Q.toGS.lieExtend ℚ_[p] '' {b ()}) := by
    refine (Neron.Impl.basis_spans p Q h).symm.trans (congrArg _ ?_)
    rw [Set.range_unique, Set.image_singleton, GS.lieBasisOver_apply]
    rfl
  have k := Q.localLie_span_bc v (e_ram v) {b ()} (g _)
  rw [Set.image_singleton, Set.image_singleton] at k
  simp only [Basis.reindex_apply]
  change Generates (E.locAV v) (E.toGS.lieExtend v.Completion (bk ()))
  rw [eq]
  exact k

def e := e_aux.choose

lemma speed :
    (e 0 : E.toGS.Lie) = Q.toGS.lieExtend K (-Y.dg (P6.Three89.W 1)) :=
  e_aux.choose_spec.1

lemma e_gen (v : FPlace K) :
    Generates (E.locAV v) (E.toGS.lieExtend v.Completion (e 0)) :=
  e_aux.choose_spec.2 v

private lemma ττ : τ * τ = 1 := by
  refine (either _).resolve_right (fun h => τ_ne ?_)
  exact mul_left_cancel (a := τ) (by rw [h, mul_one])

open scoped Classical in
private def χ : Gal(H/K) →* ℤˣ where
  toFun σ := if σ = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro σ g
    rcases either σ with rfl|rfl <;> rcases either g with rfl|rfl <;> simp [ττ, τ_ne]

private def twist := (VII.exists_form E χ).some

def B : AV K := twist.B

/-- Twist isomorphism over H. -/
def φ : B.toGS.bc (algebraMap K H) ≅ E.toGS.bc (algebraMap K H) :=
  twist.φ

lemma twist_sign : φ.hom.gal τ = -φ.hom := by
  have h : φ.hom.gal τ = (χ τ : ℤ) • φ.hom := twist.gal τ
  simpa [χ, τ_ne] using h

private lemma desc :
    ∃ y : B.toGS.Lie,
      GS.lieEquiv φ (B.toGS.lieExtend H y) = t • E.toGS.lieExtend H (e 0) := by
  let x := (GS.lieEquiv φ).symm (t • E.toGS.lieExtend H (e 0))
  have hx : φ.hom.lie x = t • E.toGS.lieExtend H (e 0) :=
    (GS.lieEquiv φ).apply_symm_apply _
  have hi : τ • x = x := by
    apply (GS.lieEquiv φ).injective
    apply neg_injective
    have h := φ.hom.gal_lie_smul τ x
    rw [twist_sign, hx, GS.smul_smul_lie, GS.smul_lieExtend, τ_t, neg_smul, ← hx] at h
    simpa using h
  have hm : x ∈ Set.range (B.toGS.lieExtend H) := by
    rw [GS.mem_range_lieExtend]
    intro u
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    rcases either σ with rfl|rfl
    · rfl
    · exact ((B.toGS.lieDualOver_lieMapOver u τ.toAlgHom x).symm.trans
        (congrArg (B.toGS.lieDualOver H u) hi))
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, by rw [hy]; exact hx⟩

private lemma b_aux :
    ∃ b : Basis (Fin 1) K B.toGS.Lie,
      GS.lieEquiv φ (B.toGS.lieExtend H (b 0)) = t • E.toGS.lieExtend H (e 0) := by
  obtain ⟨y, h⟩ := desc
  have n : y ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, ← GS.lieBasisOver_apply] at h
    exact smul_ne_zero t_ne ((E.toGS.lieBasisOver H e).ne_zero _) h.symm
  have d : finrank K B.toGS.Lie = 1 := by
    rw [← B.toGS.finrank_lieOver (S := H), (GS.lieEquiv φ).finrank_eq,
      finrank_eq_card_basis (E.toGS.lieBasisOver H e), Fintype.card_fin]
  have li : LinearIndependent K (fun _ : Fin 1 => y) :=
    linearIndependent_unique_iff.mpr n
  exact ⟨Basis.mk li ((li.span_eq_top_of_card_eq_finrank (by simp [d])).ge), by simpa using h⟩

def b := b_aux.choose

lemma transport_eq :
    GS.lieEquiv φ (B.toGS.lieExtend H (b 0)) = t • E.toGS.lieExtend H (e 0) :=
  b_aux.choose_spec

lemma transport {R : Type} [CommRing R] (f : K →+* R) (g : H →+* R)
    (h : f = g.comp (algebraMap K H)) :
    ∃ i : B.toGS.bc f ≅ E.toGS.bc f,
      GS.lieEquiv i (B.toGS.lieBaseChange f (b 0)) = g t • E.toGS.lieBaseChange f (e 0) := by
  subst f
  refine ⟨(GS.baseChange g).mapIso φ, ?_⟩
  rw [← B.toGS.lieMap_lieBaseChange (f := algebraMap K H) g rfl]
  change (φ.hom.bcMap g rfl).lie _ = _
  rw [φ.hom.bcMap_lie]
  rw [show φ.hom.lie (B.toGS.lieBaseChange (algebraMap K H) (b 0)) = _ from transport_eq,
    LinearMap.map_smulₛₗ]
  congr 1
  exact E.toGS.lieMap_lieBaseChange g rfl _

/-! ### Local generators and components -/

section

variable {F L : Type} [NontriviallyNormedField F] [LocalFld F]
    [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L]

lemma Generates.mem_iff {A : AV F} {x : A.toGS.Lie} (h : Generates A x) (n : x ≠ 0) (c : F) :
    c • x ∈ A.localLie ↔ ‖c‖ ≤ 1 := by
  rw [h, Submodule.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ => (smul_left_injective F n (show (y : F) • x = _ from hy)) ▸ y.2,
    fun h => ⟨⟨_, h⟩, rfl⟩⟩

lemma Generates.norm {A : AV F} {x : A.toGS.Lie} (h : Generates A x) (n : x ≠ 0) {c : F}
    (g : Generates A (c • x)) : ‖c‖ = 1 := by
  have le := (h.mem_iff n c).mp (by rw [g]; exact Submodule.mem_span_singleton_self _)
  have m := Submodule.mem_span_singleton.mp (g ▸
    (show x ∈ A.localLie by rw [h]; exact Submodule.mem_span_singleton_self _))
  obtain ⟨y, hy⟩ := m
  have eq := smul_left_injective F n (show ((y : F)*c) • x = (1 : F) • x by rw [one_smul, mul_smul]; exact hy)
  exact le.antisymm (by simpa [← norm_mul, eq] using
    mul_le_mul_of_nonneg_right (show ‖(y : F)‖ ≤ 1 from y.2) (norm_nonneg c))

private lemma Generates.iso {A B : AV F} (i : A.toGS ≅ B.toGS)
    {x : A.toGS.Lie} (h : Generates A x) :
    Generates B ((GS.lieEquiv i) x) := by
  let f := (GS.lieEquiv i).restrictScalars (LocalInt F)
  have eq : B.localLie = A.localLie.map f.toLinearMap := by
    ext y
    exact ⟨fun hy => ⟨f.symm y, B.lie_mem_localLie A i.inv hy, f.apply_symm_apply y⟩,
      by rintro ⟨z,hz,rfl⟩; exact A.lie_mem_localLie B i.hom hz⟩
  rw [Generates, eq, h, Submodule.map_span, Set.image_singleton]
  rfl

private lemma Generates.bc {A : AV F} (r : localRam F L = 1)
    {x : A.toGS.Lie} (h : Generates A x) :
    Generates (A.bc (algebraMap F L)) (A.toGS.lieExtend L x) := by
  rw [Generates, A.localLie_bc_of_span L (.inr r) _ h, Set.image_singleton]

open scoped LocalIntAlgebra in
private lemma local_compare (A B : AV F) (r : localRam F L = 1)
    (x : A.toGS.Lie) (y : B.toGS.Lie)
    (hx : x ≠ 0) (gx : Generates A x) (conn : A.special.GeomConnected)
    (i : B.toGS.bc (algebraMap F L) ≅ A.toGS.bc (algebraMap F L))
    (d : L) (sq : d ^ 2 = 5)
    (hy : GS.lieEquiv i (B.toGS.lieExtend L y) = d • A.toGS.lieExtend L x) :
    B.special.GeomConnected ∧
    ∀ c : F, Generates B (c • y) → ‖c‖ ^ 2 * ‖(5 : F)‖ = 1 := by
  constructor
  · have := GS.GeomConnected.of_iso
      (B.special_bc L (.inr r) ≪≫ AV.specialIso (B.bc _) (A.bc _) i ≪≫ (A.special_bc L (.inr r)).symm)
    exact GS.GeomConnected.of_bc _ (algebraMap (LocalRes F) (LocalRes L))
  · intro c g
    have ge : Generates (A.bc (algebraMap F L))
        ((algebraMap F L c * d) • A.toGS.lieExtend L x) := by
      rw [mul_smul, ← hy, ← map_smul]
      have eq : B.toGS.lieExtend L (c • y) = algebraMap F L c • B.toGS.lieExtend L y :=
        (B.toGS.lieBaseChange _).map_smulₛₗ ..
      rw [← eq]
      exact Generates.iso (A := B.bc (algebraMap F L)) (B := A.bc (algebraMap F L)) i (g.bc r)
    have n := (gx.bc r).norm (by
      intro h; apply hx
      exact A.toGS.lieExtend_injective L (h.trans (map_zero _).symm)) ge
    rw [← norm_algebraMap' L c, ← norm_algebraMap' L (5:F), map_ofNat, ← sq,
      norm_pow, ← mul_pow, ← norm_mul, n, one_pow]

end

private lemma gauge (v : FPlace K) :
    (B.locAV v).special.GeomConnected ∧
    ∀ c : v.Completion,
      Generates (B.locAV v) (c • B.toGS.lieExtend v.Completion (b 0)) →
      ‖c‖ ^ 2 * ‖(5 : v.Completion)‖ = 1 := by
  obtain ⟨w, hw⟩ := FPlace.below_surjective K H v
  let := w.completionAlg hw
  have ht := w.isCompletionTower hw
  let j := algebraMap v.Completion w.Completion
  let g := algebraMap H w.Completion
  obtain ⟨i, hi⟩ := transport (j.comp (algebraMap K v.Completion)) g
    (RingHom.ext ht.comm_fin)
  have ne : E.toGS.lieExtend v.Completion (e 0) ≠ 0 := by
    rw [← GS.lieBasisOver_apply]; exact Basis.ne_zero _ _
  apply local_compare (E.locAV v) (B.locAV v) (ht.localRam_eq.trans (unram w)) _ _
    ne (e_gen v) (e_kills v).geomConnected i (g t) (by rw [← map_pow, t_sq, map_ofNat])
  rw [← B.toGS.lieMap_lieBaseChange j rfl, ← E.toGS.lieMap_lieBaseChange j rfl] at hi
  exact hi

lemma components (v : FPlace K) :
    (E.locAV v).special.GeomConnected ∧ (B.locAV v).special.GeomConnected :=
  ⟨(e_kills v).geomConnected, (gauge v).1⟩

theorem minimal_norm (v : FPlace K) (c : v.Completion)
    (h : Generates (B.locAV v) (c • B.toGS.lieExtend v.Completion (b 0))) :
    ‖c‖ ^ 2 * ‖(5 : v.Completion)‖ = 1 := (gauge v).2 c h

theorem no_global_minimal (y : B.toGS.Lie) :
    ¬ ∀ v : FPlace K, Generates (B.locAV v) (B.toGS.lieExtend v.Completion y) := by
  let x := b.repr y 0
  have e : x • b 0 = y := by simpa [x] using b.sum_repr y
  intro h
  have eq (v : FPlace K) := minimal_norm v (algebraMap K v.Completion x) (by
    have t := h v
    rw [← e] at t
    rwa [show B.toGS.lieExtend v.Completion (x • b 0) = _ from
      (B.toGS.lieBaseChange (algebraMap K v.Completion)).map_smulₛₗ x _] at t)
  have n : x ≠ 0 := by intro g; simpa [g] using eq v5
  apply no_uniformizer x⁻¹ (inv_ne_zero n)
  intro v
  rw [map_inv₀, norm_inv, inv_pow]
  exact inv_eq_of_mul_eq_one_right (eq v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing
