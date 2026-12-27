module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Statement

/-!
# Homogeneous columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Filter Common Simplex
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {R : Type} [CommRing R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : CRep R G} {n : ℕ}

abbrev Col (M : CRep R G) (n : ℕ) := C(Fin (n+1) → G, M)

def spin (M : CRep R G) (g : G) : Col M n →+ Col M n where
  toFun b := ⟨fun x => M.ρ g (b (fun i => x i * g)), by fun_prop⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma spin_apply (b : Col M n) (g : G) (x) :
    spin M g b x = M.ρ g (b (fun i => x i * g)) := rfl

lemma spin_one (b : Col M n) : spin M 1 b = b := by ext; simp [spin_apply]

lemma spin_mul (b : Col M n) (g h : G) : spin M (g*h) b = spin M g (spin M h b) := by
  ext; simp [spin_apply, mul_assoc]

lemma spin_cont (b : Col M n) : Continuous (fun g => spin M g b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [spin_apply]
  fun_prop

def holds (b : Col M n) : Subgroup G where
  carrier := {g | spin M g b = b}
  mul_mem' hg hh := (spin_mul _ _ _).trans ((congrArg _ hh).trans hg)
  one_mem' := spin_one b
  inv_mem' {g} hg := by
    change spin M g⁻¹ b = b
    nth_rw 1 [← hg]
    rw [← spin_mul, inv_mul_cancel, spin_one]

section discrete
variable [CompactSpace G] [DiscreteTopology M]

lemma disc_col : DiscreteTopology (Col M n) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [show ({0} : Set (Col M n)) = {b : Col M n | Set.MapsTo b Set.univ {0}} from ?_]
  · exact _root_.ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _)
  · ext; simp [Set.MapsTo, DFunLike.ext_iff]

lemma holds_open (b : Col M n) : IsOpen (holds b : Set G) := by
  have := disc_col (M := M) (n := n)
  exact (isOpen_discrete {b}).preimage (spin_cont b)

lemma spin_finite (b : Col M n) : (Set.range (fun g => spin M g b)).Finite := by
  have := disc_col (M := M) (n := n)
  exact (isCompact_range (spin_cont b)).finite_of_discrete

end discrete

def Fixed (H : Subgroup G) (b : Col M n) : Prop := ∀ g ∈ H, spin M g b = b

def step : Col M n →+ Col M (n+1) where
  toFun b := ⟨δ b, by unfold δ; fun_prop⟩
  map_zero' := ContinuousMap.ext (congrFun δ_zero)
  map_add' b c := ContinuousMap.ext (congrFun (δ_add b c))

omit [IsTopologicalGroup G] in
lemma step_apply (b : Col M n) (x) : step b x = δ b x := rfl

omit [IsTopologicalGroup G] in
lemma step_step (b : Col M n) : step (step b) = 0 :=
  ContinuousMap.ext (congrFun (δ_sq b))

lemma step_spin (b : Col M n) (g : G) : step (spin M g b) = spin M g (step b) := by
  ext x
  rw [step_apply, spin_apply, step_apply]
  exact δ_map (M.ρ g) (fun y => b (fun i => y i * g)) x

def ch (f : M ⟶ N) : Col M n →+ Col N n where
  toFun b := ⟨fun x => f (b x), by fun_prop⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero f.hom
  map_add' _ _ := ContinuousMap.ext fun _ => map_add f.hom _ _

omit [IsTopologicalGroup G] in
lemma ch_apply (f : M ⟶ N) (b : Col M n) (x) : ch f b x = f (b x) := rfl

lemma ch_spin (f : M ⟶ N) (b : Col M n) (g : G) :
    ch f (spin M g b) = spin N g (ch f b) :=
  ContinuousMap.ext fun _ => f.comm g _

omit [IsTopologicalGroup G] in
lemma step_ch (f : M ⟶ N) (b : Col M n) : step (ch f b) = ch f (step b) :=
  ContinuousMap.ext fun _ => δ_map f.hom b _

section
variable {H : Subgroup G} {b c : Col M n}

lemma fixed_zero : Fixed H (0 : Col M n) := fun _ _ => map_zero _

lemma Fixed.sub (hb : Fixed H b) (hc : Fixed H c) : Fixed H (b-c) :=
  fun g hg => by rw [map_sub, hb g hg, hc g hg]

lemma Fixed.ch (hb : Fixed H b) (f : M ⟶ N) : Fixed H (ch f b) :=
  fun g hg => by rw [← ch_spin, hb g hg]

lemma Fixed.step (hb : Fixed H b) : Fixed H (step b) :=
  fun g hg => by rw [← step_spin, hb g hg]

lemma Fixed.le (hb : Fixed H b) {K : Subgroup G} (h : K ≤ H) : Fixed K b :=
  fun g hg => hb g (h hg)

end

lemma spin_fixed_iff (b : Col M n) (g : G) :
    spin M g b = b ↔ ∀ x, b (fun i => x i * g) = M.ρ g⁻¹ (b x) := by
  rw [DFunLike.ext_iff]
  simp only [spin_apply]
  constructor
  · intro h x
    rw [← h x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · intro h x
    rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

def homg : M.Cochain n →+ Col M n where
  toFun z := (M.homogenize n z).val
  map_zero' := congrArg Subtype.val (map_zero (M.homogenize n))
  map_add' _ _ := congrArg Subtype.val (map_add (M.homogenize n) _ _)

lemma homg_inj : Function.Injective (homg (M := M) (n := n)) :=
  fun _ _ h => (M.homogenize n).injective (Subtype.ext h)

lemma spin_homg (z : M.Cochain n) (g : G) : spin M g (homg z) = homg z :=
  (spin_fixed_iff ..).mpr fun x => (M.homogenize n z).property x g

lemma fixed_homg (z : M.Cochain n) (H : Subgroup G) : Fixed H (homg z) :=
  fun g _ => spin_homg _ g

lemma exists_homg (b : Col M n) (hb : ∀ g, spin M g b = b) :
    ∃ z : M.Cochain n, homg z = b := by
  obtain ⟨z,h⟩ := (M.homogenize n).surjective
    ⟨b,fun x g => (spin_fixed_iff ..).mp (hb g) x⟩
  exact ⟨z, congrArg Subtype.val h⟩

lemma step_homg (z : M.Cochain n) : step (homg z) = homg (M.d n z) :=
  (congrArg Subtype.val (CRep.homogenize_d z)).symm

lemma homg_map (f : M ⟶ N) (z : M.Cochain n) :
    homg (CRep.mapCochain (ContinuousMonoidHom.id G) (M := M) f n z) = ch f (homg z) :=
  congrArg Subtype.val (CRep.homogenize_map (ContinuousMonoidHom.id G) (M := M) f z)

section low

lemma homg_edge (z : M.Cochain 1) (g : G) : homg z ![1,g⁻¹] = z (fun _ => g) := by
  have e : CRep.steps ![1,g⁻¹] = fun _ => g := by
    funext i; fin_cases i; simp [CRep.steps]
  simpa [e] using! CRep.homogenize_apply z ![1,g⁻¹]

omit [IsTopologicalGroup G] in
lemma step_vertex (c : Col M 0) (x) :
    step c x = c (fun _ => x 1) - c (fun _ => x 0) := by
  simp [step_apply, δ, Fin.sum_univ_two, sub_eq_add_neg]
  congr 3 <;> funext i <;> fin_cases i <;> rfl

omit [IsTopologicalGroup G] in
lemma step_loop (b : Col M 1) : step b (fun _ => 1) = b ![1,1] := by
  simp [step_apply, δ, Fin.sum_univ_three, Function.comp_def]
  congr 1; funext i; fin_cases i <;> rfl

def aug : M →+ Col M 0 where
  toFun := ContinuousMap.const _
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsTopologicalGroup G] in
lemma step_aug (x : M) : step (aug x) = 0 := by ext; rw [step_vertex]; exact sub_self x

lemma spin_aug (x : M) (g : G) : spin M g (aug x) = aug (M.ρ g x) := rfl

omit [IsTopologicalGroup G] in
lemma aug_inj : Function.Injective (aug (M := M)) :=
  fun _ _ h => DFunLike.congr_fun h (fun _ => 1)

omit [IsTopologicalGroup G] in
lemma vertex_ext {c d : Col M 0} (h : step c = step d) (g : G)
    (h' : c (fun _ => g) = d (fun _ => g)) : c = d := by
  ext x
  have := DFunLike.congr_fun h ![g,x 0]
  rw [step_vertex, step_vertex] at this
  change c (fun _ => x 0) - c (fun _ => g) = d (fun _ => x 0) - d (fun _ => g) at this
  rw [h', show (fun _ => x 0) = x by funext i; fin_cases i; rfl] at this
  exact sub_left_inj.mp this

omit [IsTopologicalGroup G] in
lemma exists_aug {c : Col M 0} (h : step c = 0) : ∃ x, aug x = c :=
  ⟨_, vertex_ext ((step_aug _).trans h.symm) 1 rfl⟩

omit [IsTopologicalGroup G] in
lemma contract {b : Col M 1} (h : step b = 0) (x : M) :
    ∃ c, step c = b ∧ c (fun _ => 1) = x := by
  let c : Col M 0 := ⟨fun y => b (Fin.cons 1 y), by fun_prop⟩
  refine ⟨c + aug (x - c (fun _ => 1)), ?_, add_sub_cancel ..⟩
  rw [map_add, step_aug, add_zero]
  ext y
  have := DFunLike.congr_fun h (Fin.cons 1 y)
  rw [step_apply, δ_cons] at this
  exact (sub_eq_zero.mp this).symm

lemma spin_vertex_iff {c d : Col M 0} (g : G) (h : spin M g (step c) = step d) :
    spin M g c = d ↔ step d ![1,g⁻¹] = M.ρ g (c (fun _ => 1)) - d (fun _ => 1) := by
  rw [step_vertex]
  change spin M g c = d ↔ d (fun _ => g⁻¹) - d (fun _ => 1) = _
  rw [sub_left_inj, show M.ρ g (c (fun _ => 1)) = spin M g c (fun _ => g⁻¹) by
    simp [spin_apply]]
  exact ⟨fun e => by rw [e],
    fun e => vertex_ext ((step_spin ..).trans h) g⁻¹ e.symm⟩

lemma has_primitive_iff {H : Subgroup G} {b : Col M 1} (hb : Fixed H b) (h : step b = 0) :
    (∃ c, Fixed H c ∧ step c = b) ↔ ∃ x, ∀ g ∈ H, b ![1,g⁻¹] = M.ρ g x - x := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_, fun g hg => (spin_vertex_iff g (hb g hg)).mp (hc g hg)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨c,rfl,rfl⟩ := contract h x
    exact ⟨c, fun g hg => (spin_vertex_iff g (hb g hg)).mpr (hx g hg), rfl⟩

end low

section cut
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)

def cut : Col M n →+ Col (M.res φ) n where
  toFun b := ⟨fun x => b (φ ∘ x), by
    change Continuous (fun x : Fin (n+1) → H => b (fun i => φ (x i))); fun_prop⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma cut_step (b : Col M n) : cut φ (step b) = step (cut φ b) := rfl

lemma cut_homg (z : M.Cochain n) :
    cut φ (homg z) = homg (CRep.mapCochain φ (𝟙 _) n z) :=
  (congrArg Subtype.val (CRep.homogenize_map φ (𝟙 _) z)).symm

lemma spin_cut (b : Col M n) (h : H) :
    spin (M.res φ) h (cut φ b) = cut φ (spin M (φ h) b) := by
  ext x
  change M.ρ _ (b (fun i => φ (x i * h))) = _
  simp only [map_mul]; rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma cut_edge (b : Col M 1) (h : H) :
    cut φ b ![1,h⁻¹] = b ![1,(φ h)⁻¹] := by
  refine congrArg b (show φ ∘ ![1,h⁻¹] = _ from ?_)
  funext i; fin_cases i <;> simp

omit [IsTopologicalGroup H] in
private lemma via_prism (z : Col M (n+1)) (dz : step z = 0)
    (hz : ∀ h, spin M (φ h) z = z)
    (u : G → G) (cu : Continuous u) (hu : ∀ x h, u (x * φ h) = u x * φ h) :
    ∃ b : Col M n, (∀ h, spin M (φ h) b = b) ∧
      ∀ x, step b x = z x - z (u ∘ x) := by
  refine ⟨⟨prism u id z, ?_⟩, fun h => (spin_fixed_iff ..).mpr fun x => ?_, fun x => ?_⟩
  · exact continuous_prism u id cu continuous_id (f := fun _ => z)
      (z.continuous.comp continuous_snd) continuous_id
  · exact prism_natural u id u id (· * φ h) (· * φ h) (fun g => hu g h) (fun _ => rfl)
      (M.ρ (φ h)⁻¹).toAddMonoidHom z z ((spin_fixed_iff ..).mp (hz h)) x
  · have zero : prism u id (δ z) x = 0 := by
      have e : δ z = 0 := congrArg DFunLike.coe dz
      rw [e, ← sub_self (0 : (Fin (n+1+1+1) → G) → M), prism_sub, sub_self]
    have := prism_δ u id z x
    rw [zero, zero_add] at this
    exact this

/-- Extend a primitive along a subgroup admitting a continuous equivariant slice. -/
lemma prolong (z : Col M (n+1)) (dz : step z = 0) (hz : ∀ h, spin M (φ h) z = z)
    (a : Col (M.res φ) n) (da : step a = cut φ z) (ha : ∀ h, spin (M.res φ) h a = a)
    (r : G → H) (cr : Continuous r) (hr : ∀ x h, r (x * φ h) = r x * h)
    (hr' : ∀ h, r (φ h) = h) :
    ∃ b : Col M n, (∀ h, spin M (φ h) b = b) ∧ step b = z ∧ cut φ b = a := by
  obtain ⟨b,hb,db⟩ := via_prism φ z dz hz (φ ∘ r) (φ.continuous.comp cr)
    (fun x h => by simp [hr])
  let c := a - cut φ b
  have dc : step c = cut φ z := by
    rw [show c = a - _ from rfl, map_sub, da, ← cut_step]
    have e : cut φ (step b) = 0 := by
      ext x; change step b (φ ∘ x) = 0
      simp [db, Function.comp_def, hr']
    rw [e, sub_zero]
  let d : Col M n := ⟨fun x => c (fun i => r (x i)), by
    exact c.continuous.comp (continuous_pi fun _ => cr.comp (continuous_apply _))⟩
  refine ⟨d + b, fun h => ?_, ?_, ?_⟩
  · have ec : spin (M.res φ) h c = c := by rw [map_sub, ha, spin_cut, hb]
    rw [map_add, hb]
    congr 1
    ext x
    change M.ρ (φ h) (c (fun i => r (x i * φ h))) = _
    simp only [hr]
    exact DFunLike.congr_fun ec (r ∘ x)
  · ext x
    have e : step d x = z ((φ ∘ r) ∘ x) := DFunLike.congr_fun dc (r ∘ x)
    rw [map_add, ContinuousMap.add_apply, db, e, add_sub_cancel]
  · have e : cut φ d = c := by
      ext x; change c (fun i => r (φ (x i))) = _
      simp [hr']
    rw [map_add, e, sub_add_cancel]

end cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
