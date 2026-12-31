module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelWorld
import OAI.Geometry.PlaneColoring.PhaseSymmetries

/-!
# World symmetries
-/

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

open Words Set Filter
open scoped ComplexConjugate

lemma residue_rho (k w) : residue (rho k w) = residue w := by
  ext
  simp only [residue, mem_ofPred, rho_apply]
  refine and_congr .rfl ((Equiv.addRight k).exists_congr fun j => ?_)
  simp [add_right_comm]

lemma residue_mirror (w) : residue (mirror w) = residue w := by
  ext
  simp only [residue, mem_ofPred, mirror_apply]
  refine and_congr .rfl ((Equiv.neg Hex).exists_congr fun j => ?_)
  rw [neg_add, show -(3 : Hex) = 3 from rfl]
  rfl

lemma residue_rename (σ : Equiv.Perm Color) (w) (p : Palette) :
    p.image σ ∈ residue (rename σ w) ↔ p ∈ residue w := by
  have hc (q : Palette) : (q.image σ)ᶜ = qᶜ.image σ := by ext a; obtain ⟨a,rfl⟩ := σ.surjective a; simp
  simp only [residue, mem_ofPred, rename_apply, Finset.card_image_of_injective _ σ.injective,
    ← Finset.image_union, hc, Finset.image_inj σ.injective]

namespace World

variable (W : World)

private lemma transfer (W' : World) (f : Equiv.Perm Word) (θ τ)
    (h : ∀ w, W'.H.plot W'.x τ (f w) ↔ W.H.plot W.x θ w)
    (p : ∀ w, W'.project (f w) = f (W.project w)) (w) :
    W'.plot τ (f w) ↔ W.plot θ w := by
  unfold plot
  simp only [Plot.map]
  rw [f.surjective.exists]
  simp only [h, p, Equiv.apply_eq_iff_eq]

lemma plot_add (θ w) (k : ℤ) : W.plot (θ + k) (rho k w) ↔ W.plot θ w :=
  W.transfer W (rho k) θ _ (fun _ => W.H.plot_add W.x ..) (fun _ => rfl) w

lemma cl_add (θ w) (k : ℤ) (t) :
    rho k w ∈ W.plot.cl (θ + k) t ↔ w ∈ W.plot.cl θ t := by
  rw [Plot.mem_cl_iff, ← map_add_germ, frequently_map, Plot.mem_cl_iff]
  simp only [plot_add]

lemma ord_add (θ) (k : ℤ) : W.ord (θ + k) ↔ W.ord θ := by
  unfold ord
  exact ⟨fun h => by simpa using h.add (-k), fun h => h.add k⟩

lemma plot_add_hex (θ w) (k : Hex) : W.plot (θ + k.val) (rho k w) ↔ W.plot θ w := by
  simpa using W.plot_add θ w k.val

lemma cl_add_hex (θ w) (k : Hex) (t) :
    rho k w ∈ W.plot.cl (θ + k.val) t ↔ w ∈ W.plot.cl θ t := by
  simpa using W.cl_add θ w k.val t

lemma ord_add_hex (θ) (k : Hex) : W.ord (θ + k.val) ↔ W.ord θ := by
  simpa using W.ord_add θ k.val

lemma plot_add_one (θ w) : W.plot (θ + 1) (rho 1 w) ↔ W.plot θ w := by
  simpa using W.plot_add θ w 1

lemma cl_add_one (θ w t) : rho 1 w ∈ W.plot.cl (θ + 1) t ↔ w ∈ W.plot.cl θ t := by
  simpa using W.cl_add θ w 1 t

lemma actual_rho (k w) : rho k w ∈ W.actual ↔ w ∈ W.actual := by
  symm
  exact (Equiv.addRight (k.val : ℝ)).exists_congr fun θ => (W.plot_add_hex θ w k).symm

/-- Reverse phase direction. -/
def reflect : World where
  H := W.H.reflect
  x := conj W.x
  full := by simp [W.full]
  proj := W.proj
  law p := by simpa [IsMin] using W.law p

lemma plot_reflect (θ w) : W.reflect.plot (-θ) (mirror w) ↔ W.plot θ w :=
  W.transfer W.reflect mirror θ _ (W.H.plot_reflect W.x θ) (fun _ => rfl) w

lemma cl_reflect (θ w t) :
    mirror w ∈ W.reflect.plot.cl (-θ) (!t) ↔ w ∈ W.plot.cl θ t := by
  rw [Plot.mem_cl_iff, ← map_neg_germ, frequently_map, Plot.mem_cl_iff]
  simp only [plot_reflect]

lemma ord_reflect (θ) : W.reflect.ord (-θ) ↔ W.ord θ := by
  simp only [ord, reflect]
  exact ⟨fun h => by simpa using h.reflect, fun h => h.reflect⟩

lemma actual_reflect (w) : mirror w ∈ W.reflect.actual ↔ w ∈ W.actual :=
  ((Equiv.neg ℝ).exists_congr fun θ => (W.plot_reflect θ w).symm).symm

lemma letters_reflect : W.reflect.letters = W.letters := by
  ext p
  simp only [letters, mem_ofPred]
  rw [mirror.surjective.exists]
  simp only [actual_reflect, mirror_apply]
  exact exists_congr fun _ => and_congr .rfl ((Equiv.neg Hex).exists_congr fun _ => .rfl)

lemma g_reflect : W.reflect.g = W.g := by rw [g, letters_reflect]; rfl

lemma r_reflect : W.reflect.r = W.r := by
  ext p
  simp only [r, mem_ofPred]
  rw [mirror.surjective.exists]
  simp only [actual_reflect, residue_mirror]

variable (σ : Equiv.Perm Color)

/-- Relabel system-wide including the choice of projection. -/
def relabel : World where
  H := W.H.relabel σ
  x := W.x
  full := by ext a; obtain ⟨a,rfl⟩ := σ.surjective a; simp [W.full]
  proj p := (W.proj (p.image σ.symm)).image σ
  law p := by
    have surj : Function.Surjective (fun q : Palette => q.image σ) :=
      fun q => ⟨q.image σ.symm, by ext; simp⟩
    obtain ⟨q,rfl⟩ := surj p
    have e : (q.image σ).image σ.symm = q := by ext; simp
    unfold IsMin
    intro h
    rw [surj.forall]
    simp only [Cover.letter_relabel, e, Finset.image_subset_image_iff σ.injective,
        Finset.image_inj σ.injective] at h ⊢
    exact W.law q h

lemma plot_relabel (θ w) : (W.relabel σ).plot θ (rename σ w) ↔ W.plot θ w := by
  refine W.transfer (W.relabel σ) (rename σ) θ θ (fun v => W.H.plot_relabel W.x θ v σ) ?_ w
  intro v
  funext k
  have e : ((v k).image σ).image σ.symm = v k := by ext; simp
  simp only [project, relabel, rename_apply, e]

lemma cl_relabel (θ w t) :
    rename σ w ∈ (W.relabel σ).plot.cl θ t ↔ w ∈ W.plot.cl θ t := by
  simp only [Plot.mem_cl_iff, plot_relabel]

lemma ord_relabel (θ) : (W.relabel σ).ord θ ↔ W.ord θ := by
  simp only [ord, relabel]
  exact ⟨fun h => by simpa using h.relabel σ.symm, fun h => h.relabel σ⟩

lemma actual_relabel (w) : rename σ w ∈ (W.relabel σ).actual ↔ w ∈ W.actual :=
  exists_congr fun θ => W.plot_relabel σ θ w

lemma letters_relabel (p : Palette) :
    p.image σ ∈ (W.relabel σ).letters ↔ p ∈ W.letters := by
  simp only [letters, mem_ofPred]
  rw [(rename σ).surjective.exists]
  simp only [actual_relabel, rename_apply, Finset.image_inj σ.injective]

lemma g_relabel (p : Palette) : p.image σ ∈ (W.relabel σ).g ↔ p ∈ W.g := by
  simp only [g, mem_ofPred, Finset.card_image_of_injective _ σ.injective, letters_relabel]

lemma r_relabel (p : Palette) : p.image σ ∈ (W.relabel σ).r ↔ p ∈ W.r := by
  simp only [r, mem_ofPred]
  rw [(rename σ).surjective.exists]
  simp only [actual_relabel, residue_rename]
