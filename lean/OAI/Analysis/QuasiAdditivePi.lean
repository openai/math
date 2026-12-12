module

public import OAI.Analysis.QuasiAdditive

/-!
# Finite products and sums of quasi-additive maps
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis

namespace Scale

variable {ι J : Type*} {s : Scale ι}
  {X : ι → Type*} {Y : J → ι → Type*} {Z : J → ι → Type*}

private theorem thin_pi [Finite J] {f : ∀ j i, X i → Y j i} (h : ∀ j, s.Thin (f j)) :
    s.Thin (fun i x j => f j i x) := by
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    let d (i) : (∀ j, Y (e j) i) ≃ (∀ j, Y j i) := Equiv.piCongrLeft (fun j => Y j i) e
    exact ((ih (Y := Y ∘ e) (f := fun j => f (e j)) fun j => h (e j)).comp_left
      (fun i => d i)).congr (fun i x => (d i).apply_symm_apply (fun j => f j i x))
  | h_empty =>
    exact (Thin.const (fun i j => j.elim : ∀ i j, Y j i)).congr
      fun _ _ => Subsingleton.elim _ _
  | @h_option α _ ih =>
    let d (i) : (∀ j, Y j i) ≃ _ := Equiv.piOptionEquivProd
    exact (((h none).pair (ih (Y := Y ∘ some) (f := fun j => f (some j))
      fun j => h (some j))).comp_left (fun i => (d i).symm)).congr
      fun i x => (d i).symm_apply_apply (fun j => f j i x)

theorem Thin.pi [Finite J] {f : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.Thin (fun i x => f i x j)) : s.Thin f :=
  thin_pi (f := fun j i x => f i x j) h

theorem Thin.evalj {f : ∀ i, X i → ∀ j, Y j i} (hf : s.Thin f) (j : J) :
    s.Thin (fun i x => f i x j) :=
  hf.comp_left (fun _ y => y j)

theorem Thin.piMap [Finite J] {f : ∀ j i, Y j i → Z j i}
    (hf : ∀ j, s.Thin (f j)) :
    s.Thin (fun i (y : ∀ j, Y j i) j => f j i (y j)) :=
  Thin.pi fun j => (hf j).comp_right (fun i (y : ∀ j, Y j i) => y j)

section

variable [∀ j i, AddCommGroup (Y j i)]

theorem Near.pi [Finite J] {f g : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.Near (fun i x => f i x j) (fun i x => g i x j)) : s.Near f g :=
  Thin.pi h

theorem Near.evalj {f g : ∀ i, X i → ∀ j, Y j i} (hf : s.Near f g) (j : J) :
    s.Near (fun i x => f i x j) (fun i x => g i x j) :=
  hf.thin_sub.evalj j

theorem Near.piMap [Finite J] {f g : ∀ j i, Z j i → Y j i}
    (hf : ∀ j, s.Near (f j) (g j)) :
    s.Near (fun i (z : ∀ j, Z j i) j => f j i (z j)) (fun i z j => g j i (z j)) :=
  .pi fun j => (hf j).comp_right (fun i (z : ∀ j, Z j i) => z j)

theorem QuasiAdditive.proj (j : J) : s.QuasiAdditive (fun i (y : ∀ j, Y j i) => y j) :=
  .of_additive fun _ _ _ => rfl

theorem QuasiAdditive.single [DecidableEq J] (j : J) :
    s.QuasiAdditive (fun i (x : Y j i) => (Pi.single j x : ∀ j, Y j i)) :=
  .of_additive fun i => Pi.single_add (f := fun j => Y j i) j

variable [∀ i, AddCommGroup (X i)]

theorem QuasiAdditive.pi [Finite J] {f : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.QuasiAdditive (fun i x => f i x j)) : s.QuasiAdditive f :=
  Near.pi h

theorem QuasiAdditive.evalj {f : ∀ i, X i → ∀ j, Y j i} (hf : s.QuasiAdditive f) (j : J) :
    s.QuasiAdditive (fun i x => f i x j) :=
  (QuasiAdditive.proj (Y := Y) j).comp hf

theorem QuasiAdditive.piMap [Finite J] [∀ j i, AddCommGroup (Z j i)] {f : ∀ j i, Y j i → Z j i}
    (hf : ∀ j, s.QuasiAdditive (f j)) :
    s.QuasiAdditive (fun i (y : ∀ j, Y j i) j => f j i (y j)) :=
  .pi fun j => (hf j).comp (.proj (Y := Y) j)

end

variable {W : ι → Type*}

theorem Thin.sum [∀ i, AddCommMonoid (W i)] {f : ∀ i, X i → J → W i} {t : Finset J}
    (h : ∀ j ∈ t, s.Thin (fun i x => f i x j)) :
    s.Thin (fun i x => ∑ j ∈ t, f i x j) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Thin.zero (s := s) (X := X) (Y := W)
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [∀ i, AddCommGroup (W i)]

theorem Near.sum {f g : ∀ i, X i → J → W i} {t : Finset J}
    (h : ∀ j ∈ t, s.Near (fun i x => f i x j) (fun i x => g i x j)) :
    s.Near (fun i x => ∑ j ∈ t, f i x j) (fun i x => ∑ j ∈ t, g i x j) := by
  simp only [Near, ← Finset.sum_sub_distrib]
  exact Thin.sum h

variable [∀ i, AddCommGroup (X i)]

theorem QuasiAdditive.sum {f : ∀ i, X i → J → W i} {t : Finset J}
    (h : ∀ j ∈ t, s.QuasiAdditive (fun i x => f i x j)) :
    s.QuasiAdditive (fun i x => ∑ j ∈ t, f i x j) := by
  simp only [QuasiAdditive, ← Finset.sum_add_distrib]
  exact Near.sum h

theorem QuasiAdditive.map_sum {f : ∀ i, X i → W i} (hf : s.QuasiAdditive f)
    {V : ι → Type*} (t : Finset J) (x : ∀ i, V i → J → X i) :
    s.Near (fun i v => f i (∑ j ∈ t, x i v j)) (fun i v => ∑ j ∈ t, f i (x i v j)) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Thin.const _).near Thin.zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf.map_add (fun i v => x i v a) (fun i v => ∑ j ∈ t, x i v j)).trans
      ((Near.refl _).add ih)

/-- A quasi-additive map on a product agrees with the sum of its columns,
modulo a map with thin range. -/
theorem QuasiAdditive.columns [Fintype J] [DecidableEq J] [∀ j i, AddCommGroup (Y j i)]
    {f : ∀ i, (∀ j, Y j i) → W i} (hf : s.QuasiAdditive f) :
    s.Near f (fun i y => ∑ j, f i (Pi.single j (y j))) := by
  simpa only [Finset.univ_sum_single] using
    hf.map_sum Finset.univ (fun i (y : ∀ j, Y j i) j => Pi.single j (y j))

end Scale
end OAI.Analysis
