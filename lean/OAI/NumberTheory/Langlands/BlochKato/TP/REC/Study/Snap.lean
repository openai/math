module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study.Album

/-!
# Snap naturality and identification of the portrait
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study

open Scale Studio CX CX.Stream Crown Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)} [Fintype J]
variable {D : Type} {u : Ultrafilter D} {κ} (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
variable {s : Study E F J} {η : ℝ} {A : Set ℕ} {x x' y : ℕ} {m : ℝ≥0∞}

section

variable {R X Y Z : Type} [Ring R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

lemma ker_mod (f : X →ₗ[R] Y) {ι : Type} (b : ι → Submodule R Y) :
    ((⨅ i, b i).mkQ ∘ₗ f).ker = ⨅ i, (b i).comap f := by
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_iInf]

lemma ran (a : X →ₗ[R] Y) (surj : Surjective a) {b : Y →ₗ[R] Z} {c : X →ₗ[R] Z}
    (eq : ∀ x, b (a x) = c x) : c.range = b.range := by
  have e : b ∘ₗ a = c := LinearMap.ext eq
  rw [← e, LinearMap.range_comp, LinearMap.range_eq_top.mpr surj, Submodule.map_top]

private lemma quot (k : Submodule R X) (b : X →ₗ[R] Y) (surj : Surjective b)
    (eq : b.ker = k) :
    ∃ e : (X ⧸ k) ≃ₗ[R] Y, ∀ x, e (k.mkQ x) = b x := by
  subst k
  exact ⟨b.quotKerEquivOfSurjective surj, fun _ => rfl⟩

lemma iso_portrait {L : ℕ → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module R (L y)]
    {P : ∀ x y, Submodule R (L x × L y)} {p : ∀ y, Y →ₗ[R] L y} {k}
    (n : Negative P p k) (ha : A.Nontrivial)
    (f : X →ₗ[R] Y) (surj : Surjective f)
    (q : ∀ y, X →ₗ[R] L y) (eq : ∀ y ∈ A, ∀ w, p y (f w) = q y w)
    (g : Submodule R X) (ker : ∀ y ∈ A, (q y).ker = g) :
    ∃ e : (X ⧸ g) ≃ₗ[R] portrait P A, ∀ w y, (e (g.mkQ w)).val y = q y w := by
  let b := n.contact A ∘ₗ f
  have hidden : b.ker = g := by
    obtain ⟨y,hy⟩ := ha.nonempty
    rw [LinearMap.ker_comp, n.hidden ha.nonempty, ← n.same y, ← LinearMap.ker_comp,
      show p y ∘ₗ f = q y from LinearMap.ext (eq y hy), ker y hy]
  obtain ⟨e,he⟩ := quot _ b ((n.glue ha).comp surj) hidden
  exact ⟨e, fun w y => by rw [he]; exact eq y y.property w⟩

end

lemma ker_snap (y : ℕ) :
    (s.snap T η A y).ker = ⨅ t : s.Test y, (t.scan.pull (selectLeaf y)).blur T := by
  simp_rw [Gaze.pull_blur]
  exact ker_mod _ (fun t : s.Test y => t.scan.blur T)

section

variable {η' : ℝ} {B : Set ℕ} (f : s.V η A →ₗ[E.R] s.V η' B)

lemma onto (h : Surjective f) : Surjective (T.lin fun _ => f) :=
  T.surjective_map (.of_forall fun _ => E.equivar_linearMap f) (.of_forall fun _ => h)

lemma snap_eq (h : ∀ v, (f v).val y = v.val y) (w : s.Full T η A) :
    s.snap T η' B y (T.lin (fun _ => f) w) = s.snap T η A y w := by
  apply congrArg (s.blank T y).mkQ
  apply T.ext
  filter_upwards [T.rep_lin (fun _ => selectLeaf y) (T.lin (fun _ => f) w),
    T.rep_lin (fun _ => f) w, T.rep_lin (fun _ => selectLeaf y) w] with ω ho hm hi
  rw [ho, hm, hi]
  exact Subtype.ext (h _)

lemma snaps_eq (surj : Surjective f)
    (hx : ∀ v, (f v).val x = v.val x) (hy : ∀ v, (f v).val y = v.val y) :
    ((s.snap T η A x).prod (s.snap T η A y)).range =
      ((s.snap T η' B x).prod (s.snap T η' B y)).range := by
  exact ran _ (onto T f surj) fun w => Prod.ext (snap_eq T f hx w) (snap_eq T f hy w)

lemma album_congr
    (vol : ∀ B, volume s.S η B s.M s.spin s.d = volume s.S η' B s.M s.spin s.d) :
    s.album T η A = s.album T η' A := by
  unfold album
  have : s.buddy T η = s.buddy T η' := by
    funext x y
    let e : s.V η {x,y} ≃ₗ[E.R] s.V η' {x,y} := LinearEquiv.ofEq _ _ (vol _)
    exact snaps_eq T e.toLinearMap e.surjective (fun _ => rfl) (fun _ => rfl)
  rw [this]

end

variable (r : s.Recovery η)

include r in
lemma buddy_eq (ne : x ≠ y) :
    s.buddy T η x y =
      ((s.snap T η Set.univ x).prod (s.snap T η Set.univ y)).range :=
  have ha : ({x,y} : Set ℕ).Nontrivial := ⟨x, by simp, y, by simp, ne⟩
  snaps_eq T (r.extend ha).toLinearMap (r.extend ha).surjective
    (fun v => r.extend_here ha v (by simp)) (fun v => r.extend_here ha v (by simp))

include r

lemma identifies {k} (n : Negative (s.buddy T η) (s.snap T η Set.univ) k)
    (ha : A.Nontrivial) (g : Gaze E (s.V η A))
    (ker : ∀ y ∈ A, (s.snap T η A y).ker = g.blur T) :
    s.Identifies T η A g := by
  let f := (r.extend ha).toLinearMap
  exact iso_portrait n ha _ (onto T f (r.extend ha).surjective) _
    (fun _ hy => snap_eq T f (fun v => r.extend_here ha v hy)) _ ker

end OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study
