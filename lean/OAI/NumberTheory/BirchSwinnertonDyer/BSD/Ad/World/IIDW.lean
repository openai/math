module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb.Neb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase

/-!
# W structure on Sky

Both parallelism and replica stability persist under the W interpolation;
tensor and relabels are W morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open CAT RS H.Row

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R] [CompactSpace R] [ConnectedSpace R]
  {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)

variable {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

namespace Neb

variable {A B : Slot} [Live A] [Live B]

theorem preserves_spin (r : Reindex A B) : W.Preserves (spin (S := S) r) := by
  rw [show spin (S := S) r = rebase _ ∘ perm r from funext (spin_eq r)]
  exact (preserves_rebase _).comp (preserves_perm r)

theorem j_spin (r : Reindex A B) (x : ι → S.Port A) :
    W.j H (fun i => (x i).spin r) = W.j H x := by
  simp only [spin_eq, j_rebase, j_perm]

theorem preserves_merge (ha : S.a.Rated A) (hb : S.a.Rated B) :
    W.Preserves₂ (merge ha hb) := by
  refine ⟨(isTensor_merge ha hb).continuous, ?_⟩
  intro f g hf hg
  simp only [merge_eq]
  exact (preserves_rebase _).disk (preserves_ten.disk hf hg)

theorem j_merge (ha : S.a.Rated A) (hb : S.a.Rated B) (x : ι → S.Port A) (y : ι → S.Port B) :
    W.j H (fun i => (x i).merge ha hb (y i)) = W.j H x + W.j H y :=
  (preserves_merge ha hb).j_eq (fun _ _ _ _ => (isTensor_merge ha hb).dist_sq ..) H x y

theorem preserves_pairUp : W.Preserves₂ (pairUp (S := S) (X := X) (Y := Y)) :=
  ⟨isTensor_pairUp.continuous, fun hf hg =>
    (preserves_spin _).disk ((preserves_merge ..).disk hf hg)⟩

theorem j_pairUp (x : ι → S.Basin X) (y : ι → S.Basin Y) :
    W.j H (fun i => (x i).pairUp (y i)) = W.j H x + W.j H y := by
  simp only [pairUp, j_spin, j_merge]

theorem preserves_mirror : W.Preserves (mirror (S := S) (X := X)) :=
  ⟨lipschitz_mirror.continuous, fun h => (preserves_merge ..).disk h h⟩

end Neb

variable (S X)

theorem stable_iid : W.Stable {x : S.Basin X | x.val.IID} := by
  refine ⟨isClosed_iid .., mixClosed_iid .., fun {b} hb h => (Neb.iid_iff _).mpr ?_⟩
  intro k
  have c : ContinuousOn (Neb.mirror ∘ b) W.edge :=
    Neb.lipschitz_mirror.continuous.comp_continuousOn hb
  rw [Neb.preserves_mirror.map_center hb, (Neb.preserves_spin _).map_center c]
  exact (W.center_congr c (fun z hz => ((Neb.iid_iff _).mp (h hz) k).symm)).symm

instance : W.Stable (S.firmament X) :=
  (S.anchor X).par_stable.inter (S.stable_iid X)

variable {S X}

namespace Sky

instance : WSpace (S.Sky X) := inferInstanceAs (WSpace (S.firmament X))

theorem preserves_neb : W.Preserves (neb (S := S) (X := X)) :=
  W.preserves_subtype (s := S.firmament X)

/-- Uniform over worlds and alphabets. -/
theorem regular :
    ∃ C δ, ∀ (S : World) (X : Type) [Finite X] [Nonempty X], W.Regular (S.Sky X) H C δ := by
  obtain ⟨C,δ,h⟩ := Neb.regular H
  exact ⟨C,δ,fun S X _ _ => W.Regular.subtype (s := S.firmament X) (h _)⟩

@[simp] theorem neb_solve (x : ι → S.Sky X) (z : R) :
    (W.solve H x z).neb = W.solve H (fun i => (x i).neb) z := rfl

theorem neb_center {b : ℂ → S.Sky X} (hb : ContinuousOn b W.edge) :
    (W.center b).neb = W.center (fun z => (b z).neb) :=
  preserves_neb.map_center hb

theorem len_center {b : ℂ → S.Sky X} (hb : ContinuousOn b W.edge) :
    (W.center b).len = Real.circleAverage (fun z => (b z).len) 0 1 :=
  (S.central X).coord_center _ hb

theorem j_neb (x : ι → S.Sky X) :
    W.j H (fun i => (x i).neb) = W.j H x := rfl

theorem preserves_shift (t : ℝ) : W.Preserves (shift (S := S) (X := X) t) :=
  (S.central X).shift_preserves t

theorem preserves_perm (e : X ≃ Y) : W.Preserves (perm (S := S) e) := by
  refine .of_solve (continuous_perm e) ?_
  intros
  apply ext_neb
  simp only [neb_perm, neb_solve, Function.comp_apply]
  exact (Neb.preserves_spin _).map_solve ..

theorem preserves_ten : W.Preserves₂ (ten (S := S) (X := X) (Y := Y)) := by
  refine .of_solve isTensor.continuous ?_
  intros
  apply ext_neb
  simp only [neb_ten, neb_solve]
  exact Neb.preserves_pairUp.map_solve ..

theorem j_shift (x : ι → S.Sky X) (t : ℝ) :
    W.j H (fun i => (x i).shift t) = W.j H x :=
  (S.central X).j_shift H x t

theorem j_perm (e : X ≃ Y) (x : ι → S.Sky X) :
    W.j H (fun i => e ◂ₛ x i) = W.j H x := by
  rw [← j_neb]
  simp only [neb_perm, Neb.j_spin, j_neb]

theorem j_ten (x : ι → S.Sky X) (y : ι → S.Sky Y) :
    W.j H (fun i => x i ⊗ₛ y i) = W.j H x + W.j H y := by
  rw [← j_neb]
  simp only [neb_ten, Neb.j_pairUp, j_neb]

end Sky

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
