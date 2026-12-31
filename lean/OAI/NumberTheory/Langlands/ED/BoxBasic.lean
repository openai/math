module

public import OAI.NumberTheory.Langlands.ED.BoxExist
public import OAI.NumberTheory.Langlands.ED.ExtensionBasic

/-! # Naturality, extension, and functoriality of external products -/

public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

open scoped Ac
open Division (Arrow)

universe u

variable [Division]
variable {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)} {E : Set (Width e)}
variable {C C' : Ac} {F : Ac.{u}} {P : BiAF C C' F} {R : Target F}
variable {A : Diagram d C} {B : Diagram e C'} {X Y : Diagram (d ⊕ e) F}

section

variable [PencilExtension.{u}]
variable (hr : R.Effective) (hd : IsDomain D) (he : IsDomain E)
variable (hx : IsPencil R (joint D E) X) (hy : IsPencil R (joint D E) Y)
include hr hd he hx hy

/-- Faithfulness for joint domains. -/
theorem joint_faithful {u v : ∀ U, Mor (X U) (Y U)}
    (hu : X.Natural Y (joint D E) u) (hv : X.Natural Y (joint D E) v)
    (h : ∀ W ∈ D, ∀ V ∈ E, u (W.sum V) = v (W.sum V)) :
    ∀ U ∈ joint D E, u U = v U := by
  apply PencilExtension.faithful hr (hd.split he) hx hy hu hv
  rintro _ ⟨W,hw,V,hv,rfl⟩
  exact h W hw V hv

end

section

variable [PencilExtension.{u}] [Division.Laws]
variable (hr : R.Effective) (hd : IsDomain D) (he : IsDomain E)
variable (hx : IsPencil R (joint D E) X) (hy : IsPencil R (joint D E) Y)
include hr hd he hx hy

/-- Extension from split naturality. -/
theorem joint_full
    (v : ∀ W ∈ D, ∀ V ∈ E, Mor (X (W.sum V)) (Y (W.sum V)))
    (h : ∀ ⦃W W' V V'⦄ (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
        (f : Arrow W W') (g : Arrow V V'),
      X.map (Division.box f g) ≫ₐ v W' hw' V' hv' =
        v W hw V hv ≫ₐ Y.map (Division.box f g)) :
    ∃ u, X.Natural Y (joint D E) u ∧
      ∀ W hw V hv, u (W.sum V) = v W hw V hv := by
  obtain ⟨w,ew⟩ := extend_split (fun U => Mor (X U) (Y U)) (fun _ => 0) v
  have hn : X.Natural Y (split D E) w := by
    rintro _ _ ⟨W,hw,V,hv,rfl⟩ ⟨W',hw',V',hv',rfl⟩ f
    have hs := sum_mem_joint hw hv
    have hs' := sum_mem_joint hw' hv'
    induction f using Division.box_induction with
    | add f g hf hg =>
      rw [hx.add hs hs', hy.add hs hs', Mor.add_seq, hf, hg, Mor.seq_add]
    | box f g =>
      rw [ew W hw V hv, ew W' hw' V' hv']
      exact h hw hw' hv hv' f g
  obtain ⟨u,hu,eu⟩ := PencilExtension.full hr (hd.split he) hx hy hn
  refine ⟨u,hu,fun W hw V hv => ?_⟩
  rw [eu _ (sum_mem_split hw hv), ew W hw V hv]

/-- Natural isomorphism from split naturality. -/
theorem isoOn_joint
    (i : ∀ W ∈ D, ∀ V ∈ E, IsoA (X (W.sum V)) (Y (W.sum V)))
    (h : ∀ ⦃W W' V V'⦄ (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
        (f : Arrow W W') (g : Arrow V V'),
      Fits (i W hw V hv) (i W' hw' V' hv')
        (X.map (Division.box f g)) (Y.map (Division.box f g))) :
    X.IsoOn Y (joint D E) := by
  obtain ⟨u,hu,eu⟩ := joint_full hr hd he hx hy (fun W hw V hv => (i W hw V hv).hom) h
  apply hu.isoOn
  apply completed_isIso hr (hd.split he) hx hy hu
  rintro _ ⟨W,hw,V,hv,rfl⟩
  rw [eu W hw V hv]
  exact (i W hw V hv).hom_isIso

end

namespace IsBox

/-- Uniqueness up to isomorphism. -/
theorem unique [PencilExtension.{u}] [Division.Laws]
    (h : IsBox R P D E A B X) (k : IsBox R P D E A B Y)
    (hr : R.Effective) (hd : IsDomain D) (he : IsDomain E) :
    X.IsoOn Y (joint D E) :=
  isoOn_joint hr hd he h.pencil k.pencil
    (fun _ hw _ hv => (h.splitting.iso hw hv).trans (k.splitting.iso hw hv).symm)
    (fun _ _ _ _ hw hw' hv hv' f g =>
      (h.splitting.fits hw hw' hv hv' f g).trans (k.splitting.fits hw hw' hv hv' f g).symm)

theorem iso (h : IsBox R P D E A B X) (hr : R.Effective) (i : X.IsoOn Y (joint D E)) :
    IsBox R P D E A B Y where
  pencil := h.pencil.iso hr i
  splits := h.splitting.transport (i.mono split_subset_joint)

theorem congr (h : IsBox R P D E A B X)
    {A' B'} (ia : A.IsoOn A' D) (ib : B.IsoOn B' E) :
    IsBox R P D E A' B' X where
  pencil := h.pencil
  splits := by
    obtain ⟨i,hi⟩ := ia.exists_iso
    obtain ⟨j,hj⟩ := ib.exists_iso
    apply Splitting.build
      (fun W hw V hv => (h.splitting.iso hw hv).trans (P.iso (i W hw) (j V hv)))
    intro W W' V V' hw hw' hv hv' f g
    exact (h.splitting.fits hw hw' hv hv' f g).trans
      (Fits.map₂ P (hi hw hw' f) (hj hv hv' g))

theorem mono (h : IsBox R P D E A B X) {D' E'}
    (hd : IsDomain D') (he : IsDomain E') (sd : D' ⊆ D) (se : E' ⊆ E) :
    IsBox R P D' E' A B X where
  pencil := h.pencil.mono (hd.joint he) (joint_mono sd se)
  splits :=
    Splitting.build (fun _ hw _ hv => h.splitting.iso (sd hw) (se hv))
      (fun _ _ _ _ hw hw' hv hv' =>
        h.splitting.fits (sd hw) (sd hw') (se hv) (se hv'))

theorem change (h : IsBox R P D E A B X) {Q} (i : BiAI P Q) :
    IsBox R Q D E A B X where
  pencil := h.pencil
  splits := by
    apply Splitting.build (fun _ hw _ hv => (h.splitting.iso hw hv).trans (i.app _ _))
    intro W W' V V' hw hw' hv hv' f g
    exact (h.splitting.fits hw hw' hv hv' f g).trans (i.natural _ _)

theorem post (h : IsBox R P D E A B X)
    {F' : Ac} {R' : Target F'} {G : AF F F'} (hr : R'.Effective) (hg : R.Preserves R' G) :
    IsBox R' (P.post G) D E A B (X.post G) where
  pencil := h.pencil.post hr hg
  splits := by
    apply Splitting.build (fun _ hw _ hv => G.iso (h.splitting.iso hw hv))
    intro W W' V V' hw hw' hv hv' f g
    exact (h.splitting.fits hw hw' hv hv' f g).map G

end IsBox

theorem isBox_pre {C₁ C₂ : Ac} {Q : BiAF C₁ C₂ F} {G : AF C C₁} {G' : AF C' C₂} :
    IsBox R (Q.pre G G') D E A B X ↔ IsBox R Q D E (A.post G) (B.post G') X := by
  constructor
  · intro h
    exact ⟨h.pencil, Splitting.build (fun _ hw _ hv => h.splitting.iso hw hv)
      (fun _ _ _ _ hw hw' hv hv' => h.splitting.fits hw hw' hv hv')⟩
  · intro h
    exact ⟨h.pencil, Splitting.build (fun _ hw _ hv => h.splitting.iso hw hv)
      (fun _ _ _ _ hw hw' hv hv' => h.splitting.fits hw hw' hv hv')⟩

variable [PencilExtension.{u}] [Division.Laws] [SemTensor F]

/-- Product existence for tensor categories. -/
theorem isBox_tensor (hr : R.Effective) (hp : R.PreservesTensor)
    {A : Diagram d F} {B : Diagram e F} (ha : IsPencil R D A) (hb : IsPencil R E B) :
    IsBox R (tensorBi F) D E A B (box R (tensorBi F) D E A B) :=
  isBox_box ha hb hr hp

theorem IsPencil.cross {A : Diagram d F} {B : Diagram e F}
    (ha : IsPencil R Set.univ A) (hb : IsPencil R Set.univ B)
    (hr : R.Effective) (hp : R.PreservesTensor) :
    IsPencil R Set.univ (cross R A B) := by
  simpa only [joint_univ] using! (isBox_tensor hr hp ha hb).pencil

end OAI.NumberTheory.Langlands.ED
