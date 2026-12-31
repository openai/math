module

public import OAI.NumberTheory.Langlands.ED.BoxCompare

/-! # Associativity over upper domains -/

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

open scoped Ac
open Division (Arrow)

universe u

variable [Division] [Division.Laws] [PencilExtension.{u}] {C : Ac.{u}} {R : Target C}
variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable {D : Set (Width d)} {E : Set (Width e)} {G : Set (Width f)}

private theorem iso_triple {X Y : Diagram ((d ⊕ e) ⊕ f) C}
    (hr : R.Effective) (hd : IsDomain D) (he : IsDomain E) (hg : Upper G)
    (hx : IsPencil R (joint (joint D E) G) X)
    (hy : IsPencil R (joint (joint D E) G) Y)
    (i : ∀ W ∈ D, ∀ V ∈ E, ∀ U ∈ G,
      IsoA (X ((W.sum V).sum U)) (Y ((W.sum V).sum U)))
    (h : ∀ ⦃W W' V V' U U'⦄ (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
        (hu : U ∈ G) (hu' : U' ∈ G) (x : Arrow W W') (y : Arrow V V') (z : Arrow U U'),
      Fits (i W hw V hv U hu) (i W' hw' V' hv' U' hu')
        (X.map (Division.box (Division.box x y) z))
        (Y.map (Division.box (Division.box x y) z))) :
    X.IsoOn Y (joint (joint D E) G) := by
  have e : joint (joint D E) G = joint (split D E) G := joint_completed_left hg
  rw [e] at hx hy ⊢
  obtain ⟨j,eq⟩ := extend_split (fun Z => ∀ U ∈ G, Mor (X (Z.sum U)) (Y (Z.sum U)))
    (fun _ _ _ => 0) (fun W hw V hv U hu => (i W hw V hv U hu).hom)
  have hi : ∀ Z ∈ split D E, ∀ U (hu : U ∈ G), (j Z U hu).IsIso := by
    rintro _ ⟨W,hw,V,hv,rfl⟩ U hu
    rw [eq W hw V hv]
    exact IsoA.hom_isIso _
  apply isoOn_joint hr (hd.split he) hg.domain hx hy (fun Z hz U hu => (hi Z hz U hu).iso)
  rintro _ _ U U' ⟨W,hw,V,hv,rfl⟩ ⟨W',hw',V',hv',rfl⟩ hu hu' a z
  change _ ≫ₐ j _ U' hu' = j _ U hu ≫ₐ _
  rw [eq W hw V hv, eq W' hw' V' hv']
  induction a using Division.box_induction with
  | box x y => exact h hw hw' hv hv' hu hu' x y z
  | add _ _ ih₁ ih₂ =>
    have p := sum_mem_joint (sum_mem_split hw hv) hu
    have q := sum_mem_joint (sum_mem_split hw' hv') hu'
    rw [Division.add_box, hx.add p q, hy.add p q, Mor.add_seq, ih₁, ih₂, Mor.seq_add]

/-- Associativity for upper domains. -/
public theorem IsBox.assoc [SemTensor C]
    {A : Diagram d C} {B : Diagram e C} {H : Diagram f C}
    {L : Diagram (d ⊕ e) C} {M : Diagram (e ⊕ f) C}
    {X : Diagram ((d ⊕ e) ⊕ f) C} {Y : Diagram (d ⊕ e ⊕ f) C}
    (hx : IsBox R (tensorBi C) (joint D E) G L H X)
    (hy : IsBox R (tensorBi C) D (joint E G) A M Y)
    (hl : IsBox R (tensorBi C) D E A B L)
    (hm : IsBox R (tensorBi C) E G B H M)
    (hr : R.Effective) (hd : Upper D) (he : Upper E) (hg : Upper G) :
    Compares (joint (joint D E) G) X (joint D (joint E G)) Y
      (markMatrix (Equiv.sumAssoc d e f)) := by
  have mem : ∀ Z ∈ joint (joint D E) G,
      Z.pull (markMatrix (Equiv.sumAssoc d e f)) ∈ joint D (joint E G) := by
    rw [show joint (joint D E) G = joint (split D E) G from joint_completed_left hg]
    apply completed_pull (hd.joint (he.joint hg))
    rintro _ ⟨_,⟨W,hw,V,hv,rfl⟩,U,hu,rfl⟩
    rw [sum_assoc]
    exact sum_mem_joint hw (sum_mem_joint hv hu)
  refine ⟨mem, ?_⟩
  let P := tensorBi C
  apply iso_triple hr hd.domain he.domain hg hx.pencil
    (PencilExtension.subst hr hy.pencil ((hd.joint he).joint hg).domain mem)
    (fun W hw V hv U hu =>
      let l := (hx.splitting.iso (sum_mem_joint hw hv) hu).trans
        (P.iso (hl.splitting.iso hw hv) (.refl _))
      let r := (hy.splitting.isoAt hw (sum_mem_joint hv hu) (sum_assoc W V U)).trans
        (P.iso (.refl _) (hm.splitting.iso hv hu))
      (l.trans (tAssoc _ _ _)).trans r.symm)
  intro W W' V V' U U' hw hw' hv hv' hu hu' x y z
  have left :=
    (hx.splitting.fits (sum_mem_joint hw hv) (sum_mem_joint hw' hv') hu hu'
      (Division.box x y) z).trans
        (Fits.map₂ P (hl.splitting.fits hw hw' hv hv' x y) (.refl _))
  have right :=
    (hy.splitting.fitsAt hw hw' (sum_mem_joint hv hu) (sum_mem_joint hv' hu')
      (sum_assoc W V U) (sum_assoc W' V' U') x (Division.box y z)
      (Division.box_assoc x y z)).trans
        (Fits.map₂ P (.refl _) (hm.splitting.fits hv hv' hu hu' y z))
  exact (left.trans (tAssoc_nat _ _ _)).trans right.symm

end OAI.NumberTheory.Langlands.ED
