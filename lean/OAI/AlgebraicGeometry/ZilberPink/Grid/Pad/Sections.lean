module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Split
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Scales

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}
variable {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

open Matrix Set OAI.NumberTheory.Transcendence.Groups

def twist (f : Matrix J I (★ ℂ)) : b.Orb (I ⊕ J) ≃o b.Orb (I ⊕ J) :=
  playIso (shear_det_ne f)

/--
One-sided graph test for pullback of interval objects. The intersection
of a mask with the inverse shear of a cylinder.
Used in §L5, replacing tail reordering.
-/
structure Sections (f : Matrix J I (★ ℂ)) (L H : b.Orb Unit)
    (X : b.Orb I) (Y : b.Orb J) : Prop where
  tame : Limits k 0 f
  order : L ≤ H
  source : X ∈ Icc (padSections I L) (padSections I H)
  target : Y ∈ Icc (padSections J L) (padSections J H)
  test : tensor (padSections I H) (padSections J L) ⊓ (twist f).symm (tensor (padSections I H) Y) ≤
    tensor X (padSections J L)

theorem twist_tutti {f : Matrix J I (★ ℂ)} (hf : Limits k 0 f) (L : b.Orb Unit) :
    twist f (padSections (I ⊕ J) L) = padSections (I ⊕ J) L := by
  rw [tutti_sum]
  change play _ _ = _
  apply eq_of_ht_le
  · exact (maps_def ..).mp (maps_tutti hf L)
  rw [ht_play (shear_det_ne f),det_fromBlocks_zero₁₂]
  simp

variable {f : Matrix J I (★ ℂ)} {L H : b.Orb Unit}

private theorem mask (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J] (lh : L ≤ H) :
    tensor (padSections I H) (padSections J L) ∈ Icc (padSections (I ⊕ J) L) (padSections (I ⊕ J) H) := by
  rw [tutti_sum,tutti_sum]
  exact ⟨tensor_mono (tutti_mono I lh) le_rfl,tensor_mono le_rfl (tutti_mono J lh)⟩

theorem cylinder (hf : Limits k 0 f) (lh : L ≤ H) {Y : b.Orb J}
    (hy : Y ∈ Icc (padSections J L) (padSections J H)) :
    (twist f).symm (tensor (padSections I H) Y) ∈
      Icc (padSections (I ⊕ J) L) (padSections (I ⊕ J) H) := by
  rw [mem_Icc,(twist f).le_symm_apply,(twist f).symm_apply_le,twist_tutti hf,
    twist_tutti hf,tutti_sum,tutti_sum]
  exact ⟨tensor_mono (tutti_mono I lh) hy.1,tensor_mono le_rfl hy.2⟩

theorem sections_of_scaled (hf : Limits k 0 f) (lh : L ≤ H)
    {X : b.Orb I} {Y : b.Orb J}
    (hx : X ∈ Icc (padSections I L) (padSections I H)) (hy : Y ∈ Icc (padSections J L) (padSections J H))
    {z : ★ ℂ} {r : Matrix I J (★ ℂ)}
    (soft : Soft k z) (full : active z L H = H)
    (e : r * f = z • 1) (g : Maps r Y X) :
    Sections f L H X Y := by
  refine ⟨hf,lh,hx,hy,?_⟩
  let Z := tensor (padSections I H) (padSections J L) ⊓ (twist f).symm (tensor (padSections I H) Y)
  have iz : Z ∈ Icc (padSections (I ⊕ J) L) (padSections (I ⊕ J) H) :=
    ⟨le_inf (mask I J lh).1 (cylinder hf lh hy).1,inf_le_left.trans (mask I J lh).2⟩
  have rel : Z ≤ tensor (padSections I H) (padSections J L) := inf_le_left
  rw [le_tensor] at rel
  have t : twist f Z ≤ tensor (padSections I H) Y := (twist f).le_symm_apply.mp inf_le_right
  change play _ _ ≤ _ at t
  rw [← maps_gl (shear_det_ne f),maps_tensor] at t
  have col : Maps (f * matFst I J _) Z Y := by
    have d := t.2.sub (rel.2.mono le_rfl hy.1)
    convert d using 1
    ext i (j|j) <;> simp [matFst,matSnd]
  have v := g.comp col
  rw [← Matrix.mul_assoc,e,smul_mul,Matrix.one_mul,← maps_scale_left soft.ne] at v
  have fz : active z (padSections (I ⊕ J) L) Z = Z :=
    soft.sub (by rw [active_tutti soft.ne,full]) le_rfl iz.1 iz.2
  change Z ≤ _
  rw [← fz]
  refine sup_le (by rw [tutti_sum]; exact tensor_mono hx.1 le_rfl) ?_
  rw [le_tensor]
  exact ⟨v,rel.2.mono (soft.le _) le_rfl⟩

theorem sections_of_retraction (hf : Limits k 0 f) (lh : L ≤ H)
    {X : b.Orb I} {Y : b.Orb J}
    (hx : X ∈ Icc (padSections I L) (padSections I H)) (hy : Y ∈ Icc (padSections J L) (padSections J H))
    {r : Matrix I J (★ ℂ)} (e : r * f = 1) (g : Maps r Y X) :
    Sections f L H X Y :=
  sections_of_scaled hf lh hx hy
    (show Soft k 1 from ⟨one_ne_zero,by simpa using Subpower.one b.huge_k⟩)
    (by simp [active,sup_eq_right.mpr lh]) (by simpa) g

theorem Sections.sup {H' : b.Orb Unit} {X X' : b.Orb I} {Y Y' : b.Orb J}
    (s : Sections f L H X Y) (t : Sections f L H' X' Y') (d : Duo L H H') :
    Sections f L (H ⊔ H') (X ⊔ X') (Y ⊔ Y') := by
  refine ⟨s.tame,s.order.trans le_sup_left,
    ⟨s.source.1.trans le_sup_left,by rw [tutti_sup]; exact sup_le_sup s.source.2 t.source.2⟩,
    ⟨s.target.1.trans le_sup_left,by rw [tutti_sup]; exact sup_le_sup s.target.2 t.target.2⟩,?_⟩
  have du : Duo (padSections (I ⊕ J) L) (padSections (I ⊕ J) H) (padSections (I ⊕ J) H') := by
    rw [Duo,←tutti_inf,d.eq]
  have e := du.inf (mask I J s.order) (mask I J t.order)
    (cylinder s.tame s.order s.target) (cylinder t.tame t.order t.target)
  simpa only [← (twist f).symm.map_sup, ← tensor_sup, sup_idem, ←tutti_sup]
    using e.trans_le (sup_le_sup s.test t.test)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
