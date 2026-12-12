module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Sections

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

omit [DecidableEq J] in
/-- Reading a graph criterion on a band after frames. -/
private theorem framed_read
    (X H : b.Orb I) (Y : b.Orb J) (G : b.Orb (I ⊕ J)) (f : Matrix J I (★ ℤ))
    (fg : Maps ((fromRows 1 f).map (algebraMap (★ ℤ) (★ ℂ))) H G)
    (back : Maps (matFst I J _) (G ⊓ tensor H Y) X)
    (K : Band)
    (meet : band K (G ⊓ tensor H Y) = band K G ⊓ band K (tensor H Y))
    {p : b.Obj (K.line I)}
    (hx : p ≤ band K H) (hy : Arr (K.zMap f) p (band K Y)) :
    p ≤ band K X := by
  have a : Arr (K.zMap (fromRows 1 f)) p (band K (G ⊓ tensor H Y)) := by
    rw [meet,band_tensor,arr_inf,arr_pair,K.fst_zMap _,K.snd_zMap _]
    refine ⟨(fg.band_z K).mono_left hx,?_,hy⟩
    change Arr (K.zMap (1 : Matrix I I (★ ℤ))) _ _
    rwa [Band.zMap_one,arr_id]
  rw [← map_matFst (algebraMap (★ ℤ) (★ ℂ))] at back
  have r := (back.band_z K).comp a
  rw [Band.zMap_matFst,K.fst_zMap _] at r
  change Arr (K.zMap (1 : Matrix I I (★ ℤ))) _ _ at r
  rwa [Band.zMap_one,arr_id] at r

variable {L H : b.Orb Unit} {f : Matrix J I (★ ℂ)}
variable {X : b.Orb I} {Y : b.Orb J}

private theorem witness (s : Sections f L H X Y) :
    ∃ G ∈ Icc (padSections (I ⊕ J) L) (padSections (I ⊕ J) H),
      Maps (fromRows 1 f) (padSections I H) G ∧
      Maps (matFst I J _) (G ⊓ tensor (padSections I H) Y) X := by
  refine ⟨twist f (tensor (padSections I H) (padSections J L)), ?_, ?_, ?_⟩
  · rw [← twist_tutti s.tame L, ← twist_tutti s.tame H,mem_Icc]
    simp only [OrderIso.le_iff_le]
    rw [tutti_sum,tutti_sum]
    exact ⟨tensor_mono (tutti_mono I s.order) le_rfl,tensor_mono le_rfl (tutti_mono J s.order)⟩
  · have q := (maps_play_right (shear_det_ne f) _ _ _).mp
      (maps_inl (padSections I H) (padSections J L))
    rw [mul_matInl] at q
    change Maps _ _ (play _ _)
    convert q using 1
    ext (i|i) j <;> rfl
  · have g := (twist f (b:=b)).monotone s.test
    rw [OrderIso.map_inf,OrderIso.apply_symm_apply] at g
    refine Maps.mono ?_ g le_rfl
    change Maps _ (play _ _) _
    rw [maps_play_left (shear_det_ne f),matFst_mul]
    exact maps_fst ..

variable {D : GL I (★ ℂ)} {E : GL J (★ ℂ)} {K : Band}

theorem Sections.read (s : Sections f L H X Y) {g : Matrix J I (★ ℤ)}
    (eq : g.map (algebraMap (★ ℤ) (★ ℂ)) * D.val = E.val * f)
    (rd : Resolved K (act D (padSections I L)) (act D (padSections I H)))
    (re : Resolved K (act E (padSections J L)) (act E (padSections J H)))
    {p : b.Obj (K.line I)}
    (hx : p ≤ band K (act D (padSections I H)))
    (hy : Arr (K.zMap g) p (band K (act E Y))) :
    p ≤ band K (act D X) := by
  obtain ⟨G,r,q,w⟩ := witness s
  let mat := fromBlocks D.val 0 0 E.val
  have d : mat.det ≠ 0 := by
    unfold mat
    rw [det_fromBlocks_zero₁₂]
    exact mul_ne_zero D.det_ne_zero E.det_ne_zero
  have tens (U : b.Orb I) (V : b.Orb J) :
      play mat (tensor U V) = tensor (act D U) (act E V) :=
    play_tensor D.det_ne_zero E.det_ne_zero U V
  refine framed_read _ _ _ (play mat G) g ?_ ?_ K ?_ hx hy
  · refine (maps_frame D.det_ne_zero d ?_ _ _).mp q
    simp [mat,fromRows_map,fromBlocks_mul_fromRows,eq]
  · rw [← tens, ← play_inf d]
    refine (maps_frame d D.det_ne_zero ?_ _ _).mp w
    rw [matFst_mul]
    simp [matFst,mat]
    ext i (j|j) <;> rfl
  · refine (rd.tensor re).band_inf ?_ ?_
    · rw [← tens,← tens]
      rw [tutti_sum,tutti_sum] at r
      exact ⟨play_mono d r.1,play_mono d r.2⟩
    exact ⟨tensor_mono rd.le ((act E).monotone s.target.1),
      tensor_mono le_rfl ((act E).monotone s.target.2)⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
