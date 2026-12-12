module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Maps
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Spanning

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

open Matrix
variable {I J L : Type} [FrameIx I] [FrameIx J] [FrameIx L]

section
variable [Fintype I] [DecidableEq I]

theorem maps_gl {p : Matrix I I (★ ℂ)} (hp : p.det ≠ 0) (X Y : b.Orb I) :
    Maps p X Y ↔ play p X ≤ Y := by
  have e : (1 : Matrix I I (★ ℂ)).det ≠ 0 := by simp
  rw [maps_frame hp e (g := 1) rfl,play_one,maps_one]

theorem maps_act (p : GL I (★ ℂ)) (X Y : b.Orb I) :
    Maps p.val X Y ↔ act p X ≤ Y :=
  maps_gl p.det_ne_zero X Y

theorem maps_play_self {p : Matrix I I (★ ℂ)} (hp : p.det ≠ 0) (X : b.Orb I) :
    Maps p X (play p X) := (maps_gl hp ..).mpr le_rfl

end

theorem maps_scalar [Finite I] [DecidableEq I] (z : ★ ℂ) (X Y : b.Orb I) :
    Maps (z • 1) X Y ↔ (z ≠ 0 → scale z X ≤ Y) := by
  obtain rfl|hz := eq_or_ne z 0
  · simp
  let := Fintype.ofFinite I
  rw [maps_gl (scalar_det_ne hz),scale_eq_play]
  exact (imp_iff_right hz).symm

local notation "φ" => algebraMap (★ ℤ) (★ ℂ)

theorem Maps.comp [Finite I] [Fintype J] [Finite L]
    {f : Matrix J I (★ ℂ)} {g : Matrix L J (★ ℂ)}
    {X : b.Orb I} {Y : b.Orb J} {Z : b.Orb L}
    (hg : Maps g Y Z) (hf : Maps f X Y) :
    Maps (g*f) X Z := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite L
  obtain ⟨p,q,r,m,n,hp,hq,hr,h,e⟩ := rectify φ f g
  have d : (n*m).map φ * p = r * (g*f) := by
    rw [Matrix.map_mul,Matrix.mul_assoc,h,← Matrix.mul_assoc,e,Matrix.mul_assoc]
  rw [maps_frame hp hq h] at hf
  rw [maps_frame hq hr e] at hg
  rw [maps_frame hp hr d,maps_integral]
  intro K
  rw [Band.zMap_mul]
  exact (hg.band_z K).comp (hf.band_z K)

section
variable [Finite I] [Finite J]
variable {f g : Matrix J I (★ ℂ)}
variable {X X' : b.Orb I} {Y Y' : b.Orb J}

theorem Maps.mono (h : Maps f X Y) (p : X' ≤ X) (q : Y ≤ Y') :
    Maps f X' Y' := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simpa using ((maps_one ..).mpr q).comp (h.comp ((maps_one ..).mpr p))

theorem Maps.neg (h : Maps f X Y) : Maps (-f) X Y := by
  classical
  let := Fintype.ofFinite J
  have p : Maps ((-1 : ★ ℂ) • 1) Y Y := (maps_scalar ..).mpr fun ne =>
    scale_le ne (by simpa using Subpower.one b.huge_k) _
  simpa using p.comp h

theorem Maps.add (h : Maps f X Y) (p : Maps g X Y) : Maps (f+g) X Y := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [maps_def] at *
  have e : (fromBlocks 1 0 (f+g) 1 : Matrix (I ⊕ J) (I ⊕ J) (★ ℂ)) =
      fromBlocks 1 0 f 1 * (fromBlocks 1 0 g 1 : Matrix (I ⊕ J) (I ⊕ J) (★ ℂ)) := by
    simp [fromBlocks_multiply]
  rw [e,play_mul (shear_det_ne _) (shear_det_ne _)]
  exact (play_mono (shear_det_ne _) p).trans h

theorem Maps.sub (h : Maps f X Y) (p : Maps g X Y) : Maps (f-g) X Y := by
  rw [sub_eq_add_neg]; exact h.add p.neg

theorem maps_sum {ι : Type*} {s : Finset ι} {f : ι → Matrix J I (★ ℂ)}
    (h : ∀ i ∈ s, Maps (f i) X Y) :
    Maps (∑ i ∈ s, f i) X Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

section
variable [Finite I] [Finite J]
variable {f : Matrix J I (★ ℂ)}
variable {X X' : b.Orb I} {Y Y' : b.Orb J}

theorem Maps.inf (h : Maps f X Y) (p : Maps f X' Y') : Maps f (X ⊓ X') (Y ⊓ Y') := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [maps_def] at *
  rw [tensor_inf, play_inf (shear_det_ne _)]
  exact inf_le_inf h p

theorem Maps.sup (h : Maps f X Y) (p : Maps f X' Y') : Maps f (X ⊔ X') (Y ⊔ Y') := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [maps_def] at *
  rw [tensor_sup, play_sup (shear_det_ne _)]
  exact sup_le_sup h p

theorem maps_inf : Maps f X (Y ⊓ Y') ↔ Maps f X Y ∧ Maps f X Y' :=
  ⟨fun h => ⟨h.mono le_rfl inf_le_left,h.mono le_rfl inf_le_right⟩,
    fun ⟨h,p⟩ => by simpa using h.inf p⟩

theorem sup_maps : Maps f (X ⊔ X') Y ↔ Maps f X Y ∧ Maps f X' Y :=
  ⟨fun h => ⟨h.mono le_sup_left le_rfl,h.mono le_sup_right le_rfl⟩,
    fun ⟨h,p⟩ => by simpa using h.sup p⟩

theorem Maps.conjugate (h : Maps f X Y) : Maps (f.map star) (conj X) (conj Y) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [maps_def] at *
  have e : (fromBlocks 1 0 f 1 : Matrix (I ⊕ J) (I ⊕ J) (★ ℂ)).map star =
      fromBlocks 1 0 (f.map star) 1 := by
    ext (i|i) (j|j) <;> simp [one_apply] <;> split <;> simp
  rw [← conj_tensor, ← e, ← conj_play (shear_det_ne _)]
  exact conj_mono h

theorem Maps.scale {z : ★ ℂ} (h : Maps f X Y) (hz : z ≠ 0) :
    Maps f (scale z X) (scale z Y) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [maps_def] at *
  rw [← scale_tensor hz, play_scale hz (shear_det_ne _)]
  exact scale_mono hz h

end

theorem maps_play_left [Fintype I] [DecidableEq I] [Finite J]
    {p : Matrix I I (★ ℂ)} (hp : p.det ≠ 0) (f : Matrix J I (★ ℂ))
    (X : b.Orb I) (Y : b.Orb J) :
    Maps f (play p X) Y ↔ Maps (f*p) X Y := by
  classical
  let := Fintype.ofFinite J
  rw [maps_frame hp (q := 1) (by simp) (f := f*p) (g := f) (by simp),play_one]

theorem maps_play_right [Finite I] [Fintype J] [DecidableEq J]
    {q : Matrix J J (★ ℂ)} (hq : q.det ≠ 0) (f : Matrix J I (★ ℂ))
    (X : b.Orb I) (Y : b.Orb J) :
    Maps f X Y ↔ Maps (q*f) X (play q Y) := by
  classical
  let := Fintype.ofFinite I
  rw [maps_frame (p := 1) (by simp) hq (f := f) (g := q*f) (by simp),play_one]

variable [Finite I] [Finite J]

theorem maps_scale_left {z : ★ ℂ} (hz : z ≠ 0) (f : Matrix J I (★ ℂ))
    (X : b.Orb I) (Y : b.Orb J) :
    Maps f (scale z X) Y ↔ Maps (z • f) X Y := by
  classical
  let := Fintype.ofFinite I
  rw [scale_eq_play,maps_play_left (scalar_det_ne hz)]
  simp

theorem maps_scale_right {z : ★ ℂ} (hz : z ≠ 0) (f : Matrix J I (★ ℂ))
    (X : b.Orb I) (Y : b.Orb J) :
    Maps f X Y ↔ Maps (z • f) X (scale z Y) := by
  classical
  let := Fintype.ofFinite J
  rw [scale_eq_play,maps_play_right (scalar_det_ne hz)]
  simp

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
