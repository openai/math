module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Lax
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverX
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs

/-! # Frames in dimension 0 and 1; goodness of frame sequences

* `E.bandFrame`: the band frame.
* `E.axisFrame`: given just one axis, use band frame on that axis.
-/

public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

namespace Curve

variable (E : Curve) (n : ℕ) {F : NF}

theorem over_band (i : Fin n) : (E.band KB n i).Over F :=
  fun σ _ => E.extend_band KB n σ.toRingHom i

theorem twist_bandSec (σ : Gal(KB/ℚ)) (x : Fin n → KB) :
    (E.X KB).twist σ (E.bandSec KB n x) = E.bandSec KB n (fun i => σ (x i)) :=
  E.extend_bandSec KB n σ.toRingHom x

/-- Band frame on unary. For n = 0 this is just the empty frame. -/
def bandFrame : Frame (E.X KB) (Fin n) :=
  Frame.ofSec (E.band KB n)

theorem bandFrame_sec : (E.bandFrame n).sec = E.band KB n := by
  unfold bandFrame; rfl

theorem bandFrame_synth : (E.bandFrame n).synth = E.bandSec KB n := by
  unfold bandFrame; rfl

variable [BandBasis]

theorem bandFrame_basis : (E.bandFrame n).Basis :=
  Frame.basis_of_injective (BandBasis.injective E KB n)

theorem bandFrame_proj : (E.bandFrame n).proj = 1 :=
  (E.bandFrame_basis n).proj

theorem bandFrame_over : (E.bandFrame n).Over F :=
  (E.bandFrame_basis n).over (E.over_band n)

@[simp]
theorem bandFrame_coord_bandSec (x : Fin n → KB) :
    (E.bandFrame n).coord (E.bandSec KB n x) = x := by
  rw [← bandFrame_synth]
  exact (E.bandFrame_basis n).coord_synth x

variable {n}

theorem bandFrame_for (hn : 0 < n) : (E.bandFrame n).For (n • E.theta KB) :=
  (E.bandFrame_basis n).isFor (E.band_mem KB n)
    (fun _ hs => BandBasis.surj E KB hn hs)

theorem over_bandSec_iff (x : Fin n → KB) :
    (E.bandSec KB n x).Over F ↔ ∀ i, x i ∈ F := by
  constructor
  · intro h i
    rw [F.mem_iff_fix]
    intro σ hσ
    have hx := h σ hσ
    rw [twist_bandSec] at hx
    exact congrFun (BandBasis.injective E KB n hx) i
  · rw [← bandFrame_synth]
    exact (E.bandFrame_over n).synth_over

theorem BandBound.loss {E : Curve} {r : RP} {v : Abs r} {K : ℝ}
    (h : E.BandBound n v K) (hK : 0 ≤ K) :
    (E.bandFrame n).Loss v (n • E.theta KB) K where
  nonneg := hK
  sec i := h.single i
  coord _ hs _ hb i := by
    obtain ⟨x,rfl⟩ := BandBasis.surj E KB (Fin.pos i) hs
    simpa using h.lower hb i

end Curve

namespace Frame

variable {ι : Type} {X Y : Space KB} (F : Frame X ι)
variable (p : Y ⟶ X) (q : X ⟶ Y)

/-- Along a split projection (or any map and section). -/
@[expose] def along : Frame Y ι :=
  F.via q.comap.toLinearMap p.comap.toLinearMap

theorem along_sec (i) : (F.along p q).sec i = p.comap (F.sec i) := rfl
theorem along_coord (s) : (F.along p q).coord s = F.coord (q.comap s) := rfl
theorem along_synth [Fintype ι] (x) :
    (F.along p q).synth x = p.comap (F.synth x) :=
  via_synth (g := p.comap.toLinearMap) x

variable {p q}

theorem along_coord_comap (e : q ≫ p = 𝟙 _) (s) :
    (F.along p q).coord (p.comap s) = F.coord s := by
  rw [along_coord, ← comp_comap, e, id_comap]

theorem along_proj (e : q ≫ p = 𝟙 _) : (F.along p q).proj = F.proj := by
  ext i j
  rw [proj_apply, along_sec, along_coord_comap F e]
  rfl

variable {F} {L : Line X}

theorem Over.along [X.GalStable] [Y.GalStable] {K : NF}
    (h : F.Over K) (hp : p.Over K) (e : q ≫ p = 𝟙 _) : (F.along p q).Over K where
  sec_over i := (h.sec_over i).comap hp
  proj_mem i j := by
    rw [along_proj F e]; exact h.proj_mem i j

variable [Fintype ι]

theorem For.along (h : F.For L) (e : q ≫ p = 𝟙 _)
    (hid : ∀ s ∈ (L.pull p).sects, p.comap (q.comap s) = s) :
    (F.along p q).For (L.pull p) where
  sec_mem i := L.comap_mem p (h.sec_mem i)
  synth_coord s hs := by
    have ht : q.comap s ∈ L.sects := by
      have := (L.pull p).comap_mem q hs
      rwa [← Line.pull_comp, e, Line.pull_id] at this
    rw [along_synth, along_coord, h.synth_coord ht, hid _ hs]

omit [Fintype ι] in
theorem Loss.along [X.Group] [Y.Group]
    [X.ProperConnected] [Y.ProperConnected] [X.ValProper] [Y.ValProper]
    {r : RP} {v : Abs r} {C : ℝ}
    (h : F.Loss v L C) (e : q ≫ p = 𝟙 _) (hp : p.Additive)
    (hL : L.Canonical) :
    (F.along p q).Loss v (L.pull p) C where
  nonneg := h.nonneg
  sec i y := by
    rw [along_sec, hL.size_pull hp]
    exact h.sec i _
  coord s hs _ hb := by
    rw [along_coord]
    apply h.coord
    · have := (L.pull p).comap_mem q hs
      rwa [← Line.pull_comp, e, Line.pull_id] at this
    · intro x
      have h' := hb (q x)
      rw [Line.size, hL.gauge_pull hp, ← comp_apply, e] at h'
      exact h'

end Frame

namespace Curve

variable (E : Curve) (i n : ℕ)

/-- Insert in axis i, zero elsewhere. -/
@[expose] def axisInsert : ((color i).curve E).X KB ⟶ E.world :=
  Space.vary (F := fun j => ((color j).curve E).X KB) 0 i

theorem axisInsert_axis :
    E.axisInsert i ≫ E.axis KB color i = 𝟙 _ :=
  Hom.ext _ _ (fun x => vary_same (F := fun j => ((color j).curve E).X KB) 0 i x)

/-- Axis version of band frame. -/
@[expose] def axisFrame : Frame E.world (Fin n) :=
  (((color i).curve E).bandFrame n).along (E.axis KB color i) (E.axisInsert i)

theorem axisFrame_sec (j) :
    (E.axisFrame i n).sec j =
      (E.axis KB color i).comap (((color i).curve E).band KB n j) := by
  rw [axisFrame, Frame.along_sec, bandFrame_sec]

theorem axisFrame_synth (x) :
    (E.axisFrame i n).synth x =
      (E.axis KB color i).comap (((color i).curve E).bandSec KB n x) := by
  rw [axisFrame, Frame.along_synth, bandFrame_synth]

theorem axisFrame_coord_comap (s) :
    (E.axisFrame i n).coord ((E.axis KB color i).comap s) =
      (((color i).curve E).bandFrame n).coord s :=
  Frame.along_coord_comap _ (E.axisInsert_axis i) s

variable [BandBasis]

theorem axisFrame_proj : (E.axisFrame i n).proj = 1 := by
  rw [axisFrame, Frame.along_proj _ (E.axisInsert_axis i), bandFrame_proj]

theorem axisFrame_over {F : NF} : (E.axisFrame i n).Over F :=
  (bandFrame_over _ n).along (E.over_axis color i) (E.axisInsert_axis i)

end Curve

namespace Frame

variable (X : Space KB) [X.Group]

/-- Unit frame. -/
@[expose] def one : Frame X (Fin 1) where
  sec _ := 1
  coord := LinearMap.pi fun _ => (Fn.eval (0 : X (LR.self KB))).toLinearMap

theorem one_sec (i) : (one X).sec i = 1 := rfl
theorem one_coord (s) (i) : (one X).coord s i = s (0 : X (LR.self KB)) := rfl

theorem one_proj : (one X).proj = 1 := by
  ext i j
  rw [proj_apply, one_coord, one_sec, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
  rfl

theorem one_for [X.ProperConnected] : (one X).For 0 where
  sec_mem _ := Line.one_mem
  synth_coord s hs := by
    have h := Line.mem_zero.mp hs
    rw [synth_apply, Fintype.sum_unique, one_coord, one_sec, Algebra.smul_def, mul_one]
    ext R x
    let g : Grid (fun _ : Unit => LR.self KB) R := .one (Algebra.ofId KB R)
    have hx := reg_const h (X.map g (fun _ => 0)) x
    rw [mem_Reg.mp h g] at hx
    exact hx

theorem one_over [X.GalStable] {F : NF} : (one X).Over F :=
  ((basis_iff _).mpr (one_proj X)).over fun _ => .one

theorem one_loss {r : RP} (v : Abs r) : (one X).Loss v 0 1 where
  nonneg := zero_le_one
  sec i x := by rw [one_sec]; simp
  coord _ _ _ hb i := by
    rw [one_coord]
    simpa using hb 0

end Frame
end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM

open AG Filter

namespace FinFrame

variable {X : Space KB} [X.GalStable] [X.Group]

/-- Controlled costs, exceptional places based on E. Spatial
dimension parameter g. -/
structure Good (f : FinFrame X) (E : Curve) (L : Line X) (g : ℕ)
    (C : ℝ) (D : ℕ) : Prop extends f.frame.For L, f.frame.Over iField where
  loss {r : RP} (v : Abs r) : f.frame.Loss v L (E.clip r (Real.exp (C * D)))
  size_le : (f.size : ℝ) ≤ C * D ^ (2*g)

end FinFrame

namespace Curve

variable (E : Curve) (A : HMat ℕ)

/-- Success condition in support s. -/
@[expose] def FramesOK (s : Finset ℕ) (f : ℕ → FinFrame E.world) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in divFilter, (f D).Good E (E.dLine D A) s.card C D

end Curve

namespace FinFrame.Good

variable {X : Space KB} [X.GalStable] [X.Group]
variable {f : FinFrame X} {E : Curve} {L : Line X} {g D : ℕ} {C : ℝ}

theorem «for» (h : f.Good E L g C D) : f.frame.For L := h.toFor

theorem over (h : f.Good E L g C D) : f.frame.Over iField := h.toOver

theorem mono (h : f.Good E L g C D) {C' : ℝ} (hle : C ≤ C') :
    f.Good E L g C' D where
  toFor := h.toFor
  toOver := h.toOver
  loss v := (h.loss v).mono (E.clip_mono _ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hle (by positivity))))
  size_le := h.size_le.trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem loss_good (h : f.Good E L g C D) {p} (hp : E.Good p) (v : Abs (some p)) :
    f.frame.Loss v L 1 := by
  simpa only [E.clip_good hp] using h.loss v

end FinFrame.Good

end OAI.NumberTheory.BSD.RADCOM
