module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate

/-!
# Field and packet tubes

Column rules and evaluation on a tile with height coordinate.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {b : Tile X}

namespace FiberEquations.Column

variable (b) (et ex ea : X)

private theorem norm_height_pd (f : TrigonometricField b.sky) :
    ‖TrigonometricField.pd (0, 1) f‖ ≤ reach⁻¹ * ‖f‖ := by
  rw [le_inv_mul_iff₀ reach_pos]
  have h : Tendsto id (𝓝[<] reach) (𝓝 reach) := tendsto_id'.2 nhdsWithin_le_nhds
  refine le_of_tendsto (h.mul_const _) ?_
  filter_upwards [Ioo_mem_nhdsLT reach_pos] with r hr
  obtain ⟨z, hz⟩ := exists_norm_col_eq hr.1
  change r * _ ≤ _
  rw [← hz, ← norm_smul, ← TrigonometricField.pd_smul_dir]
  apply TrigonometricField.pd_bound
  simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ⟨b.zero_mem_cap, hz.trans_lt hr.2⟩

instance : (fld b et ex ea).toTube.Sound where
  dh_mul := TrigonometricField.pd_mul _
  tr_mul _ _ := rfl
  tr_one := rfl
  norm_dh := norm_height_pd b
  norm_tr f := TrigonometricField.norm_slice_le f _

private theorem pd_H (z : X × 𝓡) :
    TrigonometricField.pd z (fld b et ex ea).H = TrigonometricField.const z.2 :=
  TrigonometricField.pd_linear _ (.snd ..) (fun _ hx => fld_H _ _ _ hx) z

def fldDir : Axis → X
  | .time => et
  | .space => ex
  | .angle => ea

theorem fld_D (i) :
    (fld b et ex ea).D i = TrigonometricField.pd (fldDir et ex ea i, 0) := by cases i <;> rfl

instance : (fld b et ex ea).Sound where
  D_mul i := by rw [fld_D]; exact TrigonometricField.pd_mul _
  D_comm i j := by rw [fld_D, fld_D]; exact TrigonometricField.pd_comm _ _
  D_dh i := by rw [fld_D]; exact TrigonometricField.pd_comm _ _
  lift_mul _ _ := rfl
  lift_one := rfl
  tr_lift f := TrigonometricField.slice_fst _ _
  dh_lift f := TrigonometricField.pd_fst_eq_zero f rfl
  tr_H := by
    ext x hx
    rw [fld_tr _ _ _ _ hx, fld_H _ _ _ (show (x, 0) ∈ b.sky.dom from ⟨hx, height_zero⟩)]
    exact map_zero _
  D_H i := by rw [fld_D, pd_H]; exact congrArg TrigonometricField.const (map_zero _)
  dh_H := (pd_H b _ _ _ _).trans (congrArg TrigonometricField.const (map_one _))

instance : (pkt b et ex).toTube.Sound :=
  let c := fld b et ex 0
  let hom := Pack.ringLift (ι := Label) c.tr c.tr_one c.tr_mul
  {
    dh_mul := Packet.pd_mul _
    tr_mul := hom.map_mul
    tr_one := hom.map_one
    norm_dh f := Pack.norm_of_bound f (inv_nonneg.mpr reach_pos.le) (fun i => c.norm_dh (f i))
    norm_tr f := Pack.norm_le fun i => (c.norm_tr _).trans (f.norm_apply_le i)
  }

/-- Horizontal derivative on packets sends a constant-mode field to
the corresponding derivative (angle speed zero). -/
theorem pkt_D_single (i) (f : TrigonometricField b.sky) :
    (pkt b et ex).D i (Pack.single 0 f) = Pack.single 0 ((fld b et ex 0).D i f) := by
  cases i with
  | time | space => exact Packet.pd_single ..
  | angle =>
    refine (Packet.da_single ..).trans (congrArg (Pack.single _) ?_)
    rw [fld_D]
    rw [map_zero, zero_smul]
    exact (TrigonometricField.pd_zero_dir _).symm

private theorem pkt_pd_D (i) (v) (f : Packet b.sky) :
    Packet.pd v ((pkt b et ex).D i f) = (pkt b et ex).D i (Packet.pd v f) := by
  cases i with
  | time | space => exact Packet.pd_comm ..
  | angle => exact Packet.pd_da ..

instance : (pkt b et ex).Sound :=
  let c := fld b et ex 0
  let hom := Pack.ringLift (ι := Label) c.lift c.lift_one c.lift_mul
  {
    D_mul i := by
      cases i with
      | time | space => exact Packet.pd_mul _
      | angle => exact Packet.da_mul
    D_comm i j f := by
      cases i with
      | time | space => exact pkt_pd_D b et ex j _ f
      | angle =>
        cases j with
        | time | space => exact (pkt_pd_D b et ex .angle _ f).symm
        | angle => rfl
    D_dh i f := (pkt_pd_D b et ex i _ f).symm
    lift_mul := hom.map_mul
    lift_one := hom.map_one
    tr_lift f := Pack.ext fun i => c.tr_lift (f i)
    dh_lift f := Pack.ext fun i => c.dh_lift (f i)
    tr_H := by
      change Pack.map c.tr (Pack.single 0 _) = _
      rw [Pack.map_single, tr_H]
      simp
    D_H i := by rw [pkt_H, pkt_D_single, D_H]; simp
    dh_H := by
      change Pack.map c.dh (Pack.single 0 _) = _
      rw [Pack.map_single, dh_H, Pack.single_zero_one]
  }

variable {b}

/-- Recover a field from its coefficients at height zero. -/
theorem fld_taylor {x} (hx : x ∈ b.dom) {z : 𝓡} (hz : ‖z‖ < reach) (f : TrigonometricField b.sky) :
    HasSum (fun n => (z : 𝓒) ^ n * (fld b et ex ea).coeff n f x) (f (x, z)) := by
  have ho : (x, 0) ∈ b.sky.dom := ⟨hx, height_zero⟩
  have hv (s : 𝓡) (hs : ‖s‖ < reach) : s • (0, 1) ∈ b.sky.cap := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact ⟨b.zero_mem_cap, hs⟩
  have h := f.hasSum_step ho hv hz
  rw [show ((x, 0) : X × 𝓡) + z • (0, 1) = (x, z) by simp] at h
  refine h.congr_fun fun n => ?_
  rw [Tube.coeff_apply, TrigonometricField.smul_apply, fld_tr _ _ _ _ hx]
  rfl

/-- Evaluate a field graph where it has real height. -/
theorem fld_eval_apply {h : TrigonometricField b} (hh : ‖h‖ < reach) {x} (hx : x ∈ b.dom)
    {z : 𝓡} (hz : h x = z) (f : TrigonometricField b.sky) :
    (fld b et ex ea).eval h f x = f (x, z) := by
  have hs := (fld b et ex ea).hasSum_map_eval (TrigonometricField.ev x)
    (TrigonometricField.continuous_apply _) hh f
  rw [TrigonometricField.ev_apply, hz] at hs
  have hz' : ‖z‖ < reach := by simpa [hz] using (h.norm_apply_le x).trans_lt hh
  exact hs.unique (fld_taylor et ex ea hx hz' f)

theorem pkt_coeff_apply (i : Label) (n : ℕ) (f : Packet b.sky) :
    (pkt b et ex).coeff n f i = (fld b et ex 0).coeff n (f i) := by
  induction n generalizing f with
  | zero => rw [Tube.coeff_zero, Tube.coeff_zero]; rfl
  | succ n ih =>
    rw [Tube.coeff_succ, Tube.coeff_succ, Pack.smul_apply, ih]
    rfl

/-- Evaluate a packet graph where the height packet has a small real value. -/
theorem pkt_eval_apply {h : Packet b} (hh : ‖h‖ < reach) {x} (hx : x ∈ b.dom)
    {z : 𝓡} (hz : ‖z‖ < reach) (he : Packet.ev x h = algebraMap _ _ (z : 𝓒))
    (f : Packet b.sky) :
    Packet.ev x ((pkt b et ex).eval h f) = Packet.ev (x, z) f := by
  have hs := (pkt b et ex).hasSum_map_eval (Packet.ev x) (Packet.continuous_ev _) hh f
  rw [he] at hs
  refine Pack.ext fun i => ((Pack.proj 𝓒 i).hasSum hs).unique
    ((fld_taylor et ex 0 hx hz (f i)).congr_fun fun n => ?_)
  change (_ * _ : Pack Label 𝓒) i = _
  rw [← map_pow, ← Algebra.smul_def, Pack.smul_apply, Packet.ev_apply, pkt_coeff_apply, smul_eq_mul]

/-! ## Compatibility with pages -/

attribute [local instance high] cacheVol cacheFVol

namespace Over

variable {et ex ea} {s : Set X}

theorem fld_pd {f g} (h : (fld b et ex ea).Over s f g)
    (ho : IsOpen s) (hs : s ⊆ b.dom) (v : X × 𝓡) :
    (fld b et ex ea).Over s (TrigonometricField.pd v f) (TrigonometricField.pd v g) := by
  intro x hx y hy
  have hm : (x, y) ∈ b.sky.dom := ⟨hs hx, hy⟩
  have he : f =ᶠ[𝓝 (x, y)] g :=
    ((ho.prod heightTile.isOpen).eventually_mem (show (x, y) ∈ _ from ⟨hx, hy⟩)).mono
      fun z hz => h z.1 hz.1 z.2 hz.2
  exact TrigonometricField.pd_congr hm hm he v

theorem fld_dh {f g} (h : (fld b et ex ea).Over s f g) (hs : s ⊆ b.dom) :
    (fld b et ex ea).Over s (TrigonometricField.pd (0, 1) f) (TrigonometricField.pd (0, 1) g) :=
  fun x hx _ hy => vertical_congr f g (hs hx) hy (h x hx)

theorem pkt_label {f g} (h : (pkt b et ex).Over s f g) (i : Label) :
    (fld b et ex 0).Over s (f i) (g i) :=
  fun x hx y hy => congrArg (fun z => z i) (h x hx y hy)

theorem pkt_pd {f g} (h : (pkt b et ex).Over s f g)
    (ho : IsOpen s) (hs : s ⊆ b.dom) (v : X × 𝓡) :
    (pkt b et ex).Over s (Packet.pd v f) (Packet.pd v g) :=
  fun x hx y hy => Pack.ext fun i => (h.pkt_label i).fld_pd ho hs v x hx y hy

end Over

section Lifts

variable (b) (y q : Tile 𝓡)

theorem sample_lift (f : Packet b) (k : Block) (j : Strip) (i : Label) :
    sampleLift b y q f k j i = TrigonometricField.fst (TrigonometricField.fst (f i)) := rfl

theorem sample_norm (f : Packet b) : ‖sampleLift b y q f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun k =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j =>
      Pack.norm_le fun i => ?_
  rw [sample_lift, TrigonometricField.norm_fst, TrigonometricField.norm_fst]
  exact f.norm_apply_le i

variable [CellCap b]

theorem liftV_sample : liftV (a := b) = sampleLift b yBand.tile b.qBand.tile := by
  refine ContinuousLinearMap.ext fun f => funext fun k => funext fun j => ?_
  rw [liftV_apply]
  rfl

end Lifts

variable (b)

section

variable [CellCap b]

instance : (fld b et ex ea).Works (FiberEquations.fld b et ex ea) where
  D_lift i f := by cases i <;> exact TrigonometricField.pd_fst ..
  tr_D i f := by cases i <;> exact (TrigonometricField.pd_slice ..).symm
  ev_tr hx f := TrigonometricField.slice_apply _ height_zero hx
  ev_lift hx h hh f := fld_lift et ex ea f ⟨hx, hh⟩
  over_D i _ _ _ hs h := by
    rw [fld_D]
    exact h.fld_pd hs.isOpen hs.sub _
  over_dh hs h := h.fld_dh hs
  page_norm_lift f := by
    change ‖liftF f‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j => ?_
    rw [liftF_apply, TrigonometricField.norm_fst, TrigonometricField.norm_fst]

end

private theorem packet_works {L : Type} [NormedCommRing L] [NormedAlgebra 𝓒 L]
    (p : Page X (Packet b) L (Pack Label 𝓒)) (hnorm : ∀ f, ‖p.lift f‖ ≤ ‖f‖) :
    (pkt b et ex).Works
      {p with dom := b.dom, ev := Packet.ev, dt :=
        Packet.pd et, dx := Packet.pd ex, da := Packet.da} where
  D_lift i f := by
    cases i with
    | time | space => exact Pack.ext fun j => TrigonometricField.pd_fst ..
    | angle => exact Packet.da_map ..
  tr_D i f := by
    cases i with
    | time | space => exact Pack.ext fun j => (TrigonometricField.pd_slice ..).symm
    | angle => exact (Packet.da_map ..).symm
  ev_tr hx f := Pack.ext fun j => pkt_tr et ex f j hx
  ev_lift hx _ hh f := Pack.ext fun j => pkt_lift et ex f j ⟨hx, hh⟩
  over_D i _ _ _ hs h := by
    cases i with
    | time | space => exact h.pkt_pd hs.isOpen hs.sub _
    | angle =>
      exact fun x hx y hy => Pack.ext fun j => ((h.pkt_label j).smul _ x hx y hy)
  over_dh hs h := fun x hx y hy => Pack.ext fun j => ((h.pkt_label j).fld_dh hs x hx y hy)
  page_norm_lift := hnorm

section

attribute [local instance high] cacheSampleRing cacheSample

variable (y q : Tile 𝓡)

instance : (pkt b et ex).Works (pktSample b y q et ex) :=
  packet_works b et ex (pktSample b y q et ex) (sample_norm _ _ _)

end

variable [CellCap b]

instance : (pkt b et ex).Works (FiberEquations.pkt b et ex) :=
  packet_works b et ex (FiberEquations.pkt b et ex) fun f => by
    change ‖liftV f‖ ≤ _
    rw [liftV_sample]
    exact sample_norm _ _ _ _

end FiberEquations.Column
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
