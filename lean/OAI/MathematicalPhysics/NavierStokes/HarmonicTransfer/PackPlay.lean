module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Eval
import Mathlib.Analysis.Calculus.FDeriv.Linear
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter
open scoped FastPack

variable [Scale]

abbrev Ex.physK : ℝ := 10
abbrev physK : 𝓡 := cpowN Ex.physK

theorem pcap_pos : 0 < ‖physK‖⁻¹ := by tfast
theorem physK_le : ‖physK‖⁻¹ ≤ ‖K‖⁻¹ := by tfast

theorem pcap_one : ‖physK‖⁻¹ ≤ 1 := by tfast

def physAxis : Tile 𝓡 := Tile.full _ pcap_pos

theorem physTime_step (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] {v : 𝓡}
    (hv : ‖v‖ ≤ ‖physK‖⁻¹) : v ∈ τ.cap := by
  have h := (FrameCap.et_cap (b := τ.prod zTile) (hv.trans physK_le)).1
  simpa only [Prod.smul_fst, Frame.et_base, smul_eq_mul, mul_one] using h

def Tile.physTime (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] : Tile 𝓡 where
  dom := τ.dom
  cap := physAxis.cap
  nonempty := τ.nonempty
  cap_mem := physAxis.cap_mem
  step _ _ hx hv := τ.step hx (physTime_step τ hv)

abbrev physTime := timeTile.physTime

abbrev Tile.physS (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] : Tile (((𝓡 × 𝓡) × 𝓡) × 𝓡) :=
  ((τ.physTime.prod physAxis).prod physAxis).prod physAxis

abbrev physS : Tile (((𝓡 × 𝓡) × 𝓡) × 𝓡) := ((physTime.prod physAxis).prod physAxis).prod physAxis
abbrev physY : Tile ((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) := physS.prod yBand.tile
abbrev physQ : Tile (((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) × 𝓡) := physY.prod qBand.tile
abbrev PhysS := TrigonometricField physS
abbrev PhysY := TrigonometricField physY
abbrev PhysQ := TrigonometricField physQ

@[simp] theorem physAxis_dom : physAxis.dom = Set.univ := rfl
@[simp] theorem physTime_dom : physTime.dom = timeTile.dom := rfl

theorem Tile.physS_mem {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] {x} :
    x ∈ τ.physS.dom ↔ x.1.1 ∈ (τ.prod zTile).dom :=
  ⟨fun hx => ⟨hx.1.1.1, trivial⟩, fun hx => ⟨⟨⟨hx.1, trivial⟩, trivial⟩, trivial⟩⟩

theorem physS_mem {x} : x ∈ physS.dom ↔ x.1.1 ∈ slab.dom :=
  Tile.physS_mem

def PhysS.da : PhysS →L[𝓒] PhysS := TrigonometricField.pd ((0, 1), 0)
def PhysY.da : PhysY →L[𝓒] PhysY := TrigonometricField.pd (((0, 1), 0), 0)
def PhysQ.da : PhysQ →L[𝓒] PhysQ := TrigonometricField.pd ((((0, 1), 0), 0), 0)
def PhysY.dy : PhysY →L[𝓒] PhysY := TrigonometricField.pd (0, 1)
def PhysQ.dy : PhysQ →L[𝓒] PhysQ := TrigonometricField.pd ((0, 1), 0)
def PhysQ.dq : PhysQ →L[𝓒] PhysQ := TrigonometricField.pd (0, 1)

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A change of variables to physical and dummy coordinates. -/
structure Deck (p : Tile X) (b : Tile Y) where
  base : X →L[𝓡] Y
  θ : X →L[𝓡] 𝓡
  ψ : X →L[𝓡] 𝓡
  dom : Set.MapsTo base p.dom b.dom
  cap : Set.MapsTo base p.cap b.cap
  θ_cap : ∀ v ∈ p.cap, ‖θ v‖ ≤ 1
  ψ_cap : ∀ v ∈ p.cap, ‖ψ v‖ ≤ 1

variable {p : Tile X} {b : Tile Y}

def Deck.prod {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    (d : Deck p b) (c : Tile Z) : Deck (p.prod c) (b.prod c) where
  base := (d.base.comp (.fst ..)).prod (.snd ..)
  θ := d.θ.comp (.fst ..)
  ψ := d.ψ.comp (.fst ..)
  dom _ hx := ⟨d.dom hx.1, hx.2⟩
  cap _ hv := ⟨d.cap hv.1, hv.2⟩
  θ_cap _ hv := d.θ_cap _ hv.1
  ψ_cap _ hv := d.ψ_cap _ hv.1

def Tile.deckS (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] : Deck τ.physS (τ.prod zTile) where
  base := (ContinuousLinearMap.fst ..).comp (.fst ..)
  θ := (ContinuousLinearMap.snd ..).comp (.fst ..)
  ψ := .snd ..
  dom _ hx := ⟨hx.1.1.1, trivial⟩
  cap _ hv := ⟨physTime_step τ hv.1.1.1, le_trans hv.1.1.2 physK_le⟩
  θ_cap _ hv := le_trans hv.1.2 pcap_one
  ψ_cap _ hv := le_trans hv.2 pcap_one

abbrev deckS : Deck physS slab := timeTile.deckS

abbrev deckY : Deck physY ySlab := deckS.prod yBand.tile
abbrev deckQ : Deck physQ qSlab := deckY.prod qBand.tile

namespace Deck

variable {x : X} (d : Deck p b)

def phase (i : Label) : X →L[𝓡] 𝓡 :=
  (Label.m i : 𝓡) • d.θ + (i.2 : 𝓡) • d.ψ

theorem phase_apply (i : Label) (x : X) :
    d.phase i x = Label.m i * d.θ x + i.2 * d.ψ x := rfl

@[simp] theorem phase_zero : d.phase 0 = 0 := by ext; simp [phase_apply]

private theorem phase_bound (i : Label) {v : X} (ht : ‖d.θ v‖ ≤ 1) (hu : ‖d.ψ v‖ ≤ 1) :
    ‖d.phase i v‖ ≤ 1 := by
  rw [phase_apply, ← map_intCast (fixedHom (𝕜 := ℝ)), ← map_ratCast (fixedHom (𝕜 := ℝ))]
  exact um_add (um_mul_left (norm_fixed_le _) ht) (um_mul_left (norm_fixed_le _) hu)

theorem phase_ok (i : Label) : p.PhaseOK (d.phase i) :=
  fun _ hv => d.phase_bound _ (d.θ_cap _ hv) (d.ψ_cap _ hv)

theorem maps : p.Maps b d.base :=
  .linear d.base (fun _ h => d.dom h) (fun _ h => d.cap h)

def voice (i : Label) : TrigonometricField b →L[𝓒] TrigonometricField p :=
  (TrigonometricField.modulate (d.phase i)).comp (TrigonometricField.pull d.maps)

theorem norm_voice_le (i : Label) (f : TrigonometricField b) : ‖d.voice i f‖ ≤ ‖f‖ :=
  (TrigonometricField.norm_modulate (d.phase_ok _) (TrigonometricField.pull d.maps f)).le.trans
    (TrigonometricField.norm_pull_le ..)

def tracks : Packet b →L[𝓒] Packet p :=
  Pack.diag d.voice zero_le_one (fun i f => (d.norm_voice_le i f).trans (one_mul _).ge)

/-- Sum over labels, inserting both angular and dummy carriers. -/
def play : Packet b →L[𝓒] TrigonometricField p :=
  (Pack.totalL 𝓒).comp d.tracks

/-! ## Playing -/

theorem voice_def (i : Label) (f : TrigonometricField b) :
    d.voice i f = TrigonometricField.modulate (d.phase i) (TrigonometricField.pull d.maps f) := rfl

theorem voice_apply (i : Label) (f : TrigonometricField b) (hx : x ∈ p.dom) :
    d.voice i f x = wave (Label.m i * d.θ x + i.2 * d.ψ x) * f (d.base x) := by
  rw [voice_def, TrigonometricField.modulate_apply
    (d.phase_ok _) _ hx, TrigonometricField.pull_apply _ _ hx]
  rfl

theorem voice_zero (f : TrigonometricField b) : d.voice 0 f = TrigonometricField.pull d.maps f := by
  rw [voice_def, phase_zero, TrigonometricField.modulate_zero_phase]

@[simp] theorem play_single (i : Label) (f : TrigonometricField b) :
    d.play (Pack.single i f) = d.voice i f := by
  rw [play, ContinuousLinearMap.comp_apply, tracks,
    Pack.diag_single, Pack.totalL_apply, Pack.total_single]

theorem play_single_apply (f : TrigonometricField b) (hx : x ∈ p.dom) :
    d.play (Pack.single 0 f) x = f (d.base x) := by
  rw [d.play_single, d.voice_zero, TrigonometricField.pull_apply _ _ hx]

theorem hasSum_play (f : Packet b) :
    HasSum (fun i => d.voice i (f i)) (d.play f) :=
  (d.tracks f).summable.hasSum

theorem hasSum_play_apply (f : Packet b) (hx : x ∈ p.dom) :
    HasSum (fun i => wave (Label.m i * d.θ x + i.2 * d.ψ x) * f i (d.base x)) (d.play f x) :=
  ((TrigonometricField.evL x).hasSum (d.hasSum_play f)).congr_fun fun _ =>
    (d.voice_apply _ _ hx).symm

theorem play_sector (f : Packet b) (hx : x ∈ p.dom) :
    d.play f x = Pack.sector (Label.angles (d.θ x) (d.ψ x)) (Packet.ev (d.base x) f) :=
  (d.hasSum_play_apply f hx).unique
    (Pack.hasSum_sector (Label.angles (d.θ x) (d.ψ x)) (Packet.ev (d.base x) f))

theorem play_eval (f : Packet b) (hx : x ∈ p.dom) (h : d.ψ x = 0) :
    d.play f x = f.eval (d.base x) (d.θ x) := by
  rw [play_sector _ _ hx, h, Packet.eval_sector]

theorem norm_play_apply_le {f : Packet b} (hx : x ∈ p.dom)
    {r : ℝ} (h : ∀ i, ‖f i (d.base x)‖ ≤ r) : ‖d.play f x‖ ≤ r := by
  rw [play_sector _ _ hx]
  exact (Pack.norm_sector_le ..).trans (Pack.norm_le h)

theorem norm_play_le (f : Packet b) : ‖d.play f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le fun _ hx => d.norm_play_apply_le hx (fun _ => Packet.norm_at_le ..)

theorem play_apply_eq_zero {f : Packet b} (hx : x ∈ p.dom)
    (h : ∀ i, f i (d.base x) = 0) : d.play f x = 0 :=
  norm_le_zero_iff.mp (d.norm_play_apply_le hx (by simp [h]))

/-! ## Algebra -/

@[simp] theorem play_mul (f g : Packet b) : d.play (f * g) = d.play f * d.play g :=
  TrigonometricField.ext fun x hx => by
    simp only [TrigonometricField.mul_apply, d.play_sector _ hx, map_mul]

@[simp] theorem play_one : d.play 1 = 1 := by
  rw [← Pack.single_zero_one, play_single, voice_zero, TrigonometricField.pull_one]

@[simp] theorem play_star (f : Packet b) : d.play (star f) = star (d.play f) :=
  TrigonometricField.ext fun x hx => by
    simp only [TrigonometricField.star_apply, d.play_sector _ hx, Packet.ev_star, Pack.sector_star]

theorem play_real {f} (h : star f = f) : star (d.play f) = d.play f := by
  rw [← d.play_star, h]

theorem voice_mul (i j : Label) (f g : TrigonometricField b) :
    d.voice (i + j) (f * g) = d.voice i f * d.voice j g := by
  rw [← play_single, ← Pack.single_mul_single, play_mul, play_single, play_single]

theorem voice_star (i : Label) (f : TrigonometricField b) :
    d.voice (-i) (star f) = star (d.voice i f) := by
  rw [← play_single, ← Pack.star_single, play_star, play_single]

def playAlg : Packet b →ₐ[𝓒] TrigonometricField p :=
  AlgHom.ofLinearMap d.play.toLinearMap d.play_one d.play_mul

@[simp] theorem playAlg_apply (f : Packet b) : d.playAlg f = d.play f := rfl

@[simp] theorem play_pow (f : Packet b) (n : ℕ) : d.play (f ^ n) = (d.play f) ^ n :=
  map_pow d.playAlg ..

theorem play_inverse {f : Packet b} (hf : IsUnit f) :
    d.play (Ring.inverse f) = Ring.inverse (d.play f) := by
  change d.playAlg _ = Ring.inverse (d.playAlg _)
  rw [Ring.inverse_of_isUnit hf, Ring.inverse_of_isUnit (hf.map _), IsUnit.unit_inv_map]

/-! ## Differentiation -/

theorem pd_voice (i : Label) (f : TrigonometricField b) (v : X) :
    TrigonometricField.pd v (d.voice i f) =
      d.voice i (TrigonometricField.pd (d.base v) f + (cI * d.phase i v) • f) := by
  rw [voice_def, TrigonometricField.pd_modulate (d.phase_ok i),
      TrigonometricField.pd_pull _ _ _ (d.base v) (by simp [dirDerivWithin]), voice_def,
        map_add (TrigonometricField.pull _), map_smul (TrigonometricField.pull _)]

theorem pd_play {v : X} (hs : d.ψ v = 0) (f : Packet b) :
    TrigonometricField.pd v (d.play f) =
      d.play (Packet.pd (d.base v) f + (d.θ v : 𝓒) • Packet.da f) := by
  apply ((TrigonometricField.pd v).hasSum (d.hasSum_play f)).unique
  refine (d.hasSum_play _).congr_fun fun i => ?_
  rw [pd_voice]
  rw [Pack.add_apply, Pack.smul_apply, Packet.pd_apply, Packet.da_apply]
  rw [phase_apply, hs, mul_zero, add_zero, map_mul, map_intCast, ← mul_assoc, mul_comm,
    smul_smul, Label.im_eq]

theorem play_pd {v : X} {u : Y} (hu : d.base v = u) (ht : d.θ v = 0) (hs : d.ψ v = 0)
    (f : Packet b) : d.play (Packet.pd u f) = TrigonometricField.pd v (d.play f) := by
  rw [pd_play _ hs, ht, map_zero, zero_smul, add_zero, hu]

theorem play_da {v : X} (hu : d.base v = 0) (ht : d.θ v = 1) (hs : d.ψ v = 0)
    (f : Packet b) : d.play (Packet.da f) = TrigonometricField.pd v (d.play f) := by
  rw [pd_play _ hs, ht, map_one, one_smul, hu, Packet.pd_zero_dir, zero_add]

/-! ## Naturality -/

variable {X' Y' : Type} {X₀' Y₀' : ℕ → Type}
  [Model X' X₀'] [NormedAddCommGroup X'] [NormedSpace 𝓡 X']
  [Model Y' Y₀'] [NormedAddCommGroup Y'] [NormedSpace 𝓡 Y']
  {p' : Tile X'} {b' : Tile Y'}

theorem play_eq_play (d' : Deck p' b')
    {x'} (hx : x ∈ p.dom) (hx' : x' ∈ p'.dom)
    (hθ : d.θ x = d'.θ x') (hψ : d.ψ x = d'.ψ x')
    {f : Packet b} {g : Packet b'} (h : ∀ i, f i (d.base x) = g i (d'.base x')) :
    d.play f x = d'.play g x' := by
  rw [play_sector _ _ hx, play_sector _ _ hx', hθ, hψ]
  exact congrArg _ (Pack.ext h)

theorem play_apply_congr {f g : Packet b} (hx : x ∈ p.dom)
    (h : ∀ i, f i (d.base x) = g i (d.base x)) : d.play f x = d.play g x :=
  d.play_eq_play d hx hx rfl rfl h

/-- Playing commutes with any operator that is natural over a fiber of
fixed angles. -/
theorem natural {d : Deck p b} {d' : Deck p' b'}
    {L : TrigonometricField p →L[𝓒] TrigonometricField p'}
      {M : TrigonometricField b →L[𝓒] TrigonometricField b'}
    (h : ∀ x ∈ p'.dom, ∀ (g : TrigonometricField b) (g' : TrigonometricField p),
      (∀ y ∈ p.dom, d.θ y = d'.θ x → d.ψ y = d'.ψ x → g (d.base y) = g' y) →
      M g (d'.base x) = L g' x)
    (f : Packet b) : d'.play (Pack.map M f) = L (d.play f) := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [play_sector _ _ hx, ← Packet.sector_apply, Pack.sector_map]
  refine h _ hx _ _ fun y hy e e' => ?_
  rw [play_sector _ _ hy, Packet.sector_apply, e, e']

variable (c : Tile X')

theorem play_fst (f : Packet b) :
    (d.prod c).play (Pack.map TrigonometricField.fst f) = TrigonometricField.fst (d.play f) := by
  refine natural (fun x hx _ _ h => ?_) f
  rw [TrigonometricField.fst_apply _ ((d.prod c).dom hx), TrigonometricField.fst_apply _ hx]
  exact h _ hx.1 rfl rfl

theorem play_slice (x : X') (f : Packet (b.prod c)) :
    d.play (Pack.map (TrigonometricField.slice x) f) =
      TrigonometricField.slice x ((d.prod c).play f) := by
  refine natural (fun y hy _ _ h => ?_) f
  rw [TrigonometricField.slice, TrigonometricField.pull_apply _ _ (d.dom hy),
    TrigonometricField.slice, TrigonometricField.pull_apply _ _ hy]
  exact h (y, c.clip x) ⟨hy, c.clip_mem x⟩ rfl rfl

end Deck

/-! ## Jet bounds -/

variable {D : Set X} {D' : Set Y} {x : X} {a : ℝ}

theorem TrigonometricField.jet_of_hasSum {ι : Type*} [Nonempty ι]
    {f : ι → TrigonometricField p} {g : TrigonometricField p}
    (s : HasSum f g) (hx : x ∈ p.dom) (h : ∀ i, JetBound D (f i) x a) :
    JetBound D g x a := by
  refine ⟨(g.jet hx).reg, fun vs hv => ?_⟩
  rw [← (TrigonometricField.hasSum_cds s hx vs).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (h i).bound _ hv

namespace Deck

variable (d : Deck p b)

theorem voiceJet (hb : MapsTo d.base D D')
    (ht : ∀ v ∈ D, ‖d.θ v‖ ≤ 1) (hu : ∀ v ∈ D, ‖d.ψ v‖ ≤ 1)
    (hx : x ∈ p.dom) (i) {g : TrigonometricField b} (hf : JetBound D' g (d.base x) a) :
    JetBound D (d.voice i g) x a := by
  have hp : MapsTo (d.phase i) D {w | ‖w‖ ≤ 1} :=
    fun _ hv => d.phase_bound _ (ht _ hv) (hu _ hv)
  have := p.model
  have := p.finite
  have := b.model
  have w := (cjet_wave (d.phase i x)).comp_linear (d.phase i) hp
  have j := hf.comp_linear d.base hb
  refine ((w.mul j).mono (one_mul a).le).congr ?_
  filter_upwards [p.isOpen.mem_nhds hx] with y hy
  exact d.voice_apply _ _ hy

theorem playJet (hb : MapsTo d.base D D')
    (ht : ∀ v ∈ D, ‖d.θ v‖ ≤ 1) (hu : ∀ v ∈ D, ‖d.ψ v‖ ≤ 1)
    (hx : x ∈ p.dom)
    {f : Packet b} (hf : ∀ i, JetBound D' (f i) (d.base x) a) :
    JetBound D (d.play f) x a :=
  TrigonometricField.jet_of_hasSum (d.hasSum_play f) hx fun i => d.voiceJet hb ht hu hx i (hf i)

end Deck
end

/-! ## Specializations -/

abbrev Packet.playS : Skt →L[𝓒] PhysS := deckS.play
abbrev Packet.playY : Ypk →L[𝓒] PhysY := deckY.play
abbrev Packet.playQ : Qpkt →L[𝓒] PhysQ := deckQ.play

theorem Packet.playQ_single (f : TrigonometricField qSlab) {p} (hp : p ∈ physQ.dom) :
    playQ (Pack.single 0 f) p = f (deckQ.base p) :=
  deckQ.play_single_apply f hp

namespace Packet

@[simp] theorem playS_dt (f : Skt) : playS (dt f) = TrigonometricField.dt (playS f) :=
  deckS.play_pd (v := Frame.et) rfl rfl rfl f

@[simp] theorem playS_dz (f : Skt) : playS (dz f) = TrigonometricField.dz (playS f) :=
  deckS.play_pd (v := Frame.ez) rfl rfl rfl f

@[simp] theorem playS_da (f : Skt) : playS (da f) = PhysS.da (playS f) :=
  deckS.play_da (v := ((0, 1), 0)) rfl rfl rfl f

@[simp] theorem playY_dt (f : Ypk) : playY (dt f) = TrigonometricField.dt (playY f) :=
  deckY.play_pd (v := Frame.et) rfl rfl rfl f

@[simp] theorem playY_dz (f : Ypk) : playY (dz f) = TrigonometricField.dz (playY f) :=
  deckY.play_pd (v := Frame.ez) rfl rfl rfl f

@[simp] theorem playY_da (f : Ypk) : playY (da f) = PhysY.da (playY f) :=
  deckY.play_da (v := (((0, 1), 0), 0)) rfl rfl rfl f

@[simp] theorem playQ_dt (f : Qpkt) : playQ (dt f) = TrigonometricField.dt (playQ f) :=
  deckQ.play_pd (v := Frame.et) rfl rfl rfl f

@[simp] theorem playQ_dz (f : Qpkt) : playQ (dz f) = TrigonometricField.dz (playQ f) :=
  deckQ.play_pd (v := Frame.ez) rfl rfl rfl f

@[simp] theorem playQ_da (f : Qpkt) : playQ (da f) = PhysQ.da (playQ f) :=
  deckQ.play_da (v := ((((0, 1), 0), 0), 0)) rfl rfl rfl f

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
