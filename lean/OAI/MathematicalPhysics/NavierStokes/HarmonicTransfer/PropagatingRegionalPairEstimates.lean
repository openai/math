module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Propagating regional pair estimates

Further tools for uniform estimates (`Pale`, `Clear`, `Fits`) and
estimates with two separate regional prices (`DBnd`). See
`EstimatesOnPairsOfPackets.lean` for background.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

namespace Packet

variable {b : Tile X}

/-! ## Base packets -/

section
variable {f : Packet b} {k : ℝ}

theorem Sole.wAt (h : Sole f) {x : X} (hk : ‖f 0 x‖ ≤ k) {w : Wt} :
    WAt f w x (.const k) := by
  have hk₀ := (norm_nonneg _).trans hk
  rw [h.single]
  exact (WAt.embed hk).mono ⟨le_rfl, hk₀, hk₀⟩

theorem Sole.wOver (h : Sole f) (hk : ‖f‖ ≤ k) {w : X → Wt} :
    WOver f w univ (.const k) :=
  fun _ _ _ => h.wAt ((norm_at_le ..).trans hk)

theorem Base.pale [Frame X] (h : Base f) (hk : ‖f‖ ≤ k) {w} :
    Pale w f k :=
  ⟨h.sole.wOver hk, h.macro w, h.real⟩

end

/-! ## Differential operators -/

variable [Frame X]

private theorem coarse {f g : Packet b} {R : Set X} {c low : ℝ}
    (hf : WOver f tWeight R (.const c))
    (hg : WOver g tWeight R ((Cost.mk low ‖kd‖ ‖K‖).had (.const c))) (h : low ≤ ‖K‖) :
    WOver g tWeight R (.const (‖K‖ * c)) := fun x hx hr =>
  have hc := (hf x hx hr).nonneg.1
  (hg x hx hr).mono ⟨mul_le_mul_of_nonneg_right h hc,
    mul_le_mul_of_nonneg_right (by tfast : ‖kd‖ ≤ ‖K‖) hc, le_rfl⟩

section
variable {w : Width} {p : Packet b} {k : ℝ}

theorem Pale.mean (hp : Pale w p k) : Pale w (mean p) k :=
  ⟨hp.bound.mean, hp.macro.mean, by rw [← mean_star, hp.real]⟩

theorem Pale.pane (hp : Pale w p k) : Pale w (pane p) k :=
  ⟨hp.bound.pane, hp.macro.pane, by rw [← pane_star, hp.real]⟩

variable [Panel b] {a : 𝓡} {x : X}

theorem Pale.pd (hp : Pale w p k) (ha : a ≠ 0) (hx : a⁻¹ • x ∈ b.cap) :
    Pale w (pd x p) (‖a‖ * k) :=
  ⟨hp.bound.pd_t tWeight_ok (fun _ _ _ _ _ _ => trivial) ha hx, hp.macro.pd _,
   by rw [← pd_star, hp.real]⟩

theorem Pale.dt (hp : Pale w p k) : Pale w (dt p) (‖K‖ * k) :=
  hp.pd (cpowN_pos _).ne' (Panel.et_cap (norm_inv _).le)

theorem Pale.dz (hp : Pale w p k) : Pale w (dz p) (‖K‖ * k) :=
  hp.pd (cpowN_pos _).ne' (Panel.ez_cap (norm_inv _).le)

theorem Pale.red (hp : Pale w p k) : Pale w (red p) k :=
  ⟨hp.bound.red hp.macro.z, hp.macro.red, by rw [← red_star, hp.real]⟩

theorem Pale.gz (hp : Pale w p k) : Pale w (gz p) (‖K‖ * k) :=
  ⟨coarse hp.bound (hp.bound.gz hp.macro.z) (by tfast), hp.macro.gz, by rw [← gz_star, hp.real]⟩

variable [Challenge] {f : Duo (Packet b)} {R : Set X} {A : Cost}

theorem Clear.pd (hf : Clear f k) (ha : a ≠ 0) (hx : a⁻¹ • x ∈ b.cap) :
    Clear (fun i => pd x (f i)) (‖a‖ * k) :=
  hf.map (Packet.pd x) fun _ _ hp => hp.pd ha hx

theorem Fits.pd (hf : Fits f k) (ha : a ≠ 0) (hx : a⁻¹ • x ∈ b.cap) :
    Fits (fun i => pd x (f i)) (‖a‖ * k) :=
  (hf.clear.pd ha hx).fits fun i => (hf.silent i).pd _

theorem Fits.dt (hf : Fits f k) : Fits (fun i => dt (f i)) (‖K‖ * k) :=
  hf.pd (cpowN_pos _).ne' (Panel.et_cap (norm_inv _).le)

theorem DWOver.dz_cap (hf : DWOver f tWeight R A) (hR : JetThick R b.cap) :
    DWOver (fun i => dz (f i)) tWeight R (‖K‖ • A) :=
  hf.map Packet.dz fun _ hp =>
    hp.pd_t tWeight_ok hR (cpowN_pos _).ne' (Panel.ez_cap (norm_inv _).le)

theorem Fits.dz (hf : Fits f k) : Fits (fun i => dz (f i)) (‖K‖ * k) :=
  hf.pd (cpowN_pos _).ne' (Panel.ez_cap (norm_inv _).le)

theorem Clear.mean (hf : Clear f k) : Clear (fun i => mean (f i)) k :=
  hf.map _ (fun _ _ hp => hp.mean)

theorem Fits.mean (hf : Fits f k) : Fits (fun i => mean (f i)) k :=
  hf.clear.mean.fits (fun _ => (hf.silent _).mean)

theorem Clear.pane (hf : Clear f k) : Clear (fun i => pane (f i)) k :=
  hf.map _ (fun _ _ hp => hp.pane)

theorem Fits.pane (hf : Fits f k) : Fits (fun i => pane (f i)) k :=
  hf.clear.pane.fits (fun _ => (hf.silent _).pane)

theorem Clear.red (hf : Clear f k) : Clear (fun i => red (f i)) k :=
  hf.map _ (fun _ _ hp => hp.red)

theorem Fits.red (hf : Fits f k) : Fits (fun i => red (f i)) k :=
  hf.clear.red.fits (fun _ => (hf.silent _).red)

theorem Clear.gz (hf : Clear f k) : Clear (fun i => gz (f i)) (‖K‖ * k) :=
  hf.map _ (fun _ _ hp => hp.gz)

theorem Fits.gz (hf : Fits f k) : Fits (fun i => gz (f i)) (‖K‖ * k) :=
  hf.clear.gz.fits (fun _ => (hf.silent _).gz)

end

/-!
## Separate prices on a region

Sometimes (e.g. in force differences) we want a different bound
for the difference part in Duo. We also want to track macro regularity,
to make it easy to differentiate these estimates. This complements
`Fits` and `Clear` (one price, global, real fields) and `DWOver`
(just the cost estimate). Here we still allow regions but use
constant costs (all bands) and the standard startup weight system.

See `HarmonicTransfer.PrioriPassageEstimates` for its use in fast padding and
`Wall.Inertia.Cloud` for its use in exterior estimates.
-/

/-- Macro packet with amplitude bound on a region. -/
structure Bnd (w : Width) (R : Set X) (f : Packet b) (c : ℝ) : Prop where
  «macro» : Macro w f
  bound : WOver f tWeight R (.const c)

/-- Separate amplitude bounds, for (dry and wet), and (the difference part). -/
structure DBnd [Challenge] (R : Set X) (f : Duo (Packet b)) (c d : ℝ) : Prop where
  dry : Bnd .narrow R (f .dry) c
  wet : Bnd .wide R (f .wet) c
  diff : Bnd .wide R (duoDiff f) d

variable {w : Width} {R S : Set X} {c c' d d' : ℝ}

namespace Bnd

variable {f g : Packet b}

theorem le (hf : Bnd w R f c) (h : c ≤ c') : Bnd w R f c' :=
  ⟨hf.macro, hf.bound.le h⟩

theorem min (hf : Bnd w R f c) (hf' : Bnd w R f c') : Bnd w R f (min c c') :=
  ⟨hf.macro, hf.bound.inf hf'.bound⟩

theorem restrict (hf : Bnd w R f c) (h : S ⊆ R) : Bnd w S f c :=
  ⟨hf.macro, hf.bound.restrict h⟩

theorem loc (hf : Bnd w univ f c) (S) : Bnd w S f c := hf.restrict (subset_univ _)

theorem liftPatch (h : ∀ z, Bnd w (ZPatch z) f c) : Bnd w univ f c :=
  ⟨(h 0).macro, fun x hx _ => (h (Frame.z x)).bound x hx (ZNear.refl ..)⟩

theorem norm (hf : Bnd w univ f c) : ‖f‖ ≤ c := hf.bound.norm_const

theorem zero : Bnd w R (0 : Packet b) 0 := ⟨.zero, .zero⟩

theorem one : Bnd w R (1 : Packet b) 1 :=
  ⟨.one, .cone⟩

theorem neg (hf : Bnd w R f c) : Bnd w R (-f) c := ⟨hf.macro.neg, hf.bound.neg⟩

theorem add (hf : Bnd w R f c) (hg : Bnd w R g d) : Bnd w R (f + g) (max c d) :=
  ⟨hf.macro.add hg.macro, hf.bound.add hg.bound⟩

theorem sub (hf : Bnd w R f c) (hg : Bnd w R g d) : Bnd w R (f - g) (max c d) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem smul (hf : Bnd w R f c) (a : 𝓡) : Bnd w R (a • f) (‖a‖ * c) :=
  ⟨hf.macro.smul _, hf.bound.smul _⟩

theorem of_twice (hf : Bnd w R (2 * f) c) : Bnd w R f c := by
  have h := hf.smul 2⁻¹
  rwa [two_mul, ← two_smul 𝓡, inv_smul_smul₀ (by norm_num),
    norm_inv, norm_ofNat_col, inv_one, one_mul] at h

theorem da (hf : Bnd w R f c) : Bnd w R (da f) c := ⟨hf.macro.da, hf.bound.da⟩
theorem mean (hf : Bnd w R f c) : Bnd w R (mean f) c := ⟨hf.macro.mean, hf.bound.mean⟩

variable [Panel b]

theorem widen (hf : Bnd .narrow R f c) : Bnd w R f c := ⟨hf.macro.widen, hf.bound⟩

theorem wide (hf : Bnd w R f c) : Bnd .wide R f c := by
  cases w
  · exact hf.widen
  · exact hf

theorem mul (hf : Bnd w R f c) (hg : Bnd w R g d) : Bnd w R (f * g) (c * d) :=
  ⟨hf.macro.mul hg.macro, hf.bound.cmul hg.bound⟩

theorem inverse (hf : Bnd w R f 1) (hn : ‖f - 1‖ < 1) :
    Bnd w R (Ring.inverse f) 1 :=
  ⟨hf.macro.inverse hn, hf.bound.inverse hn (by cost_le) (by cost_le)⟩

variable [PatchSet R]

theorem dt (hf : Bnd w R f c) : Bnd w R (dt f) (‖K‖ * c) :=
  ⟨hf.macro.dt, coarse hf.bound (hf.bound.dt hf.macro.t) (w.tRate_le.trans (by tfast))⟩

theorem dz (hf : Bnd w R f c) : Bnd w R (dz f) (‖K‖ * c) :=
  ⟨hf.macro.dz, coarse hf.bound (hf.bound.dz hf.macro.z) (by tfast)⟩

end Bnd

theorem Pale.bnd {f : Packet b} (hf : Pale w f c) : Bnd w univ f c := ⟨hf.macro, hf.bound⟩

variable [Challenge] {f g : Duo (Packet b)}

namespace DBnd

theorem le (hf : DBnd R f c d) (h : c ≤ c') (h' : d ≤ d') : DBnd R f c' d' :=
  ⟨hf.dry.le h, hf.wet.le h, hf.diff.le h'⟩

theorem min (hf : DBnd R f c d) (hf' : DBnd R f c' d') :
    DBnd R f (min c c') (min d d') :=
  ⟨hf.dry.min hf'.dry, hf.wet.min hf'.wet, hf.diff.min hf'.diff⟩

theorem restrict (hf : DBnd R f c d) (h : S ⊆ R) : DBnd S f c d :=
  ⟨hf.dry.restrict h, hf.wet.restrict h, hf.diff.restrict h⟩

theorem loc (hf : DBnd univ f c d) (S) : DBnd S f c d := hf.restrict (subset_univ _)

theorem liftPatch (h : ∀ z, DBnd (ZPatch z) f c d) : DBnd univ f c d :=
  ⟨Bnd.liftPatch fun z => (h z).dry, Bnd.liftPatch fun z => (h z).wet,
    Bnd.liftPatch fun z => (h z).diff⟩

theorem all (hf : DBnd R f c d) (i : World) : Bnd i.width R (f i) c := by
  rcases i.dry_or_wet with rfl | rfl
  · exact hf.dry
  cases h : World.wet.width
  · rw [World.eq_dry h .wet]
    exact hf.dry
  · exact hf.wet

theorem bound (hf : DBnd R f c c) : DWOver f tWeight R (.const c) :=
  ⟨fun i => (hf.all i).bound, hf.diff.bound⟩

theorem neg (hf : DBnd R f c d) : DBnd R (fun i => -f i) c d :=
  ⟨hf.dry.neg, hf.wet.neg, (duoDiff_neg f).symm ▸ hf.diff.neg⟩

theorem add (hf : DBnd R f c d) (hg : DBnd R g c' d') :
    DBnd R (fun i => f i + g i) (max c c') (max d d') :=
  ⟨hf.dry.add hg.dry, hf.wet.add hg.wet, (duoDiff_add f g).symm ▸ hf.diff.add hg.diff⟩

theorem sub (hf : DBnd R f c d) (hg : DBnd R g c' d') :
    DBnd R (fun i => f i - g i) (max c c') (max d d') :=
  show DBnd R (f - g) _ _ from sub_eq_add_neg f g ▸ hf.add hg.neg

theorem twice (hf : DBnd R f c d) : DBnd R (fun i => 2 * f i) c d := by
  simpa only [two_mul, max_self] using hf.add hf

theorem smul (hf : DBnd R f c d) (a : 𝓡) :
    DBnd R (fun i => a • f i) (‖a‖ * c) (‖a‖ * d) :=
  ⟨hf.dry.smul _, hf.wet.smul _, (duoDiff_smul a f).symm ▸ hf.diff.smul _⟩

theorem da (hf : DBnd R f c d) : DBnd R (fun i => da (f i)) c d :=
  ⟨hf.dry.da, hf.wet.da, (duoDiff_mapC Packet.da f).symm ▸ hf.diff.da⟩

variable [Panel b]

theorem const {f : Packet b} (hf : Bnd .narrow R f c) : DBnd R (fun _ => f) c 0 where
  dry := hf
  wet := hf.widen
  diff := by rw [duoDiff_const]; exact .zero

theorem zero : DBnd (b := b) R (fun _ => 0) 0 0 := const .zero
theorem one : DBnd (b := b) R (fun _ => 1) 1 0 := const .one

/-- Control in both worlds by the dry price, given the gap condition. -/
theorem of_diff (hf : Bnd .narrow R (f .dry) c)
    (hd : Bnd .wide R (duoDiff f) d) (h : ‖duoGap‖ * d ≤ c) : DBnd R f c d := by
  refine ⟨hf, ?_, hd⟩
  rw [wet_eq f]
  exact (hf.widen.add (hd.smul _)).le (max_le le_rfl h)

theorem sharpen (hf : DBnd R f c d) (h' : Bnd .narrow R (f .dry) c')
    (h : ‖duoGap‖ * d ≤ c') : DBnd R f c' d := of_diff h' hf.diff h

theorem mul (hf : DBnd R f c d) (hg : DBnd R g c' d') :
    DBnd R (fun i => f i * g i) (c * c') (max (d * c') (c * d')) where
  dry := hf.dry.mul hg.dry
  wet := hf.wet.mul hg.wet
  diff := (duoDiff_mul f g).symm ▸ (hf.diff.mul hg.dry.widen).add (hf.wet.mul hg.diff)

theorem square (hf : DBnd R f c d) :
    DBnd R (fun i => f i ^ 2) (c ^ 2) (c * d) := by
  simpa only [pow_two, mul_comm d c, max_self] using hf.mul hf

theorem inverse (hf : DBnd R f 1 d) (hn : ∀ i, ‖f i - 1‖ < 1) :
    DBnd R (fun i => Ring.inverse (f i)) 1 d := by
  have h₁ := hf.dry.inverse (hn _)
  have h₂ := hf.wet.inverse (hn _)
  refine ⟨h₁, h₂, ?_⟩
  have h₃ := (h₂.mul hf.diff.neg).mul h₁.widen
  rw [one_mul, mul_one, duoDiff, ← smul_neg, neg_sub] at h₃
  rw [duoDiff, Ring.inverse_sub_inverse
    (iff_of_true (near_unit (hn _)) (near_unit (hn _))),
    ← smul_mul_assoc, ← mul_smul_comm]
  exact h₃

variable [PatchSet R]

theorem dt (hf : DBnd R f c d) :
    DBnd R (fun i => dt (f i)) (‖K‖ * c) (‖K‖ * d) :=
  ⟨hf.dry.dt, hf.wet.dt, (duoDiff_mapC Packet.dt f).symm ▸ hf.diff.dt⟩

theorem dz (hf : DBnd R f c d) :
    DBnd R (fun i => dz (f i)) (‖K‖ * c) (‖K‖ * d) :=
  ⟨hf.dry.dz, hf.wet.dz, (duoDiff_mapC Packet.dz f).symm ▸ hf.diff.dz⟩

end DBnd

variable [Panel b]

theorem DWOver.dbnd (hf : DWOver f tWeight R (.const c)) (hm : ∀ i : World, Macro i.width (f i)) :
    DBnd R f c c := by
  have hd : Bnd .narrow R (f .dry) c := ⟨hm .dry, hf.all _⟩
  have hw := (Bnd.mk (hm .wet) (hf.all _)).wide
  exact ⟨hd, hw, ⟨(hw.macro.sub hd.macro.widen).smul _, hf.diff⟩⟩

theorem Clear.dbnd (hf : Clear f c) : DBnd univ f c c :=
  hf.bound.dbnd hf.macro

theorem Fits.dbnd (hf : Fits f c) : DBnd univ f c c := hf.clear.dbnd

end Packet

/-!
## Vertical propagation of pair estimates

Vertical operators act on the passive variables (cell and strip
coordinates). They preserve macroscopic packet estimates with the
startup time weight, including regional estimates on columns.
-/

open Packet HarmonicTransfer.Frame

variable [Frame X] {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y} {A : Cost} {k : ℝ} {v : Width}

namespace Vert

variable {u : Packet a → Packet b} {f : Packet a}

theorem pale [Panel a] [Panel b] (h : Vert u) (hf : Pale v f k) :
    Pale v (u f) k :=
  ⟨h.wOver hf.bound, h.isMacro hf.macro, by rw [← h.star, hf.real]⟩

variable [Challenge] {g : Duo (Packet a)}

theorem dWOver_local (h : Vert u) {R : Set X} {S : Set Y}
    (hg : DWOver g tWeight R A)
    (hr : ∀ x y, t x = t y → z x = z y → y ∈ S → x ∈ R) :
    DWOver (fun i => u (g i)) tWeight S A := by
  obtain ⟨L, rfl⟩ := h.exists_clm
  exact hg.map L fun _ hp => h.wOver_local hp hr

theorem dWOver (h : Vert u) (hg : DWOver g tWeight univ A) :
    DWOver (fun i => u (g i)) tWeight univ A :=
  h.dWOver_local hg fun _ _ _ _ _ => trivial

variable [Panel a] [Panel b]

theorem fits (h : Vert u) (hg : Fits g k) :
    Fits (fun i => u (g i)) k :=
  ⟨h.dWOver hg.bound, fun i => h.good (hg.good i)⟩

end Vert

namespace VertVia

variable {ι L : Type} [Fintype ι] [Nonempty ι] {site : L → ι → Packet a}
    {act : (Packet a → Packet a) → L → L} {u : L → Packet b} {r : L}

theorem pale [Panel a] [Panel b] (h : VertVia site act u) (hr : ∀ i, Pale v (site r i) k) :
    Pale v (u r) k := by
  refine ⟨h.wOver (fun i => (hr i).bound), h.isMacro fun i => (hr i).macro, ?_⟩
  obtain ⟨m, hm, he⟩ := h.decomp
  rw [he, star_sum]
  exact Finset.sum_congr rfl fun i _ => ((hm i).pale (hr i)).real

end VertVia
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
