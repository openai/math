module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Complete

-- internal

/-!
# Very short retarded emission (Slice + Screen)

Main results:

* `Good.energy`: energy over the print slab
* `Setup.sol`, `Setup.outgoing`: retarded solution and sharp outgoing estimates
* `Setup.var`, `Setup.outgoing_var`: corresponding variation
* `CM`, `Setup.retarded`: closure class for further solves
* `launch_plot`, `outgoing_plot`: analytic dependence
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret

set_option autoImplicit false

open scoped Dominance Price

open Wave ShortWave
open scoped Accelerate FastAdditive
open Ep (K l)

/-- Wave launched by a conormal density. -/
def launch [Epoch] {ι : Type} [Fintype ι] :
    ℋ (LinearEq ι → Front → WaveDensity ι → WaveField ι) := /-impl-/
  fun p g F => vol g (born 100000 p g F)

/-- Closure class for conormal fields. Use at a `Setup` for `d, g`.
On `Out`, demodulating gives slope `d`. Closed under differential
operators with coefficient bounds as below. For systems, use componentwise.
This is a class of representatives (not meant to be invariant under
negligible changes).
-/
def CM [Epoch] (d : ℝ) (g : ℋ Front) (u : ℋ (X 4 → ℂ)) : Prop := /-impl-/
  Style d g u

variable [Epoch] {ι : Type} [Fintype ι] {p : ℋ (LinearEq ι)}

/-! ## Energy -/

/-- Slab energy, compact waves with derivative slope `c` and source price `b`. -/
theorem Good.energy (hp : Good p)
    {c b : ℝ} (hc : l ≤ c)
    {u : ℋ (WaveField ι)} (comp : Compact u)
    (reg : ∃ b₀, Priced c b₀ u)
    (res : ∀ x : ℋ (X 4), Slab x → K.Bd b (P p u x)) :
    Priced c (b + 10 * c) u := /-impl-/
  hp.energy_impl hc comp reg res

theorem Good.unique (hp : Good p)
    {c : ℝ} (hc : l ≤ c)
    {f u v : ℋ (WaveField ι)} (hu : Sol c p f u) (hv : Sol c p f v)
    (x : ℋ (X 4)) (hx : Slab x) :
    K.Negl (u x - v x) := /-impl-/
  hp.unique_impl hc hu hv x hx

theorem Good.price (hp : Good p)
    {c b : ℝ} (hc : l ≤ c)
    {f u : ℋ (WaveField ι)} (hu : Sol c p f u)
    (res : ∀ x : ℋ (X 4), Slab x → K.Bd b (f x)) :
    Priced c (b + 10 * c) u := /-impl-/
  hp.price_impl hc hu res

variable {e d : ℝ} {g : ℋ Front}

/-! ## Conormal launching -/

section
variable {F : ℋ (WaveDensity ι)}

/-- Retarded wave, deterministically for a rough uniform source bound. -/
theorem Setup.sol (hs : Setup e d p g)
    (hF : Density d 100000 g F) :
    Sol e p (forcing g F) (launch p g F) := /-impl-/
  hs.born_sol (hF.amp hs.ld2)

/-- Crude bound for the source. Here `ι` specifies both operator and source;
`Setup.forcing_priced_any` below also allows a separate index type. -/
theorem Setup.forcing_priced (hs : Setup e d p g)
    {b : ℝ} (hF : Density d b g F) :
    Priced e (b + 2 * e) (forcing g F) := /-impl-/
  hs.forcing_priced_impl hF

variable {u : ℋ (WaveField ι)}

/-- Sharp outgoing estimate. `B` is an arbitrary global bound; `b` is the bound
at just the screen jet. -/
theorem Setup.outgoing (hs : Setup e d p g)
    {B : ℝ} (hF : Density d B g F)
    (hu : Sol e p (forcing g F) u)
    {x : ℋ (X 4)} (hx : Out x)
    {b : ℝ} (locality : K.Sym d b F (g.screen x, 0)) :
    K.Sym d b (demod g u) x ∧
    K.Bd (b - l / 2) (demod g u x - lead g F x) := /-impl-/ by
  have hf := hF.amp hs.ld2
  obtain ⟨hsym, he⟩ := hs.born_local hf hu hx locality
  refine ⟨hsym, ?_⟩
  have hb := (hs.total_first Cap.zero hf.cap (hs.spine_crown hx.1) .zero
    (hf.localize locality (hs.patch_screen hx.1)) (hs.spine_leaf hx.1)).kval
  have h : K.Bd (b - l/2) (circle • born B p g F ((x, 0), 0) - lead g F x) := by
    simp only [Setup.lead_flow, ← smul_sub]
    exact ((K.const_bd circle).smul hb).mono (by unfold gain; price only [lp])
  simpa only [sub_add_sub_cancel] using
    (he.mono (by price only [lp, hs.le_fq])).add h

end

/-! ## Variation -/

section
variable {F dF : ℋ (WaveDensity ι)} {u du : ℋ (WaveField ι)} {dp : ℋ (LinearEq ι)}
variable {B B' C : ℝ}

/-- Retarded solution of the varied equation. -/
theorem Setup.var (hs : Setup e d p g)
    (hF : Density d B g F) (hdF : Density d B' g dF)
    (hdp : ∀ x : ℋ (X 4), Patch x → K.Sym d C dp x)
    (hu : Sol e p (forcing g F) u) :
    ∃ du : ℋ (WaveField ι), Sol e p (varSource dp g dF u) du := /-impl-/ by
  obtain ⟨_, _, _, hv⟩ := hs.variation_kernel (hF.amp hs.ld2) (hdF.amp hs.ld2)
    (fun _ hx => hdp _ hx) hu
  exact ⟨_, hv⟩

/-- Sharp local variation estimate. Compared to a scalar multiple of the
*actual nominal wave*, to gain more than flight-time smallness. -/
theorem Setup.outgoing_var (hs : Setup e d p g)
    (hF : Density d B g F) (hdF : Density d B' g dF)
    (hdp : ∀ x : ℋ (X 4), Patch x → K.Sym d C dp x)
    (hu : Sol e p (forcing g F) u)
    (hdu : Sol e p (varSource dp g dF u) du)
    {x : ℋ (X 4)} (hx : Out x)
    {b c r : ℝ} {D : ℋ ℂ}
    (src : K.Sym d b F (g.screen x, 0))
    (dsrc : K.Sym d (b + c) dF (g.screen x, 0))
    (segment : ∀ a : ℋ ℝ, Ev (a ∈ Set.uIcc (0 : ℝ) (g.s x)) →
      K.Sym d (c - e) dp (g.ray (x, a)))
    (hD : K.Bd c D)
    (err : K.Bd r (dF (g.screen x, 0) - D • F (g.screen x, 0))) :
    K.Sym d (b + c) (demod g du) x ∧
    K.Bd (max (b + c - 0.8 * e) r) (demod g du x -
      (D - Complex.I * discrepancy dp.prin g x) • demod g u x) := /-impl-/ by
  have hF := hF.amp hs.ld2
  have hdF := hdF.amp hs.ld2
  -- Varied kernel and its local cap on the spine
  obtain ⟨_, H, ha', hs'⟩ := hs.variation_kernel hF hdF (fun _ hx => hdp _ hx) hu
  have ha : Answer d B p g (.edge F) (born B p g F) := hs.answer (.edge hF)
  have hj := hs.born_spine hF hx.1 src
  have hm := hs.mild hx.1 (fun _ hx => hdp _ hx) segment
  have hj' := hs.coupled_loc hx.1 hm ha' hj (hdF.localize dsrc (hs.patch_screen hx.1))
  -- Compare each wave to its kernel
  have hu' := (hs.born_local hF hu hx src).2
  obtain ⟨hdu_sym, hdu'⟩ := hs.local_vol ha'.kernel hdu.reg
    (fun _ hy => hs.toGood.unique hs.le_fq hdu hs' _ hy.slab) hx
    (hj' (hs.spine_leaf hx.1))
  -- Compare kernels and combine
  have hk := hs.compare_kernel hx.1 hm ha ha' hj hj' hD err
  have hl := hs.correction_bd hx.1 hm hD reach_end
  have he := (K.const_bd circle).smul hk
  simp only [smul_sub, smul_comm circle (correctionFactor _ _ _ _ _)] at he
  simp only [← correction_end]
  exact ⟨hdu_sym, (transfer_cmp hl hdu' hu' he).mono (by price only [hs.ep])⟩

end

/-! ## Closure class -/

namespace CM

variable {u v : ℋ (X 4 → ℂ)}

theorem zero : CM d g (fun _ => 0) := /-impl-/
  Style.zero

theorem add (hu : CM d g u) (hv : CM d g v) :
    CM d g (fun x => u x + v x) := /-impl-/
  Style.add hu hv

theorem coeff {b : ℝ} (hu : CM d g u)
    (hv : ∀ x : ℋ (X 4), Patch x → K.Sym d b v x) :
    CM d g (fun x => v x * u x) := /-impl-/
  Style.coeff hu (fun _ hx => hv _ hx)

theorem pd (hu : CM d g u) (i : Fin 4) :
    CM d g (pd i u) := /-impl-/
  Style.partials hu i

/-- WKB amplitude on the outgoing region; with the same price when already
known by other means. -/
theorem wkb (hu : CM d g u) (hs : Setup e d p g)
    {b : ℝ} (cost : ∀ x : ℋ (X 4), Out x → K.Bd b (u x))
    {x : ℋ (X 4)} (hx : Out x) :
    K.Sym d b (demod g u) x := /-impl-/ by
  obtain ⟨a, P, hp, he⟩ := Style.repr hu hs
  have ht : Priced e (e+a) u :=
    fun _ hx => (hs.emit_sym hp hx.1).congr (patch_germ he hx.1)
  have hh {x : ℋ (X 4)} (hx : Out x) : Like (u x) (vol g P.interior x) :=
    (Like.of_eq (he _ hx.1)).trans (hs.emit_out hp hx)
  apply renew (b := a)
  · intro y hy
    have hv := hx.near hs.ld2 hy
    exact (hs.scalar_local hp.kernel ⟨_, ht⟩ (fun _ => hh) hv
      (hp.kernel.cap ⟨hv.1, small_zero, freq_zero⟩)).1
  · exact fun _ hy => ((expi_bd _).smul (cost _ (hx.near hs.ld2 hy))).mono (by price)

end CM

/-- Closure under retarded inverses. -/
theorem Setup.retarded (hs : Setup e d p g) {f : ℋ (WaveField ι)}
    (h : ∀ i : ι, CM d g (fun x => f x i)) :
    ∃ u : ℋ (WaveField ι), Sol e p f u ∧ ∀ i : ι, CM d g (fun x => u x i) := /-impl-/
  hs.retarded_impl h

theorem CM.compact {u : ℋ (X 4 → ℂ)} (hu : CM d g u) (hs : Setup e d p g) :
    Compact u := /-impl-/
  Style.compact hu hs

section
variable {κ : Type} [Fintype κ] {F : ℋ (WaveDensity κ)} {b : ℝ}

theorem Setup.forcing_priced_any (hs : Setup e d p g) (hF : Density d b g F) :
    Priced e (b + 2 * e) (forcing g F) := /-impl-/
  hs.forcing_priced_impl hF

theorem Setup.forcing_out (hs : Setup e d p g) (hF : Density d b g F)
    {x : ℋ (X 4)} (hx : Out x) : K.Negl (forcing g F x) := /-impl-/
  hs.forcing_out_impl hF hx

theorem Setup.forcing_cm (hs : Setup e d p g) (hF : Density d b g F) (i : κ) :
    CM d g (fun x => forcing g F x i) := /-impl-/
  (Style.forcing hs hF).coord i

end

/-! ## Analyticity -/

/-- Plot on the whole retarded wave when geometry is fixed, as used when
interpolating the low inputs. -/
theorem launch_plot {m : PlotKind}
    {p : ℋ (ℝ → LinearEq ι)} {F : ℋ (ℝ → WaveDensity ι)} {u : ℋ (ℝ → WaveField ι)}
    {b : ℝ}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t →
      Setup e d (p t) g ∧ Density d b g (F t) ∧ Sol e (p t) (forcing g (F t)) (u t))
    (pf : ∀ x : ℋ (X 4), Patch x → ∀ η : ℋ ℝ, Freq η →
      K.Plot m (fun t => F t (x, η)))
    (pp : ∀ x : ℋ (X 4), Patch x → K.Plot m (fun t => p t x))
    {x : ℋ (X 4)} (hx : Slab x) :
    K.Plot m (fun t => u t x) := /-impl-/ by
  have hf (t : ℋ ℝ) (ht : K.PlotDom m t) := (h t ht).2.1.amp (h t ht).1.ld2
  have he : EdgeCap m d b F := fun t ht => (hf t ht).cap
  have hs := family_fixed (fun t ht => (h t ht).1) pp
  have hp := hs.born_plot he (fun _ hv _ => pf _ hv.patch _ hv.freq)
  exact (vol_plot hs.setup (J := fun t => born b (p t) g (F t))
    (fun t ht => ((h t ht).1.born_kernel (hf t ht)).cap) hp hx.1).congr_negl
      (fun t ht => ((h t ht).1.born_same (hf t ht) (h t ht).2.2 hx).symm)

/-- Plot on the outgoing amplitude. Allows varying the phase and frequency.
The Plot hypothesis on the density needs to hold only at small normal frequencies. -/
theorem outgoing_plot {m : PlotKind}
    {p : ℋ (ℝ → LinearEq ι)} {g : ℋ (ℝ → Front)}
    {F : ℋ (ℝ → WaveDensity ι)} {u : ℋ (ℝ → WaveField ι)}
    {b : ℝ}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t →
      Setup e d (p t) (g t) ∧ Density d b (g t) (F t) ∧
      Sol e (p t) (forcing (g t) (F t)) (u t))
    (pf : ∀ x : ℋ (X 4), Patch x → ∀ η : ℋ ℝ, K.Bd (-0.2 * e) η →
      K.Plot m (fun t => F t (x, η)))
    (pp : ∀ x : ℋ (X 4), Patch x → K.Plot m (fun t => p t x))
    (same : ∀ t : ℋ ℝ, K.PlotDom m t →
      Ev ((g t).q = (g 1).q ∧ (g t).s = (g 1).s))
    (pL : K.Plot m (fun t => (g t).L)) (pLi : K.Plot m (fun t => (g t).L⁻¹))
    (phase : ∀ x : ℋ (X 4), Patch x → K.Plot m (fun t => (g t).phase x))
    (pbi : ∀ x : ℋ (X 4), Patch x → K.Plot m (fun t => ((g t).b x)⁻¹))
    (ray : ∀ x : ℋ (X 4), Patch x → ∀ a : ℋ ℝ, Small a →
      K.Plot m (fun t => (g t).ray (x, a)))
    {d' : ℝ} (hd : d < d')
    (shift : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ x : ℋ (X 4), Patch x → ∀ a : ℋ ℝ, Small a →
      K.Bd (-d') ((g t).ray (x, a) - (g 1).ray (x, a)))
    {x : ℋ (X 4)} (hx : Out x) :
    K.Plot m (fun t => demod (g t) (u t) x) := /-impl-/ by
  have he := (h _ .one).1.ep
  have fam : Family e d m (fun η => K.Bd (-0.2*e) η) p g :=
    ⟨fun t ht => (h t ht).1, fun hb hv => nearby hb hv (by price only [he]),
      same, pp, phase, pL, pLi, pbi,
      fun _ hv => div_plot (fun t ht => (h t ht).1) hv.patch same (pbi _ hv.patch),
      ray, fun t ht _ hx _ ha => (shift t ht _ hx _ ha).fine (by price only [hd])⟩
  exact fam.outgoing_plot (fun t ht => (h t ht).2.1.amp (h t ht).1.ld2)
    (fun t ht => (h t ht).2.2) (fun _ hv hη => pf _ hv.patch _ hη) (by dominance only) hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret
