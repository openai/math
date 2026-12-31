module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Ration
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Access
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Register
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Grow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Variegated.GAppoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Eligible.RAppoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Over
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Regular and generic rations

On either horizontal system, use the actual tour of `Hanger.Cheer` again.
Now track its price exactly. The two-tier current along the tour
translates the horizontal palette limit to the actual climatic
palette. The slot volumes divided by exchange factor are thus the
horizontal nominal profiles.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter Lander
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

section

variable {L : Type} {c : ClockData L}
  {b : U.Branch V} {f : Face} {s : I → Schedule c} {t : J → Schedule c} {d : L → ℝ}

private lemma shift_end (h : Current b f s t d) {a : Col} (ha : a ∈ f)
    {x y : c.Color}
    (src : Tendsto (fun i => (s i).relative a) U.f (𝓝 x))
    (dst : Tendsto (fun j => (t j).relative a) V.f (𝓝 y)) :
    c.shift d x = y := by
  obtain ⟨k,tk,h⟩ := h
  let Δ j := (t j).relative a - (s (b.base j)).relative a
  have lim : Tendsto Δ V.f (𝓝 (y - x)) := dst.sub (src.comp b.tendsto)
  have fiber : ∀ᶠ i in U.f, Tendsto Δ (b.over i).f (𝓝 (c.shift (k i) 0)) := by
    refine (h a ha).mono fun i hi => hi.congr' ?_
    filter_upwards [b.back i] with j hj
    simp only [Δ,hj]
  have e := tendsto_nhds_unique (Over.tendsto_of_fiber b fiber lim)
    ((c.continuous_shift.tendsto (d,0)).comp (tk.prodMk_nhds tendsto_const_nhds))
  rw [sub_eq_iff_eq_add.mp e]
  funext i
  simp [ClockData.shift_apply, add_comm]

private lemma canvas_shift [Fintype L] {g : Face} (X : f → c.Color) (Y : g → c.Color) (sub : f ⊆ g)
    (shift : ∀ i, c.shift d (X i) = Y ⟨_, sub i.property⟩)
    {w} (hw : f.supports w) (j) :
    c.canvas f X j w = c.canvas g Y j w / c.vol d := by
  rw [← c.canvas_smaller j hw sub shift, ClockData.canvas, ClockData.canvas,
    ← c.nominal_shift 0 d X, zero_add, ClockData.nominal, ClockData.nominal,
    ClockData.lenRR_real, ClockData.lenRR_real, ClockData.vol_zero, div_one]

end

private lemma forecast {b : U.Branch V} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {f : Face}
    {r : I → g.d.Leg → ℝ} {d : g.d.Leg → ℝ} {X : Col → g.clock.Color}
    {p : Nat.Primes} {l : g.setup.Scope p} {y} {t : J → Terrain l y} {t' : Terrain l y}
    (cur : Current b x.shape (settlementSchedule r x) (fun j => (t j).sched) d)
    (sub : f ⊆ x.shape) (paint : Paints U r { x with shape := f } X)
    (cl : Terrain.Climate V x.shape t t') :
    ForecastVolume t' x.shape f (g.clock.vol d) (Gov.raw g f X) where
  continuous := by
    unfold Gov.raw
    refine continuous_finsetProd _ fun j _ => ?_
    have node : Continuous (fun z => ((X ∘ Subtype.val : f → _), Vacuum.restrict z j)) := by
      apply continuous_const.prodMk
      apply continuous_pi
      intro c
      change Continuous (fun w : Col → ℝ => if c.1 = j then w c else 0)
      split_ifs <;> fun_prop
    have h := (g.clock.continuous_canvas f j).comp node
    simp only [Function.comp_def] at h
    exact h
  predicts {z} hz := by
    apply Finset.prod_congr rfl
    intro j _
    apply canvas_shift _ _ sub
    · intro i
      refine shift_end cur (sub i.property) (paint _ i.property) ?_
      apply (cl.colors _ (sub i.property)).congr
      intro j
      change _ = g.clock.shift (-0) _
      rw [neg_zero,ClockData.shift_zero]
    · intro i hi
      simp [Vacuum.restrict, hz _ hi]

namespace Hanger

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup Couture

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

def Stores : Prop :=
  ∀ d hd, ∃ p : (W.act d hd).Polished,
    ((W.act d hd).plate p W.shop (W.scope d hd)).Register (W.bg.fuel g.setup)

variable {W}

theorem Seal.rationed [ScopeAPI W.T] (σ : W.Seal) (a : W.Access) (s : W.Stores) : W.Rgov.Rationed := by
  intro I U c x D m f X hx un ok ne cov paint
  obtain ⟨d, p, hd, land⟩ := hx.appoint
  obtain ⟨J, V, b, y, T, w, δ, ar, far, cur, fit⟩ := land (W.scope d hd) (g.scope_theta W.P d hd)
  obtain ⟨_,reg⟩ := s d hd
  obtain ⟨_,t',cl⟩ := fit.season.limit
  have move := σ.visit d hd far
  obtain ⟨pos,live⟩ := reg.full (fun _ => move.ready) un ok (W.rFuel U c x)
    move.entertains (a.visit d hd ar un)
    (far.lim.eventually (eventually_ge_atTop 1))
    cur.briefing fit.season.fits t' cl (fit.seasonAfter ..)
    ne cov (forecast cur (un.covered cov) paint cl)
  exact ⟨pos,live _⟩

theorem Seal.gRationed [HasDonors g W.T.K] (σ : W.Seal) (a : W.Access) (r : W.Stores)
    {S} (ss : g.S₀ ⊆ S) (s : Stage g.d.N) :
    (W.G S s).GRationed s := by
  intro I U x D m f X hx un ok ne cov paint
  obtain ⟨J, V, b, e, k, y, exp, -, M, Z, c, w, z, far, -, land⟩ := hx.appoint W.T.K S
  have hd := fun m => exp.eligible.ok.prime (ss m)
  obtain ⟨cur, fit⟩ := land (W.scope e.d hd)
  have hp := a.probe hd ss (exp.board c) un
  have eq : g.lagSites (W.Q e.d hd).scope (k ∘ c.base) (y.reindex c.base) =
      g.lagSites (W.scope e.d hd) k y ∘ c.base := rfl
  rw [eq] at hp
  obtain ⟨_,reg⟩ := r e.d hd
  obtain ⟨_,t',cl⟩ := fit.season.limit
  have move := σ.probe _ hd (σ.drive ss exp) far
  obtain ⟨pos,live⟩ := reg.full (fun _ => move.ready) un ok (W.gFuel U S s x)
    move.entertains hp (far.lim.eventually (eventually_ge_atTop 1))
    cur.briefing fit.season.fits t' cl (fit.seasonAfter ..)
    ne cov (forecast cur (un.covered cov) paint cl)
  exact ⟨pos,live _⟩

end Hanger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
