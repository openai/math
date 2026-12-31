module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dusk.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCheque
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cool
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray
public import OAI.NumberTheory.Langlands.Kindled
import OAI.NumberTheory.Langlands.ArcRYScale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Uniform base rates with the creator

Across donors, lags and nearby palettes, at an actual width appointment.
No limit or amplitude rescaling here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications _root_.Filter Wall Supply Emission Rush FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Service

open scoped _root_.Topology

theorem basis_uniform {A B X} (h : ∀ p, Lights (g := g) p A B X) :
    ∃ M, 0 < M ∧ ∀ p (l : g.setup.Scope p), ∀ᶠ Y in nearLights (g := g) B X, ∀ k,
      let t := g.plainLag l k Y
      let d := g.arcDial l A (t.sched.paint A)
      t.Fits B ∧ d.Valid ∧ d.Basis M := by
  have one := h (⟨2,Nat.prime_two⟩)
  have hB : Tendsto (fun Y a => Y a.val) (nearLights (g := g) B X) (𝓝 (fun a : B => X a)) :=
    tendsto_comap
  have hA : Tendsto (fun Y a => Y a.val) (nearLights (g := g) B X) (𝓝 (fun a : A => X a)) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mp hB ⟨a,one.sub a.2⟩
  have hn : A.Nonempty := by
    have ht : A.slots.Nonempty := Finset.card_pos.mp (by rw [one.slots]; decide)
    exact Finset.image_nonempty.mp ht
  obtain ⟨M,t⟩ := ArcRY.uniform_axes g.setup.clock one.spans hA
  refine ⟨max M 1, by positivity, ?_⟩
  intro p l
  have range : ∀ᶠ Y in nearLights (g := g) B X, ∀ a : B,
      g.d.Range g.clock (Real.log p) (Y a) :=
    eventually_all.mpr fun a => (tendsto_pi_nhds.mp hB a).eventually
      ((h p).range a a.2).eventually
  filter_upwards [range,t] with Y r ht
  intro k
  refine ⟨g.fits_plainLag l k (fun a ha => r ⟨a,ha⟩), g.arc_axes l hn
      (fun a ha => ⟨(r ⟨a, one.sub ha⟩).regular.strict, (r ⟨a, one.sub ha⟩).spread⟩) ?_⟩
  intro i
  obtain ⟨x,v,le⟩ := ht i
  exact ⟨x,v,fun a => (le a).trans (le_max_left ..)⟩

lemma margin (c : Face) : ∃ ε, 0 < ε ∧ ∀ a, ε ≤ (orth c).unit a := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ a, x ≤ (orth c).unit a :=
    eventually_all.mpr fun a => ge_mem_nhds ((orth c).unit_pos a)
  exact ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

end Service

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {D : Depot L}

def Chill {p : Nat.Primes} {l : g.setup.Scope p} {s} {f : Film l L s}
    (a : f.Tariff D) (A B : Face) (M C : ℝ) : Prop :=
  ∀ k Y w, 0 ≤ k → 1 ≤ w →
    let t := g.plainLag l k Y
    let d := g.arcDial l A (t.sched.paint A)
    t.Fits B → d.Valid → d.Basis M →
    (f.terminal D A B t w).Funds (orth A).base C (a.fee A B t w)

theorem Cool.of_chill
    {Q : ∀ d : Donor K, d.p ∉ g.S₀ → Service g.setup L d.p}
    {a : ∀ d hd, (Q d hd).film.Tariff D}
    (lag : ∀ d hd, (Q d hd).LagLodge (a d hd))
    (chill : ∀ {A B : Face} {j}, A ⊆ B → A.slots = {j} → ∀ M, 0 < M →
      ∃ C, 0 ≤ C ∧ ∀ d hd, Chill (g := g) (a d hd) A B M C) :
    Cool (g := g) Q a := by
  intro A B X h
  have one := h (⟨2,Nat.prime_two⟩)
  obtain ⟨M,pos,b⟩ := Service.basis_uniform h
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp one.slots
  obtain ⟨C,c0,t⟩ := chill one.sub hj M pos
  refine ⟨C,c0,fun d hd => ?_⟩
  obtain ⟨_,lgt⟩ := lag d hd (h d.p)
  filter_upwards [lgt,b d.p (Q d hd).scope] with Y f hb
  intro k w hk hw
  have cp := f k w hk hw
  exact ⟨cp.honors,cp.charge,t d hd k Y w hk hw (hb k).1 (hb k).2.1 (hb k).2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dusk

open scoped Ac
open LatticeModifications FieldSetup BoxOffice Wall Supply Rush Emission Lab AG AG.Space Lander Author

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}
    [(l.roster Unit).Valid]
    [PostmarkAPI p l.ground.k g.n g.setup.Emb]
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [ProperCancel (Space l.ground.k)] [ChowPointAPI l.ground.k]
    [MarkActionLaws p l.ground.k g.n g.setup.Emb] [MarkProper p l.ground.k g.n g.setup.Emb]
    [WTProgram (l.roster Unit)] [WTBasicAPI (l.roster Unit)] [WTInjectAPI (l.roster Unit)]
    [ChartChow l.ground.k] [Orientation l.ground.k]
    [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
    [TileOrientation p.val l.ground.k g.n g.setup.Emb]
    [HaveLocale] [Serre.Available.{0}] [WTCoarsenAPI (l.roster Unit)]

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

variable {floor : ℕ} {u : Dusk g l} {ρ : Reservoir} (lit : u.Lit ρ)
    {k : Census} {r : Sash g l floor} {B : (l.twilight floor).Tables}
    (rdy : r.Hired k) (tab : B.Enamel k)
    {o : x.Slot H} (v : o.Serves (k.emblem l))

include lit rdy tab v

variable {c f : Face} {M : ℝ}

/-- Creator pricing at a kindled slot backs the terminal wages themselves. -/
theorem Lit.cap
    {y} {t : Terrain l y} {j} (le : c ⊆ f) (fit : t.Fits f)
    (prom : r.Prom t j c)
    (hb : (g.arcDial l c (t.sched.paint c)).Basis M)
    (kind : (l.twilight floor).Kindled (t.venue.quake j))
    {W} (h : 1 ≤ W) (n : Seal.Mode) :
    let V := P.film.terminal (bareDepot K n) c f t W
    V.Staffed ∧ V.Caps (g.clock.totalDim/2) (g.postage M)
      (fun w => (r.honor (g.grant l w) n o).fee c f t W) := by
  obtain ⟨issue,-,payout⟩ := lit.sponsors.payout lit.issues rdy tab v le fit prom kind h
  have ready := rdy.late_ready tab prom.shape kind.fits
  rw [Config.venue_eq_sashQuake _ prom.shape] at kind
  let D' := (l.twilight floor).diadem _ (g.sash_sound l (t.venue.tag j))
  obtain ⟨e,-⟩ := tab.from_crown _ (g.sash_sound l _) kind.fits (.inl (g.slot_ordinary l))
  have staff := (issue.lights n).staffed
  refine ⟨staff, ?_⟩
  rw [funext fun w => funext (payout n w)]
  have light : c.light (fun _ => g.clock.totalDim) = g.clock.totalDim := by
    simp [Face.light, prom.slots]
  have pays := issue.pays n
  rw [light] at pays
  exact g.arc_caps l (D := D') ready e.epoch.armed
    (lit.blue.trade _ _ (kind.clips_one _) rfl ready.portrait e.epoch)
    (fun _ vd => lit.sponsors.tuition tab ready.portrait _ kind vd)
    lit.aperture prom.valid hb staff pays

theorem Lit.chill {j} (le : c ⊆ f) (slots : c.slots = {j})
    (n : Seal.Mode) (w : l.Weight) {ε N}
    (pos : 0 < ε) (small : ∀ a, ε ≤ (orth c).unit a)
    (limit : g.postage M * ‖w‖ / ε ^ (g.clock.totalDim/2) ≤ N) :
    Chill (g := g) (r.honor (g.grant l w) n o) c f M N := by
  intro lags Y W hn h _ _ fit valid hb
  have kind := g.plainLag_kindled l floor hn Y j
  obtain ⟨staff,caps⟩ := lit.cap rdy tab v le fit
    ⟨r.holds_late rfl slots kind.fits,valid⟩ hb kind h n
  obtain ⟨_,b⟩ := staff.bound
  exact (caps.funds pos small w).mono b
    ((orth c).tube_subset_ctube (orth c).base_mem) limit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dusk
