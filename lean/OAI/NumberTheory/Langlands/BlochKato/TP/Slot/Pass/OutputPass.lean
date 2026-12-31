module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Tracking
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Show

/-!
# Wall transit output
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass

open scoped NNReal
open Pad ED ED.Torsion ED.Code

variable {R D P V : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] [Phases]
variable [AddCommMonoid D] [Module ℝ≥0 D]
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {m : Mix D V} {h : V → ℝ} {g : Turn V} {wall : Wall R}

variable (k : Pass A w B E c m h g wall)
variable {I : Band} {s : Cost P}

variable [RadAPI] [IsReduced R] [Edges.IntegralAPI]
include k

open Aspect

variable (G : Type) [AddCommGroup G] [Finite G]

theorem prices_pulse (p : Cost P) :
    Prices c m h g E.dime (g.rim A w h (Real.log (Nat.card G)) p)
      (fun d => c.seam (B.pulse G) g.x g.y d p)
      (fun η => (wall.shape B η).pulse G p) := by
  have z := g.zoom_standard A w h p ((Label.factor_mass G).symm.trans (mul_comm _ _))
  have r := k.excellent.radial
  have s := k.excellent.shimmers
  have y := k.prices_ray Band.high_pos p
  have wp η t := r.sync_shape G (k.ground.sound η) p t
  constructor
  · intro ι _ _ η t he ht
    have e := (Budget.Sync.iInf fun i => wp (η i) (t i)).dime r s
    rw [e,y.sectors he ht,mul_comm]
    simpa only [one_mul] using (z.retained (∑ i, t i)).symm
  intro d ρ hr η t ht ha
  have sp := r.sync_shape G (k.gallery.sound g.x g.y hr.good) p 1
  rw [k.gallery.cone_one _ _ hr.good, k.gallery.pulse _ _ hr.good,
    Real.toNNReal_one,one_smul] at sp
  rw [((wp η t).inf sp).dime r s, y.joint hr η ht,mul_comm]
  · simpa only [Rate.scale_one,one_mul] using (z.joint ρ t).symm
  · exact (z.admits ..).mp (by simpa)

theorem paid_ray (hi : I.Pos) :
    Paid (standard A w (I.mass 0)) (E.gauge R) c m h g (B.ray I)
      (fun p η => (wall.shape B η).cone I p) where
  bot_ok := (B.stone E).tidy_bot
  bot := E.dime_bot
  twin := k.twins
  width := k.width
  solid := k.excellent.solid_ray hi
  clear := (k.gallery.front_ray hi).clear
  has := fun _ _ => trivial
  good := (k.excellent.solid_ray hi).toValid.rim_good k.nn k.hz
  ok hd p := by
    rw [← k.gallery.cone_one _ _ hd]
    exact (k.gallery.sound _ _ hd).tidy_cone hi ..
  wall_ok p η t := (k.ground.sound η).tidy_cone hi p t
  wall_le p η t := (k.ground.sound η).family_le ..
  meet _ _ _ _ := k.ground.meet_cone k.excellent.radial _ hi ..
  prices := k.prices_ray hi

omit k [RadAPI] [Division] [TorsionData] [Phases] [Edges.IntegralAPI]
  [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
theorem ready_same (d : D) (ρ : Rate) :
    Ready c.pulse m h d g.u g.v ρ ↔ Ready c m h d g.u g.v ρ :=
  ⟨fun x => ⟨x.good,x.rate,x.threshold,x.both,x.scaled⟩,
    fun x => ⟨x.good,x.rate,x.threshold,x.both,x.scaled⟩⟩

theorem paid_pulse :
    Paid (standard A w (Real.log (Nat.card G))) (E.gauge _) c.pulse m h g (B.pulse G)
      (fun p η => (wall.shape B η).pulse G p) := by
  have z := k.excellent.solid_pulse G
  have r := k.excellent.radial
  have s := k.excellent.shimmers
  have sy η p t := r.sync_shape G (k.ground.sound η) p t
  exact {
    bot_ok := (z.ok 0).stone.tidy_bot
    bot := E.dime_bot
    twin := k.twins
    width := k.width
    solid := z
    clear := (k.gallery.front_pulse G).clear
    has := fun _ _ => trivial
    good := z.toValid.rim_good k.nn k.hz
    ok := by
      intro d hd p
      have h₁ := (k.gallery.sound g.x g.y hd).pulse_tidy r s G p 1
      rw [k.gallery.pulse _ _ hd,Real.toNNReal_one,one_smul] at h₁
      exact h₁
    wall_ok := fun p η => (k.ground.sound η).pulse_tidy r s G p
    wall_le := fun p η t => (sy η p t).le (r.sync G p) ((k.ground.sound η).family_le ..)
    meet := fun p q η t => (sy η _ t).eq ((sy η p t).inf (sy η q t))
      (k.ground.meet_cone r η Band.high_pos ..)
    prices := fun p => {
      sectors := (k.prices_pulse G p).sectors
      joint := fun hr => (k.prices_pulse G p).joint ((ready_same (g := g) ..).mp hr)
    }
  }

omit k in
theorem exhibit {f : ℕ → V → Mark R}
    (kp : ∀ g : Turn V, 0 < h g.w → Pass A w B E c m h g (g.wall f)) :
    Show A w c m B E h f := by
  have : Nontrivial DeckMod := ⟨red (1/2), 0, mt red_eq_zero.mp not_period_half⟩
  refine ⟨fun g hg => (kp g hg).ground.sound, fun g hg => (kp g hg).ground.column, ?_,
          fun hi g hg => ((kp g hg).paid_ray hi).lengths, ?_⟩
  · intro g
    apply Wall.shape_eq_of_cut
    exact (Edges.IntegralAPI.raw (g.wall f)).perm
  intro G _ _ g hg p
  have eq : (fun d ρ => Ready c m h d g.u g.v ρ) =
           (fun d ρ => Ready c.pulse m h d g.u g.v ρ) :=
    funext fun d => funext fun ρ => propext (ready_same (g := g) d ρ).symm
  rw [eq]
  exact ((kp g hg).paid_pulse G).lengths p

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass
