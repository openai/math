module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BPeelDirty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Rotation

/-!
# Spectating on a solver evaluation

Given a solver invocation and audit in a world, with spectator parameter.
We evaluate at zero clock shifts as usual.

* Provide metric, density, optical Hamiltonian and energy graph at any cut.
* Carry through the joint width given by a grammar (and angular factors),
  notably joint with the spectator. This applies also to the interpolation
  data at a note.
* Respect rotations.
* Quiet: exact invariance of metric and density through silenced notes;
  also Hamiltonian through the world precision.

Contract: `Peel.ShineTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Set Raw Score Plate Rotate

section

variable [Zoom]

def castBed (g : Prize.BedFn K) : MF := fun x => (g x).map KC.ofK

/-- One solver at a fixed degree, with spectators of one case. -/
structure Show (t : Tune) (σ β : Type) where
  hall : Score.Hall σ β Unit
  lines : Lines t σ β Unit
  cuts : Cuts t σ β Unit
  inputs : Inputs t σ β Unit
  index : β
  degree : ℕ
  receipts : K → Receipts t
  world : World

namespace Show

variable {t : Tune} {σ β : Type} (d : Show t σ β)

def atV (v : K) : Cases β Unit := (d.index, fun _ => v)
def ink (v) := d.inputs (d.atV v)
def score (v) := d.hall.score d.lines (d.atV v)

variable [Finite σ]

def metric (u : Set t.Note) (v : K) : MF :=
  (d.score v).metric (d.ink v) d.degree u 0

def eff (u : Set t.Note) (v : K) : MF :=
  (d.score v).eff (d.ink v) d.degree u 0

def action (u : Set t.Note) (v : K) : OH :=
  (d.score v).action (d.ink v) d.degree u 0

def g (u : Set t.Note) (v : K) : Prize.BedFn K := fun x => (d.metric u v x).map KC.re

def H (u : Set t.Note) (v : K) : FullFn K := fun z => (d.action u v z).re

def graph (u : Set t.Note) : Family K := fun v => Prize.read (d.g u v) (d.H u v)

def Mirrored (φ : Rotate.Map) (c v v' : K) : Prop :=
  ∃ flip, EvalMatch φ univ fullBand c flip d.degree (d.score v) (d.score v') (d.ink v) (d.ink v')

def Period (v v' a b : K) : Prop := d.Mirrored ⟨.az a b, false⟩ 1 v v'

/-- Width-independent inputs at an audited solver. -/
structure OK : Prop where
  player : d.hall.Played d.lines d.cuts d.inputs
  cap (n : MI σ) : n.size ≤ d.degree → n ∈ d.hall.D
  aperture (v) : fullBand ⊆ d.hall.Ω (d.atV v)
  audit (v) : (d.score v).Audit (d.ink v) d.degree (d.receipts v) d.world
  port : fullBand ⊆ d.world.Ω
  real (v) : d.Mirrored .real 1 v v
  dilation (v) : ∀ᶠ c in nhdsZ 1, d.Mirrored .ident c v v
  healthy (v x) : Healthy (d.g univ v x)

/-- Reading width from the grammar before the suffix of interest,
jointly at this index. -/
structure Width (b : ℝ) (s : Set t.Packet) : Prop where
  pos : 0 < b
  pay : 100*b ≤ d.world.r
  lower : IsLowerSet s
  reach {n f} : MI.size n ≤ d.degree → d.cuts s n f →
    ∀ z, Hol (f d.index) (disc b z)
  angular {f} : d.hall.ether f → ∀ z, z.2 ∈ fullBand →
    Hol (f d.index) (disc b z)

/-- Grammar criterion for silence of a note. -/
def Silent (a : t.Note) (v : K) (x : K4) : Prop :=
  ∀ ⦃n f⦄, MI.size n ≤ d.degree → d.cuts (Iio a.packet) n f →
    ∀ θ z, f d.index (Function.update θ a z, (fun _ => v), x) =
             f d.index (θ, (fun _ => v), x)

/-- Audit fields at one note. -/
def J (a : t.Note) (v : K) : OP (t.key a) :=
  (d.score v).focusedAction (d.ink v) d.degree a 0

def P (a : t.Note) (v : K) : Avg.Passage (t.key a) :=
  (d.score v).passage (d.ink v) d.degree a 0

theorem freeze_J_zero (a v) : freeze (d.J a v) 0 = d.action (Iio a) v := by
  rw [J, Score.freeze_focusedAction]
  rw [show Function.update (0 : Clocks t.key) a (0 : Clock (t.key a)) = (0 : Clocks t.key)
    from Function.update_eq_self ..]
  rfl

/-- Width for the interpolation data at a note. -/
structure Open (b : ℝ) (a : t.Note) : Prop where
  well : Avg.Well b {x | x.2.2 ∈ fullBand} (Function.uncurry (d.J a))
  G (ℓ) : Avg.Well b {x | x.2.2 ∈ fullBand}
    (Function.uncurry fun v => (d.P a v).G ℓ)
  V (ℓ) : Avg.Well b {x | x.2 ∈ fullBand}
    (Function.uncurry fun v => (d.P a v).V ℓ)

/-- Outputs of silence used during interpolation. -/
structure Silence (a : t.Note) (v : K) (z : Full K) : Prop where
  osc (θ) : Clock.osc (d.J a v) (θ,z) = 0
  G (ℓ θ) : (d.P a v).G ℓ (θ,z) = 0

/-- Solution at an endpoint. -/
structure Shining (b : ℝ) (u : Set t.Note) : Prop where
  cast (v) : castBed (d.g u v) = d.metric u v
  real_eff (v x i j) : ((d.eff u v x i j).re : KC) = d.eff u v x i j
  real_H (v z) : z ∈ fullBand → (d.H u v z : KC) = d.action u v z
  price (v) : Price d.world.r (d.g u v - d.g univ v)
  uniform : UniformZ b (Function.uncurry (d.eff u))
  film : Prize.Film b d.world.r (d.g u) (d.H u)
  central (v) : Central (d.H u v)
  joint : Joint (10*b) (d.graph u)
  pushes {v v' r θ} : d.Period v v' r θ → Pushes r θ (d.g u v) (d.g u v')
  like {v v' r θ} : d.Period v v' r θ →
    Like4 r θ (d.H u v) (d.H u v') ∧ Like r θ (d.graph u v) (d.graph u v')

/-- Quiet throughout a suffix. -/
def Quiet (u : Set t.Note) (v : K) (x : K4) : Prop := ∀ a ∉ u, d.Silent a v x

/-- The compilation results prior to pricing a peel. -/
structure Shines : Prop where
  shining {b s u} : d.Width b s → IsLowerSet u → t.cut s ⊆ u → d.Shining b u
  opened {b s a} : d.Width b s → t.cut s ⊆ Iio a → d.Open b a
  silence {a v z} : z ∈ fullBand → d.Silent a v z.1 → d.Silence a v z
  exact {u v x} : IsLowerSet u → d.Quiet u v x →
    d.g u v x = d.g univ v x ∧ d.eff u v x = d.eff univ v x
  quiet {u v z} : IsLowerSet u → z ∈ fullBand →
    (∀ x ∈ disc d.world.w z.1, d.Quiet u v x) →
    Price d.world.e (d.action u v z - d.action univ v z)

end Show

end

class ShineTheory : Prop where
  shines : ∀ [Zoom] {t : Tune} {σ β : Type} [Finite σ] {d : Show t σ β}, d.OK → d.Shines

namespace Show.OK
export ShineTheory (shines)
end Show.OK

/-! ## Convenience -/

namespace Show

variable [Zoom] {t : Tune} {σ β : Type} [Finite σ] {d : Show t σ β}
  {b : ℝ} {s : Set t.Packet} {u : Set t.Note}

theorem OK.ok (h : d.OK) : d.world.OK := (h.audit 0).ok

theorem OK.shining [ShineTheory] (h : d.OK) (w : d.Width b s) :
    d.Shining b (t.cut s) :=
  h.shines.shining w (Tune.cut_lower w.lower) Subset.rfl

theorem OK.terminal [ShineTheory] (h : d.OK) (w : d.Width b s) : d.Shining b univ :=
  h.shines.shining w isLowerSet_univ (subset_univ _)

theorem Mirrored.eff {φ c v v'} (h : d.Mirrored φ c v v') (u) :
    FieldMatch φ univ (d.eff u v) (d.eff u v') := by
  obtain ⟨_, h⟩ := h
  exact (h.e u).freeze (Mirrors.zero _)

theorem Mirrored.metric {φ c v v'} (h : d.Mirrored φ c v v') (u) :
    FieldMatch φ univ (d.metric u v) (d.metric u v') := by
  obtain ⟨_, h⟩ := h
  exact (h.h u).freeze (Mirrors.zero _)

theorem Mirrored.action {φ c v v'} (h : d.Mirrored φ c v v') (hu : IsLowerSet u) :
    PhaseMatch φ fullBand c 2 (d.action u v) (d.action u v') := by
  obtain ⟨_, h⟩ := h
  exact (h.ham hu).freeze (Mirrors.zero _)

variable [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory]

theorem Shining.graph_price (h : d.Shining b u) (hend : d.Shining b univ)
    {v z p} (hz : z ∈ band)
    (hact : ∀ τ, Price 0 τ →
      Price p (d.action u v (hang z τ) - d.action univ v (hang z τ))) :
    Price p (d.graph u v z - d.graph univ v z) := by
  have f := h.film.frame v
  have f' := hend.film.frame v
  refine f'.compare f hz ((h.price v z.1).high f.reserve) ?_
  rw [← sub_zero (d.H u v _), ← f'.zero hz]
  rw [H, H, ← KC.sub_re]
  exact (hact _ (f'.exact_read hz).price.neg).re

theorem OK.quiet_graph [ShineTheory] (h : d.OK) (w : d.Width b s)
    (hu : IsLowerSet u) (hs : t.cut s ⊆ u) {v z} (hz : z ∈ band)
    (q : ∀ x ∈ disc d.world.w z.1, d.Quiet u v x) :
    Price d.world.e (d.graph u v z - d.graph univ v z) :=
  (h.shines.shining w hu hs).graph_price (h.terminal w) hz
    fun _ hτ => h.shines.quiet hu (Prize.hang_band hz hτ) q

end Show

end

/-!
## Joint widths and quiet from the grammar

Provider of `Peel.ShineTheory`.
-/

open ZoomCalc Set Raw Score Plate Rotate
open scoped Matrix

variable [Zoom]

/-! ## Algebra helpers -/

theorem Q_castBed (g : Prize.BedFn K) (z) (h : Healthy (g z.1)) :
    Q (castBed g) z = (quadForm (g z.1) z.2 : KC) := by
  unfold Q castBed KC.ofK
  have hmap := congrArg (algebraMap K KC).mapMatrix
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_neg.ne))
  rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hmap
  rw [Matrix.inv_eq_right_inv hmap]
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul,
    form, Matrix.map_apply, KC.ofK, ← mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (· * _) (mul_comm _ _)

theorem pushes_of_castBed {t θ} {g g' : Prize.BedFn K}
    (h : FieldMatch ⟨.az t θ, false⟩ univ (castBed g) (castBed g')) :
    Pushes t θ g g' := by
  intro x
  apply Matrix.map_injective (algebraMap K KC).injective
  have hx := h (mem_univ x)
  rw [Map.mat_apply, Iso.mat] at hx
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul]
  refine hx.trans ?_
  have e : (castBed g x).map (Rotate.Map.scalar ⟨.az t θ, false⟩) = castBed g x :=
    Matrix.ext fun i j => Map.scalar_ofK _ _
  rw [e]
  rfl

theorem like4_phase {t θ d} {f g}
    (h : PhaseMatch ⟨.az t θ, false⟩ fullBand 1 d f g) :
    Like4 t θ (fun z => (f z).re) (fun z => (g z).re) := by
  intro z hz
  have e := h hz
  rw [Map.lift, one_smul, one_pow, one_smul, Map.scalar_apply] at e
  exact congrArg KC.re e

private theorem euler_phase {d : ℕ} {f} {z} (hz : z ∈ fullBand)
    (h : ∀ᶠ c in nhdsZ 1, PhaseMatch .ident fullBand c d f f)
    {y} (hy : HasDifZ (fun c : K => c^d * (f z).re) 1 1 y) :
    difZ (fun x => (f x).re) z (OpticK.euler z) = y := by
  have hk : HasDifZ (fun c : K => (f (z.1, c • z.2)).re) 1 1 y := by
    apply hy.congr
    filter_upwards [h] with c hc
    have e : f (z.1, c • z.2) = c^d • f z := by simpa [Map.lift] using hc hz
    rw [e]
    exact (KC.reₗ.map_smul _ _).symm
  apply HasDifZ.difZ
  intro p
  obtain ⟨r, hr⟩ := hk p
  refine ⟨r, fun t ht h0 => ?_⟩
  have e : z + t • OpticK.euler z = (z.1, (1 + t • (1:K)) • z.2) := by
    apply Prod.ext <;> simp [OpticK.euler, add_smul]
  rw [e]
  simpa only [one_smul, Prod.mk.eta] using hr t ht h0

theorem central_phase {d f} (h : ∀ᶠ c in nhdsZ 1, PhaseMatch .ident fullBand c d f f) :
    Central (fun z => (f z).re) := by
  intro z hz he
  apply euler_phase hz h
  simp only [show (f z).re = 0 from he, mul_zero]
  exact HasDifZ.const _

theorem euler_phase_one {f} (h : ∀ᶠ c in nhdsZ 1, PhaseMatch .ident fullBand c 1 f f)
    {z} (hz : z ∈ fullBand) : difZ (fun x => (f x).re) z (OpticK.euler z) = (f z).re := by
  apply euler_phase hz h
  simpa only [pow_one, one_mul, mul_zero, add_zero] using
    (HasDifZ.id (x := (1:K)) (v := 1)).mul (HasDifZ.const (f z).re)

/-! ## Reading the grammar -/

theorem band_disc {b : ℝ} {z} (hb : 0 ≤ b) (hz : z ∈ fullBand) :
    disc b z ⊆ fullBand := by
  intro y hy
  have h : High 0 (y.2 - z.2) := hy.snd.mono hb
  change ExactPrice 0 y.2
  simpa only [add_sub_cancel] using (show ExactPrice 0 z.2 from hz).add h

namespace Show

variable {t : Tune} {σ β : Type} [Finite σ] {d : Show t σ β}
  {b : ℝ} {s : Set t.Packet} {u : Set t.Note} {a : t.Note} {v : K}

private def Body (d : Show t σ β) (s : Set t.Packet) (F : Cases β Unit → Series σ (GM t.key)) : Prop :=
  ∀ n ∈ d.hall.D, Logic.OK (d.cuts s).sliced n (fun c => F c n)

private theorem Body.uniform [RawTheory] (h : d.OK) (w : d.Width b s)
    {F} (hf : Body d s F) :
    UniformZ b (fun z : K × K4 => (F (d.atV z.1)).eval d.degree (0,z.2)) := by
  have eq : (fun z : K × K4 => (F (d.atV z.1)).eval d.degree (0,z.2)) =
      ∑ n ∈ MI.cap d.degree, (fun z : K × K4 => F (d.atV z.1) n (0,z.2)) := by
    funext z; simp only [Series.eval, Finset.sum_apply]
  rw [eq]
  refine UniformZ.sum fun n hn => ?_
  replace hn := MI.mem_cap.mp hn
  have hm := h.cap n hn
  refine uniform_matrix.mpr fun i j => ?_
  have hg := hf n hm i j
  unfold DSL.Grammar.sliced at hg
  let tag (z : K × K4) : Clocks t.key × (Unit → K) × K4 := (0, fun _ => z.1, z.2)
  constructor
  · refine ((h.player.chain.stage w.lower).vigil.uniform hm hg d.index).lifts.comp
      (f := tag) ?_ (fun _ _ => trivial)
    exact .pair (.const _) (.pair (.pi fun _ => .fst .id) (.snd .id))
  · intro z p hp hs
    refine w.reach hn hg (tag z) (show Arc (tag ∘ p) from ?_) ?_
    · exact ⟨Arc.const _, fun _ => hp.fst, hp.snd⟩
    intro t ht
    obtain ⟨r,hr,h1,h2⟩ := hs ht
    refine ⟨r,hr,?_,fun _ => h1, h2⟩
    change Price r (0-0 : Clocks _)
    rw [sub_self]; exact Price.zero

private theorem Body.silent (h : d.OK) {x} (q : d.Silent a v x)
    {F} (hf : Body d (Iio a.packet) F) (τ) :
    (F (d.atV v)).eval d.degree (Function.update 0 a τ,x) =
    (F (d.atV v)).eval d.degree (0,x) := by
  simp only [Series.eval, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n hn => Matrix.ext fun i j => ?_
  replace hn := MI.mem_cap.mp hn
  exact q hn (hf n (h.cap n hn) i j) 0 τ

private def Light (d : Show t σ β) (s : Set t.Packet)
    (F : Cases β Unit → Series σ (GO t.key)) : Prop :=
  ∀ n ∈ d.hall.D, Lucid.tint d.hall.ether (d.cuts s n) d.hall.Ω (fun c => F c n)

private theorem Light.well [Lucid.LucidTheory] (h : d.OK) (w : d.Width b s)
    {F} (hf : Light d s F) :
    Avg.Well b {z | z.2.2 ∈ fullBand}
      (fun z : K × Clocks t.key × Full K => (F (d.atV z.1)).eval d.degree z.2) := by
  let tag (z : K × Clocks t.key × Full K) := (z.2.1, (fun _ : Unit => z.1), z.2.2)
  simp only [Series.eval, Finset.sum_apply]
  constructor
  · refine LiftsOn.sum fun n hn => ?_
    refine ((hf n (h.cap _ (MI.mem_cap.mp hn))).lifts d.index).comp
      (f := tag) ?_ (fun _ hz => h.aperture _ hz)
    exact .pair (.fst (.snd .id)) (.pair (.pi fun _ => .fst .id) (.snd (.snd .id)))
  · intro z hz p hp hs
    have hp' : Arc (tag ∘ p) := ⟨hp.snd.fst, fun _ => hp.fst, hp.snd.snd⟩
    have hs' : MapsTo (tag ∘ p) delta (disc b (tag z)) := by
      intro i hi
      obtain ⟨r,hr,h1,h2,h3⟩ := hs hi
      exact ⟨r,hr,h2,fun _ => h1,h3⟩
    refine Arc.sum fun n hn => ?_
    replace hn := MI.mem_cap.mp hn
    refine (hf n (h.cap _ hn)).arc (b := d.index) hp' ?_ ?_ ?_
    · intro i hi
      exact h.aperture _ (band_disc w.pos.le hz (hs hi).snd.snd)
    · exact fun _ hc => w.angular hc (tag z).2 hz hp'.snd (fun _ hi => (hs' hi).snd)
    · intro g hg
      let body (i) := ((p i).2.1, (tag (p i)).2.1, (p i).2.2.1)
      refine w.reach hn hg (z.2.1,(tag z).2.1,z.2.2.1) (show Arc body from ?_) ?_
      · exact ⟨hp.snd.fst,fun _ => hp.fst,hp.snd.snd.fst⟩
      intro i hi
      obtain ⟨r,hr,h1,h2,h3,_⟩ := hs hi
      exact ⟨r,hr,h2,fun _ => h1,h3⟩

private theorem Light.silent [Lucid.LucidTheory] (h : d.OK) {z} (hz : z ∈ fullBand)
    (q : d.Silent a v z.1) {F} (hf : Light d (Iio a.packet) F) (τ) :
    (F (d.atV v)).eval d.degree (Function.update 0 a τ,z) =
    (F (d.atV v)).eval d.degree (0,z) := by
  simp only [Series.eval, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n hn => ?_
  replace hn := MI.mem_cap.mp hn
  exact (hf n (h.cap _ hn)).eqAt (h.aperture _ hz) (h.aperture _ hz)
    (fun _ _ => rfl) (fun _ hg => q hn hg 0 τ)

private theorem Light.focus [Lucid.LucidTheory] (h : d.OK) (w : d.Width b s)
    {F} (hf : Light d s F) (a : t.Note) :
    Avg.Well b {z | z.2.2 ∈ fullBand}
      (Function.uncurry fun v => Clocks.focus a ((F (d.atV v)).eval d.degree) 0) := by
  let l := LinearMap.single K (fun a => Clock (t.key a)) a
  let f (z : K × Clock (t.key a) × Full K) := (z.1, l z.2.1, z.2.2)
  have hl := hf.well h w
  constructor
  · exact hl.lifts.comp (f := f)
      (.pair (.fst .id) (.pair (.linear (.fst (.snd .id)) l) (.snd (.snd .id))))
      (fun _ hx => hx)
  · intro z hz
    refine (hl.hol (f z) hz).comp (f := f)
      (.pair (.fst .id) (.pair (.linear (.fst (.snd .id)) l) (.snd (.snd .id)))) ?_
    rintro y ⟨p,hp,h1,h2,h3⟩
    refine ⟨p,hp,h1,?_,h3⟩
    change Price p (l y.2.1 - l z.2.1)
    rw [← map_sub]
    intro i
    change Price p (Pi.single (M := fun a => Clock (t.key a)) a (y.2.1 - z.2.1) i)
    rcases eq_or_ne i a with rfl | hne
    · rw [Pi.single_eq_same]; exact h2
    · rw [Pi.single_eq_of_ne hne]; exact Price.zero

private theorem Light.freeze [Lucid.LucidTheory] (h : d.OK) (w : d.Width b s)
    {F} (hf : Light d s F) :
    Avg.Well b {z | z.2 ∈ fullBand}
      (Function.uncurry fun v => freeze ((F (d.atV v)).eval d.degree) 0) := by
  let f (z : K × Full K) := (z.1, (0 : Clocks t.key), z.2)
  have hl := hf.well h w
  constructor
  · exact hl.lifts.comp (f := f) (.pair (.fst .id) (.pair (.const _) (.snd .id))) (fun _ hx => hx)
  · intro z hz
    refine (hl.hol (f z) hz).comp (f := f) (.pair (.fst .id) (.pair (.const _) (.snd .id))) ?_
    rintro y ⟨p,hp,h1,h2⟩
    refine ⟨p,hp,h1,?_,h2⟩
    change Price p (0 - 0 : Clocks _)
    rw [sub_self]; exact Price.zero

namespace Provider

private theorem ham [Score.Theory] (h : d.OK) (hs : IsLowerSet s)
    (hu : IsLowerSet u) (hsub : t.cut s ⊆ u) :
    Light d s (fun c => (d.hall.score d.lines c).ham (d.inputs c) u) :=
  (h.player.correct.ham hs hu hsub).ok

private theorem gen [PriceTheory] (h : d.OK) (hs : IsLowerSet s)
    (hsub : t.cut s ⊆ Iio a) (ℓ) :
    Light d s (fun c => (d.hall.score d.lines c).generator (d.inputs c) a ℓ) :=
  fun _ hn => h.player.generator_ok hs hsub hn _

private theorem opened [Lucid.LucidTheory] [Score.Theory] [PriceTheory]
    (h : d.OK) (w : d.Width b s) (ha : t.cut s ⊆ Iio a) :
    d.Open b a where
  well := (ham h w.lower (isLowerSet_Iio _) ha).focus h w a
  G ℓ := by
    have st (v) := (h.audit v).stable
    simp only [P, Stable.passage_G _ _ (st _)]
    by_cases hℓ : ℓ < d.degree
    · simp only [ite_eq_left hℓ]
      exact (gen h w.lower ha ℓ).focus h w a
    · simp only [ite_eq_right hℓ]
      exact ⟨.const _, fun _ _ => Hol.const _⟩
  V ℓ := by
    simp only [P, passage_V]
    by_cases hℓ : ℓ < d.degree
    · simp only [ite_eq_left hℓ]
      have hg : Light d s (fun c => (d.hall.score d.lines c).flux (d.inputs c) a ℓ) :=
        fun _ hn => h.player.flux_ok w.lower (ha.trans Iio_subset_Iic_self) hn _
      exact hg.freeze h w
    · simp only [ite_eq_right hℓ]
      exact ⟨.const _, fun _ _ => Hol.const _⟩

/-! ## Any endpoint -/

private theorem price (h : d.OK)
    (hu : IsLowerSet u) (v) :
    Price d.world.r (d.g u v - d.g univ v) := by
  suffices h' : Price d.world.r (d.metric u v - d.metric univ v) by
    intro x i j
    simpa only [Pi.sub_apply, Matrix.sub_apply, KC.sub_re, g, Matrix.map_apply]
      using (h' x i j).re
  suffices ∀ u', IsLowerSet u' → u ⊆ u' → Price d.world.r (d.metric u v - d.metric u' v)
    from this _ isLowerSet_univ (subset_univ _)
  intro u' hu' hs
  induction u', hu', hs using inductionFrom hu with
  | base => rw [sub_self]; exact Price.zero
  | step a _ ih =>
    apply ih.sub_trans
    have he := (h.audit v).metric_step a 0 ((0 : Clocks t.key) a) |>.symm
    rw [Function.update_eq_self] at he
    rw [metric, metric, ← he, add_sub_cancel_left]
    exact fun _ => ((h.audit v).vac a 0).price _

private theorem metric [Score.Theory] (h : d.OK) (hs : IsLowerSet s)
    (hu : IsLowerSet u) (hsub : t.cut s ⊆ u) :
    Body d s (fun c => (d.hall.score d.lines c).h (d.inputs c) u) :=
  fun _ => h.player.correct.h hs hu hsub

private theorem density [Score.Theory] (h : d.OK) (hs : IsLowerSet s)
    (hu : IsLowerSet u) (hsub : t.cut s ⊆ u) :
    Body d s (fun c => (d.hall.score d.lines c).e (d.inputs c) u) :=
  fun _ => h.player.correct.e hs hu hsub

private theorem cast (h : d.OK) (u v) : castBed (d.g u v) = d.metric u v :=
  funext fun x => Matrix.ext fun i j => ((h.real v).metric u).real (mem_univ x) i j

private theorem film [Silo.Warden.LowTheory] [Score.Theory] [Lucid.LucidTheory] [RawTheory]
    (h : d.OK) (w : d.Width b s) (hu : IsLowerSet u) (hs : t.cut s ⊆ u) :
    Prize.Film b d.world.r (d.g u) (d.H u) := by
  have hg v x : Healthy (d.g u v x) := by
    have px := (h.audit v).patch hu 0 x
    have hr : 0 < d.world.r := by linarith only [w.pos, w.pay]
    exact (h.healthy v x).transfer ((px.symm x mem_disc_self).map KC.re)
      (((price h hu v).apply x).high hr)
  have well := (ham h w.lower hu hs).freeze h w
  refine ⟨w.pos, w.pay, hg, ?_, fun z hz => (well.hol z hz).linear KC.reₗ,
    well.lifts.linear KC.reₗ, ?_⟩
  · exact (metric h w.lower hu hs).uniform h w |>.linear (LinearMap.mapMatrix KC.reₗ)
  · intro v z hz
    have hp : Price d.world.r (d.action u v z - Q (d.metric u v) z) :=
      (h.audit v).price hu 0 z (h.port hz)
    rw [← cast h, Q_castBed _ _ (hg v _)] at hp
    simpa only [KC.sub_re, KC.ofK_re, H] using hp.re

private theorem pushes (h : d.OK) (u) {v v' t θ} (p : d.Period v v' t θ) :
    Pushes t θ (d.g u v) (d.g u v') := by
  apply pushes_of_castBed
  rw [cast h, cast h]
  exact Mirrored.metric p u

private theorem shining [Silo.Warden.LowTheory] [Score.Theory] [Lucid.LucidTheory] [RawTheory]
    [ShellTheory] [Silo.Foyer.FrameTheory]
    (h : d.OK) (w : d.Width b s) (hu : IsLowerSet u) (hs : t.cut s ⊆ u) :
    d.Shining b u := by
  have f := film h w hu hs
  have hc v : Central (d.H u v) :=
    central_phase ((h.dilation v).mono fun _ he => he.action hu)
  have joint := f.joint hc
  exact {
    cast := cast h u
    real_eff := fun v x => ((h.real v).eff u).real (mem_univ x)
    real_H := fun v _ hz => ((h.real v).action hu).real hz
    price := price h hu
    uniform := (density h w.lower hu hs).uniform h w
    film := f
    central := hc
    joint := joint
    pushes := pushes h u
    like := fun p =>
      have h4 := like4_phase (Mirrored.action p hu)
      ⟨h4, like_of_band (joint.conic _) (joint.conic _)
        (fun _ hz => h4.read_band (pushes h u p) hz)⟩ }

/-! ## Quiet -/

omit [Zoom] in
private theorem pre (a : t.Note) : t.cut (Iio a.packet) ⊆ Iio a :=
  fun _ h => Tune.Item.lt_of_packet h

private theorem mean_eq {i X B : Type} [Finite i]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : Clock i × X → B} {x : X} {y} (h : ∀ t, f (t,x) = y) :
    Clock.mean f x = y := by
  simp only [Clock.mean, h]
  exact congrFun (Clock.mean_inert (i := i) (fun _ : X => y)) x

private theorem silence [Lucid.LucidTheory] [Score.Theory] [PriceTheory]
    (h : d.OK) {z} (hz : z ∈ fullBand) (q : d.Silent a v z.1) :
    d.Silence a v z where
  osc θ := by
    have e τ : d.J a v (τ,z) = d.action (Iio a) v z :=
      (ham h (isLowerSet_Iio _) (isLowerSet_Iio _) (pre a)).silent h hz q τ
    change _ - Clock.mean (d.J a v) z = 0
    rw [mean_eq e, e, sub_self]
  G ℓ θ := by
    let f := ((d.score v).generator (d.ink v) a ℓ).eval d.degree
    have e τ : (d.P a v).G ℓ (τ,z) = if ℓ < d.degree then f (0,z) else 0 := by
      rw [P, (h.audit v).stable.passage_G]
      split
      · exact (gen h (isLowerSet_Iio _) (pre a) ℓ).silent h hz q τ
      · rfl
    rw [e, ← mean_eq e]
    exact ((h.audit v).claim a 0).admitG ℓ |>.hard.mean (h.port hz)

private theorem same [Score.Theory]
    (h : d.OK) {u'} (hu : IsLowerSet u) (hu' : IsLowerSet u') (sub : u ⊆ u')
    {x} (q : d.Quiet u v x) :
    d.metric u v x = d.metric u' v x ∧ d.eff u v x = d.eff u' v x := by
  induction u', hu', sub using inductionFrom hu with
  | base => exact ⟨rfl,rfl⟩
  | step a ha ih =>
    have qa := q a (fun hh => lt_irrefl a (ha hh))
    have e : d.metric (Iic a) v x =
        Clock.mean (Clocks.focus a (((d.score v).h (d.ink v) (Iio a)).eval d.degree) 0) x := by
      rw [Show.metric, Score.metric, eval_h, eval_h, Clocks.before_Iic]; rfl
    have e' : d.eff (Iic a) v = Clock.mean ((d.score v).focusedEff (d.ink v) d.degree a 0) :=
      (mean_focusedEff ..).symm
    rw [ih.1, ih.2, e, e']
    constructor
    · symm; apply mean_eq
      exact (metric h (isLowerSet_Iio _) (isLowerSet_Iio _) (pre a)).silent h qa
    · symm; apply mean_eq
      exact (density h (isLowerSet_Iio _) (isLowerSet_Iio _) (pre a)).silent h qa

private theorem quiet [Lucid.LucidTheory] [Score.Theory] [PriceTheory] [Avg.PassageTheory]
    (h : d.OK) {u'} (hu : IsLowerSet u) (hu' : IsLowerSet u') (sub : u ⊆ u')
    {z} (hz : z ∈ fullBand) (q : ∀ x ∈ disc d.world.w z.1, d.Quiet u v x) :
    Price d.world.e (d.action u v z - d.action u' v z) := by
  induction u', hu', sub using inductionFrom hu with
  | base => rw [sub_self]; exact Price.zero
  | step a ha ih =>
    have hw := h.ok.room
    have hd := band_disc hw.pos.le hz
    have hc := ((h.audit v).claim a 0).restrict (hd.trans h.port) le_rfl le_rfl le_rfl
    have hp : Above (disc d.world.w z) d.world.e (Clock.osc (d.J a v)) := by
      rintro ⟨τ,y⟩ hy
      change y ∈ disc d.world.w z at hy
      have qa := q _ hy.fst a (fun hh => lt_irrefl a (ha hh))
      rw [(silence h (hd hy) qa).osc]; exact Price.zero
    apply ih.sub_trans
    rw [← freeze_J_zero]
    apply (hp (0,z) mem_disc_self).sub_trans
    have hq := hc.quiet ⟨hw.pos, fun _ hy _ hxy => High.sub_trans hxy hy, hw.le⟩ hp z mem_disc_self
    exact Price.sub_symm (hq.mono (le_min le_rfl (by linarith only [hw.pos,hw.le])))

end Provider
end Show

omit [Zoom] in
theorem makeShineTheory [RawTheory] [Lucid.LucidTheory] [Score.Theory] [PriceTheory]
    [Avg.PassageTheory] [Silo.Warden.LowTheory] [ShellTheory] [Silo.Foyer.FrameTheory] :
    ShineTheory where
  shines := by
    intro _ _ _ _ _ d h
    exact {
      shining := Show.Provider.shining h
      opened := Show.Provider.opened h
      silence := Show.Provider.silence h
      exact := by
        intro _ _ _ hu q
        obtain ⟨h1,h2⟩ := Show.Provider.same h hu isLowerSet_univ (subset_univ _) q
        exact ⟨congrArg (fun m => Matrix.map m KC.re) h1, h2⟩
      quiet := fun hu => Show.Provider.quiet h hu isLowerSet_univ (subset_univ _) }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Peel.makeShineTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel
