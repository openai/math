module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.VolumeCloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Kernel
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice

/-!
# The dark solution space

On the pair of eyes, test invisibility by linear measurements called
signals. They commute with spectator variation. Thus, when Width splits
all solutions, it also splits the invisible ones: each individual signal
vanishes separately at the two children by splitting in its target reel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest

open Gait Studio

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {J : Type} [Fintype J]
  {d : Desk K} {B : Braid D dye} {T : TanShift D.E} {r : Echo.Radar K J}
  {S : Finset (Place ℚ)}

variable (F : Forest d B T r S) {v u p : Pin}

abbrev orchestra (v) := (F.roll v).orchestra B T r

abbrev hall (v) := (F.orchestra v).auditorium F.eyes

abbrev concerto (v) := (F.roll v).concerto B T r

abbrev Score (v) := (F.concerto v).Score

theorem ready (pos : 0 < span v) (A) :
    (F.concerto v).Ready A (((F.roll v).tactus B T r).tests 0.06) :=
  (F.result (F.plays pos)).ready A _

structure Probe where
  i : Fin 2
  t : ℝ
  k : ℕ
  high : 1 ≤ t
  limit : d.flush (F.eye i) t ≤ d.run k

abbrev flush (i t) := d.flush (F.eye i) t

abbrev target (g : F.Probe) := spin B T J F.x (F.twig g.i (F.flush g.i g.t))

def signal (v) (g : F.Probe) :
    F.Score v →ₗ[T.target.R] ((F.target g).T v).X :=
  LinearMap.piMap (fun _ : J => (F.roll v).slicer (B.cut T)
    (F.eye g.i) (F.flush g.i g.t) ((F.roll v).run g.k)) ∘ₗ
      LinearMap.proj g.k ∘ₗ LinearMap.proj (F.eye g.i)

theorem signal_eq (v) (g : F.Probe) (z) :
    F.signal v g z = fun j => (F.roll v).slicer (B.cut T)
      (F.eye g.i) (F.flush g.i g.t) ((F.roll v).run g.k) (z (F.eye g.i) g.k j) := rfl

theorem signal_zero (v) (g : F.Probe) (z) :
    F.signal v g z = 0 ↔ ∀ j, (F.roll v).slicer (B.cut T)
      (F.eye g.i) (F.flush g.i g.t) ((F.roll v).run g.k) (z (F.eye g.i) g.k j) = 0 := by
  rw [F.signal_eq]
  exact funext_iff

def Dark (v) (z : F.Score v) : Prop := ∀ g : F.Probe, F.signal v g z = 0

theorem dark_iff (z : F.Score v) :
    F.Dark v z ↔
      ∀ i j, (F.roll v).Blind B T (F.eye i) (fun k => z (F.eye i) k j) := by
  unfold Dark Desk.Blind
  have fl i t : (F.roll v).flush (F.eye i) t = F.flush i t := d.tune_flush (F.spare i) _ t
  simp only [F.signal_zero, F.one_width]
  constructor
  · intro h i j t ht k hk
    rw [fl] at hk ⊢
    exact h ⟨i,t,k,ht,hk⟩ j
  · intro h g j
    specialize h g.i j g.high (k := g.k)
    rw [fl] at h
    exact h g.limit

theorem cuts (v) : (F.hall v).Cuts (F.Dark v) :=
  (F.hall v).cuts_all (fun g z => F.signal v g z = 0) fun g =>
    cuts_zero _ (ACloud.pi fun _ : J =>
      B.cloud T (F.twig g.i (F.flush g.i g.t) v)) (F.signal v g)

def world (v) := (F.cuts v).space

theorem tame {z} : z ∈ (F.world v).tame ↔ z ∈ (F.hall v).tame ∧ F.Dark v z :=
  (F.cuts v).tame

abbrev sol (v) := (F.world v).tame

theorem dark_sol (z : F.sol v) : F.Dark v z.val := (F.tame.mp z.property).2

theorem valid_sol (z : F.sol v) : z.val ∈ (F.hall v).tame := (F.tame.mp z.property).1

theorem low (pos : 0 < span v) : (F.world v).rank ≠ ⊤ :=
  ((F.cuts v).rank.trans_lt (lt_top_iff_ne_top.mpr
    ((F.result (F.plays pos)).finite (η := 0.06) (by norm_num) F.many))).ne

abbrev push (u v) : F.Score u →ₗ[T.target.R] F.Score v :=
  Width.push B T r (F.roll u) (F.roll v)

theorem nice (g : F.Probe) : d.Nice (F.flush g.i g.t) :=
  F.pl.toValid.nice_flush (by rw [F.one]; exact g.high)

theorem signal_push (pos : 0 < span u) (le : u ≤ v) (g) (z) :
    F.signal v g (F.push u v z) = (F.target g).i u v (F.signal u g z) := by
  rw [F.signal_eq, F.signal_eq]
  have pl := F.plays pos
  funext j
  exact (F.shared le g.i).slicer (u := F.flush g.i g.t) (v := (F.roll u).run g.k)
    pl.toValid pl.b.symm F.endorse (F.nice g) g.limit (z (F.eye g.i) g.k j)

theorem push_sol (pos : 0 < span u) (le : u ≤ v) ⦃z⦄ (hz : z ∈ F.sol u) :
    F.push u v z ∈ F.sol v := by
  obtain ⟨hall,h⟩ := F.tame.mp hz
  refine F.tame.mpr ⟨F.width.raise (F.step pos le) hall,fun g => ?_⟩
  rw [F.signal_push pos le, h g, map_zero]

theorem target_split (g : F.Probe) : (F.target g).Splits :=
  (F.rpm _ (F.spins_twig g.i (F.nice g).1).1).split

theorem dim (c : Clip v u p) (s : 0 < span (v-p)) (z z')
    (h : F.Dark v (F.push u v z + F.push (v-p) v z')) :
    F.Dark u z ∧ F.Dark (v-p) z' := by
  have both g : F.signal u g z = 0 ∧ F.signal (v-p) g z' = 0 := by
    specialize h g
    rw [map_add, F.signal_push c.pos c.le, F.signal_push s (sub_le_self _ c.nn)] at h
    exact pair_vanish (F.target_split g) c s h
  exact ⟨fun g => (both g).1,fun g => (both g).2⟩

open scoped Classical in
def grow (u v) : F.sol u →ₗ[T.target.R] F.sol v :=
  if h : 0 < span u ∧ u ≤ v then (F.push u v).restrict (F.push_sol h.1 h.2) else 0

theorem grow_val (pos : 0 < span u) (le : u ≤ v) (z) :
    (F.grow u v z).val = F.push u v z.val := by
  rw [grow, dite_eq_left ⟨pos,le⟩]; rfl

theorem grow_split (c : Clip v u p) (s : 0 < span (v-p)) :
    Function.Bijective ((F.grow u v).coprod (F.grow (v-p) v)) := by
  have right := sub_le_self v c.nn
  have bij := F.width.split (F.step c.pos c.le) (F.step s right) (F.splitAt c s)
  have eff (a : F.sol u × F.sol (v-p)) :
      ((F.grow u v).coprod (F.grow (v-p) v) a).val =
        (F.push u v).coprod (F.push (v-p) v) (a.1.val,a.2.val) := by
    rw [LinearMap.coprod_apply, Submodule.coe_add, F.grow_val c.pos c.le, F.grow_val s right]
    rfl
  constructor
  · intro a b h
    have eq := congrArg Subtype.val h
    rw [eff, eff] at eq
    obtain eq' : (a.1.val,a.2.val) = (b.1.val,b.2.val) := bij.injOn
      ⟨F.valid_sol a.1,F.valid_sol a.2⟩ ⟨F.valid_sol b.1,F.valid_sol b.2⟩ eq
    exact Prod.ext (Subtype.ext (Prod.mk.inj eq').1) (Subtype.ext (Prod.mk.inj eq').2)
  · intro z
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,eq⟩ := bij.surjOn (F.valid_sol z)
    have h := F.dark_sol z
    rw [← eq] at h
    obtain ⟨dx,dy⟩ := F.dim c s x y h
    refine ⟨⟨⟨x,F.tame.mpr ⟨hx,dx⟩⟩,⟨y,F.tame.mpr ⟨hy,dy⟩⟩⟩,Subtype.ext ?_⟩
    rw [eff]
    exact eq

abbrev tests (v) := ((F.roll v).tactus B T r).tests 0.06

theorem plays_sol (pos : 0 < span v) (z : F.sol v) :
    (F.concerto v).Solution F.eyes (F.tests v) z.val :=
  (F.ready pos F.eyes).tame.mp (F.valid_sol z)

theorem quiet (pos : 0 < span v) (z : F.sol v) {y} (h : y ∉ F.eyes) :
    z.val y = 0 := (F.plays_sol pos z).2.1 y h

abbrev rowReel (i k) := spin B T J F.x (F.row i k)

def rowEval (i k v) : F.sol v →ₗ[T.target.R] ((F.rowReel i k).T v).X :=
  LinearMap.proj k ∘ₗ LinearMap.proj (F.eye i) ∘ₗ (F.sol v).subtype

theorem row_split (i k) : (F.rowReel i k).Splits :=
  (F.rpm _ (F.spins_row i k).1).split

theorem row_ext (pos : 0 < span v) {z z'}
    (h : ∀ i k, F.rowEval i k v z = F.rowEval i k v z') : z = z' := by
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ F.eyes
  · obtain ⟨i,rfl⟩ := F.see hy
    exact funext fun k => h i k
  · rw [F.quiet pos z hy, F.quiet pos z' hy]

theorem row_grow (pos : 0 < span u) (le : u ≤ v) (i k z) :
    F.rowEval i k v (F.grow u v z) = (F.rowReel i k).i u v (F.rowEval i k u z) := by
  change (F.grow u v z).val (F.eye i) k = _
  rw [F.grow_val pos le]
  rfl

abbrev solution : Reel T.target :=
  loom (fun v => (F.world v).tin) F.grow

theorem grow_self (u) (pos : 0 < span u) (x) : F.grow u u x = x := by
  apply F.row_ext pos
  intro i k
  rw [F.row_grow pos le_rfl, (F.row_split i k).refl u pos]

theorem grow_trans {w} (pos : 0 < span u) (uv : u ≤ v) (vw : v ≤ w) (x) :
    F.grow v w (F.grow u v x) = F.grow u w x := by
  have pos' := pos.trans_le (span_mono uv)
  apply F.row_ext (pos'.trans_le (span_mono vw))
  intro i k
  rw [F.row_grow pos' vw, F.row_grow pos uv, F.row_grow pos (uv.trans vw),
    (F.row_split i k).transit pos uv vw]

theorem sol_split : F.solution.Splits :=
  loom_splits F.grow_self F.grow_trans F.grow_split

abbrev ball (v) (s : ℝ) : Set (F.sol v) := (F.solution.T v).B s

theorem ball_hall (pos : 0 < span v) (z : F.sol v) (s) :
    z ∈ F.ball v s ↔
      z.val ∈ (F.concerto v).Ball F.eyes (F.tests v) s.toNNReal := by
  change z.val ∈ (F.cuts v).space.ball s.toNNReal ↔ _
  rw [(F.cuts v).ball, and_iff_left (F.dark_sol z)]
  have eq : (F.hall v).ball s.toNNReal = _ := (F.ready pos F.eyes).ball s.toNNReal
  rw [eq]

theorem ball_rows (pos : 0 < span v) (z : F.sol v) (s) :
    z ∈ F.ball v s ↔ ∀ i k,
      F.rowEval i k v z ∈ ((F.rowReel i k).T v).B (s * Amp.w k) := by
  let C := F.concerto v
  have eq i k : (F.rowEval i k v z ∈ ((F.rowReel i k).T v).B (s * Amp.w k)) ↔
      z.val (F.eye i) k ∈ (C.voice (F.eye i) k).ball (Amp.w k * s.toNNReal) := by
    have e : Amp.w k * s.toNNReal = (s * Amp.w k).toNNReal := by
      rw [mul_comm s, Real.toNNReal_mul (Amp.w k).coe_nonneg, Real.toNNReal_coe]
    rw [e]; rfl
  simp only [eq, F.ball_hall pos]
  have hz := F.plays_sol pos z
  constructor
  · exact fun h i => (C.tune_ball.mp (C.stage_ball.mp h.1 (F.eye i))).1
  · intro h
    refine ⟨C.stage_ball.mpr (fun y => ?_), hz.2⟩
    by_cases hy : y ∈ F.eyes
    · obtain ⟨i,rfl⟩ := F.see hy
      exact C.tune_ball.mpr ⟨h i,(C.mem_tune.mp (C.stage_eval hz.1 _)).2⟩
    · rw [F.quiet pos z hy]; exact (C.tune y).zero _

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest
