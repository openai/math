module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Plant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Duct: periodicity

Pass from epoch 0 (Street) to all epochs, by time translation.
We constructed the ducts periodically (see Installed), so this is
a matter of checking the definitions, given echo results in the
nominal kit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

noncomputable section

open scoped Accelerate

open Ep Filter Topology Gauge

namespace Archive
open scoped Epoch EvRW
open Kit Duct

/-! ### Translating a duct -/

local notation:max "bump " t:max => X.cons t (0 : X 3)

lemma bump_neg (t : ℝ) : bump (-t) = -bump t := by simp [← X.cons_neg]

lemma tail_bump (x : X 4) (t : ℝ) : X.tail (x + bump t) = X.tail x := by simp

lemma around {x v : X 4} {P : X 4 → Prop} (h : ∀ᶠ y in 𝓝 x, P (y+v)) :
    ∀ᶠ y in 𝓝 (x+v), P y := by
  rwa [← map_add_right_nhds, eventually_map]

section
variable (d : Duct) (t : ℝ) (x : X 4)

lemma pd_shift : pd 0 (d.shift t).emb (x + bump t) = pd 0 d.emb x :=
  congrArg (fun g => fun i => g i 0) (d.shift_jac_emb t x)

variable {d t x} {g : Field}

lemma works_shift (p : Function.Periodic g (bump t)) (h : d.Works g x) :
    (d.shift t).Works g (x + bump t) where
  back := by
    apply around
    filter_upwards [h.back] with y e
    rw [Function.comp_apply, shift_emb, shift_back]
    exact congrArg (· + bump t) e
  fwd := by
    rw [shift_emb]
    apply around
    filter_upwards [h.fwd] with y e
    rw [Function.comp_apply, shift_back, shift_emb]
    exact congrArg (· + bump t) e
  speed := by rw [shift_speed]; exact h.speed
  flows := by rw [shift_cyl, tail_bump]; exact (Ray.flows_periodic p).mpr h.flows
  pose := by
    rw [shift_emb, shift_pose, shift_cyl, tail_bump]
    simpa [shift, Ray.flow_periodic p] using h.pose
  cov := by
    rw [shift_emb, shift_pose, shift_cyl, shift_cov, h.cov]
    have e (z : Pose) : Ray.event (d.cyl x + t) z = Ray.event (d.cyl x) z + bump t := by
      simp [Ray.event, ← X.cons_add]
    simp only [Ray.momentum, e, p _]; rfl
  future := by rw [shift_emb, shift_k d t _ p]; exact h.future
  eik := by rw [shift_emb, shift_cov, p]; exact h.eik
  tangent := by rw [shift_emb, shift_k d t _ p, shift_speed, pd_shift]; exact h.tangent

end

section
open scoped Est
variable {q : ℋ (X 4)} {d : ℋ Duct} {t : ℋ ℝ}
variable {a b : ℝ} {g : ℋ Field}

lemma moved {f f' : ℋ (X 4 → Mat 4)} {r : ℋ (Fin 4 → ℝ)}
    (h : K.g.Sym ⊤ f q r 1) (e : Ev (∀ x, f' (x + bump t) = f x)) :
    K.g.Sym ⊤ f' (q + bump t) r 1 := by
  refine (Sym.translate (v := -bump t) (f := f) (by simpa using h)).congr ?_
  evt [e]
  exact Eventually.of_forall fun y => by simpa using e (y + -bump t)

lemma uc {f : ℋ (X 4 → X 4)} (h : UCAt ⊤ f q) :
    UCAt ⊤ (fun x => f (x-bump t)+bump t) (q+bump t) := by
  have : UCAt ⊤ f (q+bump t-bump t) := by simpa
  intro n hn
  evt [this n hn] with d
  est

variable (p : Ev (Function.Periodic g (bump t)))
include p

lemma sound_shift (h : Sound d g q a b) :
    Sound (d.shift t) g (q + bump t) a b where
  works := (p.and h.works).mono fun e => works_shift e.1 e.2
  clock := by simpa [shift_cyl] using h.clock
  speed := by simpa only [shift_speed] using h.speed
  k := by
    simp only [shift_emb]
    evrw [p.mono fun g => shift_k d t (d.emb q) g]
    exact h.k
  temporal := by
    simp only [shift_emb]
    evrw [p.mono fun g => g (d.emb q)]
    exact h.temporal
  emb := uc h.emb
  back := by simp only [shift_emb]; exact uc h.back
  jac_emb := moved h.jac_emb (.all (shift_jac_emb d t))
  jac_back := by
    simp only [shift_emb]
    exact moved h.jac_back (.all (shift_jac_back d t))
  jac_pull := moved h.jac_pull (by
    evt []; intro x; rw [Function.comp_apply, shift_emb, shift_jac_back]; rfl)
  metric := moved h.metric (by
    evt [p]; intro x; rw [Function.comp_apply, shift_emb]; exact p _)
  par := moved h.par (p.mono fun g x => shift_par d t x g)
  par_inv := moved h.par_inv (p.mono fun g x => congrArg Mat.inv (shift_par d t x g))

omit p in
lemma un_here (h : Here (d.shift t) q) : Here d (q - bump t) := by
  simpa [shift_shift, shift_zero, bump_neg, sub_eq_add_neg] using h.shift (-t)

lemma clear_shift (h : Clear d g a b) : Clear (d.shift t) g a b where
  pos := h.pos
  stop := h.stop.mono fun d => by simpa [shift]
  sound e := by simpa using sound_shift p (h.sound (un_here e))
  halo {q x} e m := by
    have u [Cur] : x - bump t - d.emb (q-bump t) = x - (d.shift t).emb q := by
      simp only [shift]; abel
    obtain ⟨b, i⟩ := h.halo (un_here e) (x := x-bump t) (by simp only [u]; exact m)
    simp only [u] at i
    refine ⟨by simpa using b.shift t, i.congr ?_⟩
    evt []; simp only [shift]; abel
  lip e f := by simpa [shift] using h.lip (un_here e) (un_here f)
  mono {s u z} e f := by
    have eq [Cur] (v : ℝ) : X.cons v z - bump t = X.cons (v-t) z := by
      simp [← X.cons_sub]
    have e' := un_here e
    have f' := un_here f
    simp only [eq] at e' f'
    simpa [cyl, shift, eq] using h.mono e' f'
  cover {q} e := by
    obtain ⟨s, m, c⟩ := h.cover (un_here e)
    refine ⟨s+t, ?_⟩
    have eq [Cur] : X.cons (s+t) (X.tail q) =
        X.cons s (X.tail (q-bump t)) + bump t := by
      simp [← X.cons_add]
    simp only [eq]
    exact ⟨m.shift t, c.mono fun e => by rw [shift_cyl, e]; simp⟩

end

/-! ### Gates and epochs -/

epoch_bundle Record where
  zero := Plant.built_now
  kit := spacing
  low := lowBook
  prep := txPrep

variable [Epoch]

lemma gated_shift {s : ℋ Sill} {d : ℋ Duct} {t : ℋ ℝ}
    (p : Ev (Function.Periodic (ER.tensor g0) (bump t)))
    (a : Gated d s) : Gated (d.shift t) (s.shift t) := by
  have b [Cur] : bump (s.shift t).time = bump s.time + bump t := by
    simp [Sill.time_shift, ← X.cons_add]
  refine ⟨by simp only [b]; exact a.visits.shift t, ?_, ?_⟩
  · simp only [b]; simpa [shift, Sill.shift] using a.center
  intro q h e
  obtain ⟨c, f⟩ := a.near (un_here h) (by
    simpa [Sill.time_shift, sub_add_eq_sub_sub_swap] using e)
  refine ⟨?_, by simpa using sound_shift p f⟩
  evt [c]; apply around
  filter_upwards [c] with y h
  rw [shift_time, Sill.clock_shift, h]

lemma wire_add [Cur] (p : Port) (i j : ℤ) :
    wireAt p (i+j) = (wireAt p i).shift (mark j) := by
  simp [wireAt, Wire.shift_shift]

variable [Record] {p : ℋ Port} {i j : ℋ ℤ}

lemma per (j : ℋ ℤ) : Ev (Function.Periodic (ER.tensor g0) (bump (mark j))) := by
  evt [Record.low.periodic] with f
  exact fun x => congrArg ER.unpack (f.int_mul j x)

lemma D_shift (d : DuctGood p i) : DuctGood p (i+j) := by
  have e [Cur] (q : X 4) :
      (q - bump (mark j)) 0 - (duct p i).birth =
      q 0 - ((duct p i).shift (mark j)).birth := by simp [shift, sub_add_eq_sub_sub_swap]
  constructor <;> simp only [duct_add_mark]
  · exact d.radius
  · exact clear_shift (per j) d.clear
  · exact fun a => clear_shift (per j) (d.regular a)
  · exact fun a => clear_shift (per j) (d.thick a)
  · evt [d.birth] with b
    simp [shift, b, sillAt_add, Sill.time_shift]
  · evt [d.launch] with b
    simpa [shift, sillAt_add, Sill.pose_shift]
  · simp only [sillAt_add]; exact gated_shift (per j) d.at_birth
  · intro a
    simpa only [fun [Cur] => add_right_comm i j (board.shift p), sillAt_add]
      using gated_shift (per j) (d.at_dst a)
  · intro q a h m
    evt [d.flat a (un_here h) (by simpa only [e])] with b
    apply around
    filter_upwards [b] with x hx
    rw [shift_time, hx]; rfl
  · intro q a h m
    have b (d : Duct) (q : X 4) (t : ℝ) :
        fderiv ℝ (jac (d.shift t).back) ((d.shift t).emb q) =
        fderiv ℝ (jac d.back) (d.emb (q-bump t)) := by
      rw [show jac (d.shift t).back = fun x => jac d.back (x - bump t) by
        funext x; simpa using shift_jac_back d t (x-bump t)]
      simp [fderiv_comp_sub, shift]
    simp only [b]
    exact d.flat_second a (un_here h) (by simpa only [e])

/-! ### Route tracking -/

lemma destination (w : Ev (board.IsWire p)) : Ev (board.HasPort (board.dst p)) := by
  obtain ⟨_, a⟩ := Record.kit.atlas
  evt [a, w]; exact .inl (a.board.target _ w)

lemma echo (h : Ev (board.HasPort p)) (i j : ℋ ℤ) :
    Ev ((Cast.stem p i).Echo j) := by
  obtain ⟨_, e⟩ := Record.kit.atlas
  evt [e, h]; exact e.echo (c := Cast.stem p i) h _

variable {t : ℋ ℝ} {z : ℋ Pose}

lemma stem (j : ℋ ℤ) (h : Ev (board.HasPort p)) (d : follows p i t z) :
    follows p (i+j) (t + mark j) z := by
  have e : Ev ((Cast.stem p (i+j)).pose (t + mark j) = (Cast.stem p i).pose t) :=
    (echo h i j).mono fun g => g.pose _
  unfold follows; evrw [e]; exact d

lemma leg {l : ℋ Leg} (j : ℋ ℤ) (o : Ev (l.Ok stationI)) (d : followsLeg l t z) :
    followsLeg (l.shift (mark j)) (t+mark j) z := by
  obtain ⟨u, θ, h, b, d⟩ := d
  refine ⟨u+mark j, θ, by simpa only [Leg.shift_stage], by simpa, ?_⟩
  have e : Ev ((l.shift (mark j)).pose stationI (u+mark j) = l.pose stationI u) := by
    evt [Record.prep.metric.regular, o, Record.prep.periodic j] with r o p
    obtain ⟨_, r⟩ := r
    exact o.live.shift_pose r p _
  evrw [e]; exact d

lemma road (j : ℋ ℤ) (h : Ev (board.HasPort p)) (r : Road p i t z) :
    Road p (i+j) (t+mark j) z where
  launch d := stem j h (r.launch (by simpa [← add_assoc] using d))
  free d := stem j h (r.free d)
  wire {k} w := by
    simp only [wire_add]
    intro d m
    change Ev (k < (wireAt p i).n) at d
    obtain ⟨_, a⟩ := Record.kit.atlas
    refine leg j ?_ (r.wire w d (by simpa [Wire.shift, Leg.shift] using m))
    evt [w, d, a]
    exact (a.lens (l := ⟨p, k, i⟩) ⟨w, d⟩).leg.toOk
  tail w := by
    simp only [fun [Cur] => add_right_comm i j (board.shift p)]
    exact fun d => stem j (destination w)
      (r.tail w (by simpa [← add_assoc] using d))

lemma stop_echo (h : Ev (board.HasPort p)) (i j : ℋ ℤ) :
    Ev ((Cast.stem p (i+j)).stop 50 = (Cast.stem p i).stop 50 + mark j) :=
  (echo h i j).mono fun g => g.stop ⟨by norm_num, by norm_num⟩

lemma countryside (x : ℋ (X 4)) (j : ℋ ℤ)
    (r : rural (x + bump (mark j))) : rural x := by
  obtain ⟨_, b⟩ := Record.kit.atlas
  intro l o
  have m : Ev (l.Echo j) := (b.and o).mono fun e => e.1.lens_echo e.2 _
  have h := r (l.shift j) (m.mono fun g => g.ok)
  evrw [m.mono fun g => g.pt] at h
  simpa using h

lemma road_x {x : ℋ (X 4)} (hp : Ev (board.HasPort p)) (d : Built p i)
    (m : Inside ((duct p i).shift (mark j)) x) :
    Road p (i+j) (x 0) (((duct p i).shift (mark j)).pose x) := by
  have h := m.shift (-mark j)
  simp only [bump_neg, shift_shift, add_neg_cancel, shift_zero, ← sub_eq_add_neg] at h
  have e := road j hp (d.road h)
  simp only [Pi.sub_apply, X.cons_zero, sub_add_cancel] at e
  have k : Ev (((duct p i).shift (mark j)).pose x = (duct p i).pose (x-bump (mark j))) := by
    evt []; simpa using shift_pose (duct p i) (mark j) (x-bump (mark j))
  evrw [k]; exact e

lemma keep (j : ℋ ℤ) (hp : Ev (board.HasPort p)) (d : Built p i) :
    Built p (i+j) := by
  refine ⟨D_shift d.toDuctGood, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [duct_add_mark]
  · evt [d.start] with e; simp [shift, e, add_assoc]
  · intro w
    evt [d.stop_free w, stop_echo hp i j] with e f; simp [shift, e, f]
  · intro w
    evt [d.stop_wire w, stop_echo (destination w) (i+board.shift p) j] with e f
    simp [shift, e, f, add_right_comm i j (board.shift p)]
  · exact road_x hp d
  · intro q h b
    simpa using sound_shift (per j) (d.birth_slow (un_here h)
      (by simpa [shift, sub_add_eq_sub_sub_swap] using b))
  · intro q h a b
    simpa using sound_shift (per j) (d.slow (un_here h) a (countryside _ j b))
  · intro q h a b
    simpa using sound_shift (per j) (d.thick_slow (un_here h) a (countryside _ j b))

lemma fetch (h : Ev (board.HasOut p)) (i : ℋ ℤ) : Built p i := by
  simpa using keep i (h.mono Or.inr) (Record.zero p h)

end Archive

/-- Duct construction at all epochs, with tracking. -/
public theorem built_all : Usually (∀ p : ℋ Port, Ev (board.HasOut p) → ∀ i : ℋ ℤ, Built p i) :=
  Archive.Record.usually.mono (fun _ _ h => Archive.fetch h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
