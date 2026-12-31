module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatSpec
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Jig -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction

-- internal

/-!
# The placement of seats

Using the placement and generic seed in Rigging, exclude accidental
encounters. We track agreement (`Blot`)
up to power-small multiples of any h (both h=1 and h from a tangent
pair). Agreement along a short ray away from its launch time determines
its launch direction given its launching position, by sky inversion.
Thus ruling out accidents comes down to showing we had a free knob:
that would give a nontrivial tangent variation if there were such an
encounter, but can't because agreement forces knob agreement too.
We also deal directly with the rigid pairs (e.g., two printing rays).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open Filter Topology

-- begin internal

section
namespace Jig
open scoped Dominance
open Set Kit Kit.Mount
open scoped Accelerate

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Agreement up to power-small multiples of h. -/
def Blot (h : ℋ ℝ) (x y : ℋ E) := ¬ K.Lo 0 (dist x y / h)

namespace Blot
variable {x y z : ℋ E} {u v : ℋ F} {h : ℋ ℝ}

lemma one : Blot 1 x y ↔ ¬ K.Lo 0 (x-y) := by
  unfold Blot
  simp only [dist_eq_norm, div_one]
  constructor <;> intro e <;> dominance

lemma vanish (b : Blot h x y) (hp : Ev (0 < h)) (hh : K.Bd 0 h) :
    Cv (dist x y) 0 := by
  unfold Blot at b
  rw [cv_zero_iff]
  dominance

lemma symm (b : Blot h x y) : Blot h y x := by simpa [Blot, dist_comm] using b

lemma trans (a : Blot h x y) (b : Blot h y z) : Blot h x z := by
  have e : Ev (dist x z ≤ dist x y + dist y z) := by evt []; exact dist_triangle _ _ _
  unfold Blot at *
  simp only [dist_eq_norm] at *
  dominance

lemma mono' {s : ℋ ℝ} (b : Blot h x y) (p : Ev (0 ≤ s)) (l : K.Lo 0 s) (C : ℝ)
    (e : Ev (s * dist u v ≤ C * dist x y)) :
    Blot h u v := by
  unfold Blot at *
  simp only [dist_eq_norm] at *
  dominance

lemma mono (b : Blot h x y) (C : ℝ) (e : Ev (dist u v ≤ C * dist x y)) :
    Blot h u v := by
  unfold Blot at *
  simp only [dist_eq_norm] at *
  dominance

lemma of_eq (e : Ev (x = y)) : Blot h x y := by
  unfold Blot
  have g : Ev (dist x y = 0) := e.mono fun f => dist_eq_zero.mpr f
  dominance only [g]

lemma congr (b : Blot h x y) {u v : ℋ E} (e : Ev (x = u ∧ y = v)) : Blot h u v :=
  (of_eq (e.mono fun e => e.1.symm)).trans (b.trans (of_eq (e.mono And.right)))

lemma prepend (b : Blot h x y) (u : ℋ F) : Blot h (u, x) (u, y) :=
  b.mono 1 (by evt []; simp [Prod.dist_eq])

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F]
    (b : Blot h x y) (hp : Ev (0 < h)) (hh : K.Bd 0 h)
    {a} (cv : Cv x a) {f : E → F} (hf : CAt ⊤ f a) :
    Blot h (f x) (f y) := by
  obtain ⟨C, t, ht, L⟩ := (hf.of_le (by simp)).exists_lipschitzOnWith
  have cy : Cv y a := cv.congr_dist (b.vanish hp hh)
  exact b.mono C (((cv.ev ht).and (cy.ev ht)).mono fun e => L.dist_le_mul _ e.1 _ e.2)

end Blot
end

variable [Epoch] [Supply]

variable {p q : ℋ Port} {a b : ℋ Addr}

local notation "stem " p:max => (Sum.inl p)
local notation "probe " a:max => (Sum.inr a)
local notation "ray " z:max r:max => (Jig.launch z r)
local notation "ang " z:max r:max => (Prod.snd (Jig.launch z r))

lemma Ported.ok (h : Ported p) : Ev (optic.label p).Ok :=
  (h.and labels_ok).mono fun ⟨hp, ok⟩ => ok p hp

lemma recovery (hp : Ported p) {M : ℋ Label} (hm : Ev M.Ok)
    (b : Blot 1 (ang choice (stem p)) (dir (seat p.gate) M)) :
    Blot 1 (optic.label p).dir M.dir := by
  obtain ⟨c, hc, h⟩ := hp.gate.coframe
  obtain ⟨L, hL, hl⟩ := hp.label
  apply (((b.prepend (seat p.gate).A).prepend (stationI (seat p.gate).x)).map
    (by evt []; exact zero_lt_one) (by dominance only)
    (hp.gate.metric.prodMk_nhds (hc.prodMk_nhds (dir_limit h hl hc hL))) (read_reg h hl)).congr
  obtain ⟨_, _, hs⟩ := hp.gate.setup
  evt [hs, hp.ok, hm] with hs hp hm
  exact ⟨get_dir hs.coframe hp, get_dir hs.coframe hm⟩

lemma angle (hp : Ported p) (hq : Ported q) (ne : Ev (p ≠ q)) (e : Ev (p.gate = q.gate)) :
    ¬ Blot 1 (ang choice (stem p)) (ang choice (stem q)) := by
  intro b
  have g := recovery hp hq.ok (b.congr (e.mono fun e => ⟨rfl, by rw [e]; rfl⟩))
  have n : Blot 1 (optic.labels p.gate p.label).dir (optic.labels p.gate q.label).dir :=
    g.congr (e.mono fun e => ⟨rfl, by rw [e]; rfl⟩)
  apply Blot.one.mp n
  refine (clear_board _ hp.gate).sep p.label q.label ?_
  evt [hp, hq, ne, e]
  refine ⟨at_gate hp, by rw [e]; exact at_gate hq, fun f => ne (Port.ext e f)⟩

lemma probe_angle (hp : Ported p) (ha : Detect a) (e : Ev (p.gate = a)) :
    ¬ Blot 1 (ang choice (stem p)) (ang choice (probe a)) := by
  intro b
  have g := recovery hp (M := ghost) (by evt []; exact ghost_ok)
    (b.congr (e.mono fun e => ⟨rfl, by rw [e]; rfl⟩))
  obtain ⟨ε, pos, c⟩ := Supply.clear
  have lo : Ev (ε ≤ dist (optic.label p).dir ghost.dir) := by
    evt [hp, ha, e, c]
    exact c p hp (by rw [e]; exact ha.2)
  unfold Blot at g
  apply g
  simp only [dist_eq_norm] at *
  dominance only [lo, pos]

/-! ## Short rays -/

variable {r s : ℋ Tip} {h t u : ℋ ℝ} {z w : ℋ Seed}

abbrev Brief (t : ℋ ℝ) := Ev (|t-gateTime| ≤ design.τ / 2)
abbrev Ball (z : ℋ Seed) := Ev (‖z‖ ≤ 1)

omit [Supply] in
lemma Brief.bdd (ht : Brief t) : K.Bd 0 t := by
  unfold Brief at ht
  dominance only [ht]

lemma chosen : Ball choice := draw.1

lemma Gate.adjust (ha : Gate a) : ∃ C : ℝ, 0 < C ∧ Ev (Adjusted C a (racks a)) :=
  let ⟨C, hc, h⟩ := fits
  ⟨C, hc, (ha.and h).mono fun ⟨ha, h⟩ => h _ ha⟩

lemma Gate.installed (ha : Gate a) (hz : Ball z) : ∃ C : ℝ, 0 < C ∧ Ev (Setup C a z) :=
  let ⟨C, hc, h⟩ := ha.adjust
  ⟨C, hc, (hz.and h).mono fun ⟨hz, h⟩ => h.works (play_ball hz _)⟩

structure Live (r : ℋ Tip) : Prop where
  base : Gate (gate r)
  in_tips : Ev (r ∈ tips)
  ok : Ev (tag r).Ok

lemma Ported.live (hp : Ported p) : Live (stem p) :=
  ⟨hp.gate, hp.mono fun hp => by simpa [tips, Board.mem_ports], hp.ok⟩

omit [Supply] in
lemma Gate.live (ha : Gate a) : Live (probe a) :=
  ⟨ha, ha.mono fun ha => by simpa [tips], by evt []; exact ghost_ok⟩

lemma sky
    {x y : ℋ (Ray.Phase 3)}
    (hf : Ev (Ray.freq x = 1 ∧ Ray.freq y = 1))
    (hg : Ev (x.1 = y.1 ∧ len x.1 ≤ 0.4 ∧ |t-u| ≤ design.τ))
    (b : Blot h (Ray.flow stationI 0 u t x).1 (Ray.flow stationI 0 u t y).1)
    (l : K.Lo 0 (t-u)) :
    Blot h x.2 y.2 := by
  refine b.mono' (s := |t-u|) (by evt []; exact abs_nonneg _) (by dominance only [l]) design.B ?_
  evt [hf, hg, Supply.roomEv] with hf hg g
  have k := g.wide.short.sky u t hg.2.2 x.1 x.2 y.2 hg.2.1 hf.1 hf.2
  have e : (x.1, y.2) = y := by rw [hg.1]
  rwa [e] at k

namespace Live
variable (hr : Live r)
include hr

lemma freq (hz : Ball z) : Ev (Ray.freq (ray z r) = 1) :=
  let ⟨_, _, h⟩ := hr.base.installed hz
  (h.and hr.ok).mono fun g => (g.1.ray g.2).1

lemma start (hz : Ball z) :
    Ev (X.cons gateTime (pos z r gateTime) = (install z (gate r)).x) := by
  obtain ⟨_, _, h⟩ := hr.base.installed hz
  evt [h, hr.ok] with h o
  rw [pos, Ray.flow_self]
  exact (h.ray o).2

lemma spread (hs : Live s) (hz : Ball z) (hw : Ball w)
    (e : Ev ((install z (gate r)).x = (install w (gate s)).x))
    (ht : Brief t) (lt : K.Lo 0 (t-gateTime))
    (b : Blot h (pos z r t) (pos w s t)) :
    Blot h (ang z r) (ang w s) := by
  refine sky ((hr.freq hz).and (hs.freq hw)) ?_ b lt
  obtain ⟨_, _, g⟩ := hr.base.installed hz
  evt [e, g, ht, shrink radius_pos] with e g ht c
  exact ⟨congrArg X.tail e, (radius (g.near.trans c)).le, ht.trans (half_le_self time_pos.le)⟩

lemma speed (hz : Ball z) (b : Blot h t u) :
    Blot h (pos z r t) (pos z r u) := by
  obtain ⟨C, reg⟩ := regular
  obtain ⟨B, _, speed⟩ := Ray.flow_bounds 3 C
  apply b.mono B
  evt [reg, hr.freq hz] with reg f
  have flows (v) := reg.flows gateTime v (unit_ne (p := (ray z r).2) f)
  have g := (speed _ _ _ _ ((flows u).change (flows t)) (fun _ _ => (reg _).2)).2
  rw [(flows u).flow_change (flows t), Ray.logDist, Prod.dist_eq] at g
  exact (le_max_left _ _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans g)

abbrev Meet (r s : ℋ Tip) (t : ℋ ℝ) := Blot 1 (pos choice r t) (pos choice s t)
abbrev Touch (a b : ℋ Addr) := Blot 1 (seat a).x (seat b).x

lemma vertex_iff (hs : Live s) (hz : Ball z) (hw : Ball w) :
    Blot h (pos z r gateTime) (pos w s gateTime) ↔
    Blot h (install z (gate r)).x (install w (gate s)).x := by
  have e : Ev (dist (pos z r gateTime) (pos w s gateTime) =
      dist (install z (gate r)).x (install w (gate s)).x) := by
    evt [hr.start hz, hs.start hw] with a b
    rw [← a, ← b, cons_dist]
  unfold Blot
  simp only [dist_eq_norm] at *
  constructor <;> intro g <;> dominance only [g, e]

lemma vertex (hs : Live s) : Meet r s gateTime ↔ Touch (gate r) (gate s) :=
  hr.vertex_iff hs chosen chosen

lemma away (hs : Live s) (ne : ¬ Touch (gate r) (gate s)) (b : Meet r s t) :
    K.Lo 0 (t-gateTime) := by
  by_contra g
  have b' := Blot.one.mpr g
  exact ne ((hr.vertex hs).mp ((hr.speed chosen b'.symm).trans (Blot.trans b (hs.speed chosen b'))))

lemma joint (hs : Live s) (e : Ev (gate r = gate s))
    (ne : ¬ Blot 1 (ang choice r) (ang choice s))
    (ht : Brief t) (b : Meet r s t) :
    ¬ K.Lo 0 (t-gateTime) :=
  fun lt => ne (hr.spread hs chosen chosen (e.mono fun e => by rw [e]) ht lt b)

end Live
open Live

/-! ## Rays running to print vertices -/

abbrev Prints (p : ℋ Port) (i : Bool) := Ev (board.Prints p i)

omit [Supply] in
lemma prints (hp : Ev (board.Printing p)) : ∃ i, Prints p i := by
  have e : Prints p true ∨ Prints p false := Ev.or_iff.mp (by
    evt [hp]
    rcases hp with ⟨_|_, h⟩
    · exact .inr h
    · exact .inl h)
  exact e.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

lemma print_range (i : Bool) :
    K.Lo 0 (gateTime - printTime i) ∧
    Ev (len (X.tail (printAxis i)) ≤ 0.4 ∧ |printTime i-gateTime| ≤ design.τ/2) := by
  obtain ⟨A, p, h⟩ := Supply.ink
  constructor
  · have e : Ev (A⁻¹ ≤ |gateTime - printTime i|) := by
      evt [h]
      rw [abs_sub_comm]
      exact (h.short i).1.trans (le_abs_self _)
    dominance only [p, e]
  evt [Supply.goodEv, print_short] with g sh
  refine ⟨?_, sh i⟩
  change printAxis i ∈ Cyl.tube 0.4
  apply (g.solves.charts.phi_tube (by norm_num)).mpr
  change Cyl.rad (X.cons (printTime i) Cyl.focus) ≤ _
  by_contra! bad
  have f := Aug.Play.Charts.far ((by norm_num : (0.33:ℝ) ≤ 0.4).trans bad.le)
  norm_num [X.tail_cons] at f

namespace Prints
variable {i : Bool} (hp : Prints p i)
include hp

omit [Supply] in
lemma port : Ported p := hp.mono fun h => .inr h.1

lemma ok : Ev (InkOK (inkOrder p)) :=
  (hp.and InkOrders.specs.range).mono fun ⟨hp, g⟩ => (g _ hp.printing).1

lemma route : Ev (ray choice (stem p) = Ray.dir (shot p i)) :=
  let ⟨_, _, h⟩ := hp.port.gate.setup
  (hp.and h).mono fun ⟨hp, h⟩ => congrArg Ray.dir (h.printShot hp rfl).1

def landed [Cur] (p : Port) (i : Bool) :=
  Ray.dir (X.tail (printAxis i), inkOrder p)

lemma arrive (t : ℋ ℝ) :
    Ev (Ray.freq (landed p i) = 1 ∧
      pos choice (stem p) t = (Ray.flow stationI 0 (printTime i) t (landed p i)).1) := by
  obtain ⟨_, reg⟩ := regular
  obtain ⟨A, hA, h⟩ := formats
  evt [hp, hp.route, reg, h] with hp e reg h
  have g := h p i hp
  have ne : (shot p i).2 ≠ 0 := Ray.freq_pos.mp
    ((mul_pos (inv_pos.mpr hA) inkMin_pos).trans_le g.freq.1)
  have f := reg.flows gateTime (printTime i) ne
  have m := reg.flows gateTime t ne
  have eq : landed p i = Ray.dflow stationI gateTime (printTime i) (shot p i) := by
    rw [Ray.dflow, g.hit]; rfl
  rw [eq, pos, e, m.flow_dir]
  have e := congrArg Prod.fst (f.dflow_change m).symm
  exact ⟨f.freq_dflow, e⟩

end Prints

lemma mixed (hp : Prints p false) (hq : Prints q true) (ht : Brief t) :
    ¬ Meet (stem p) (stem q) t := by
  intro b
  apply Blot.one.mp _ (Supply.apart _ _ _ hp.ok hq.ok ht)
  apply Blot.congr b
  evt [hp.route, hq.route] with ep eq
  rw [pos, pos, ep, eq]
  exact ⟨rfl, rfl⟩

lemma shared {i} (hp : Prints p i) (hq : Prints q i) (ne : Ev (p ≠ q))
    (ht : Brief t) (b : Meet (stem p) (stem q) t) :
    ¬ K.Lo 0 (t - printTime i) := by
  intro l
  have s := (hp.arrive t).and (hq.arrive t)
  have angsep := InkOrders.specs.sep i p q (hp.and (hq.and ne))
  have g : Blot 1 (Prints.landed p i).2 (Prints.landed q i).2 := by
    refine sky (s.mono fun g => ⟨g.1.1, g.2.1⟩) ?_
      (Blot.congr b (s.mono fun g => ⟨g.1.2, g.2.2⟩)) l
    evt [(print_range i).2, ht] with d ht
    refine ⟨rfl, d.1, (abs_sub_le _ gateTime _).trans ?_⟩
    rw [abs_sub_comm gateTime]
    exact (add_le_add ht d.2).trans_eq (add_halves _)
  exact Blot.one.mp g angsep

lemma printed (hp : Ev (board.Printing p)) (hq : Ev (board.Printing q))
    (ne : Ev (p ≠ q)) (ht : Brief t) (b : Meet (stem p) (stem q) t) :
    ∃ i, Ev (board.Prints p i ∧ board.Prints q i) ∧ ¬ K.Lo 0 (t - printTime i) := by
  obtain ⟨i, ip⟩ := prints hp
  obtain ⟨j, iq⟩ := prints hq
  obtain rfl : i = j := by
    cases i <;> cases j <;> try rfl
    · exact (mixed ip iq ht b).elim
    · exact (mixed iq ip ht (Blot.symm b)).elim
  exact ⟨i, ip.and iq, shared ip iq ne ht b⟩

lemma print_centers (ha : Ev (Beam a)) (hb : Ev (Beam b)) (ne : Ev (a ≠ b)) :
    ¬ Touch a b := by
  intro g
  obtain ⟨p, hp⟩ := Ev.exists_iff.mp ha
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp hb
  have pn : Ported p := hp.mono fun h => .inr h.2.out
  have qn : Ported q := hq.mono fun h => .inr h.2.out
  have n : Ev (p ≠ q) := by
    evt [hp, hq, ne]
    exact fun e => ne (by rw [← hp.1, ← hq.1, e])
  have m := (pn.live.vertex qn.live).mpr (Blot.congr g (by
    evt [hp, hq]
    rw [← hp.1, ← hq.1]; exact ⟨rfl, rfl⟩))
  obtain ⟨i, _, no⟩ := printed (hp.mono And.right) (hq.mono And.right) n
    (by evt []; simpa using (half_pos time_pos).le) m
  exact no (print_range i).1

/-! ## A two-knob tangent

The test has one-dimensional nuisance (time). Use a free two-dimensional
control block, fixing time to first order and freezing all other controls.
-/

def push [Cur] (a : Addr) (k : Fin 3) (j : Fin 2) : Seed :=
  fun d => if d = (row a, k, j) then 1 else 0

section
omit [Supply]

lemma push_bd (a : ℋ Addr) (k) : K.Bd 0 (push a k) := by
  have e : Ev (‖push a k‖ ≤ 1) := by
    evt []
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun d => ?_
    rw [push]; split <;> simp
  dominance only [e]

lemma sparse (a : ℋ Addr) (k) : Scale.SeedSparse (push a k) := by
  refine ⟨2, ?_⟩
  evt []
  refine ⟨Finset.univ.image (fun j => (row a, k, j)), Finset.card_image_le.trans (by simp), fun d h j => ?_⟩
  rw [push, ite_eq_right]
  exact fun e => h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩)

lemma slide [Cur] (a k z) (h : ℝ) (v : X 2) :
    ‖v‖ ≤ |dist (play z a k) (play choice a k) / h| +
      ‖h⁻¹ • (z-choice) - ∑ j, v j • push a k j‖ := by
  let x := h⁻¹ • (play z a k - play choice a k)
  have b : ‖v‖ ≤ ‖x‖ + ‖x-v‖ := by simpa using norm_sub_le x (x-v)
  refine b.trans (add_le_add ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_))
  · simp [x, norm_smul, dist_eq_norm, div_eq_mul_inv, mul_comm]
  refine le_trans ?_ (norm_le_pi_norm _ (row a, k, i))
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, push,
    Prod.mk.injEq, true_and, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact le_rfl

end

structure Move (a : ℋ Addr) (k : Fin 3) (h : ℋ ℝ) (z : ℋ Seed) : Prop where
  pos : Ev (0 < h)
  small : ¬ K.Lo 0 h
  ball : Ball z
  shift : ¬ Blot h (play choice a k) (play z a k)
  freeze : Ev (∀ j, j ≠ k → play z a j = play choice a j)

/-- At an encounter between rays of distinct gates, replay tangentially
in any chosen control block at the first gate. The other gate's placement
is frozen, so the moved position at the same ray time agrees with the
old one to first order (speed bound absorbs tiny nuisance change). -/
lemma second (hr : Live r) (hs : Live s)
    (ne : Ev (gate r ≠ gate s)) (ht : Brief t) (bad : Meet r s t) (k) :
    ∃ (h : ℋ ℝ) (z : ℋ Seed), Move (gate r) k h z ∧ Blot h (pos choice r t) (pos z r t) := by
  have mem : Ev ((r, s) ∈ tests) :=
    (hr.in_tips.and hs.in_tips).mono fun h => Finset.mem_product.mpr h
  unfold Meet Blot at bad
  simp only [div_one] at bad
  obtain ⟨h, v, z, u, m⟩ := draw.2 mem ht.bdd bad (push (gate r) k) 0 (push_bd _ _)
    (by dominance only) (sparse ..)
  refine ⟨h, z, ⟨m.pos, m.small, m.ball, ?_, ?_⟩, ?_⟩
  · intro b
    have e : Ev (1 ≤ |dist (play z (gate r) k) (play choice (gate r) k) / h| +
        ‖h⁻¹ • (z-choice) - ∑ j, v j • push (gate r) k j‖) :=
      m.unit.mono fun u => u ▸ slide _ _ _ _ _
    apply m.seed
    have d := b.symm
    unfold Blot at d
    dominance! only [d, e]
  · evt [m.freeze] with eq
    intro j ne
    funext i
    exact eq (row (gate r), j, i) (fun l => by simp [push, ne])
  have time : Blot h u t := by
    have e : ¬ K.Lo 0 (h⁻¹ * (u-t)) := by simpa using m.param
    unfold Blot
    simp only [Real.dist_eq]
    dominance only [e]
  have first : Blot h (pos choice r t) (pos choice s t) := m.error
  have second : Blot h (pos z r u) (pos z s u) := m.error'
  have other : Blot h (pos z s u) (pos choice s u) := .of_eq (by
    evt [m.freeze, hr.base, hs.base, ne] with eq ha hb ne
    have n : row (gate s) ≠ row (gate r) := by simp [row, ha, hb, ne.symm]
    have same : play z (gate s) = play choice (gate s) := by
      funext j i
      exact eq (row (gate s), j, i) (fun l => by simp [push, n])
    unfold pos Jig.launch install; rw [same])
  exact first.trans ((hr.speed m.ball time.symm).trans
    (second.trans (other.trans (hs.speed chosen time)))).symm

lemma free_center (ha : Gate a) (np : Ev (¬ Beam a))
    (hb : Gate b) (ne : Ev (a ≠ b)) :
    ¬ Touch a b := by
  intro g
  obtain ⟨h, z, m, g⟩ := second ha.live hb.live ne
    (by evt []; simpa using (half_pos time_pos).le) ((ha.live.vertex hb.live).mpr g) 0
  have start : Blot h (seat a).x (install z a).x :=
    (ha.live.vertex_iff ha.live chosen m.ball).mp g
  apply m.shift
  refine start.mono' (s := cluster^4)
    (by evt []; positivity) (by dominance only [cluster_mag]) 1 ?_
  obtain ⟨_, _, ha⟩ := ha.adjust
  evt [ha, np]
  rw [one_mul]
  exact ha.translation np _ _

lemma centers (ha : Gate a) (hb : Gate b) (ne : Ev (a ≠ b)) :
    ¬ Touch a b := by
  by_cases p : Ev (Beam a)
  · by_cases q : Ev (Beam b)
    · exact print_centers p q ne
    exact fun g => free_center hb (Ev.not_iff.mpr q) ha (ne.mono Ne.symm) (Blot.symm g)
  exact free_center ha (Ev.not_iff.mpr p) hb ne

lemma still (hr : Live r) (hs : Live s)
    (ne : Ev (gate r ≠ gate s)) (ht : Brief t) (b : Meet r s t)
    {k} (nk : 0 ≠ k) :
    ∃ (h : ℋ ℝ) (z : ℋ Seed), Move (gate r) k h z ∧ Blot h (ang choice r) (ang z r) := by
  have l := hr.away hs (centers hr.base hs.base ne) b
  obtain ⟨h, z, m, g⟩ := second hr hs ne ht b k
  exact ⟨h, z, m, hr.spread hr chosen m.ball
    (m.freeze.mono fun g => congrArg (racks _).center (g 0 nk).symm)
    ht l g⟩

lemma can_aim (ha : Detect a) (hs : Live s)
    (ne : Ev (a ≠ gate s)) (ht : Brief t) :
    ¬ Meet (probe a) s t := by
  intro b
  obtain ⟨h, z, m, g⟩ := still ha.gate.live hs ne ht b (k := 1) (by decide)
  change Move a _ _ _ at m
  apply m.shift
  refine g.mono' (s := cluster^4) (by evt []; positivity)
    (by dominance only [cluster_mag]) 2 ?_
  obtain ⟨_, _, aj⟩ := ha.gate.adjust
  evt [aj, ha, chosen, m.ball] with aj ha hc hz
  have x := play_ball hc a
  have y := play_ball hz a
  have f := Setup.ghost_dir (aj.works x) ha.2
  have k := Setup.ghost_dir (aj.works y) ha.2
  change ray choice (probe a) = _ at f
  change ray z (probe a) = _ at k
  rw [f, k]
  exact aj.angle ha.2 _ _ x y

omit [Epoch] [Supply] in
lemma slot_gap {M L : ℋ Label} {m l : Label} (hm : Cv M m) (hl : Cv L l)
    {δ : ℝ} (d : 0 < δ) (e : Ev (δ ≤ dist L.dir M.dir)) : l.dir ≠ m.dir := by
  have b : Cv (dist L.dir M.dir) (dist l.dir m.dir) := by
    refine (hl.post ?_).dist (hm.post ?_)
    all_goals unfold Label.dir; fun_prop
  exact dist_pos.mp (d.trans_le (b.mem_closed isClosed_Ici e))

lemma can_slip (hp : Ev (board.Regular p)) (hs : Live s)
    (ne : Ev (p.gate ≠ gate s)) (ht : Brief t) :
    ¬ Meet (stem p) s t := by
  intro b
  have q : Ported p := hp.mono And.left
  obtain ⟨h, z, m, g⟩ := still q.live hs ne ht b (k := 2) (by decide)
  let a : ℋ Addr := p.gate
  change Move a _ _ _ at m
  obtain ⟨F, L, _, v, hF, hL, hl, R, hc⟩ := q.gate.limits
  obtain ⟨M, hM, hm⟩ := q.label
  obtain ⟨C, hC, X⟩ := q.gate.setup
  have pos := inv_pos.mpr hC
  have l := slot_gap hM hL pos ((X.and hp).mono fun ⟨x, p⟩ => (x.regular p rfl).1)
  have d := dir_limit (chair_coframe R hl _ _) hm hc hM
  have view := ((g.prepend ((racks a).F (play choice a)).inv).prepend
    (stationI (seat a).x)).map m.pos (by dominance only [m.small])
    (q.gate.metric.prodMk_nhds ((hF.post (Mat.continuousAt_inv R.det_pos.ne')).prodMk_nhds d))
    (look_reg R hl hm l site v)
  apply m.shift
  refine view.mono' (s := cluster) (by evt []; exact cluster_pos.le) cluster_mag.2 1 ?_
  evt [X, q.ok, hp, m.freeze] with x ok hp fr
  let r := racks a
  let u := play choice a
  let w := play z a
  let readSlip := look (stationI (r.x u)) (r.F u).inv
  have gap := dist_pos.mp (pos.trans_le (x.regular hp rfl).1)
  have slip (s) : readSlip (dir (chair (r.x u) r.horn (r.F u) s) (optic.label p)) =
      side (off r.horn (optic.label p)) - s :=
    slip_read x.ready x.horn.1 ok gap _ _
  have hw : r.x w = r.x u := congrArg r.center (fr 0 (by decide))
  have hf : r.F w = r.F u := congrArg₂ r.mount (fr 0 (by decide)) (fr 1 (by decide))
  change _ ≤ 1 * dist (readSlip (dir (r.ch u) (optic.label p)))
    (readSlip (dir (r.ch w) (optic.label p)))
  rw [one_mul, Rack.ch, Rack.ch, hw, hf, slip, slip, dist_sub_left,
    Rack.s, Rack.s, dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub,
    norm_smul_of_nonneg cluster_pos.le]

lemma routed (hp : Ported p) (hs : Live s) (ne : Ev (p.gate ≠ gate s))
    (ht : Brief t) (b : Meet (stem p) s t) :
    Ev (board.Printing p) := by
  by_contra np
  exact can_slip (hp.and (Ev.not_iff.mpr np)) hs ne ht b

/-! ## Consolidation -/

lemma seated : Seated where
  span := by rw [maxSpan, ite_eq_left time_pos]
  specs := specs
  center_cv := Gate.center
  coframe_cv := fun ha =>
    let ⟨c, h⟩ := Gate.coframe ha
    ⟨c.A, h⟩
  frame_cv := frame_cv
  gate_gap := fun ha hb ne => by
    by_contra n
    exact centers ha hb ne (Blot.one.mpr n)
  angle := fun hp hq ne e => by
    by_contra n
    exact angle hp hq ne e (Blot.one.mpr n)
  probe_angle := fun hp d => by
    by_contra n
    exact probe_angle hp ((Ported.gate hp).and d) (by evt []; rfl) (Blot.one.mpr n)
  stem_meet := by
    intro p q t (hp : Ported p) (hq : Ported q) ne ht g
    have b : Meet (stem p) (stem q) t := Blot.one.mpr g
    by_cases e : Ev (p.gate = q.gate)
    · exact .inl ⟨e, hp.live.joint hq.live e (angle hp hq ne e) ht b⟩
    have n := Ev.not_iff.mpr e
    exact .inr (printed (routed hp hq.live n ht b)
      (routed hq hp.live (n.mono Ne.symm) ht (Blot.symm b)) ne ht b)
  probe_meet := by
    intro p a t (hp : Ported p) (ha : Detect a) ht g
    have b : Meet (stem p) (probe a) t := Blot.one.mpr g
    by_cases e : Ev (p.gate = a)
    · exact ⟨e, hp.live.joint ha.gate.live e (probe_angle hp ha e) ht b⟩
    exact (can_aim ha hp.live ((Ev.not_iff.mpr e).mono Ne.symm) ht (Blot.symm b)).elim

end Jig
end

-- end internal

public theorem seated : Usually Seated := /-impl-/
  Jig.supply.mono fun _ => Jig.seated

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
