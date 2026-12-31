module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Near-test, ordinary cell; conclusion of ray geometry

Away and primary near-tests in Band and Flat. Here we finish the
echo ray geometry contract by the near-test at an ordinary site,
which has only one chamber yet a more complicated range of
energy scales and heading dependence.

* The ray of highest energy in a tested product gives a model cone
  condition at two signed impacts. Sort all factors between these
  two sides.
* The impact approximate match is to the tolerance enlarged by the
  cell radius; this is exactly enough to identify a heading. Hence
  unlimited addition on one side, using its model heading.
* The null test forces one of the sides so weak after summation
  that it passes the test for the other side also, allowing us to
  combine both sums.

See ADS qecho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Wave Close

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {x : KESU} {i : Site} {ξ η : Cov}
variable {w v : Word} {σ : Dir} {φ ψ : K}

/-- The ordinary ray of this word, when active. -/
def note (i : Site) (w : Word) : Ray := tag i ⟨w, false⟩

lemma note_eq {l : Canopy.Key} (hi : i ≠ 0) (g : Live P (tag i l)) :
    note i l.w = tag i l := by
  rcases l with ⟨w, _|_⟩
  · rfl
  · exact (hi (g.active.extension rfl).2).elim

/-- Ordinary site, with one through-ray chosen as reference. -/
structure Studio (P : Plan) (x : KESU) (i : Site) where
  c : Close P x i
  ne : i ≠ 0
  word : Word
  angle : K
  ray : Cov
  star : Through P x (note i word) ray
  aim : Aim P x (note i word) ray angle

namespace Studio
open scoped KArith
variable (d : Studio P x i)

def T : K := (P.c i).time d.word
def θ : K := P.g.q i + P.g.u i * d.T
def power : ℝ := E P (note i d.word)

/-! ### Notes -/

def F (_ : Studio P x i) (w : Word) (φ : K) : K := (P.c i).F w φ
def G (_ : Studio P x i) (w : Word) (φ : K) : K := (P.c i).G w φ
def ratio (w : Word) (φ : K) : K := d.G w φ / d.F w φ

abbrev In (w : Word) : Prop := (P.c i).InRoom w ((P.c i).room d.word)

include d

lemma hot : d.power < -P.p := d.star.hot
lemma price_T : Price 0 d.T := d.star.tau

lemma basic : (P.c i).Basic false :=
  (decide_eq_false d.ne) ▸ d.c.basic

lemma live (h : d.In w) (nw : w ≠ 0) : Live P (note i w) :=
  d.c.live_tag ⟨h.shot nw, fun e => by cases e⟩

section
variable (g : Live P (note i w))
include g

lemma room : (P.c i).room w = (P.c i).room d.word :=
  d.basic.same_room g.shot d.star.shot

lemma room_in : d.In w := by
  rw [In, ← d.room g]; exact g.shot.inRoom

lemma tau : (row P (note i w)).τ = d.T :=
  (d.basic.room_data g.shot d.star.shot (d.room g)).1

lemma theta_eq : theta P (note i w) = d.θ := by
  rw [theta, d.tau g]
  rfl

lemma exact_F (φ : K) : ExactPrice (E P (note i w)) (d.F w φ) := g.F φ
lemma exact_G (φ : K) : ExactPrice (E P (note i w)) (d.G w φ) := g.G φ
lemma exact_ratio (φ : K) : ExactPrice 0 (d.ratio w φ) :=
  (d.exact_F g φ).div_exact_zero_iff.mpr (d.exact_G g φ)
lemma ratio_eq (φ : K) : d.ratio w φ * d.F w φ = d.G w φ :=
  div_mul_cancel₀ _ (d.exact_F g φ).ne_zero

lemma mark_eq (φ : K) :
    rowMark P (note i w) φ = mark d.T (d.F w φ) (d.G w φ) := by
  rw [rowMark, d.tau g]; rfl

end

lemma realized (g : Through P x (note i w) ξ) (a : Aim P x (note i w) ξ φ) :
    d.c.Realize (-P.p) ξ (mark d.T (d.F w φ) (d.G w φ)) := by
  rw [← d.mark_eq g.toLive φ]
  exact d.c.through_mark g a

lemma inc (g : Through P x (note i w) ξ) (a : Aim P x (note i w) ξ φ) :
    Price (d.c.ρ + gain P (note i w)) (d.c.defect d.T (d.ratio w φ)) :=
  d.c.incidence d.price_T (d.exact_F g.toLive _) (d.exact_G g.toLive _).price
    (d.ratio_eq g.toLive _) g.hot.le g.null (d.realized g a)

/-! ### Signed impacts -/

def b : K := d.ratio d.word d.angle
def side (σ : Dir) : K := σ.val * d.b
lemma exact_b : ExactPrice 0 d.b := d.exact_ratio d.star.toLive _

lemma exact_side (σ : Dir) : ExactPrice 0 (d.side σ) :=
  σ.exactPrice_val.red_mul d.exact_b

lemma side_sq (σ : Dir) : (d.side σ)^2 = d.b^2 := by
  rw [side, mul_pow, Dir.val_sq, one_mul]

lemma side_neg (σ : Dir) : d.side (-σ) = -d.side σ := by
  rw [side, side, Dir.val_neg, neg_mul]

lemma reference : Price (d.c.ρ + (-P.p-d.power)) (d.c.defect d.T d.b) :=
  d.inc d.star d.aim

lemma reference_side (σ : Dir) :
    Price (d.c.ρ + (-P.p-d.power)) (d.c.defect d.T (d.side σ)) := by
  rw [defect, d.side_sq]
  exact d.reference

lemma near_side {y : K} {a : ℝ} (h : Price a (y^2-d.b^2)) :
    ∃ σ, Price a (y-d.side σ) := by
  have b2 : ExactPrice 0 (d.b^2) := by rw [sq]; exact d.exact_b.red_mul d.exact_b
  have p : Price a ((y/d.b)^2 - 1) := by
    rw [div_pow, div_sub_one b2.ne_zero]
    exact (h.div b2.low).mono (sub_zero _).ge
  obtain ⟨σ, v⟩ := close_sign p
  have l := v.mul d.exact_b.price
  rw [sub_mul, div_mul_cancel₀ _ d.exact_b.ne_zero] at l
  exact ⟨σ, l.mono (add_zero _).ge⟩

lemma sort (g : Through P x (note i w) ξ) (a : Aim P x (note i w) ξ φ)
    (le : d.power ≤ E P (note i w)) :
    ∃ σ, Price (d.c.ρ-P.p) (d.G w φ - d.side σ * d.F w φ) := by
  have p := d.inc g a
  have e : Price (d.c.ρ + gain P (note i w)) (d.c.defect d.T d.b) :=
    d.reference.mono (by unfold gain; karith [le])
  have v := e.sub p
  rw [defect, defect, sub_sub_sub_cancel_left, add_sub_add_left_eq_sub] at v
  obtain ⟨σ, h⟩ := d.near_side v
  refine ⟨σ, ?_⟩
  rw [← d.ratio_eq g.toLive φ, ← sub_mul]
  exact (h.mul (d.exact_F g.toLive φ).price).mono (by unfold gain; karith)

/-! ### Recording at a side -/

def model (σ : Dir) : Vec := d.c.guide d.θ d.T (d.side σ)
def heading (σ : Dir) : K := best (P.c i).frm (d.model σ)
def error (σ : Dir) (w : Word) (φ : K) : K :=
  d.G w φ - d.side σ * d.F w φ

structure Ticket (σ : Dir) (w : Word) (ξ : Cov) (φ : K) : Prop where
  ok : d.In w
  tan : Tan x ξ
  price_F : Price d.power (d.F w φ)
  residual : Price (d.c.ρ-P.p) (d.error σ w φ)
  stamp : d.c.Realize (-P.p) ξ (mark d.T (d.F w φ) (d.G w φ))
  dir : Price (-P.p)
    (P.g.u i • H x d.θ ξ - d.F w φ • head (P.c i).frm φ)

lemma mark_zero (φ : K) : mark d.T (d.F 0 φ) (d.G 0 φ) = 0 := by
  rw [F, G, Canopy.F_zero, Canopy.G_zero, mark, mul_zero]
  rfl

lemma ticket_zero :
    d.Ticket σ 0 ξ φ ↔ Tan x ξ ∧ d.c.Realize (-P.p) ξ 0 := by
  constructor
  · intro t
    exact ⟨t.tan, by rw [← d.mark_zero φ]; exact t.stamp⟩
  · rintro ⟨ht, z⟩
    refine ⟨.zero, ht, ?_, ?_, by rw [d.mark_zero]; exact z, ?_⟩
    · rw [F, Canopy.F_zero]; exact .zero
    · rw [error, F, G, Canopy.F_zero, Canopy.G_zero, mul_zero, sub_self]; exact .zero
    · rw [F, Canopy.F_zero, zero_smul, sub_zero]
      exact z.low_H ht _

lemma F_add (w v : Word) (φ : K) : d.F (w+v) φ = d.F w φ + d.F v φ :=
  Canopy.F_add ..

lemma G_add (w v : Word) (φ : K) : d.G (w+v) φ = d.G w φ + d.G v φ :=
  Canopy.G_add ..

omit d [Loom] in
lemma mark_add (t a b c e : K) :
    mark t (a+b) (c+e) = mark t a c + mark t b e := by
  rw [mark, mul_add]; rfl

namespace Ticket
variable {d} (t : d.Ticket σ w ξ φ)
include t

lemma add (u : d.Ticket σ v η φ) :
    d.Ticket σ (w+v) (ξ+η) φ := by
  refine ⟨t.ok.add u.ok, t.tan.add u.tan, ?_, ?_, ?_, ?_⟩
  · rw [d.F_add]
    exact t.price_F.add u.price_F
  · rw [error, d.F_add, d.G_add, mul_add, add_sub_add_comm]
    exact t.residual.add u.residual
  · rw [d.F_add, d.G_add, mark_add]
    exact t.stamp.add u.stamp
  · rw [d.F_add, H_add, smul_add, add_smul, add_sub_add_comm]
    exact t.dir.add u.dir

lemma live (ne : w ≠ 0) : Live P (note i w) := d.live t.ok ne

lemma power (ne : w ≠ 0) : d.power ≤ E P (note i w) :=
  t.price_F.le (d.exact_F (t.live ne) φ).low

lemma collapse (hn : Null x ξ) :
    Collapse P x (Phase.single i w) ξ := by
  by_cases nw : w = 0
  · subst w
    exact .inl ⟨Phase.single_zero _, d.c.see_zero_iff.mp (d.ticket_zero.mp t).2.see⟩
  have g := t.live nw
  right
  refine ⟨_, d.c.accept (φ := φ) g hn ?_ ?_, rfl⟩
  · change d.c.Realize _ ξ (rowMark P (note i w) φ)
    rw [d.mark_eq g]; exact t.stamp
  · change Price _ (P.g.u i • H x (theta P (note i w)) ξ - _)
    rw [d.theta_eq g]; exact t.dir

lemma head_model (ne : w ≠ 0) :
    Price (gain P (note i w)) (d.model σ - head (P.c i).frm φ) :=
  priced (d.exact_F (t.live ne) φ)
    (by rw [smul_sub, model]
        exact (t.stamp.guide t.tan t.residual d.θ).sub_symm.sub_trans t.dir)
    Live.gain_add.le

lemma change (ne : w ≠ 0)
    (dh : Price (gain P (note i w)) (head (P.c i).frm φ - head (P.c i).frm ψ)) :
    d.Ticket σ w ξ ψ := by
  have f : Price (-P.p) (d.F w φ - d.F w ψ) := ((t.live ne).heading_gain dh).1
  have g : Price (-P.p) (d.G w φ - d.G w ψ) := ((t.live ne).heading_gain dh).2
  refine ⟨t.ok, t.tan, t.price_F.also (f.sub_symm.mono d.hot.le), ?_,
    ⟨t.stamp.energy.sub_trans f, t.stamp.offset.sub_trans ?_, t.stamp.spin.sub_trans ?_⟩,
    t.dir.sub_trans ?_⟩
  · refine t.residual.also ?_
    rw [error, error, sub_sub_sub_comm, ← mul_sub]
    exact (g.sub_symm.sub (((d.exact_side _).price.mul f.sub_symm).mono (zero_add _).ge)).mono
      (by karith [d.c.nonpos])
  · change Price _ (d.T*_ - d.T*_)
    rw [← mul_sub]
    exact (d.price_T.mul f).mono (zero_add _).ge
  · rw [← sub_smul]
    exact (g.smul (exact_axis _).price).mono (add_zero _).ge
  · refine Price.sub_trans (b := d.F w φ • head (P.c i).frm ψ) ?_ ?_
    · rw [← smul_sub]
      exact ((d.exact_F (t.live ne) φ).price.smul dh).mono Live.gain_add.ge
    · rw [← sub_smul]
      exact (f.smul (exact_head _ _).price).mono (add_zero _).ge

lemma normalize : d.Ticket σ w ξ (d.heading σ) := by
  by_cases nw : w = 0
  · subst w
    exact d.ticket_zero.mpr (d.ticket_zero.mp t)
  have h := t.head_model nw
  exact t.change nw (h.sub_symm.sub_trans (price_best_of (t.live nw).gain_pos h))

lemma transfer (weak : Price (d.c.ρ-P.p) (d.F w φ)) (τ : Dir) :
    d.Ticket τ w ξ φ := by
  refine ⟨t.ok, t.tan, t.price_F, ?_, t.stamp, t.dir⟩
  refine t.residual.also ?_
  rw [error, error, sub_sub_sub_cancel_left, ← sub_mul]
  exact (((d.exact_side _).price.sub (d.exact_side _).price).mul weak).mono (zero_add _).ge

end Ticket

/-! ### Opposite sides -/

/-- In a pair on opposite sides summing to null, the lower energy
side can transfer. -/
lemma weak_of_le (t : d.Ticket σ w ξ φ) (u : d.Ticket (-σ) v η ψ)
    (hn : Null x (ξ+η)) (nw : w ≠ 0) (nv : v ≠ 0)
    (le : E P (note i w) ≤ E P (note i v)) :
    Price (d.c.ρ-P.p) (d.F v ψ) := by
  let a := E P (note i w)
  let b := d.side σ
  let f := d.F w φ
  let h := d.F v ψ
  let g := d.G w φ + d.G v ψ
  have pf : ExactPrice a f := d.exact_F (t.live nw) φ
  have ph : Price a h := (d.exact_F (u.live nv) ψ).price.mono le
  have pg : Price a g :=
    (d.exact_G (t.live nw) φ).price.add ((d.exact_G (u.live nv) ψ).price.mono le)
  have ps := pf.price.add ph
  have pb : ExactPrice 0 b := d.exact_side σ
  have total : d.c.Realize (-P.p) (ξ+η) (mark d.T (f+h) g) := by
    unfold g
    rw [mark_add]; exact t.stamp.add u.stamp
  -- Compare two expressions for the squared net spin g².
  have null : Price (d.c.ρ-P.p+a) ((b*(f+h))^2 - g^2) := by
    have qa := total.quad hn (price_mark d.price_T ps pg) (t.live nw).hot.le
    rw [d.c.quad_mark _ _ _ b] at qa
    have gain := (d.reference_side σ).mul (show Price (a+a) ((f+h)^2) by rw [sq]; exact ps.mul ps)
    have q := qa.sub (gain.mono (by have le' : d.power ≤ a := t.power nw; karith [le']))
    change Price _ (_ - d.c.defect d.T b * _) at q
    rw [add_sub_cancel_left] at q
    exact q
  have cross : Price (d.c.ρ-P.p+a) (g^2 - (b*(f-h))^2) := by
    rw [sq_sub_sq, mul_comm]
    refine Price.mul ?_ (pg.add ((pb.price.mul (pf.price.sub ph)).mono (zero_add _).ge))
    have eq : g - b*(f-h) = d.error σ w φ + d.error (-σ) v ψ := by
      rw [error, error, d.side_neg]
      unfold f h g b
      karith
    rw [eq]
    exact t.residual.add u.residual
  have q := null.sub_trans cross
  rw [show (b*(f+h))^2 - (b*(f-h))^2 = (4*(b*b)*f)*h by karith] at q
  exact pricedK (((exact_four.red_mul (pb.red_mul pb)).mul pf).atPrice (zero_add _))
    q (add_comm ..).le

lemma weak (t : d.Ticket σ w ξ φ) (u : d.Ticket (-σ) v η ψ)
    (hn : Null x (ξ+η)) :
    Price (d.c.ρ-P.p) (d.F w φ) ∨ Price (d.c.ρ-P.p) (d.F v ψ) := by
  by_cases nw : w = 0
  · left; rw [nw, F, Canopy.F_zero]; exact .zero
  by_cases nv : v = 0
  · right; rw [nv, F, Canopy.F_zero]; exact .zero
  rcases le_total (E P (note i w)) (E P (note i v)) with le|le
  · exact .inr (d.weak_of_le t u hn nw nv le)
  · rw [add_comm] at hn
    exact .inl (d.weak_of_le u (by rwa [Dir.neg_neg]) hn nv nw le)

lemma tickets (t : d.Ticket σ w ξ φ) (u : d.Ticket (-σ) v η ψ)
    (hn : Null x (ξ+η)) :
    Collapse P x (Phase.single i (w+v)) (ξ+η) := by
  rcases d.weak t u hn with z|z
  · exact ((t.transfer z (-σ)).normalize.add u.normalize).collapse hn
  · exact (t.normalize.add (u.transfer z σ).normalize).collapse hn

/-! ### Combining -/

def Both (w : Word) (ξ : Cov) : Prop :=
  ∃ w' v ξ' η, w = w'+v ∧ ξ = ξ'+η ∧
    d.Ticket .plus w' ξ' (d.heading .plus) ∧ d.Ticket .minus v η (d.heading .minus)

namespace Both
variable {d}

lemma add (h : d.Both w ξ) (g : d.Both v η) : d.Both (w+v) (ξ+η) := by
  obtain ⟨_, _, _, _, rfl, rfl, t, u⟩ := h
  obtain ⟨_, _, _, _, rfl, rfl, t', u'⟩ := g
  exact ⟨_, _, _, _, add_add_add_comm .., add_add_add_comm .., t.add t', u.add u'⟩

lemma ticket (h : d.Ticket σ w ξ φ) : d.Both w ξ := by
  cases σ
  · exact ⟨_, _, _, _, (add_zero _).symm, (add_zero _).symm, h.normalize,
      d.ticket_zero.mpr ⟨.zero, .zero⟩⟩
  · exact ⟨_, _, _, _, (zero_add _).symm, (zero_add _).symm,
      d.ticket_zero.mpr ⟨.zero, .zero⟩, h.normalize⟩

lemma low (ht : Tan x ξ) (h : d.c.Realize (-P.p) ξ 0) : d.Both 0 ξ :=
  ticket (σ := .plus) (φ := 0) (d.ticket_zero.mpr ⟨ht, h⟩)

lemma sum {ι : Type} {s : Finset ι} {l : ι → Word} {f : ι → Cov}
    (h : ∀ j ∈ s, d.Both (l j) (f j)) :
    d.Both (∑ j ∈ s, l j) (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact low .zero .zero
  | @insert j s ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma collapse (h : d.Both w ξ) (hn : Null x ξ) :
    Collapse P x (Phase.single i w) ξ := by
  obtain ⟨_, _, _, _, rfl, rfl, t, u⟩ := h
  exact d.tickets t u hn

lemma tan (h : d.Both w ξ) : Tan x ξ := by
  obtain ⟨_, _, _, _, -, rfl, t, u⟩ := h
  exact t.tan.add u.tan

lemma collapse_fit (h : d.Both w η)
    (hv : Price (-P.p) (view P.s.L P.p x ξ - view P.s.L P.p x η))
    (hn : Null x ξ) :
    Collapse P x (Phase.single i w) ξ := by
  rw [← view_sub] at hv
  have z := low (d := d) (hn.tan.sub h.tan)
    ((d.c.see_zero_iff.mpr hv).realize (d.c.padded_ord d.ne))
  have g := z.add h
  rw [zero_add, sub_add_cancel] at g
  exact g.collapse hn

end Both

lemma enter (g : Through P x (note i w) ξ)
    (le : d.power ≤ E P (note i w)) : d.Both w ξ := by
  obtain ⟨φ, a⟩ := g.atom.aim
  obtain ⟨σ, z⟩ := d.sort g a le
  refine Both.ticket (σ := σ) (φ := φ)
    ⟨d.room_in g.toLive, g.tan, (g.F φ).price.mono le, z, d.realized g a, ?_⟩
  rw [← d.theta_eq g.toLive]
  exact a.vector

end Studio

variable {ν : Phase} {z : View}

theorem Close.collapse_ord (c : Close P x i) (hi : i ≠ 0)
    (hz : Allow P x ν (view P.s.L P.p x ξ)) (hn : Null x ξ) :
    Collapse P x ν ξ := by
  obtain ⟨ι, s, l, f, h, rfl, hv⟩ := c.allow hz
  rcases Finset.eq_empty_or_nonempty s with rfl|ne
  · rw [Finset.sum_empty, view_zero, sub_zero] at hv
    rw [Finset.sum_empty, Phase.single_zero]
    exact .inl ⟨rfl, hv⟩
  obtain ⟨j, hj, min⟩ := Finset.exists_min_image s (fun j => E P (note i (l j).w)) ne
  have g (k) (hk : k ∈ s) : Through P x (note i (l k).w) (f k) := by
    rw [note_eq hi (h k hk).toLive]
    exact h k hk
  obtain ⟨φ, a⟩ := (g j hj).atom.aim
  let d : Studio P x i := ⟨c, hi, _, φ, _, g j hj, a⟩
  exact (Studio.Both.sum (fun k hk => d.enter (g k hk) (min k hk))).collapse_fit hv hn

/-! ## Conclusion -/

lemma Ready.collapse (h : Ready P)
    (hz : Allow P x ν (view P.s.L P.p x ξ)) (hn : Null x ξ) :
    Collapse P x ν ξ := by
  rcases h.dichotomy x with away | ⟨i, c⟩
  · exact h.collapse_away away hn hz
  by_cases hi : i = 0
  · subst i
    exact c.collapse_primary hz hn
  exact c.collapse_ord hi hz hn

lemma Ready.chord (h : Ready P) (hz : Allow P x ν z)
    (hi : P.g.u 0 ≠ 0) (e : K.sin (co x σ - P.g.q 0) = 0) :
    Chord P σ ν z := by
  rcases h.dichotomy x with away | ⟨i, c⟩
  · exact h.chord_away away hz hi e
  have eq := c.site_of_radial hi e
  subst i
  exact c.chord_primary hz e

/-- Energy separation at multiple scales. -/
theorem separation : RowSeparation where
  gap {_ _ _ _ e d w v} h low hw hv ne he hd :=
    h.energy_gap (r := ⟨w, e⟩) (s := ⟨v, d⟩) low ⟨hw, he⟩ ⟨hv, hd⟩ ne

/-- Echo geometry. -/
theorem geometry [RowSeparation] : Theory where
  row_freq h := RowSeparation.gap h (fun _ hi => by
    have e := (h.fits.lower hi).inv (inv_ne_zero (h.basic.f_pos hi 0).ne')
    rwa [inv_inv] at e)
  not_core a h := (h.ready.through a).not_core
  not_low a h := (h.ready.through a).not_low
  atom_rate a h :=
    let t := h.ready.through a
    t.view_price.mono t.rate
  hit_pair h := h.ready.hit_pair
  slide a h := (h.ready.through a).slide
  width_rim h g a b := (h.ready.through a).width_rim (g.ready.through b)
  tiny a h := (h.ready.through a).tiny
  refines_of_tiny h g := h.ready.tiny_refine g.ready
  collapse hz h := h.ready.collapse hz
  rim_zero hz h hr := h.ready.rim_zero hr hz
  radial_not_rim hx h := h.ready.radial_not_rim hx
  radial_zero hz h hi e :=
    (h.ready.chord hz hi e).elim And.right (fun g => (g.1 rfl).elim)
  radial_ne hz h hi e ne :=
    (h.ready.chord hz hi e).elim (fun g => (ne g.1).elim) And.right

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Echo.Rays.separation SmoothBranching.ADS.Echo.Rays.geometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays
