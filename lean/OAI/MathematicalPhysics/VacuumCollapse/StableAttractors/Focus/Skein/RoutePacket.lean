module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteCell
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI

/-!
# Exterior propagation — packets

Internal for RouteAPI. Echoed cuts and field assembly. See RouteCell
for geometry; the actual equation solvers come later.

The `Play` setting gives isolated beams (width W, 32 times the job
width). We have data up to width U (4 times). The leg width w used
for a solution need not reach U, to allow slack in transport.
A `Tag` means one field per beam and echo index. This could be data
on the cut, coordinated by ray label; or a whole leg solution, in
reference (echo-zero) event coordinates.

* `cut_good`: marking a field at the cut gives label data with
  compact-piece estimates and echo behavior.
* `dispatch`, `relay`: prepare labels *beyond* their initial role
  as cut data. Extend by ambient taper for the controller;
  change normalization and extend for the corner.

Properties of leg fields:

* `Proper`: internal ambient smoothness through closed leg;
  appropriate echo condition.
* `OutUnit` (outgoing): compact-piece bounds.
* Tail bounds (incoming), as in `Tail.Rig`.
* `Trim` (amplitude): supported in the smaller aperture, as judged
  eventually for every slightly larger width. Only about values on
  the leg.

Sewing global fields from these fields:

* `weave_post`: common construction, dyeing (multiplying by an
  ambient taper of ray label) before gluing. Support through the
  leg width. Through any positive width where dye didn't change
  values on legs, even agreement of jets (`Stitch`).
* `phase_post`: freely taper, sacrificing width.
* `amp_weave`: amplitude localization. Support even as a germ.
  The taper to each fixed slightly larger aperture can be done
  maintaining exact agreement on *whole* closed legs; diagonalize.
* Agreement of jets lets us infer estimates even after such
  diagonalization. Outside leg width, zero; hence transfer of bounds
  also at width U in flight coordinates. For amplitude the transfer
  results here will also be used after subtracting an incident profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein

set_option autoImplicit false

noncomputable section

@[expose] public section

open Veil ER Set Filter Topology
open Corner hiding Pt
open scoped Matrix Matrix.Norms.Elementwise Accelerate
open Job.Venue

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
variable {i : j.Id} {x p : Pt} {b w : ℝ}
variable {t : ℝ} {B : Branch}

local notation "W" => (32*j.w)
local notation "U" => (4*j.w)
local notation "β" => (j.beam i)

-- Carry readiness and the Play setting throughout for uniformity.

set_option linter.unusedSectionVars false

/-! ### Echo and support properties on legs -/

section
variable {E : Type} [Zero E]

/-- Two clauses of the echo constraint at reference p. -/
structure Repeats (late : Bool) (j : Job c) (f : ℤ → Pt → E) (p : Pt) : Prop where
  before : late = true → ∀ n, j.now n (p 0) ≤ 0 → f n p = 0
  again : late = false → ∀ n, f n p = f 0 p

def plays (v : j.Venue) (B : Branch) (late : Bool) (w : ℝ) (f : Tag j E) :=
  ∀ k p, p ∈ leg v k B w → Repeats late j (f k) p

def tag (j : Job c) (g : Pt → E) : Tag j E :=
  fun _ n => g ∘ j.echo n

def Trim (v : j.Venue) (B : Branch) (b w : ℝ) (f : ℋ (Tag j E)) : Prop :=
  ∀ a : ℝ, b < a →
    Ev (∀ k n p, p ∈ leg v k B w → (j.beam k).dec p ∉ (v.hub k 0).cap a → f k n p = 0)

namespace Play
variable (h : Play v) {late : Bool}
include h

lemma tag_play {g : Pt → E} (hg : Scroll.Repeat v late g) :
    plays v B late w (tag j g) := by
  intro k p hp
  unfold Scroll.Repeat at hg
  constructor
  · intro l n e
    rw [ite_eq_left l] at hg
    exact hg _ ((v.echo_exterior h.deck n).mpr hp.1.1) (by rw [Job.echo_time]; exact e)
  · intro l n
    rw [ite_eq_right (by simp [l])] at hg
    exact (hg p hp.1.1 n).trans (hg p hp.1.1 0).symm

lemma trim {g : ℋ (Pt → E)} (hb : b < W) (hw : w ≤ W)
    (hg : Aim v b g) :
    Trim v B b w (tag j g) := by
  intro a ha
  evt [hg _ (lt_min ha hb)] with hg
  intro k n p hp no
  refine (hg _ ((v.echo_exterior h.deck n).mpr hp.1.1) (fun r => no ?_)).eq_of_nhds
  exact cap_mono _ (min_le_left ..) (((h.atBand hw hp.1).ray_iff (min_le_right ..) n).mp r)

lemma cut_tight {f : ℋ (Pt → E)}
    (hb : b ∈ Ico 0 (j.w/8)) (hf : Aim v b f) (B : Branch) :
    Tag.Tight v b (v.mark B f) := by
  intro a ha
  evt [h.trim (B := B) (by linarith only [hb.2, h.pos]) h.four hf a ha] with e
  intro k n x hx nz
  by_contra no
  exact nz (e k n _ (h.cut_leg h.four B hx) (by rwa [h.cut_dec B (labels_mono h.four hx)]))

end Play
end

namespace Play
variable (h : Play v)
include h

open Wedge Gauge

/-! ### Cut data -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Scale} {late : Bool}

lemma awake {f : ℋ (Pt → E)} (hf : Idle v K late f)
    {y : ℋ Pt} (hy : Ev (y ∈ v.exterior)) (hp : p ∈ v.exterior) (hc : Cv y p)
    (n : ℋ ℤ) :
    K.g.Sym ⊤ (f ∘ j.echo n) y 1 1 := by
  obtain ⟨b, hb, c⟩ := j.ρ_cv h.soundD hp.1.2 hc
  have e := c.ev (le_mem_nhds (half_lt_self hb))
  have l := hf.bound _ (half_pos hb) (j.echo n y) (by
    evt [hy, e]
    exact ⟨(v.echo_exterior h.deck n).mpr hy, (j.echo_ρ n y).symm ▸ e⟩)
  exact Sym.translate (v := X.cons (n * j.root.L) 0) l

lemma two_lt : 2*j.w < U := by linarith only [h.pos]

lemma period_pos : 0 < j.root.L := h.deck.good.bg.geometry.geo.pos

lemma early_echo (hs : v.Seams) (ht : t ≤ (β).hi) (n : ℤ) (hn : n < 0) :
    j.now n t ≤ 0 := by
  unfold Job.now
  linarith only [ht, hs.end_hi i,
    mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ -1 from by exact_mod_cast (show n ≤ -1 by omega))
      h.period_pos.le]

lemma early_out (hs : v.Seams) (hp : p ∈ leg v i .outgoing W)
    (n : ℤ) (ht : j.now n (p 0) ≤ 0) : n < 0 := by
  by_contra! e
  have k := (h.atBand le_rfl hp.1).late hp.2
  simp [cutTime, Branch.sgn] at k
  exact ht.not_gt (add_pos_of_pos_of_nonneg (by linarith only [k, hs.inside i, h.half_pos, h.half_lt])
    (mul_nonneg (by exact_mod_cast e) h.period_pos.le))

lemma cut_reg (hx : x ∈ Labels (β).o W) :
    CAt ⊤ (v.cutPt i B) x := by
  exact CAt.thenPost (contDiffAt_id.prodMk contDiffAt_const) (h.cut_on B hx).ray_reg

lemma cut_good (hl : late = true → v.Seams) {f : ℋ (Pt → E)}
    (hf : Idle v K late f) (B : Branch) :
    Tag.Good K late (v.mark B f) where
  smooth := by
    evt [hf.smooth] with hf
    intro i n x hx
    have hx := labels_mono h.four hx
    have hp := (h.cut_at B hx).mem.1
    exact ((h.cut_reg (B := B) hx).thenPost (j.echo_reg n _)).thenPost
      (hf _ ((v.echo_exterior h.deck n).mpr hp))
  bound i n x hx := by
    have e := hx.mono fun h' => labels_mono h.four h'
    obtain ⟨p, hp, c⟩ := exists_cv_mem (labels_compact ..) e
    have s := h.cut_reg (B := B) hp
    have a := h.awake hf (e.mono fun he => (h.cut_at B he).mem.1) (h.cut_at B hp).mem.1
      (c.post s.continuousAt) n
    exact Sym.comp (f := v.cutPt i B) (x := x) a (CvJet.fixed s c).sym.of_ordinary.drift.fits_one
  beat := by
    evt [hf.beat] with hf
    intro i n
    split
    · next u =>
      intro hn x hx
      exact (h.tag_play hf _ _ (h.cut_leg h.four B hx)).before u n
        (h.early_echo (hl u) (h.cut_at B (labels_mono h.four hx)).mem.2.1 n hn)
    · next u =>
      intro x hx
      exact (h.tag_play hf _ _ (h.cut_leg h.four B hx)).again (Bool.eq_false_iff.mpr u) n

end Play

/-! ### Tapering labels -/

lemma taper {d : Pt → ℝ} (hd : Continuous d) (hb : b < w) :
    ∃ χ : ScalF, (∀ y, CAt ⊤ χ y) ∧ (∀ y, d y ≤ b → χ y = 1) ∧
      (∀ y, w < d y → χ =ᶠ[𝓝 y] 0) := by
  obtain ⟨χ, s, z, e, _⟩ := cutoff_closed
    (isClosed_le hd (continuous_const (y := b)))
    (isOpen_lt hd (continuous_const (y := w))) (fun _ hx => lt_of_le_of_lt hx hb)
  exact ⟨χ, fun _ => s.contDiffAt, fun y hy => (e y hy).self_of_nhds, fun y hy =>
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hy.not_gt (z h))⟩

open Gauge

section
variable {A E F ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Axes A ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unit-symbol estimates with internal smoothness. -/
structure Silk (G : Gauge) (f : ℋ (A → E)) (x : ℋ A) : Prop where
  sym : G.Sym ⊤ f x 1 1
  smooth : Ev (CAt ⊤ f x)

namespace Silk
open VacuumCollapse.Extensions
variable {G : Gauge} {x : ℋ A} {f g : ℋ (A → E)}

lemma fixed {f : A → E} {s : Set A} (hx : G.Safe s x) (hf : COn ⊤ f s) :
    Silk G f x := ⟨hx.sym hf, hx.mem.mono fun e => hf _ e⟩

lemma zero : Silk (E := E) G 0 x := ⟨Sym.zero, Ev.all contDiffAt_const⟩

lemma congr (hf : Silk G f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Silk G g x :=
  ⟨hf.sym.congr e, by evt [e, hf.smooth] with e s; exact s.congr e⟩

lemma chain {κ : Type} [Axes E κ] [Fintype κ] {g : ℋ (E → F)}
    (hf : Silk G f x) (hg : Silk G g (f x)) : Silk G (g ∘ f) x :=
  ⟨hg.sym.comp hf.sym.drift.fits_one, by evt [hg.smooth, hf.smooth] with g' f'; exact g'.chain f'⟩

lemma add (hf : Silk G f x) (hg : Silk G g x) : Silk G (fun z => f z + g z) x :=
  ⟨hf.sym.add hg.sym, by evt [hf.smooth, hg.smooth] with a b; exact a.add b⟩

lemma smul {f : ℋ (A → ℝ)} (hf : Silk G f x) (hg : Silk G g x) :
    Silk G (fun z => f z • g z) x :=
  ⟨by simpa using hf.sym.smul hg.sym,
    by evt [hf.smooth, hg.smooth] with a b; exact a.smul b⟩

lemma mv {f : ℋ (A → Conic.Square ℂ)} {g : ℋ (A → Ten ℂ)}
    (hf : Silk G f x) (hg : Silk G g x) :
    Silk G (fun z => f z *ᵥ g z) x := by
  refine ⟨Sym.pi fun k => ?_, ?_⟩
  · unfold Matrix.mulVec dotProduct
    refine Sym.sum _ fun l _ => ?_
    simpa only [one_mul] using! ((hf.sym.apply k).apply l).mul (hg.sym.apply l)
  · evt [hf.smooth, hg.smooth] with a b; exact ContDiffAt.mulVec a b

end Silk
end

variable {K : Scale} {late : Bool}

/-- An ambient label taper. It kills the whole germ, not just the
trace, even in directions normal to the label manifold. -/
structure Shade (j : Job c) (b w : ℝ) where
  dye : j.Id → ScalF
  smooth (k : j.Id) (y : Pt) : CAt ⊤ (dye k) y
  one (k : j.Id) (y : Pt) : y ∈ Labels (j.beam k).o b → dye k y = 1
  none (k : j.Id) (y : Pt) : Label y → y ∉ Labels (j.beam k).o w → dye k =ᶠ[𝓝 y] 0

lemma shade (j : Job c) (hb : b < w) : Nonempty (Shade j b w) := by
  choose f h g l using fun k : j.Id =>
    taper (continuous_id.dist (continuous_const (y := (j.beam k).o))) hb
  exact ⟨⟨f, h, fun k y e => g k y e.2, fun k y a e =>
    l k y (lt_of_not_ge (fun u => e ⟨a, u⟩))⟩⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tag_silk {p : ℋ (Tag j E)} (hp : Tag.Good K late p)
    (k : j.Id) (n : ℋ ℤ) (x : ℋ Pt) (hx : Ev (x ∈ Labels (j.beam k).o U)) :
    Silk K.g (p k n) x :=
  ⟨hp.bound k n x hx, by evt [hp.smooth, hx] with h x; exact h _ _ _ x⟩

lemma smooth_label {f : Pt → E}
    (hs : COn ⊤ f {x | Label x})
    (hz : ∀ x, Label x → x ∉ Labels (β).o w → f =ᶠ[𝓝 x] 0) :
    AllSmooth {x | Label x} f := by
  intro x hx
  by_cases l : Ev (x ∈ Labels (β).o w)
  · exact (Safe.of_compact (labels_compact ..) l).sym (fun _ e => hs _ e.1)
  · apply Sym.zero.congr
    evt [hx, Ev.not_iff.mpr l] with hx l
    exact hz x hx l

lemma tag_smooth {q : ℋ (Tag j E)} {s : j.Id → Set Pt}
    (h : ∀ k (n : ℋ ℤ) (x : ℋ Pt), Ev (x ∈ s k) → Silk K.g (q k n) x) :
    Ev (∀ k n, COn ⊤ (q k n) (s k)) := by
  exact Ev.forall_finite.mpr fun k => Ev.forall_iff.mpr fun n =>
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (h k n x hx).smooth

namespace Shade

def tint (s : Shade j b w) (f : Tag j E) : Tag j E :=
  fun k n x => s.dye k x • f k n x

lemma off (s : Shade j b w) {f : Tag j E} {n : ℤ}
    (hx : Label x) (no : x ∉ Labels (β).o w) :
    s.tint f i n =ᶠ[𝓝 x] 0 :=
  (s.none i x hx no).mono fun y hy => by rw [tint, hy]; exact zero_smul _ _

lemma silk (s : Shade j b w) {f : ℋ (Tag j E)} {n : ℋ ℤ} {x : ℋ Pt}
    (hf : Ev (x ∈ Labels (β).o w) → Silk K.g (f i n) x) (hx : Ev (Label x)) :
    Silk K.g (s.tint f i n) x := by
  by_cases l : Ev (x ∈ Labels (β).o w)
  · exact (Silk.fixed (Safe.of_compact (labels_compact ..) l)
      (fun _ _ => s.smooth i _)).smul (hf l)
  · exact Silk.zero.congr ((hx.and (Ev.not_iff.mpr l)).mono fun h => s.off h.1 h.2)

end Shade

end

/-! ### Extending cut data

For the scalar controller input on negative echoes, we must enforce
global zero (not just on label manifold). -/

lemma Play.dispatch (h : Play v) {p : ℋ (Tag j ℝ)}
    (hp : Tag.Good K true p) :
    ∃ q : ℋ (Tag j ℝ), Control.Fine K q ∧ Ev (Tag.Along q p) := by
  obtain ⟨s⟩ := shade j h.two_lt
  let q : ℋ (Tag j ℝ) := fun k n => if n < 0 then 0 else s.tint p k n
  have silk k (n : ℋ ℤ) (x : ℋ Pt) (hx : Ev (Label x)) : Silk K.g (q k n) x := by
    by_cases e : Ev (n < 0)
    · exact Silk.zero.congr (e.mono fun h => .of_eq (ite_eq_left h))
    · exact (s.silk (tag_silk hp k n x) hx).congr
        ((Ev.not_iff.mpr e).mono fun h => .of_eq (ite_eq_right h))
  refine ⟨q, ⟨Ev.all fun _ _ hn => ite_eq_left hn, tag_smooth silk,
    fun k n x hx => (silk k n x hx).sym⟩, ?_⟩
  evt [hp.beat] with a
  intro k n x hx
  unfold q
  split
  · next hn =>
      specialize a k n; rw [ite_eq_left rfl] at a
      exact (a hn (labels_mono h.two_lt.le hx)).symm
  · rw [Shade.tint, s.one k x hx, one_smul]

/-- Reel cut data back into the vertex frame. As spool in Tail.Ray,
but using absolute duration (both branches). -/
def reel (v : j.Venue) (B : Branch) (p : Tag j (Ten ℂ)) : Tag j (Ten ℂ) :=
  fun k n x => |v.cutTime k B - x 0| •
    ((Conic.RC (j.beam k).a j.base.ice j.base.pull x (v.cutTime k B))⁻¹ *ᵥ p k n x)

namespace Play
variable (h : Play v)
include h

omit [c.Ready] h in
lemma smoothCut {t : ℝ} {x : Pt} (ne : t ≠ x 0) :
    CAt ⊤ (fun y : Pt => |t - y 0|) x := by
  have k : CAt ⊤ (fun y : Pt => t - y 0) x :=
    contDiffAt_const.sub (contDiffAt_pi.mp contDiffAt_id 0)
  exact k.norm ℝ (sub_ne_zero.mpr ne)

lemma reel_silk (B : Branch) {p : ℋ (Tag j (Ten ℂ))} (hp : Tag.Good K late p)
    (k : j.Id) (n : ℋ ℤ) (x : ℋ Pt) (hx : Ev (x ∈ Labels (j.beam k).o U)) :
    Silk K.g (reel v B p k n) x := by
  have s := Safe.of_compact (G := K.g) (labels_compact ..) hx
  unfold reel
  let t := v.cutTime k B
  have d := Silk.fixed s (f := fun y => |t - y 0|) (fun y hy =>
    smoothCut (h.cut_ne B (labels_mono h.four hy)))
  let m (y) := (Conic.RC (j.beam k).a j.base.ice j.base.pull y t)⁻¹
  have e := Silk.fixed s (f := m) (fun y hy =>
    CAt.thenPost (contDiffAt_id.prodMk (contDiffAt_const (c := t)))
      (h.cut_on B (labels_mono h.four hy)).good.smoothInvC)
  exact d.smul (e.mv (tag_silk hp k n x hx))

lemma relay {p : ℋ (Tag j (Ten ℂ))} (hg : Tag.Good K late p)
    (ht : Tag.Tight v b p) (B : Branch) :
    ∃ q : ℋ (Tag j (Ten ℂ)), Tag.Good K late q ∧ Tag.Tight v b q ∧
      Ev (Tag.Along (v.projectTag B q) p) ∧
      ∀ (i : j.Id) (n : ℋ ℤ), Trace.OK (v.hub i b) K (q i n) := by
  obtain ⟨s⟩ := shade j h.two_lt
  let q : ℋ (Tag j (Ten ℂ)) := s.tint (reel v B p)
  have silk k (n : ℋ ℤ) (x : ℋ Pt) (hx : Ev (Label x)) : Silk K.g (q k n) x :=
    s.silk (h.reel_silk B hg k n x) hx
  have sm := tag_smooth (s := fun _ => {x | Label x}) silk
  have good : Tag.Good K late q := by
    refine ⟨sm.mono (fun e k n x hx => e k n x hx.1),
      fun k n x hx => (silk k n x (hx.mono fun m => m.1)).sym, ?_⟩
    evt [hg.beat] with d
    intro k n; specialize d k n
    by_cases l : late = true <;> simp only [l, ↓reduceIte] at d ⊢
    · intro hn x hx; simp [q, Shade.tint, reel, d hn hx]
    · intro x hx; simp [q, Shade.tint, reel, d hx]
  have size (a : ℝ) (ha : b < a) :
      Ev (∀ k n x, Label x → q k n x ≠ 0 → x ∈ (v.hub k b).cap a) := by
    evt [ht a ha] with t
    intro k n x hx nz
    have l := not_not.mp (fun no => nz (s.off hx no).eq_of_nhds)
    exact t _ n _ l (fun e => nz (by simp [q, Shade.tint, reel, e]))
  refine ⟨q, good, fun a ha => (size a ha).mono fun s k n x l => s k n x l.1, ?_, ?_⟩
  · evt []
    intro k n x hx
    have l := labels_mono (h.two_lt.le.trans h.four) hx
    unfold projectTag Job.project q
    rw [Shade.tint, s.one k x hx, one_smul, reel, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.cut_on B l).good.detC),
      Matrix.one_mulVec]
    exact inv_smul_smul₀ (abs_ne_zero.mpr (sub_ne_zero.mpr (h.cut_ne B l))) _
  · intro k n
    refine ⟨⟨fun x hx => (silk k n x (hx.mono fun e => e.2)).sym, ?_⟩,
      fun a ha => (size a ha).mono fun t x hx => t k n x hx.2⟩
    evt [sm]
    intro x hx
    exact smooth_label (sm k n) (fun _ => s.off) x (hx.mono fun e => e.2)

end Play

/-! ### Sewing the two legs

Gluing formula operates on full punctured beams (without regard to
exterior or working width); thus a germ formula even at boundaries.
For smoothness through the exterior, taper of course. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : ℝ}

/-- Regularity and echo behavior; leg in reference coordinates. -/
structure Proper (v : j.Venue) (B : Branch) (late : Bool) (w : ℝ)
    (f : Tag j E) : Prop where
  smooth (k : j.Id) (n : ℤ) : COn ⊤ (f k n) (leg v k B w)
  beat : plays v B late w f

def Stitch (v : j.Venue) (B : Branch) (w : ℝ) (f : Tag j E)
    (F : Pt → E) : Prop :=
  ∀ k n p, p ∈ leg v k B w → JEq p ⊤ (F ∘ j.echo n) (f k n)

structure Cover (v : j.Venue) (late : Bool) (u : ℝ) (F : Pt → E) : Prop where
  smooth : COn ⊤ F v.exterior
  beat : Scroll.Repeat v late F
  off : ∀ x, x ∈ v.exterior → x ∉ j.tubes u → F =ᶠ[𝓝 x] 0

/-- Dyed version of a tag, by a node-specific label function. -/
def dye (d : j.Id → ScalF) (f : Tag j E) : Tag j E :=
  fun k n p => d k ((j.beam k).dec p) • f k n p

def wovenVal (f : Branch → Tag j E) (x : Pt) (z : E) : Prop :=
  ∃ k n p, x = j.echo n p ∧ p ∈ (j.beam k).punct j.G W ∧
    z = f (flank k p) k n p

open Classical in
def weave (f : Branch → Tag j E) (x : Pt) : E :=
  if h : ∃ z, wovenVal f x z then h.choose else 0

namespace Play
variable (h : Play v)
include h

lemma weave_eq (f : Branch → Tag j E) (n : ℤ) (hp : p ∈ (β).punct j.G W) :
    weave f (j.echo n p) = f (flank i p) i n p := by
  have ex : ∃ z, wovenVal f (j.echo n p) z := ⟨_, i, n, p, rfl, hp, rfl⟩
  rw [weave, dite_eq_left ex]
  obtain ⟨k, m, y, e, q, r⟩ := ex.choose_spec
  have e' : j.echo (-m+n) p = y := by rw [Job.echo_add, e, Job.echo_neg_echo]
  obtain ⟨rfl, g⟩ := h.isolated i k (-m+n) p (Or.inl ((β).punct_tube hp))
    (e'.symm ▸ Or.inl ((j.beam k).punct_tube q))
  rw [g, Job.echo_zero] at e'
  obtain rfl : n = m := by omega
  rw [r, e']

lemma weave_leg (hw : w < W) (f : Branch → Tag j E) (n : ℤ) (hp : p ∈ leg v i B w) :
    (weave f ∘ j.echo n) =ᶠ[𝓝 p] f B i n := by
  have a := h.atBand hw.le hp.1
  have q := (h.beam i).punct_interior hw (h.exterior_punct hw.le hp.1.2 hp.1.1)
    ((h.beam i).time_lt a.mem.2 (subset_closure a.mem.1.1))
  filter_upwards [mem_interior_iff_mem_nhds.mp q, a.flank_near] with y hy g
  rw [Function.comp_apply, h.weave_eq f n hy, g.trans hp.2]

omit h in
lemma echo_germ (n : ℤ) {F f : Pt → E} (g : F ∘ j.echo n =ᶠ[𝓝 p] f) :
    F =ᶠ[𝓝 (j.echo n p)] f ∘ j.echo (-n) := by
  have e := (j.echo_reg (-n) (j.echo n p)).continuousAt
  unfold ContinuousAt at e
  rw [Job.echo_neg_echo] at e
  filter_upwards [e.eventually g] with x hx
  rwa [Function.comp_apply, Job.echo_echo_neg] at hx

lemma weave_off (hu : u ≤ W) (f : Branch → Tag j E) (d : j.Id → ScalF)
    (hz : ∀ k x, Label x → x ∉ Labels (j.beam k).o u → d k x = 0)
    (hx : x ∈ v.exterior) (no : x ∉ j.tubes u) :
    weave (dye d ∘ f) =ᶠ[𝓝 x] 0 := by
  have e : x ∉ closure (j.tubes u) :=
    fun q => no (h.tubes_closed h.deck hu ⟨q, hx.1.2⟩)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with y ey
  unfold weave
  split
  · next ex =>
      obtain ⟨k, n, p, rfl, a, g⟩ := ex.choose_spec
      have ng : (j.beam k).dec p ∉ Labels (j.beam k).o u := fun l =>
        ey (subset_closure ((j.echo_tubes n).mpr (Job.tube_tubes
          (((h.beam k).tube_iff a hu).mpr l))))
      rw [g, Function.comp_apply, dye, hz k _ ((h.beam k).mem a).1 ng, zero_smul]; rfl
  · rfl

lemma echo_band {u : ℝ} (hx : x ∈ v.exterior) (ht : x ∈ j.tubes u) :
    ∃ k n p, x = j.echo n p ∧ p ∈ v.band k u := by
  obtain ⟨k, n, e⟩ := ht
  exact ⟨k, n, _, (j.echo_echo_neg n x).symm, (v.echo_exterior h.deck _).mpr hx, e⟩

lemma weave_post (hw : w < W)
    {f : Branch → Tag j E} (hf : ∀ B, Proper v B late w (f B))
    (d : j.Id → ScalF)
    (hs : ∀ k x, CAt ⊤ (d k) x)
    (hz : ∀ k x, Label x → x ∉ Labels (j.beam k).o w → d k x = 0) :
    Cover v late w (weave (dye d ∘ f)) := by
  have offt {y} := h.weave_off (x := y) hw.le f d hz
  refine ⟨fun y hy => ?_, ?_, fun _ => offt⟩
  · by_cases q : y ∈ j.tubes w
    · obtain ⟨k, n, p, rfl, l⟩ := h.echo_band hy q
      have t : p ∈ leg v k (flank k p) w := ⟨l, rfl⟩
      have a : CAt ⊤ (dye d (f (flank k p)) k n) p :=
        ((hs k _).chain (h.atBand hw.le t.1).dec_reg).smul ((hf _).smooth _ _ _ t)
      refine CAt.congr ?_ (echo_germ n (h.weave_leg hw _ n t))
      apply CAt.chain _ (j.echo_reg _ _)
      rwa [j.echo_neg_echo]
    · exact CAt.congr contDiffAt_const (offt hy q)
  · unfold Scroll.Repeat
    split
    · next e =>
      intro y hy qt
      by_cases q : y ∈ j.tubes w
      · obtain ⟨k, n, p, rfl, l⟩ := h.echo_band hy q
        rw [j.echo_time] at qt
        rw [h.weave_eq _ n (h.atBand hw.le l).punct, Function.comp_apply, dye,
          ((hf (flank k p)).beat k p ⟨l, rfl⟩).before e n qt, smul_zero]
      · exact (offt hy q).eq_of_nhds
    · next e =>
      intro y hy m
      by_cases q : y ∈ j.tubes w
      · obtain ⟨k, n, p, rfl, l⟩ := h.echo_band hy q
        have a := ((hf (flank k p)).beat k p ⟨l, rfl⟩).again
          (Bool.eq_false_iff.mpr e)
        have z := (h.atBand hw.le l).punct
        rw [← Job.echo_add, h.weave_eq _ _ z, h.weave_eq _ _ z]
        simp only [Function.comp_apply, dye, a (m+n), a n]
      · exact (offt ((v.echo_exterior h.deck m).mpr hy) ((j.echo_tubes m).not.mpr q)).eq_of_nhds.trans
          (offt hy q).eq_of_nhds.symm

/-- On a positive leg width u, density promotes equality to
jet equality. Use for the width through which the dye left the
leg fields unchanged. -/
lemma stitch (hu : u ∈ Ioc 0 w) (hw : w < W)
    {f : Branch → Tag j E} {d : j.Id → ScalF}
    (cv : Cover v late w (weave (dye d ∘ f))) (hf : Proper v B late w (f B))
    (eq : ∀ k n p, p ∈ leg v k B u → f B k n p ≠ 0 → d k ((j.beam k).dec p) = 1) :
    Stitch v B u (f B) (weave (dye d ∘ f)) := by
  intro k n p hp
  apply JEq.of_closure
    ((cv.smooth _ ((v.echo_exterior h.deck n).mpr hp.1.1)).chain (j.echo_reg n p))
    (hf.smooth k n p (leg_mono hu.2 hp))
  refine closure_mono (interior_mono ?_) (h.leg_dense ⟨hu.1, hu.2.trans hw.le⟩ hp)
  intro y hy
  refine (h.weave_leg hw (dye d ∘ f) n (leg_mono hu.2 hy)).eq_of_nhds.trans ?_
  change _ • f B k n y = _
  by_cases z : f B k n y = 0
  · rw [z, smul_zero]
  · rw [eq k n y hy z, one_smul]

end Play

/-! ### Estimating a cover

In the tails transfer estimates in flight coordinates; through outgoing
legs only need unit estimates, by compactness even automatic classically.
-/

def Collar (v : j.Venue) (G : Gauge) (I : Set ℝ) (u : ℝ)
    (F : ℋ (Pt → E)) : Prop :=
  ∀ k (n : ℋ ℤ) (x : ℋ Pt),
    Ev (x ∈ leg v k .outgoing u ∧ j.echo n x 0 ∈ I) →
      G.Sym ⊤ (F ∘ j.echo n) x 1 1

namespace Play
variable (h : Play v)
include h

lemma collar_classic (hu : u ≤ W)
    {F : Pt → E} (cv : Cover v late u F) (l : ℝ) :
    Collar v ordinary (Iio l) u F := by
  intro k n x hx
  obtain ⟨y, hy, c⟩ := exists_cv_mem (h.leg_compact hu k) (hx.mono fun m => m.1)
  apply Sym.translate (v := X.cons (n * j.root.L) 0)
  refine j.sym_lid (h.exterior_dense h.deck) cv.smooth ?_
    (hx.mono fun m => ⟨(v.echo_exterior h.deck n).mpr m.1.1.1, m.2⟩)
    (n := -n) (y := y) ?_ ?_
  · have b := cv.beat
    unfold Scroll.Repeat at b
    split at b
    · exact .inr b
    · exact .inl b
  · change Cv (j.echo (-n) (j.echo n x)) y
    simpa only [Job.echo_neg_echo]
  · exact fun i => cv.smooth _ ((v.echo_exterior h.deck i).mpr hy.1.1)

lemma global_bounds (G : Gauge) (I : Set ℝ) (m : ℝ) (hu : u ≤ W)
    {F : ℋ (Pt → E)} (cv : Ev (Cover v late u F))
    (inRig : ∀ k (n : ℋ ℤ),
      v.RigBd G I k n u m (F ∘ j.echo n ∘ v.fly k))
    (outRig : Collar v G I u F) :
    Scroll.Bounds v (fun x => j.ρ x ^ m) G I F := by
  intro x hx
  by_cases e : Ev (x ∈ j.tubes u)
  swap
  · apply Sym.zero.congr
    evt [cv, hx, Ev.not_iff.mpr e] with cv hx e
    exact cv.off x hx.1 e
  obtain ⟨k, n, ey⟩ := Job.tubes_ev.mp e
  let y : ℋ Pt := j.echo (-n) x
  have mem : Ev (y ∈ v.band k u) := by
    evt [hx, ey]
    exact ⟨(v.echo_exterior h.deck _).mpr hx.1, ey⟩
  have time : Ev (j.echo n y 0 ∈ I) := by evt [hx]; simpa [y, Job.echo_echo_neg] using hx.2
  suffices s : G.Sym ⊤ (F ∘ j.echo n) y (j.cost y) (j.ρ y ^ m) by
    have q : G.Sym ⊤ (fun p => F (j.echo n (j.echo (-n) p))) x (j.cost y) (j.ρ y ^ m) :=
      Sym.translate (v := X.cons ((-n:ℤ) * j.root.L) 0) s
    simpa only [y, Job.echo_echo_neg, Job.echo_ρ, Job.echo_cost] using q
  by_cases d : Ev (flank k y = .outgoing)
  · have a : Ev (y ∈ leg v k .outgoing u) := mem.and d
    obtain ⟨p, hp, c⟩ := exists_cv_mem (h.leg_compact hu k) a
    obtain ⟨r, hr, cr⟩ := j.ρ_cv h.soundD hp.1.1.1.2 c
    have unit (s : ℝ) : G.Dom (1 : ℋ ℝ) (j.ρ y ^ s) :=
      ((cr.post (continuousAt_id.rpow_const (.inl hr.ne'))).lower_dom
        (Real.rpow_pos_of_pos hr s).ne').of_ordinary
    exact ((outRig k n y (a.and time)).mono (unit _)).cost fun l => by
      simp_rw [j.cost_rpow]
      exact unit _
  · refine (h.rig_iff hu).mp (inRig k n) y ?_
    evt [Ev.not_iff.mpr d, mem, time] with d mem time
    rw [Job.echo_time] at time
    exact ⟨⟨mem, by cases e : flank k y; exact e; exact False.elim (d e)⟩, time⟩

lemma bounds_of_tests (m : ℝ) (hw : w ≤ W) (hu : w ≤ u)
    {F : ℋ (Pt → E)} (cv : Ev (Cover v late w F))
    (inRig : ∀ k, v.RigTest K k u m (fun n => F ∘ j.echo n))
    (outRig : Collar v K.g univ w F) :
    Both K (Scroll.Bounds v (fun x => j.ρ x ^ m)) F := by
  refine ⟨h.global_bounds K.g univ m hw cv (fun k n z hz =>
    (inRig k).now n z (hz.mono fun e => rig_mono hu e)) outRig, ?_⟩
  have rig : Ev (∀ k, let f : Pt → E := F; ∀ l, ∀ n : ℋ ℤ,
      v.RigBd ordinary (Iio l) k n u m (f ∘ j.echo n ∘ v.fly k)) :=
    Ev.forall_finite.mpr fun k => (inRig k).classic
  evt [cv, rig]
  intro l
  exact h.global_bounds ordinary _ m hw (Ev.all cv)
    (fun k n z hz => rig k l n z (hz.mono fun e => rig_mono hu e))
    (h.collar_classic hw cv l)

end Play

def OutUnit (v : j.Venue) (K : Scale) (w : ℝ) (f : ℋ (Tag j E)) : Prop :=
  ∀ k (n : ℋ ℤ) (p : ℋ Pt), Ev (p ∈ leg v k .outgoing w) →
    K.g.Sym ⊤ (f k n) p 1 1

lemma collar_of {f : ℋ (Tag j E)} {F : ℋ (Pt → E)}
    (hs : Ev (Stitch v .outgoing w f F)) (ho : OutUnit v K w f) :
    Collar v K.g univ w F := by
  intro k n x hx
  have hy := hx.mono fun e => e.1
  exact silk_jet (ho k n x hy) (by evt [hs, hy]; exact hs k n x hy)

/-! Transfer in flight coordinates. At inner width w use stitches;
outside, only the zero germ. We state this on a general label leg to
handle also subtraction of the leading term in `Tracks`. -/

structure TwinJet (v : j.Venue) (k : j.Id) (w : ℝ)
    (f g : ℤ → Pt → E) : Prop where
  width : w ≤ W
  inner : ∀ n x, x ∈ leg v k .incoming w → JEq x ⊤ (f n) (g n)
  outer : ∀ n x, x ∈ leg v k .incoming W → x ∉ v.band k w →
    JEq x ⊤ (f n) 0

namespace Play
variable (h : Play v)
include h

lemma twin (hw : w ≤ W)
    {F : Pt → E} {f : Tag j E} (cv : Cover v late w F)
    (e : Stitch v .incoming w f F) (k : j.Id) :
    TwinJet v k w (fun n => F ∘ j.echo n) (f k) where
  width := hw
  inner n x hx := e k n x hx
  outer n x hx no := by
    have a := h.atBand le_rfl hx.1
    have he := (v.echo_exterior h.deck n).mpr hx.1.1
    exact JEq.of_eq ((cv.smooth _ he).chain (j.echo_reg n x))
      ((j.echo_reg n x).continuousAt.eventually (cv.off _ he (mt (a.tubes hw n) no)))

lemma twin_rig (hu : u ≤ W)
    {f g : ℋ (ℤ → Pt → E)} (he : Ev (TwinJet v i w f g))
    (n : ℋ ℤ) (z : ℋ Pt) {I : Set ℝ} (hz : Ev (z ∈ v.rig I i n u)) :
    Ev (JEq z ⊤ (f n ∘ v.fly i) 0) ∨
      Ev (z ∈ v.rig I i n w ∧ JEq z ⊤ (f n ∘ v.fly i) (g n ∘ v.fly i)) := by
  rw [← Ev.or_iff]
  evt [hz, he]
  have hz := rig_mono hu hz
  have a := h.atStrip le_rfl (strip_rig hz)
  have leg := h.fly_leg le_rfl a.strip_w
  by_cases m : v.fly i z ∈ v.band i w
  · have e := a.strip_of he.width m
    exact .inr ⟨⟨hz.1, e.2.1, hz.2.2⟩, (he.inner n _ ⟨m, leg.2⟩).pre a.reg⟩
  · exact .inl ((he.outer n _ leg m).pre a.reg)

lemma twin_bd (hu : u ≤ W)
    {f g : ℋ (ℤ → Pt → E)} (he : Ev (TwinJet v i w f g))
    (G : Gauge) (I : Set ℝ) (n : ℋ ℤ)
    (hg : v.RigBd G I i n w b (g n ∘ v.fly i)) :
    v.RigBd G I i n u b (f n ∘ v.fly i) := by
  intro z hz
  rcases h.twin_rig hu he n z hz with e|e
  · exact silk_jet Sym.zero e
  · exact silk_jet (hg z (e.mono fun a => a.1)) (e.mono fun a => a.2)

lemma twin_test (hu : u ≤ W)
    {f g : ℋ (ℤ → Pt → E)} (he : Ev (TwinJet v i w f g))
    (hg : v.RigTest K i w b g) : v.RigTest K i u b f := by
  refine ⟨fun n => h.twin_bd hu he _ _ n (hg.now n), ?_⟩
  evt [he, hg.classic] with he c
  exact fun l n => h.twin_bd hu (Ev.all he) _ _ n (c l n)

lemma twin_phase (hu : u ≤ W)
    {f g : ℋ (ℤ → ScalF)} (he : Ev (TwinJet v i w f g))
    (G : Gauge) (I : Set ℝ) (n : ℋ ℤ)
    (hg : v.RigPhase G I i n w (g n)) :
    v.RigPhase G I i n u (f n) := by
  refine ⟨h.twin_bd hu he _ _ _ hg.all, fun z hz => ?_⟩
  rcases h.twin_rig hu he n z hz with e|e
  · refine silk_jet Sym.zero ?_
    evt [e]
    rw [← show pd 0 (0 : ScalF) = fun _ => 0 by funext y; exact pd_const ..]
    exact e.pd 0 le_top
  · exact silk_jet (hg.time z (e.mono fun a => a.1))
      (e.mono fun a => a.2.pd _ le_top)

lemma twin_eik (hu : u ≤ W)
    {f g : ℋ (ℤ → ScalF)} (he : Ev (TwinJet v i w f g))
    (hg : v.RigEik K i w g) : v.RigEik K i u f := by
  refine ⟨fun n => h.twin_phase hu he _ _ n (hg.now n), ?_⟩
  evt [he, hg.classic] with he c
  exact fun l n => h.twin_phase hu (Ev.all he) _ _ n (c l n)

/-! ### Phase assembly

Dye and estimate right away: the taper is constant along rays.
In particular, use that pd 0 of the taper in flight coordinates
is zero; this preserves the improved time estimate. -/

lemma along_tail_sym (G : Gauge) {z : ℋ Pt}
    (hz : Ev (z ∈ strip v i W))
    (f : ScalF) (hf : ∀ x, CAt ⊤ f x) :
    G.Sym ⊤ (f ∘ (β).dec ∘ v.fly i) z 1 1 :=
  h.follow hz fun _ hx => (Safe.of_compact (labels_compact ..) hx).sym (fun _ _ => hf _)

lemma phaseDye (hw : w ≤ W) (d : ScalF) (hd : ∀ x, CAt ⊤ d x)
    (G : Gauge) (I : Set ℝ) (n : ℋ ℤ) {f : ℋ ScalF}
    (hf : v.RigPhase G I i n w f) :
    v.RigPhase G I i n w (fun x => d ((β).dec x) * f x) := by
  constructor
  · intro z hz
    have a := h.along_tail_sym G (hz.mono fun g => strip_rig (rig_mono hw g)) d hd
    simpa only [one_mul] using! a.mul (hf.all z hz)
  intro z hz
  have a := h.along_tail_sym G (hz.mono fun g => strip_rig (rig_mono hw g)) d hd
  have m := a.mul (hf.time z hz)
  simp only [one_mul] at m
  apply m.congr
  evt [hz, a.uc 1 le_top, (hf.all z hz).uc 1 le_top] with hz ca cf
  filter_upwards [ca.ev_nat, cf.ev_nat,
    h.along_tail_pd (strip_rig (rig_mono hw hz)) d] with y a c e
  exact (pd_mul 0 a.diff1 c.diff1).trans (by rw [e]; simp)

lemma phaseDye_test (hw : w ≤ W) (d : ScalF) (hd : ∀ x, CAt ⊤ d x)
    {f : ℋ (ℤ → ScalF)} (hf : v.RigEik K i w f) :
    v.RigEik K i w (fun n x => d ((β).dec x) * f n x) := by
  refine ⟨fun n => h.phaseDye hw d hd _ _ _ (hf.now n), ?_⟩
  evt [hf.classic] with c
  exact fun l n => h.phaseDye hw d hd _ _ _ (c l n)

lemma out_dye (hw : w ≤ W) (d : j.Id → ScalF) (hd : ∀ k x, CAt ⊤ (d k) x)
    {f : ℋ (Tag j E)} (hf : OutUnit v K w f) :
    OutUnit v K w (dye d f) := by
  intro k n x hx
  have s := Safe.of_compact (G := K.g) (h.leg_compact hw k) hx
  simpa only [one_mul] using!
    (s.sym (f := d k ∘ (j.beam k).dec)
      (fun y hy => (hd k _).chain (h.atBand hw hy.1).dec_reg)).smul (hf k n x hx)

lemma phaseClear (hw : w ≤ W)
    {F : ℋ ScalF} (cv : Ev (Cover v late w F))
    (hr : ∀ u ≤ W, ∀ k, v.RigEik K k u (fun n => F ∘ j.echo n))
    (ho : Collar v K.g univ w F) : ClearPhase v K F := by
  refine ⟨cv.mono fun g => g.smooth, ?_, ⟨fun k => (hr U h.four k).now, ?_⟩⟩
  · have eq : (fun x => j.ρ x ^ (0 : ℝ)) = 1 := funext fun _ => Real.rpow_zero _
    rw [← eq]
    refine h.bounds_of_tests 0 hw le_rfl cv (fun k => ?_) ho
    refine ⟨fun n => ((hr w hw k).now n).all, ?_⟩
    evt [(hr w hw k).classic] with c
    exact fun l n => (c l n).all
  · have e : Ev (∀ k, let f : ScalF := F; ∀ l, ∀ n : ℋ ℤ,
        v.RigPhase ordinary (Iio l) k n U (f ∘ j.echo n)) :=
      Ev.forall_finite.mpr fun k => (hr U h.four k).classic
    evt [e]
    exact fun l k => e k l

lemma weave_stitch (hw : w < W)
    {f : Branch → Tag j E}
    (sm : COn ⊤ (weave f) v.exterior) (B : Branch) :
    Stitch v B w (f B) (weave f) := by
  intro k n p hp
  exact JEq.of_eq ((sm _ ((v.echo_exterior h.deck n).mpr hp.1.1)).chain (j.echo_reg n p))
    (h.weave_leg hw f n hp)

/-- Scalar leg assembly. Solve at width w; only retain equations/data
at width b. Dye permits the small reservation of width, retaining
estimates even on wider packets. -/
lemma phase_post (hw : w < W) (hb : b ∈ Ioo 0 w)
    (f : ℋ (Branch → Tag j ℝ)) (hf : Ev (∀ B, Proper v B late w (f B)))
    (r : ∀ k, v.RigEik K k w (f .incoming k))
    (o : OutUnit v K w (f .outgoing)) :
    ∃ F : ℋ ScalF, ClearPhase v K F ∧
      Ev (Scroll.Repeat v late F ∧ ∀ B, Stitch v B b (f B) F) := by
  obtain ⟨a⟩ := shade j hb.2
  let g : ℋ (Branch → Tag j ℝ) := dye a.dye ∘ f
  let F : ℋ ScalF := weave g
  have cv : Ev (Cover v late w F) := by
    evt [hf]
    exact h.weave_post hw hf a.dye a.smooth (fun _ _ y z => (a.none _ _ y z).eq_of_nhds)
  have st (B) : Ev (Stitch v B w (g B) F) := by
    evt [cv]; exact h.weave_stitch hw cv.smooth _
  refine ⟨F, h.phaseClear hw.le cv (fun u hu k => ?_)
    (collar_of (st _) (h.out_dye hw.le _ a.smooth o)), ?_⟩
  · refine h.twin_eik hu ?_ (h.phaseDye_test hw.le _ (a.smooth k) (r k))
    evt [cv, st .incoming] with cv e
    exact h.twin hw.le cv e k
  · evt [cv, hf]
    refine ⟨cv.beat, fun B => h.stitch ⟨hb.1, hb.2.le⟩ hw cv (hf B) ?_⟩
    intro k n p hp _
    exact a.one k _ ((h.atBand (hb.2.trans hw).le hp.1).label_of hp.1)

end Play

/-! ### Aperture localization for amplitude assembly -/

def Missing (v : j.Venue) (a : ℝ) (F : Pt → E) : Prop :=
  ∀ x ∈ v.exterior, x ∉ v.rays a → F =ᶠ[𝓝 x] 0

lemma Missing.mono {F : Pt → E} (m : Missing v b F) (hb : b ≤ w) : Missing v w F := by
  intro x hx e; refine m x hx ?_
  rintro ⟨k, n, y, hy, eq⟩
  exact e ⟨k, n, y, cap_mono _ hb hy, eq⟩

lemma cap_taper (a : Hub) (hb : b < w) :
    ∃ d : ScalF, (∀ y, CAt ⊤ d y) ∧ (∀ y ∈ a.cap b, d y = 1) ∧
      (∀ y, Label y → y ∉ a.cap w → d =ᶠ[𝓝 y] 0) := by
  let r := fun y : Pt => max |y 0 - a.t| (len (X.tail y - a.d))
  obtain ⟨d, s, e, z⟩ := taper (d := r) (by unfold r; fun_prop) hb
  exact ⟨d, s, fun y hy => e y (max_le hy.2.1 hy.2.2),
    fun y l h => z y (lt_of_not_ge fun g => h ⟨l, max_le_iff.mp g⟩)⟩

/-- Localizing ambient germs by diagonalization. Keep any
internal specification P, e.g. agreement of jets on legs. -/
lemma aim_compact (P : ℋ ((Pt → E) → Prop))
    (hp : ∀ᶠ a in 𝓝[>] b, Ev (∃ F : Pt → E, P F ∧ Missing v a F)) :
    ∃ F : ℋ (Pt → E), Ev (P F) ∧ Aim v b F := by
  obtain ⟨a, ha, h⟩ := Spillover.extract _ (fun r => ∃ F, P F ∧ Missing v r F) hp.frequently
  obtain ⟨F, h⟩ := Ev.exists_iff.mp h
  refine ⟨F, h.mono (·.1), fun r hr => ?_⟩
  evt [h, ha.ev (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr))] with h e
  exact h.2.mono e

namespace Play
variable (h : Play v)
include h

lemma amp_weave (hw : w ∈ Ioo 0 W) (hb : b < w)
    (f : ℋ (Branch → Tag j E)) (hf : Ev (∀ B, Proper v B late w (f B)))
    (tight : ∀ B, Trim v B b w (f B)) :
    ∃ F : ℋ (Pt → E), Ev (Cover v late w F ∧ ∀ B, Stitch v B w (f B) F) ∧ Aim v b F := by
  refine aim_compact (fun F => Cover v late w F ∧ ∀ B, Stitch v B w (f B) F) ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with a ha
  obtain ⟨r, l, m⟩ := exists_between ha.1
  choose d s e z using fun k => cap_taper (v.hub k 0) m
  evt [hf, tight .incoming _ l, tight .outgoing _ l] with hf q t
  have cv := h.weave_post hw.2 hf d s (by
    intro k x lx no
    exact (z k x lx (fun c => no (labels_mono ha.2
      ((v.hub k 0).cap_subset_labels _ c)))).eq_of_nhds)
  refine ⟨_, ⟨cv, fun B => ?_⟩, ?_⟩
  · refine h.stitch ⟨hw.1, le_rfl⟩ hw.2 cv (hf B) ?_
    intro k n p hp nz
    apply e
    by_contra no; apply nz
    cases B
    · exact q k n p hp no
    · exact t k n p hp no
  · intro x hx no
    by_cases y : x ∈ j.tubes w
    swap
    · exact cv.off _ hx y
    obtain ⟨k, n, p, rfl, l⟩ := h.echo_band hx y
    have g := h.atBand hw.2.le l
    have ny := mt (g.ray_iff (ha.2.trans hw.2.le) n).mpr no
    have u := z k _ g.lab.1 ny
    apply echo_germ n (f := 0)
    refine (h.weave_leg hw.2 _ n (show p ∈ leg v k (flank k p) w from ⟨l, rfl⟩)).trans ?_
    exact (g.dec_reg.continuousAt.eventually u).mono fun p' q => by
      rw [Function.comp_apply, dye, q]; exact zero_smul _ _

/-! ### Base phase -/

lemma base_phase (K : Scale) :
    ∃ φ : ℋ ScalF, ClearPhase v K φ ∧
      Ev (Fundamental v φ ∧ Scroll.Repeat v false φ) := by
  have hw : 8*j.w < W := by linarith only [h.pos]
  have hb : U ∈ Ioo 0 (8*j.w) := by constructor <;> linarith only [h.pos]
  let f : Branch → Tag j ℝ := fun _ k _ => (j.beam k).phase
  have s (B) : Proper v B false (8*j.w) (f B) :=
    ⟨fun k _ _ hp => (h.beam k).phase_reg (h.atBand hw.le hp.1).punct,
      fun _ _ _ => ⟨by simp, fun _ _ => rfl⟩⟩
  have o : OutUnit v K (8*j.w) (f .outgoing) :=
    fun k n _ hx => (Safe.of_compact (h.leg_compact hw.le k) hx).sym
      ((s .outgoing).smooth k 0)
  have r : ∀ k, v.RigEik K k (8*j.w) (f .incoming k) := by
    intro k
    let g := fun x : Pt => x 0
    have gg : ∀ x, CAt ⊤ g x := fun _ => contDiffAt_pi.mp contDiffAt_id 0
    have rig (G : Gauge) (I : Set ℝ) (n : ℋ ℤ) :
        v.RigPhase G I k n (8*j.w) (j.beam k).phase := by
      constructor
      · intro z hz
        simp only [depthSize, Real.rpow_zero]
        exact h.along_tail_sym G (hz.mono fun e => rig_mono hw.le (strip_rig e)) g gg
      · intro z hz
        exact Sym.zero.congr (hz.mono fun e => h.along_tail_pd (rig_mono hw.le (strip_rig e)) g)
    exact ⟨rig _ _, Ev.all fun _ => rig _ _⟩
  obtain ⟨φ, c, d⟩ := h.phase_post hw hb (late := false) f (Ev.all s) r o
  refine ⟨φ, c, ?_⟩
  evt [d]
  refine ⟨fun k n x hx ht => ?_, d.1⟩
  let p := j.echo n x
  have hp : p ∈ leg v k (flank k p) U :=
    ⟨⟨(v.echo_exterior h.deck n).mpr hx, ht⟩, rfl⟩
  simpa only [p, Function.comp_apply, Job.echo_neg_echo] using (d.2 _ k (-n) p hp).value

end Play
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein
