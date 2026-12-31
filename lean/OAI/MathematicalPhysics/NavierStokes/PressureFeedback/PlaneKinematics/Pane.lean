module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Rotation
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Control through flag changes

Preserving nearly-internality, analyticity, and proximity.

For a shape plot we keep track of analytic reciprocals too
(`Pane`). Once rotating a pane, it suffices to prove the new
Q is analytic; its reciprocal is automatic. And the same
criterion lets us pass *tangent* plots too.

In a tiny tube around the reference pane, the new Q is
controlled using an elementary perturbation estimate through
the rational formulas (`FrameTag.rotate`). In particular
we keep its norm constant, hence can recover analyticity
from that of its reciprocal (`Pane.roll`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PlaneKinematics
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## Nearly-internal families -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
variable {g : X → Shape} {f : X → Flag} {b : X → Shear}

@[fun_prop] theorem Shape.niOn_Q (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x).Q) S := hg.fst.fst

@[fun_prop] theorem Shape.niOn_η (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x).η) S := hg.fst.snd

@[fun_prop] theorem Shape.niOn_D (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (g x).D) S := hg.snd

@[fun_prop] theorem Flag.niOn_x (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).x) S := hf.fst

@[fun_prop] theorem Flag.niOn_y (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).y) S := hf.snd

@[fun_prop] theorem Shear.niOn_flag (hb : NearlyInternalOn b S) :
    NearlyInternalOn (fun x => (b x).flag) S := hb.fst

@[fun_prop] theorem Shear.niOn_amp (hb : NearlyInternalOn b S) :
    NearlyInternalOn (fun x => (b x).amp) S := hb.snd

namespace Shape

variable {a b' : X → 𝓡 × 𝓡} (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b' S)
variable (hg : NearlyInternalOn g S) (hp : ∀ x ∈ S, (g x).Pos)

include ha hb in
private theorem niOn_bil {r s t : X → 𝓡} (hr : NearlyInternalOn r S)
    (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun x => bil (r x) (s x) (t x) (a x) (b' x)) S := by
  unfold bil; fun_prop

include hg hp ha hb

theorem niOn_gram : NearlyInternalOn (fun x => (g x).gram (a x) (b' x)) S := by
  have hq : ∀ x ∈ S, (g x).Q ≠ 0 := fun x hx => (hp x hx).1.ne'
  have hd : ∀ x ∈ S, (g x).D ≠ 0 := fun x hx => (hp x hx).2.ne'
  unfold gram gram22 gram12 gram11
  apply niOn_bil ha hb <;> fun_prop (disch := assumption)

theorem niOn_dgram {v : X → Shape} (hv : NearlyInternalOn v S) :
    NearlyInternalOn (fun x => (g x).dgram (v x) (a x) (b' x)) S := by
  have hq : ∀ x ∈ S, (g x).Q ≠ 0 := fun x hx => (hp x hx).1.ne'
  have hd : ∀ x ∈ S, (g x).D ≠ 0 := fun x hx => (hp x hx).2.ne'
  unfold dgram dgram22 dgram12 dgram11 gram12 gram11
  apply niOn_bil ha hb <;> fun_prop (disch := assumption)

end Shape

namespace Flag

@[fun_prop] theorem niOn_inv (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).inv) S := by
  unfold inv; fun_prop

variable (hf : NearlyInternalOn f S) (hd : ∀ x ∈ S, (f x).det = 1)
variable (hg : NearlyInternalOn g S) (hp : ∀ x ∈ S, (g x).Pos)
include hf hd hg hp

@[fun_prop] theorem niOn_rotate : NearlyInternalOn (fun x => (f x).rotate (g x)) S := by
  have hx := niOn_x hf
  have hy := niOn_y hf
  have hi := (Shape.niOn_gram hx hx hg hp).inv fun x hm =>
    (Shape.gram_pos (hp x hm) (x_ne (hd x hm))).ne'
  have hz := Shape.niOn_gram hx hy hg hp
  exact (hi.prod (hi.mul hz)).prod (Shape.niOn_D hg)

@[fun_prop] theorem niOn_drotate {v : X → Shape} (hv : NearlyInternalOn v S) :
    NearlyInternalOn (fun x => (f x).drotate (g x) (v x)) S := by
  have hx := niOn_x hf
  have hy := niOn_y hf
  have hi := Shape.niOn_Q (niOn_rotate hf hd hg hp)
  have hz := Shape.niOn_gram hx hy hg hp
  have hq := (hi.pow 2).neg.mul (Shape.niOn_dgram hx hx hg hp hv)
  have hη := (hq.mul hz).add (hi.mul (Shape.niOn_dgram hx hy hg hp hv))
  exact (hq.prod hη).prod (Shape.niOn_D hv)

end Flag
end

namespace Shape

variable {I : Set 𝓡} {e : 𝓡} (hI : OrdConnected I) (he : e ∈ I)
include hI he

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
variable {g : X → 𝓡 → Shape} (hg : NearlyInternalOn (fun p => g p.1 p.2) (S ×ˢ I))
include hg

theorem niOn_clock_joint : NearlyInternalOn (fun p => clock (g p.1) e p.2) (S ×ˢ I) :=
  (niOn_Q hg).intervalIntegral_joint hI he

theorem niOn_hor_joint {a : X → 𝓡} (ha : NearlyInternalOn a S) :
    NearlyInternalOn (fun p => hor (a p.1) e (g p.1) p.2) (S ×ˢ I) := by
  have hc := niOn_clock_joint hI he hg
  have ha' : NearlyInternalOn (fun p => a p.1)
    (S ×ˢ I) := ha.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)
  exact ((niOn_Q hg).prod ((niOn_η hg).add (ha'.mul hc))).prod (niOn_D hg)
end

theorem niOn_hor {g : 𝓡 → Shape} (hg : NearlyInternalOn g I) (a : 𝓡) :
    NearlyInternalOn (hor a e g) I :=
  ((niOn_Q hg).prod ((niOn_η hg).add
    ((NearlyInternalOn.const a).mul ((niOn_Q hg).intervalIntegral_right hI he)))).prod
    (niOn_D hg)

end Shape

/-! ## Agreement of shapes -/

namespace Shape

variable {g g' : 𝓡 → Shape} {I : Set 𝓡} {e : 𝓡}

lemma clock_agrees (i : I.OrdConnected) (he : e ∈ I) (agree : EqOn g g' I) :
    EqOn (clock g e) (clock g' e) I :=
  fun _ ht => intervalIntegral_congr fun _ hu => congrArg Q (agree (i.uIcc_subset he ht hu))

lemma hor_agrees (i : I.OrdConnected) (he : e ∈ I) (agree : EqOn g g' I) (L) :
    EqOn (hor L e g) (hor L e g') I := by
  intro t ht
  rw [hor, hor, agree ht, clock_agrees i he agree ht]

end Shape

/-! ## Analyticity -/

local notation "panel" => Icc (-1 : 𝓡) 1

lemma unit_cost {z : 𝓡} (hz : z ∈ panel) : ‖z‖ ≤ 1 := by
  simpa only [norm_abs_eq_norm, norm_one] using norm_mono (abs_nonneg _) (abs_le.mpr hz)

lemma unit_mem {z : 𝓡} (hz : ‖z‖ < 1) : z ∈ panel :=
  abs_le.mp (col_abs_lt zero_le_one (norm_one (α := 𝓡) ▸ hz)).le

lemma unit₀ : (0 : 𝓡) ∈ panel := unit_mem (by simp)

/-- One-variable shape disc including reciprocals. -/
structure Pane (g : 𝓡 → Shape) : Prop where
  disc : Disc g
  invQ : Disc fun z => (g z).Q⁻¹
  invD : Disc fun z => (g z).D⁻¹

namespace Pane

variable {g : 𝓡 → Shape} (h : Pane g)
include h

lemma congr {g'} (eq : EqOn g g' panel) : Pane g' :=
  ⟨h.disc.congr (fun _ hz => eq (unit_mem hz)),
    h.invQ.congr (fun _ hz => by rw [eq (unit_mem hz)]),
    h.invD.congr (fun _ hz => by rw [eq (unit_mem hz)])⟩

lemma Q : Disc (fun z => (g z).Q) := h.disc.fst.fst
lemma η : Disc (fun z => (g z).η) := h.disc.fst.snd
lemma D : Disc (fun z => (g z).D) := h.disc.snd
lemma r : Disc (fun z => (g z).r) := by simp only [Shape.r, div_eq_mul_inv]; exact h.Q.mul h.invD
lemma invr : Disc (fun z => (g z).r⁻¹) := by
  simp only [Shape.r, inv_div]
  simp only [div_eq_mul_inv]
  exact h.D.mul h.invQ

lemma gram₁₂ : Disc (fun z => (g z).gram12) := h.invQ.mul h.η
lemma gram₂₂ : Disc (fun z => (g z).gram22) :=
  (h.gram₁₂.mul h.η).add (h.Q.mul (h.invD.pow 2))

omit h in
lemma disc_bil {a b c : 𝓡 → 𝓡} (da : Disc a) (db : Disc b)
    (dc : Disc c) {x y : 𝓡 → 𝓡 × 𝓡} (dx : Disc x) (dy : Disc y) :
    Disc (fun z => Shape.bil (a z) (b z) (c z) (x z) (y z)) := by
  unfold Shape.bil; fun_prop

lemma gram {x y} (dx : Disc x) (dy : Disc y) :
    Disc (fun z => (g z).gram (x z) (y z)) :=
  disc_bil h.invQ h.gram₁₂ h.gram₂₂ dx dy

lemma dgram {v} (dv : Disc v) {x y} (dx : Disc x) (dy : Disc y) :
    Disc (fun z => (g z).dgram (v z) (x z) (y z)) := by
  have a : Disc (fun z => (g z).dgram11 (v z)) := (h.invQ.pow 2).neg.mul dv.fst.fst
  have b : Disc (fun z => (g z).dgram12 (v z)) := (a.mul h.η).add (h.invQ.mul dv.fst.snd)
  have c : Disc (fun z => (g z).dgram22 (v z)) :=
    ((b.mul h.η).add (h.gram₁₂.mul dv.fst.snd)).add
      ((dv.fst.fst.mul (h.invD.pow 2)).sub
        ((((Disc.const _).mul h.Q).mul (h.invD.pow 3)).mul dv.snd))
  exact disc_bil a b c dx dy

variable {f : 𝓡 → Flag} (df : Disc f)
include df

lemma reciprocal : Disc (fun z => ((f z).rotate (g z)).Q⁻¹) := by
  simp only [Flag.rotate, Shape.pack, Shape.Q, inv_inv]
  exact h.gram df.fst df.fst

lemma rotate (q : Disc (fun z => ((f z).rotate (g z)).Q)) :
    Pane (fun z => (f z).rotate (g z)) :=
  ⟨(q.prodMk (q.mul (h.gram df.fst df.snd))).prodMk h.D,
    h.reciprocal df, h.invD⟩

lemma drotate (q : Disc (fun z => ((f z).rotate (g z)).Q))
    {v} (dv : Disc v) :
    Disc (fun z => (f z).drotate (g z) (v z)) :=
  let a := (q.pow 2).neg.mul (h.dgram dv df.fst df.fst)
  (a.prodMk ((a.mul (h.gram df.fst df.snd)).add
    (q.mul (h.dgram dv df.fst df.snd)))).prodMk dv.snd

end Pane

lemma disc_inv_uniform {a : 𝓡 → 𝓡} (h : Disc a) {r : ℝ}
    (un : ∀ z ∈ panel, ‖a z‖ = r) : Disc (fun z => (a z)⁻¹) :=
  h.inv_of_norm_le (fun _ hz => by rw [un _ (unit_mem hz), un _ unit₀])

lemma Pane.auto {g} (h : Disc g) {q d}
    (uq : ∀ z ∈ panel, ‖(g z).Q‖ = q) (ud : ∀ z ∈ panel, ‖(g z).D‖ = d) :
    Pane g :=
  ⟨h, disc_inv_uniform h.fst.fst uq, disc_inv_uniform h.snd ud⟩

lemma Pane.roll {g} (h : Pane g) {f : 𝓡 → Flag} (df : Disc f) {q}
    (uq : ∀ z ∈ panel, ‖((f z).rotate (g z)).Q‖ = q) :
    Pane (fun z => (f z).rotate (g z)) := by
  refine h.rotate df ?_
  simpa only [inv_inv] using disc_inv_uniform (h.reciprocal df)
    (r := q⁻¹) (fun _ hz => by rw [norm_inv, uq _ hz])

/-! ## Perturbation estimates -/

/-- Price for a nominal/perturbed value pair (nominal first). When
multiplied by the radius this pays for the error. -/
structure PriceTag (ε K : ℝ) (x y : 𝓡) : Prop where
  size : ‖x‖ ≤ K
  error : ‖y - x‖ ≤ ε * K
  unit : ε ∈ Icc 0 1

variable {ε K H : ℝ}

namespace PriceTag

variable {x y a b : 𝓡} (p : PriceTag ε K x y)

lemma same (u : ε ∈ Icc 0 1) (h : ‖x‖ ≤ K) : PriceTag ε K x x :=
  ⟨h, by rw [sub_self]; trop [h, u.1], u⟩

include p

lemma mono (le : K ≤ H) : PriceTag ε H x y :=
  ⟨p.size.trans le, p.error.trans (mul_le_mul_of_nonneg_left le p.unit.1), p.unit⟩

lemma add (q : PriceTag ε H a b) : PriceTag ε (max K H) (x + a) (y + b) :=
  ⟨by trop [p.size, q.size], by
    rw [add_sub_add_comm]
    trop [p.size, q.size, p.error, q.error, p.unit.1], p.unit⟩

lemma mul (q : PriceTag ε H a b) : PriceTag ε (K * H) (x * a) (y * b) :=
  ⟨by trop [p.size, q.size], by
    rw [show y * b - x * a = (y - x) * b + x * (b - a) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    trop [p.size, q.size, p.error, q.error, p.unit.1, p.unit.2], p.unit⟩

lemma strict (small : ε * K ^ 2 < 1) (hx : 0 < x) (ix : ‖x⁻¹‖ ≤ K) :
    ‖y‖ = ‖x‖ ∧ 0 < y := by
  have : ‖x - y‖ < ‖x‖ := by
    rw [norm_sub_rev]
    trop [small, norm_pos_iff.mpr hx.ne', ix, p.error, p.unit.1]
  exact ⟨by trop [this], by simpa using (col_lt hx.le this)⟩

lemma inv (big : 1 ≤ K) (small : ε * K ^ 2 < 1) (hx : 0 < x) (ix : ‖x⁻¹‖ ≤ K) :
    PriceTag ε (K ^ 3) x⁻¹ y⁻¹ := by
  have h := p.strict small hx ix
  exact ⟨by trop [ix, big], by
    rw [inv_sub_inv h.2.ne' hx.ne', norm_div, norm_mul, norm_sub_rev]
    trop [ix, big, p.error, h.1, p.unit.1], p.unit⟩

end PriceTag

structure FrameTag (ε K : ℝ) (x y : Shape) : Prop where
  Q : PriceTag ε K x.Q y.Q
  η : PriceTag ε K x.η y.η
  D : PriceTag ε K x.D y.D
  iq : PriceTag ε K x.Q⁻¹ y.Q⁻¹
  id : PriceTag ε K x.D⁻¹ y.D⁻¹

namespace FrameTag

variable {x y : Shape} (p : FrameTag ε K x y)
include p

lemma mono (le : K ≤ H) : FrameTag ε H x y :=
  ⟨p.Q.mono le, p.η.mono le, p.D.mono le, p.iq.mono le, p.id.mono le⟩

lemma strict (s : ε * K ^ 2 < 1) (hx : x.Pos) :
    ‖y.Q‖ = ‖x.Q‖ ∧ ‖y.D‖ = ‖x.D‖ ∧ y.Pos :=
  let a := p.Q.strict s hx.1 p.iq.size
  let b := p.D.strict s hx.2 p.id.size
  ⟨a.1, b.1, a.2, b.2⟩

lemma error : ‖y - x‖ ≤ ε * K :=
  max_le (max_le p.Q.error p.η.error) p.D.error

lemma shift {a b} (c : PriceTag ε K a b) : FrameTag ε K (x.shift a) (y.shift b) :=
  ⟨p.Q, (p.η.add c).mono (max_le le_rfl le_rfl), p.D, p.iq, p.id⟩

variable (big : 1 ≤ K)
include big

lemma gram {a b} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) : PriceTag ε (K ^ 5) (x.gram a b) (y.gram a b) := by
  have xy := p.iq.mul p.η
  have yy := (xy.mul p.η).add (p.Q.mul (p.id.mul p.id))
  simp only [← sq] at yy
  rw [Prod.norm_def, max_le_iff] at ha hb
  have u := PriceTag.same p.Q.unit ha.1
  have v := PriceTag.same p.Q.unit ha.2
  have w := PriceTag.same p.Q.unit hb.1
  have z := PriceTag.same p.Q.unit hb.2
  exact (((p.iq.mul (u.mul w)).add (xy.mul ((u.mul z).add (v.mul w)))).add
    (yy.mul (v.mul z))).mono (by trop [big])

lemma rotate (small : ε * K ^ 10 < 1) {f : Flag} (hf : ‖f‖ ≤ K)
    (pos : (f.rotate x).Pos) (uq : ‖(f.rotate x).Q‖ ≤ K) :
    FrameTag ε (K ^ 20) (f.rotate x) (f.rotate y) := by
  rw [Prod.norm_def, max_le_iff] at hf
  have a : ‖f.x‖ ≤ K := hf.1
  have b : ‖f.y‖ ≤ K := hf.2
  have u := p.gram big a a
  have i := u.inv (by trop [big]) (by trop [big, small]) (inv_pos.mp pos.1)
    (uq.trans (by trop [big]))
  have le : K ≤ K ^ 20 := by trop [big]
  refine ⟨i.mono (by trop [big]), (i.mul (p.gram big a b)).mono (by trop [big]), p.D.mono le,
    ?_, p.id.mono le⟩
  simp only [Flag.rotate, Shape.pack, Shape.Q, inv_inv]
  exact u.mono (by trop [big])

omit p in
lemma entry (hx : x.Pos) (small : ε * K ^ 2 < 1)
    (norm : ‖x‖ ≤ K) (iq : ‖x.Q⁻¹‖ ≤ K) (id : ‖x.D⁻¹‖ ≤ K)
    (close : ‖y - x‖ ≤ ε) :
    FrameTag ε (K ^ 3) x y := by
  have u : 0 ≤ ε := (norm_nonneg _).trans close
  have he : ‖y - x‖ ≤ ε * K := close.trans (le_mul_of_one_le_right u big)
  have le : K ≤ K ^ 3 := by trop [big]
  have hu : ε ∈ Icc 0 1 := ⟨u, by trop [u, small, big]⟩
  simp only [Prod.norm_def, max_le_iff] at norm he
  have q : PriceTag ε K x.Q y.Q := ⟨norm.1.1, he.1.1, hu⟩
  have d : PriceTag ε K x.D y.D := ⟨norm.2, he.2, hu⟩
  exact ⟨q.mono le, PriceTag.mono ⟨norm.1.2, he.1.2, hu⟩ le, d.mono le,
    q.inv big small hx.1 iq, d.inv big small hx.2 id⟩

end FrameTag

end PressureFeedback.PlaneKinematics

end

end OAI.MathematicalPhysics.NavierStokes
