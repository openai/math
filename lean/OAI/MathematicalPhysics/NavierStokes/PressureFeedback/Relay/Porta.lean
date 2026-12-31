module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.InducedField
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Relay

open Filter Set Analysis.AsymptoticField MovingDomain
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]
public section
variable [param : Params]

/-- The div-curl condition, on fields through the same time collar. -/
structure Stitch (r : Desk) (b : ℝ) (Y m v : Tx → AsymptoticVector3) : Prop where
  impulse : r.Speed b m
  field : r.Speed b v
  core : ∀ z ∈ r.area b, z.2 ∉ r.core → m z = 0
  div : ∀ z ∈ r.area b,
    cdiv univ (freeze (fun p => (frame Y p).adjugate *ᵥ v p) z.1) z.2 = 0
  curl : ∀ z ∈ r.area b,
    ccurl univ (freeze (fun p => (frame Y p)ᵀ *ᵥ (m p - v p)) z.1) z.2 = 0

/-- All the price comparison we'll need for the small relabeling. -/
structure Match (r : Desk) (v u : Tx → AsymptoticVector3) : Prop where
  cost (C) : r.Le u C ↔ r.Le v C
  near {C} : r.Le v C → r.Le (u - v) (exp (-param.B 819) * C)

/-- Geometry and relaying through any sufficiently thin time collar. -/
structure Passes (e : Ship) (g : Deck) (b : ℝ) : Prop where
  clearance : e.Clearance g b
  relay {p l m v} :
    Candidate g b vert p l →
    Stitch g.toDesk b e.RY m v →
    (∀ z ∈ g.zone, z.2 ∉ g.core → v z = g.sect 0 (l.v g) z) →
    ∃ m' v',
      Stitch g.toDesk b e.CY m' v' ∧
      Notice g.toDesk p e.CY m' v' ∧
      Match g.toDesk m m' ∧ Match g.toDesk v v'

end

/-! ## Compact gluing and relabeling by notice transfer -/

namespace Porta

/-- The impulse and velocity at one time. -/
structure Fit (r : Desk) (Y m v : AsymptoticVector3 → AsymptoticVector3) : Prop where
  place : Place r.W Y
  momentum : RegularOn m r.W
  support : Inside r.W r.core m
  reg : RegularOn v r.W
  sol : ∀ x ∈ r.W, cdiv univ (fun z => (jacobianWithin univ Y z).adjugate *ᵥ v z) x = 0
  pot : ∀ x ∈ r.W, ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ (m z - v z)) x = 0

/-- One time of Notice. -/
structure Letter (r : Desk) (inc out Y m v : AsymptoticVector3 → AsymptoticVector3) : Prop where
  law : ∀ x ∈ r.W, v x = inc (Y x) + send r.W Y m (Y x)
  exterior : ∀ x ∉ Y '' r.W, send r.W Y m x = out x

section

variable {r : Desk} {inc out Y m v Z n w : AsymptoticVector3 → AsymptoticVector3}

theorem Fit.div (f : Fit r Y m v) (x) (hx : x ∈ r.W) : divAt Y v x = 0 := by
  have h := f.sol x hx
  rwa [piola_div (f.place.regAt hx) (f.place.det _ hx)
    (f.reg.regAt (f.place.nhds hx)), f.place.vol _ hx, one_mul] at h

theorem Fit.curl (f : Fit r Y m v) : EqOn (curlAt Y v) (curlAt Y m) r.W := by
  intro x hx
  have hn := f.place.nhds hx
  symm
  rw [← sub_eq_zero, ← curlAt_sub (f.momentum.regAt hn) (f.reg.regAt hn),
    ← f.place.curl_unpull ((f.momentum.sub f.reg).regAt hn) hx, f.pot _ hx, Matrix.mulVec_zero]

/-- Changing labels preserves fit and letter (assuming the obvious regularity/support). -/
theorem Fit.relabel (f : Fit r Y m v) (pl : Place r.W Z)
    (im : Z '' r.W = Y '' r.W) (mn : RegularOn n r.W) (hi : Inside r.W r.core n)
    (rw' : RegularOn w r.W)
    (rel : ∀ x ∈ r.W, ∃ y ∈ r.W, Z x = Y y ∧ n x = m y ∧ w x = v y) :
    Fit r Z n w ∧ ∀ a b, Letter r a b Y m v → Letter r a b Z n w := by
  -- The fields in physical variables are simply identical.
  have mp : put r.W Z n = put r.W Y m := pl.put_unique (by
    intro x hx
    obtain ⟨y, hy, e, e', _⟩ := rel x hx
    rw [e, e', f.place.put_apply hy]) (fun _ hn => put_off (im ▸ hn))
  have vp : put r.W Z w = put r.W Y v := pl.put_unique (by
    intro x hx
    obtain ⟨y, hy, e, _, e'⟩ := rel x hx
    rw [e, e', f.place.put_apply hy]) (fun _ hn => put_off (im ▸ hn))
  refine ⟨⟨pl, mn, hi, rw', ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, e, _⟩ := rel x hx
    rw [piola_div (pl.regAt hx) (pl.det _ hx) (rw'.regAt (pl.nhds hx)),
      ← pl.cdiv_put_image rw' hx, vp, e, f.place.cdiv_put_image f.reg hy, f.div _ hy, mul_zero]
  · intro x hx
    obtain ⟨y, hy, e, _⟩ := rel x hx
    have hn := pl.nhds hx
    rw [pl.curl_pull ((mn.sub rw').regAt hn) hx,
      curlAt_sub (mn.regAt hn) (rw'.regAt hn), ← pl.ccurl_put_image mn hx,
      ← pl.ccurl_put_image rw' hx, vp, mp, e, f.place.ccurl_put_image f.reg hy,
      f.place.ccurl_put_image f.momentum hy, f.curl hy, sub_self, Matrix.mulVec_zero]
  · intro a b l
    have e : send r.W Z n = send r.W Y m := by unfold send; rw [mp]
    refine ⟨?_, fun x hx => by rw [e]; exact l.exterior x (im ▸ hx)⟩
    intro x hx
    obtain ⟨y, hy, q, _, q'⟩ := rel x hx
    rw [q, q', e, l.law _ hy]

variable [NearlyInternal.ColKernelTheory]

theorem Fit.glow (f : Fit r Y m v) (ins : Inset r.W r.core) :
    send r.W Y m = glowAt r.W Y v := by
  rw [send, glowAt, ← NearlyInternal.cBs_ccurl (f.place.regular_put ins f.momentum f.support)
    (f.place.supp_put ins f.support), f.place.ccurl_put ins f.momentum f.support,
    f.place.put_congr (fun _ _ => rfl) f.curl]

/-- Compact modification preserves the incident/emission law. -/
theorem Letter.swap (l : Letter r inc out Y m v) (f : Fit r Y m v) (g : Fit r Z n w)
    (ins : Inset r.W r.core) (ho : IsOpen (r.W \ r.core))
    (agree : EqOn Z Y (r.W \ r.core)) (image : Z '' r.W = Y '' r.W)
    (same : EqOn w v (r.W \ r.core)) :
    Letter r inc out Z n w := by
  have vel : Velocity r.W r.core Y v (inc ∘ Y) := by
    refine ⟨f.place, f.reg, ins, ?_, f.div, ?_⟩
    · have back : Inside r.W r.core (curlAt Y m) := f.support.of_local ho
        fun _ _ he => (curlAt_congr .rfl he).trans (curlAt_const 0)
      exact back.congr f.curl
    · rw [← f.glow ins]; exact l.law
  obtain ⟨vel', eq⟩ := vel.modify (k := inc ∘ Z) subset_rfl ho g.place.reg agree
    g.place.vol g.reg same g.div (fun _ _ _ _ => congrArg inc)
  constructor
  · rw [g.glow ins]; exact vel'.velo
  · intro x hx
    rw [image] at hx
    rw [g.glow ins, eq (fun hy => hx (image_mono ins.sub hy)), ← f.glow ins, l.exterior x hx]

end

variable {r : Desk} {p : Post} {Y m v : Tx → AsymptoticVector3}

theorem notice_iff : Notice r p Y m v ↔ ∀ t ∈ r.span,
    Letter r (freeze p.inc t) (freeze p.out t) (freeze Y t) (freeze m t) (freeze v t) :=
  ⟨fun h t ht => ⟨h.velocity t ht, h.exterior t ht⟩,
    fun h => ⟨fun t ht => (h t ht).law, fun t ht => (h t ht).exterior⟩⟩

variable [Params] {b h : ℝ} {t : 𝓡}

theorem speedReg (ht : t ∈ r.sea b) (s : r.Speed b v) : RegularOn (freeze v t) r.W :=
  s.reg.comp ((RegularOn.const t).prod .id) (fun _ hx => ⟨ht, hx⟩)

theorem fitStitch (s : Stitch r b Y m v) (ht : t ∈ r.sea b) (pl : Place r.W (freeze Y t)) :
    Fit r (freeze Y t) (freeze m t) (freeze v t) where
  place := pl
  momentum := speedReg ht s.impulse
  support := inside_iff.mpr (fun x hx => s.core (t, x) ⟨ht, hx⟩)
  reg := speedReg ht s.field
  sol x hx := s.div (t, x) ⟨ht, hx⟩
  pot x hx := s.curl (t, x) ⟨ht, hx⟩

variable {e : Ship} {g : Deck} {l : Leaf}

theorem symbolReg {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] {f : Pt → E}
    (s : g.Symbol b h f) (ph : Regular g.phase) (ht : t ∈ g.sea b) (θ : Ang) :
    RegularOn (freeze (g.sect θ f) t) g.W :=
  s.reg.comp ((RegularOn.const t).prod (.prod .id ((ph.mono (subset_univ _)).add (.const θ))))
    (fun _ hx => ⟨ht, hx, trivial⟩)

/-- Fit for the time-slice data of a leaf, even before Notice. -/
theorem leafFit (ph : Regular g.phase) (cl : e.Clearance g b)
    (hk : g.Vector b h l.k) (ha : g.Vector b h l.a)
    (core : ∀ z ∈ g.labels b, z.2.1 ∉ g.core → l.k z = 0)
    (ht : t ∈ g.sea b)
    (free : ∀ x ∈ g.W, cdiv univ (freeze (g.sect 0 l.a) t) x = 0)
    (curl : ∀ x ∈ g.W, ccurl univ (freeze (g.sect 0 (l.grad g)) t) x = 0) :
    Fit g.toDesk (freeze (g.sect 0 g.leaf) t)
      (freeze (g.sect 0 (l.m g)) t) (freeze (g.sect 0 (l.v g)) t) := by
  let q (x : AsymptoticVector3) : Pt := (t, x, g.phase x + 0)
  have mem {x} (hx : x ∈ g.W) : q x ∈ g.labels b := ⟨ht, hx, trivial⟩
  have pl := cl.volume _ ht 0
  have jac {x} (hx : x ∈ g.W) : jacobianWithin univ (freeze (g.sect 0 g.leaf) t) x = g.F (q x) :=
    cl.jac 0 (x := (t, x)) ⟨ht, hx⟩
  have mat := symbolReg cl.F ph ht 0
  refine ⟨pl, mat.adjugate.transpose.mulVec (symbolReg hk.toSymbol ph ht 0), ?_,
    mat.mulVec (symbolReg ha.toSymbol ph ht 0), ?_, ?_⟩
  · refine inside_iff.mpr ?_
    intro x hx hn
    change l.m g (q x) = _
    rw [Leaf.m, core _ (mem hx) hn, Matrix.mulVec_zero]
  · intro x hx
    rw [← free _ hx]
    apply cdiv_congr
    filter_upwards [pl.nhds hx] with y hy
    rw [jac hy]
    change _ *ᵥ l.v g (q y) = l.a (q y)
    rw [Leaf.v, Matrix.mulVec_mulVec, Matrix.adjugate_mul, cl.det _ (mem hy), one_smul,
      Matrix.one_mulVec]
  · intro x hx
    rw [← curl _ hx]
    apply ccurl_congr
    filter_upwards [pl.nhds hx] with y hy
    rw [jac hy]
    change _ *ᵥ (l.m g (q y) - l.v g (q y)) = l.grad g (q y)
    rw [Matrix.mulVec_sub, Leaf.m, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.adjugate_mul, cl.det _ (mem hy), one_smul, Matrix.transpose_one, Matrix.one_mulVec]
    rfl

/-- Express cleared locations by choosing the right labels in true root coordinates. -/
structure Route (e : Ship) (g : Deck) (b : ℝ) (X : Tx → AsymptoticVector3) : Prop where
  place : ∀ t ∈ g.sea b, Place g.W (freeze e.RY t)
  image : ∀ t ∈ g.sea b, freeze e.RY t '' g.W = freeze e.CY t '' g.W
  whereAt : ∀ z ∈ g.area b, X z ∈ g.W ∧ e.CY z = e.RY (z.1, X z)
  outside : ∀ z ∈ g.area b, z.2 ∉ g.core → X z ∉ g.core
  take {f : Tx → AsymptoticVector3} : g.Speed b f →
    g.Speed b (f ∘ along X) ∧ Match g.toDesk f (f ∘ along X)

variable {X : Tx → AsymptoticVector3}

theorem agree (y : e.Yard g) (hp : e.Pose g b) (ht : t ∈ g.sea b) (θ) :
    EqOn (freeze (g.sect θ g.leaf) t) (freeze e.RY t) (g.W \ g.core) :=
  fun x hx => hp.agree _ ht x ⟨hx.1, fun h => hx.2 (y.lanes_core h)⟩ _

theorem Route.clear (d : Route e g b X)
    (ph : Regular g.phase) (y : e.Yard g) (hp : e.Pose g b) : e.Clearance g b := by
  have det (s) (hs : s ∈ g.sea b) (θ) (x) (hx : x ∈ g.W) :
      (jacobianWithin univ (freeze (g.sect θ g.leaf) s) x).det = 1 := by
    change (frame _ (s, x)).det = 1
    rw [hp.jac θ (show (s, x) ∈ g.area b from ⟨hs, hx⟩)]
    exact hp.det _ ⟨hs, hx, trivial⟩
  have both (s) hs θ := (d.place s hs).modify y.inset (symbolReg hp.leaf ph hs θ)
    (agree y hp hs θ) (det s hs θ)
  exact ⟨hp, fun s hs θ => (both s hs θ).1,
    fun s hs θ => (both s hs θ).2.1.trans (d.image s hs)⟩

theorem Route.carry (d : Route e g b X) (hp : e.Pose g b)
    (s : Stitch g.toDesk b e.RY m v) (n : Notice g.toDesk p e.RY m v) :
    ∃ m' v', Stitch g.toDesk b e.CY m' v' ∧ Notice g.toDesk p e.CY m' v' ∧
      Match g.toDesk m m' ∧ Match g.toDesk v v' := by
  obtain ⟨hm, mm⟩ := d.take s.impulse
  obtain ⟨hv, mv⟩ := d.take s.field
  have core (z) (hz : z ∈ g.area b) (hn : z.2 ∉ g.core) : (m ∘ along X) z = 0 :=
    s.core (z.1, X z) ⟨hz.1, (d.whereAt z hz).1⟩ (d.outside z hz hn)
  have both (τ) ht := (fitStitch s ht (d.place τ ht)).relabel (hp.place τ ht)
    (d.image τ ht).symm (speedReg ht hm)
    (inside_iff.mpr fun x hx => core (τ, x) ⟨ht, hx⟩)
    (speedReg ht hv) (fun x hx => by
      obtain ⟨k, l⟩ := d.whereAt (τ, x) ⟨ht, hx⟩
      exact ⟨_, k, l, rfl, rfl⟩)
  exact ⟨_, _, ⟨hm, hv, core,
    fun z hz => (both _ hz.1).1.sol _ hz.2, fun z hz => (both _ hz.1).1.pot _ hz.2⟩,
    notice_iff.mpr fun τ ht =>
      (both τ (g.span_subset_sea b ht)).2 _ _ (notice_iff.mp n τ ht),
    mm, mv⟩

/-- Notice transfers across a core modification of the leaf. -/
theorem letterLeaf [NearlyInternal.ColKernelTheory]
    (ph : Regular g.phase) (y : e.Yard g) (cl : e.Clearance g b)
    (c : Candidate g b h p l)
    (fit : ∀ τ ∈ g.sea b, Fit g.toDesk (freeze Y τ) (freeze m τ) (freeze v τ))
    (im : ∀ τ ∈ g.sea b, freeze Y τ '' g.W = freeze (g.sect 0 g.leaf) τ '' g.W)
    (agr : ∀ τ ∈ g.sea b, EqOn (freeze Y τ) (freeze (g.sect 0 g.leaf) τ) (g.W \ g.core))
    (same : ∀ z ∈ g.zone, z.2 ∉ g.core → v z = g.sect 0 (l.v g) z) :
    Notice g.toDesk p Y m v := by
  apply notice_iff.mpr
  intro τ ht
  have hh := g.span_subset_sea b ht
  have fit0 := leafFit ph cl c.k c.a c.core hh (c.div _ _ hh) (c.curl _ _ hh)
  exact (notice_iff.mp c.note _ ht).swap fit0 (fit τ hh) y.inset
    (y.space.isOpen.sdiff y.core.isClosed) (agr τ hh) (im τ hh)
    (fun x hx => same (τ, x) ⟨ht, hx.1⟩ hx.2)

/-- Thus relay via true root by two transfers:
leaf → true root by core modification; true root → cleared by relabeling. -/
theorem Route.passes [NearlyInternal.ColKernelTheory] (d : Route e g b X)
    (ph : Regular g.phase) (y : e.Yard g) (hp : e.Pose g b) : Passes e g b := by
  have cl := d.clear ph y hp
  refine ⟨cl, ?_⟩
  intro q k a w c s same
  apply d.carry hp s
  exact letterLeaf ph y cl c
    (fun τ ht => fitStitch s ht (d.place τ ht))
    (fun τ ht => (d.image τ ht).trans (cl.image τ ht 0).symm)
    (fun _ ht => (agree y hp ht 0).symm) same

end Porta

open Porta in
/-- Swap in a new pair of fields satisfying the div-curl conditions.
Then the notice still holds because the position is the same, the velocity
is the same off the core, and the difference of velocities in physical space
is the projection of the difference of momenta. -/
public theorem Candidate.swap [NearlyInternal.ColKernelTheory]
    [Params] {e : Ship} {g : Deck} {b h h' p l}
    (l' : Leaf) :
    Regular g.phase → e.Yard g → e.Clearance g b →
    Candidate g b h p l →
    g.Vector b h' l'.k →
    g.Vector b h' l'.a →
    (∀ z ∈ g.labels b, z.2.1 ∉ g.core → l'.k z = 0) →
    (∀ θ, ∀ t ∈ g.sea b, ∀ x ∈ g.W,
      cdiv univ (MovingDomain.freeze (g.sect θ l'.a) t) x = 0) →
    (∀ θ, ∀ t ∈ g.sea b, ∀ x ∈ g.W,
      ccurl univ (MovingDomain.freeze (g.sect θ (l'.grad g)) t) x = 0) →
    (∀ t ∈ g.span, ∀ x ∈ g.W \ g.core, ∀ θ,
      l.a (t, x, θ) = l'.a (t, x, θ)) →
    Candidate g b h' p l' := by
  intro ph y cl c hk ha core free curl same
  refine ⟨hk, ha, core, free, curl, ?_⟩
  refine letterLeaf ph y cl c
    (fun _ ht => leafFit ph cl hk ha core ht (free _ _ ht) (curl _ _ ht))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) ?_
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hn
  exact congrArg (fun a => g.F (t, x, g.phase x + 0) *ᵥ a) (same t ht x ⟨hx, hn⟩ _).symm

namespace Porta
open Filter Metric

/-!
## Clearance by small relabeling

We can match the true-root and cleared placements by a small shift. We
obtain it at each individual spacetime label by the ball inverse theorem,
then realize the matching in the spacetime symbol class by Newton iteration
with frozen Jacobian. This gives us the route back from replay to the cleared
desk.
-/

variable [p : Params]

/-! ### Costs under small shifts -/

section

abbrev radius := exp (-p.B 819.5)
abbrev width := exp (-vert)

/-- What we use of the workspace geometry. -/
structure Dock (r : Desk) (b : ℝ) : Prop where
  span : r.full b
  op : IsOpen r.W
  thick : JetThick (r.area b) (dirs b vert)
  ball {x} : x ∈ r.W → closedBall x radius ⊆ r.W
  outside {x} : x ∉ r.core → closedBall x radius ⊆ r.coreᶜ

variable {r : Desk} {b : ℝ}

/-- Desk symbol with given cost. -/
structure Meter (r : Desk) (b : ℝ) (f : Tx → AsymptoticVector3) (C : ℝ) : Prop where
  reg : RegularOn f (r.area b)
  jet : ∀ z ∈ r.area b, JetBound (dirs b vert) f z C

/-- A small displacement of the label basepoint. -/
abbrev Slip (r : Desk) (b : ℝ) (u : Tx → AsymptoticVector3) := Meter r b u radius

def push (u : Tx → AsymptoticVector3) (z : Tx) : AsymptoticVector3 := z.2 + u z

theorem Slip.zero : Slip r b (fun _ => 0) :=
  ⟨.const _, fun _ _ => (JetBound.const _).mono (norm_zero.trans_le (Real.exp_pos _).le)⟩

variable {u : Tx → AsymptoticVector3}

namespace Slip

theorem small (h : Slip r b u) {z} (hz : z ∈ r.area b) : ‖u z‖ ≤ radius :=
  (h.jet z hz).norm

theorem dist (h : Slip r b u) {z} (hz : z ∈ r.area b) :
    push u z ∈ closedBall z.2 radius := by
  rw [push, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact h.small hz

theorem landed (h : Slip r b u) (d : Dock r b) {z} (hz : z ∈ r.area b) : push u z ∈ r.W :=
  d.ball hz.2 (h.dist hz)

theorem maps (h : Slip r b u) (d : Dock r b) :
    MapsTo (along (push u)) (r.area b) (r.area b) :=
  fun _ hz => ⟨hz.1, h.landed d hz⟩

theorem of_speed (d : Dock r b) (s : r.Speed b u)
    (m : ∀ z ∈ r.area b, ‖u z‖ ≤ radius) : Slip r b u :=
  ⟨s.reg, s.sharp d.op d.thick m⟩

end Slip

theorem Slip.limit (d : Dock r b) {v : ℕ → Tx → AsymptoticVector3} (ok : ∀ n, Slip r b (v n))
    (lim : TendstoUniformlyOn v u atTop (r.area b)) : Slip r b u := by
  obtain ⟨reg, j, _⟩ := regularOn_limit_cjet (r.isOpen_area d.op b) dirs_nhds d.thick.step
    (fun n => (ok n).reg) (fun n => (ok n).jet) lim
  exact ⟨reg, j⟩

variable [Separated p]

theorem Dock.yard {e : Ship} {g : Deck} (y : e.Yard g) (hb : g.full b) :
    Dock g.toDesk b where
  span := hb
  op := y.space.isOpen
  thick := y.thick (by separate) b
  ball := by
    intro x hx z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    simpa using y.rim x hx (z - x) (dirs_space hz (by separate) (by separate))
  outside := by
    intro x hx z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    simpa using y.core.compl x hx (z - x) (dirs_space hz (by separate) (by separate))

theorem Slip.map (h : Slip r b u) {z} (hz : z ∈ r.area b) :
    PositiveOrderJetBound (dirs b vert) (along (push u)) z (dirs b vert) := by
  have q : PositiveOrderJetBound (dirs b vert) (fun a => (0, u a)) z (dirs b vert) := by
    refine ((PositiveOrderJetBound.const 0 (mem_singleton 0)).prod (h.jet z hz).map).mono ?_
    rintro ⟨_, v⟩ ⟨rfl, hv⟩
    exact dirs_space (a := p.B 819.5) hv (by separate) (by separate)
  rw [show along (push u) = fun a => a + (0, u a) by
    ext <;> simp [along, push]]
  exact (PositiveOrderJetBound.id zero_mem_dirs subset_rfl).add q (fun _ ha _ => dirs_add ha)

variable {f : Tx → AsymptoticVector3} {C : ℝ}

theorem Slip.pull (h : Slip r b u) (d : Dock r b) (s : r.Speed b f) :
    r.Speed b (f ∘ along (push u)) where
  reg := s.reg.comp (.prod RegularOn.id.fst (RegularOn.id.snd.add h.reg)) (h.maps d)
  jet := s.jet.imp fun _ j _ hz => (j _ (h.maps d hz)).comp (h.map hz)

namespace Meter

omit [Separated p] in
theorem speed (m : Meter r b f C) : r.Speed b f :=
  ⟨m.reg, C, m.jet⟩

omit [Separated p] in
theorem of_le (d : Dock r b) (s : r.Speed b f) (c : r.Le f C) :
    Meter r b f C :=
  ⟨s.reg, s.sharp d.op d.thick (s.extrapolate d.span c)⟩

theorem slice (m : Meter r b f C) {t} (ht : t ∈ r.sea b) :
    RegularOn (freeze f t) r.W ∧ ∀ x ∈ r.W,
      JetBound (closedBall 0 width) (freeze f t) x C := by
  refine ⟨speedReg ht m.speed, ?_⟩
  intro x hx
  apply (m.jet (t, x) ⟨ht, hx⟩).comp (f := Prod.mk t)
  have zero : (0 : AsymptoticVector3) ∈ closedBall 0 width := mem_closedBall_self (Real.exp_pos _).le
  refine ((PositiveOrderJetBound.const t (mem_singleton 0)).prod (.id zero subset_rfl)).mono ?_
  rintro ⟨_, v⟩ ⟨rfl, hv⟩
  exact dirs_space (mem_closedBall_zero_iff.mp hv) le_rfl (by separate)

theorem frameJet (m : Meter r b f C) {z} (hz : z ∈ r.area b) :
    JetBound (dirs b vert) (frame f) z (C / width) := by
  let s := cpowN (-vert)
  have ns : ‖s‖ = width := norm_cpowN _
  rw [← ns]
  have j := m.jet z hz
  refine JetBound.of_entry (div_nonneg j.nonneg (norm_nonneg _)) fun i k => ?_
  have hd : s • ((0 : 𝓡), asymptoticUnitVec k) ∈ dirs b vert := by
    rw [Prod.smul_mk, smul_zero]
    apply dirs_space _ le_rfl (by separate)
    rw [norm_smul, ns, norm_asymptoticUnitVec, mul_one]
  refine ((j.dirDerivWithin_of_smul_mem (cpowN_pos _).ne' hd).apply i).congr ?_
  filter_upwards [j.reg.eventually] with a ha
  exact frame_apply ha i k

end Meter

theorem Slip.matches (h : Slip r b u) (d : Dock r b) (s : r.Speed b f)
    (surj : ∀ t ∈ r.sea b, SurjOn (freeze (push u) t) r.W r.W) :
    Match r f (f ∘ along (push u)) where
  cost C := by
    constructor
    · rintro hc ⟨t, x⟩ ⟨ht, hx⟩
      obtain ⟨y, hy, rfl⟩ := surj t (r.span_subset_sea b ht) hx
      exact hc (t, y) ⟨ht, hy⟩
    · exact fun hc z hz => hc _ ⟨hz.1, h.landed d (r.zone_subset_area b hz)⟩
  near {A} c := by
    intro z hz
    have za := r.zone_subset_area b hz
    obtain ⟨reg, j⟩ := (Meter.of_le d s c).slice za.1
    have dist := h.dist za
    have self : z.2 ∈ closedBall z.2 radius := mem_closedBall_self (Real.exp_pos _).le
    refine (reg.lip_of_cjet d.op
      (fun _ ht => d.ball za.2 (segment_closedBall self dist ht))
      (Real.exp_pos _) j).trans ?_
    rw [mem_closedBall, dist_eq_norm] at dist
    trop [dist, (j _ za.2).nonneg]

end

/-! ### The matching -/

abbrev size := exp vert
abbrev tiny := exp (-p.B 820)
abbrev fee := (size / width) ^ 2
abbrev ratio := fee * (radius * (size / width / width))

omit [Scale] in
theorem ratio_nonneg : 0 ≤ ratio := by trop []

/-- For source Y and target Z, try matching Y(t, x) by Z(t, x+u). -/
structure Search (r : Desk) (b : ℝ) (Y Z : Tx → AsymptoticVector3) : Prop where
  dock : Dock r b
  src : Meter r b Y size
  tgt : Meter r b Z size
  vol : ∀ z ∈ r.area b, (frame Z z).det = 1
  close : ∀ z ∈ r.area b, ‖Y z - Z z‖ ≤ tiny

structure Hit (Y Z : Tx → AsymptoticVector3) (z : Tx) (x : AsymptoticVector3) : Prop where
  near : x ∈ closedBall z.2 radius
  eq : Z (z.1, x) = Y z

variable [Separated p]

omit [Scale] in
theorem small : ratio < 1 := by trop []

namespace Search

variable {r : Desk} {b : ℝ} {Y Z : Tx → AsymptoticVector3}

variable (s : Search r b Y Z) {z : Tx} (hz : z ∈ r.area b)

include s hz

omit [Separated p] in
theorem det : (jacobianWithin univ (freeze Z z.1) z.2).det ≠ 0 :=
  (s.vol _ hz).trans_ne one_ne_zero

theorem lower (v) :
    ‖v‖ ≤ fee * ‖dirDerivWithin univ v (freeze Z z.1) z.2‖ :=
  ((s.tgt.slice hz.1).2 _ hz.2).dirDerivWithin_lower (Real.exp_pos _) (s.det hz)
    (by
      change ‖(frame Z z).det‖⁻¹ * fee ≤ fee
      rw [s.vol _ hz, norm_one, inv_one, one_mul]) v

/-- Pointwise match within the ball, by a local inverse theorem. -/
theorem find : ∃ x, Hit Y Z z x := by
  obtain ⟨reg, j⟩ := s.tgt.slice hz.1
  have bound : fee * dist (Y z) (freeze Z z.1 z.2) ≤ radius := by
    rw [dist_eq_norm]
    change fee * ‖Y z - Z z‖ ≤ radius
    trop [s.close z hz]
  obtain ⟨x, hx, e⟩ := reg.fill_closedBall s.dock.op j (Real.exp_pos _) (s.dock.ball hz.2)
    (sq_nonneg _) (surjective_dirDerivWithin (s.det hz)) (s.lower hz) small bound
  exact ⟨x, hx, e⟩

/-- The contraction estimate behind `find`, to reuse for regularity via
uniform convergence of the Newton iteration. -/
theorem improve {x v} (h : Hit Y Z z x) (hv : v ∈ closedBall z.2 radius) :
    dist x (v + (frame Z z).adjugate *ᵥ (Y z - Z (z.1, v))) ≤ ratio * dist x v := by
  obtain ⟨reg, j⟩ := s.tgt.slice hz.1
  have app := reg.approx_closedBall s.dock.op j (Real.exp_pos _) (s.dock.ball hz.2) hv h.near
  rw [dist_eq_norm, sub_add_eq_sub_sub]
  refine (s.lower hz _).trans ?_
  rw [← jacobianWithin_mulVec]
  change fee * ‖frame Z z *ᵥ _‖ ≤ _
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_adjugate, s.vol _ hz,
    one_smul, Matrix.one_mulVec, ← h.eq, norm_sub_rev]
  rw [ratio, mul_assoc fee, dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← jacobianWithin_mulVec] at app
  exact app

theorem unique {x v} (h : Hit Y Z z x) (k : Hit Y Z z v) : x = v := by
  have bound := s.improve hz h k.near
  rw [k.eq, sub_self, Matrix.mulVec_zero, add_zero] at bound
  by_contra ne
  exact (mul_lt_of_lt_one_left (dist_pos.mpr ne) small).not_ge bound

omit hz

def step (Y Z : Tx → AsymptoticVector3) (v : Tx → AsymptoticVector3) : Tx → AsymptoticVector3 :=
  fun z => v z + (frame Z z).adjugate *ᵥ (Y z - Z (z.1, push v z))

/-- The step with frozen Jacobian preserves symbolic structure. -/
theorem step_speed {v} (a : Slip r b v) : r.Speed b (step Y Z v) := by
  have f := s.src.speed.sub (a.pull s.dock s.tgt.speed)
  have adj := (s.tgt.reg.frame (r.isOpen_area s.dock.op b)).adjugate
  obtain ⟨_, j⟩ := f.jet
  exact ⟨a.reg.add (adj.mulVec f.reg), _,
    fun w hw => (a.jet w hw).add ((s.tgt.frameJet hw).adjugate.mulVec (j w hw))⟩

/-- Realize pointwise ball matching in the symbol class, via Newton iteration. -/
theorem solve :
    ∃ u, Slip r b u ∧ ∀ w ∈ r.area b, Hit Y Z w (push u w) := by
  choose! X ok using fun z hz => s.find (z := z) hz
  let v n := (step Y Z)^[n] (fun _ => (0 : AsymptoticVector3))
  have induction (n) : Slip r b (v n) ∧ ∀ w ∈ r.area b,
      dist (X w) (push (v n) w) ≤ ratio ^ n * radius := by
    induction n with
    | zero =>
      refine ⟨.zero, fun w hw => ?_⟩
      change dist _ (w.2 + 0) ≤ _
      rw [add_zero, pow_zero, one_mul]
      exact (ok w hw).near
    | succ n ih =>
      rw [show v (n + 1) = step Y Z (v n) from Function.iterate_succ_apply' ..]
      have estimate (w) (hw : w ∈ r.area b) :
          dist (X w) (push (step Y Z (v n)) w) ≤ ratio ^ (n + 1) * radius := by
        rw [push, step, ← add_assoc, pow_succ', mul_assoc]
        exact (s.improve hw (ok w hw) (ih.1.dist hw)).trans
          (mul_le_mul_of_nonneg_left (ih.2 w hw) ratio_nonneg)
      -- Upgrade speed to slip at the new iterate, using the distance estimate.
      refine ⟨Slip.of_speed s.dock (s.step_speed ih.1) ?_, estimate⟩
      intro w hw
      have near : dist (push (step Y Z (v n)) w) w.2 ≤ radius := by
        refine (IsUltrametricDist.dist_triangle_max _ (X w) _).trans (max_le ?_ (ok w hw).near)
        rw [dist_comm]
        exact (estimate w hw).trans (mul_le_of_le_one_left (Real.exp_pos _).le
          (pow_le_one₀ ratio_nonneg small.le))
      rwa [push, dist_eq_norm, add_sub_cancel_left] at near
  let u w := X w - w.2
  have eqn w : push u w = X w := add_sub_cancel ..
  refine ⟨u, Slip.limit s.dock (fun n => (induction n).1) ?_,
    fun w hw => by rw [eqn]; exact ok _ hw⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_nonneg small).mul_const radius
  rw [zero_mul] at lim
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn w hw
  rw [← dist_add_left w.2, show w.2 + u w = X w from eqn w]
  exact ((induction n).2 w hw).trans_lt hn

omit [Separated p] in
theorem reverse (hv : ∀ w ∈ r.area b, (frame Y w).det = 1) :
    Search r b Z Y :=
  ⟨s.dock, s.tgt, s.src, hv, fun w hw => (norm_sub_rev ..).trans_le (s.close w hw)⟩

/-- If Y is a placement, surjectivity of the relabeling follows from
reversing the matching direction (pointwise existence suffices). This
also keeps Z injective. -/
theorem matchUp (pl : ∀ t ∈ r.sea b, Place r.W (freeze Y t)) :
    ∃ u, Slip r b u ∧ ∀ t ∈ r.sea b,
      SurjOn (freeze (push u) t) r.W r.W ∧
      EqOn (freeze Y t) (freeze Z t ∘ freeze (push u) t) r.W ∧
      Place r.W (freeze Z t) ∧
      freeze Z t '' r.W = freeze Y t '' r.W := by
  have back := s.reverse (fun _ hz => (pl _ hz.1).vol _ hz.2)
  obtain ⟨u, a, h⟩ := s.solve
  refine ⟨u, a, fun t ht => ?_⟩
  let X := freeze (push u) t
  have surj : SurjOn X r.W r.W := by
    intro x hx
    obtain ⟨y, k⟩ := back.find (z := (t, x)) ⟨ht, hx⟩
    have hy := s.dock.ball hx k.near
    have close : dist x y ≤ radius := (dist_comm ..).trans_le k.near
    exact ⟨y, hy, s.unique ⟨ht, hy⟩ (h (t, y) ⟨ht, hy⟩) ⟨close, k.eq.symm⟩⟩
  have eqn : EqOn (freeze Y t) (freeze Z t ∘ X) r.W :=
    fun x hx => (h (t, x) ⟨ht, hx⟩).eq.symm
  have pl' := pl t ht
  refine ⟨surj, eqn, Place.build pl'.op (s.tgt.slice ht).1 ?_
    (fun x hx => s.vol (t, x) ⟨ht, hx⟩), ?_⟩
  · intro x hx y hy e
    obtain ⟨x', hx', rfl⟩ := surj hx
    obtain ⟨y', hy', rfl⟩ := surj hy
    exact congrArg X (pl'.inj hx' hy' ((eqn hx').trans (e.trans (eqn hy').symm)))
  · have im : X '' r.W = r.W :=
      subset_antisymm (image_subset_iff.mpr fun x hx =>
        a.landed s.dock (z := (t, x)) ⟨ht, hx⟩) surj
    rw [eqn.image_eq, image_comp, im]

end Search

/-- Geometry and relay for sufficiently thin time collars. -/
public theorem passes [NearlyInternal.ColKernelTheory] (e : Ship) (g : Deck) :
    Regular g.phase → g.start < g.stop → e.Yard g → (∃ b, e.Pose g b) →
    ∀ᶠ b in Filter.atTop, Passes e g b := by
  intro ph hl y existsPose
  obtain ⟨b₀, hp⟩ := existsPose
  filter_upwards [eventually_ge_atTop b₀, g.eventually_full hl] with b hb span
  have pose := hp.mono hb
  have d := Dock.yard y span
  have ry : g.Le e.RY size := by
    intro z hz
    rw [← sub_add_cancel (e.RY z) (e.CY z)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((pose.tiny z hz).trans (by trop [])) (pose.cy_le z hz))
  have tiny := (pose.ry.sub pose.cy).extrapolate span pose.tiny
  have s : Search g.toDesk b e.CY e.RY :=
    ⟨d, Meter.of_le d pose.cy pose.cy_le, Meter.of_le d pose.ry ry, pose.vol,
      fun z hz => (norm_sub_rev ..).trans_le (tiny z hz)⟩
  obtain ⟨u, a, h⟩ := s.matchUp pose.place
  suffices r : Route e g b (push u) from r.passes ph y pose
  exact {
    place t ht := (h t ht).2.2.1
    image t ht := (h t ht).2.2.2
    whereAt z hz := ⟨a.landed d hz, (h _ hz.1).2.1 hz.2⟩
    outside _ hz hn := d.outside hn (a.dist hz)
    take f := ⟨a.pull d f, a.matches d f (fun _ ht => (h _ ht).1)⟩
  }

end Porta
end PressureFeedback.Relay

end

end OAI.MathematicalPhysics.NavierStokes
