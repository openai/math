module

public import OAI.Geometry.Langlands.EF.Shrink.MotionAPI
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Register
import OAI.Geometry.Langlands.EF.PrecisionLemmas

/-!
# EF Shrink: realizing one stage

Starting with displayed tables (kit and field agreements), we rewrite
the kit move as a sum over accepted outcomes. Each resulting state agrees
with the placement of the corresponding explicit shape net, and on a
good step each is in the target box. Applying fusion's algebraic
guarantee gives the noise estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

set_option autoImplicit false

open Page
open scoped Classical

variable {s : Scale} {u k p d d' z : ℕ}
variable {H : Shape d k d' z} {S : Schema s d (u+k)}

variable {J : Recipe H S} {r : ℕ}
variable {src tgt : Estimate.Box} {A U h : ℝ} {c B : ℕ}

namespace Play

variable (w : Play J p)

def before (j : s.Cost) : S.State p := ((j, w.M.rack), w.x)

theorem good {j} (g : S.Good src A U (w.before j)) :
    src.Good A U w.y := by
  change src.Good A U (S.widths w.M.rack w.x) at g
  let e : w.G.OldArc ≃ w.M.rack.Active × Fin d :=
    w.M.placed.toFills.activeEquiv.prodCongr (Equiv.refl (Fin d))
  apply Estimate.Box.Good.reindex g e.symm
  intro i
  obtain ⟨a, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  rfl

/-- Pins in the old net. -/
def oldPins (arg : Fin p → Packet s) (i : w.G.Old) : S.P → Wire :=
  w.M.rack.pins.read arg (w.M.loc i)

variable (K : Register J p r)

/-- Pins in the placed net, uncurried. -/
def newPins (arg : Fin p → Packet s) (b : Bool) (o : H.New w.G) : H.PinSlot × S.P → Wire :=
  (K.floor w.M b).pins.read arg (w.sites.slot o)

/-- State after a given outcome (if accepted). -/
def after (j : s.Cost) (q : w.Outcome) : K.target.State p :=
  (((w.totals q).adjust j, K.floor w.M (w.place q.1)),
   fun v => (w.place q.1, w.memo r (w.encode q) v))

end Play

namespace Describes

variable {T : Art J p} {K : Register J p r}
variable (D : Describes T K) (w : Play J p)
include D

theorem total (q : w.Outcome) :
    K.total w.M w.x (w.encode q) = w.totals q := by
  funext i
  have eq := w.sum_stat (w.encode q) i
  rw [Play.decode_encode] at eq
  exact (Finset.sum_congr rfl (fun v _ => congrFun (D.stat w _ v) i)).trans eq

/-- Reindex the kit sum exactly. -/
theorem act (B : ℕ) (j F) :
    K.act w.M w.x B j F =
      ∑ q, if (w.totals q).Accept B (s.exp j) then F (w.after K j q) else 0 := by
  symm
  unfold Kit.act
  refine Fintype.sum_of_injective w.encode w.encode_inj _ _ ?_ ?_
  · intro c hc
    exact ite_eq_right (fun h =>
      hc ⟨_, w.encode_decode c (fun v => (D.legal w c v).mp (h.1 v))⟩)
  · intro q
    have hp : K.Pass w.M w.x (w.encode q) B j ↔ (w.totals q).Accept B (s.exp j) := by
      rw [Kit.Pass, D.total w q]
      exact and_iff_right (fun v => (D.legal w _ v).mpr (w.legal_encode q v))
    simp only [hp, Kit.next, D.total w q]
    rfl

theorem placed (b) :
    Placed (K.floor w.M b) w.sites.slot (H.rot b w.G).symm :=
  (D.draws w b).placed (K.valid b w.M) w.M.rack.pins

theorem pins (arg b i pin) :
    w.newPins K arg b (H.send b w.G i) (H.pinSlot b w.G i, pin) =
      w.oldPins arg i pin :=
  (D.draws w b).read (K.valid b w.M) w.M.rack.pins i arg pin

/-- The step's target schema indeed contracts the oriented shape, with
displayed tables and pin inputs. This uses the `Draws` and `Placed`
interfaces to account for the active cells and pad out inactive ones. -/
theorem tensor (arg) (j) (q : w.Outcome) :
    let b := w.place q.1
    K.target.tensor (w.after K j q).1.2 (w.after K j q).2 arg =
      contract (H.rot b w.G).symm (H.outWidth q.1 b)
        (fun o => T w q b o (w.newPins K arg b o)) := by
  intro b
  refine Eq.trans ((D.placed w b).tensor (S := K.target) (w.after K j q).2 arg) ?_
  exact congrArg₂ (contract _)
    (funext (fun i => D.width w q b i.1 i.2))
    (funext (fun o => congrFun (D.table w q b o) (w.newPins K arg b o)))

variable (safe : J.Safe src tgt A U h c B) (j : s.Cost)
include safe

/-- Every accepted outcome lands in the target box. -/
theorem good (g : S.Good src A U (w.before j)) (warm : Warm S h w.M w.x)
    (q : w.Outcome) (hq : (w.totals q).Accept B (s.exp j)) :
    K.target.Good tgt A U (w.after K j q) :=
  (safe.transfer w.G w.y (w.good g) warm q.1 hq.2.1 hq.2.2.1 _ (w.optimal q.1)).reindex
    ((D.placed w _).toFills.activeEquiv.prodCongr (Equiv.refl _))
    (fun i => (D.width w q _ i.1 i.2).symm)

theorem continuation (g : S.Good src A U (w.before j)) (warm : Warm S h w.M w.x)
    {F G : K.target.State p → ℚ}
    (eq : ∀ x, K.target.Good tgt A U x → F x = G x) :
    K.act w.M w.x B j F = K.act w.M w.x B j G := by
  rw [D.act, D.act]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split
  · rename_i hq
    exact eq _ (D.good w safe j g warm q hq)
  · rfl

end Describes

/-! ## Net algebra -/

namespace Play

variable (w : Play J p)

theorem eval (arg j) :
    S.eval arg (w.before j) =
      2 ^ s.exp j *
        (contract w.G.oldRot.symm w.y (fun i => w.table i (w.oldPins arg i)) : ℚ) := by
  have eq := w.M.placed.tensor (S := S) w.x arg
  rw [Schema.eval, before]
  simp only [eq]
  rfl

theorem accept (j : ℤ) (q : w.Outcome) :
    (w.totals q).Accept B j ↔ H.Accept B j q.1 q.2 := by
  unfold Tally.Accept Shape.Accept
  have : j.natAbs ≤ 2*B ↔ |j| ≤ 2*(B:ℤ) := by rw [abs_le]; omega
  rw [this]
  rfl

variable (K : Register J p r) (T : Art J p)

/-- Desired contribution as in the fusion expansion (zero if not accepted). -/
def term (B : ℕ) (j : ℤ) (arg : Fin p → Packet s) (q : w.Outcome) : ℚ :=
  if H.Accept B j q.1 q.2 then
    let b := w.place q.1
    2 ^ H.nextShift j q.1 q.2 *
      (contract (H.rot b w.G).symm (H.outWidth q.1 b)
        (fun o => T w q b o (w.newPins K arg b o)) : ℚ)
  else 0

end Play

variable {K : Register J p r} {v : ℕ}

theorem Describes.expand {T : Art J p} (D : Describes T K)
    (w : Play J p) (safe : J.Safe src tgt A U h c B) (arg j) :
    K.act w.M w.x B j (K.target.eval arg) =
      ∑ q, w.term K T B (s.exp j) arg q := by
  rw [D.act]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Play.term]
  split
  · rename_i hq
    have shift : s.exp (w.after K j q).1.1 = H.nextShift (s.exp j) q.1 q.2 :=
      Tally.exp_adjust safe.pos safe.exp hq
    rw [ite_eq_left ((w.accept ..).mp hq), Schema.eval, shift, D.tensor]
  · rename_i hq
    rw [ite_eq_right (mt (w.accept ..).mpr hq)]

/-- Kit semantics with displayed fusion tables has only the budgeted noise.
No Warm condition needed for this part. -/
theorem Describes.noise {F : Fusion H} (D : Describes (art F J p) K)
    (w : Play J p) (stock : J.Stock r v F.cap)
    (safe : J.Safe src tgt A U h c B) (j) (g : S.Good src A U (w.before j)) (arg) :
    Noise (((c + 2) * s.e : ℕ) : ℤ)
      (S.eval arg (w.before j) - K.act w.M w.x B j (K.target.eval arg)) := by
  rw [w.eval, D.expand w safe, Fintype.sum_prod_type]
  obtain ⟨_, _, ok⟩ := safe.ok
  obtain ⟨hc, hv⟩ := safe.bounds w.G w.y (w.good g)
  rw [Nat.card_eq_fintype_card] at hc
  refine Noise.mono ?_ (Int.ofNat_le.mpr safe.precision)
  exact F.algebra (T := w.table) ok (fun _ => S.small _) w.old
    (fun q e => (stock.width w q e).trans (cap42 stock.size))
    hv hc stock.digits w.place (w.oldPins arg)
    (fun b o => Function.curry (w.newPins K arg b o))
    (fun b i => funext (D.pins w arg b i)) (s.exp j)

/-! ## Stage realization -/

private theorem realize (p : ℕ) (F : Fusion H)
    (tools : ToolboxAt s d k (radius F) d' H.PinSlot)
    (ub : u ≤ s.b) (stock : J.Stock (radius F) v F.cap)
    (safe : J.Safe src tgt A U h c B) :
    ∃ S' : Schema s d' u, S'.Fits v ∧
      ∃ op, Planner.Script (S.bank p) (S'.bank p) 2 op ∧
        Sound S S' p src tgt A U c op := by
  obtain ⟨K, D, fit, stat⟩ := displayable F stock p
  obtain ⟨op, script, act⟩ := tools K B h ub stock.small
    (fits_larger fit stock.size)
    (by rw [← Nat.card_eq_fintype_card]; exact stock.token)
    stat safe.budget
  refine ⟨_, fit, op, script, ?_, ?_⟩
  · rintro arg ⟨⟨j, floor⟩, x⟩ g
    obtain ⟨mark, shear, _, eq⟩ := act j floor x
    rw [eq]
    exact D.noise ⟨⟨floor, mark, shear⟩, x⟩ stock safe j g arg
  · rintro f g ⟨⟨j, floor⟩, x⟩ hg e
    obtain ⟨mark, shear, warm, eq⟩ := act j floor x
    rw [eq, eq]
    exact D.continuation ⟨⟨floor, mark, shear⟩, x⟩ safe j hg warm e

/-- Composition: fix the fusion, hence radius. Take stage capacity
from provisioning, and eventually the hypotheses here hold both for
planning and for provision of bounds. -/
theorem claim_of (fusion : FusionAPI) (provision : Provision) (tools : Toolbox) :
    Claim := by
  intro d d' src tgt st
  obtain ⟨F⟩ := fusion st.shape
  obtain ⟨K, hK, prov⟩ := provision st (radius F) F.cap
  refine ⟨K, hK, ?_⟩
  intro L hL c m
  filter_upwards [prov L hL c m, tools d st.k (radius F) d' st.shape.PinSlot L hL]
    with n pr tb
  intro A U hA hU lo hi p u v ub vb kb S fit
  obtain ⟨J, h, B, stock, safe⟩ := pr A U hA hU lo hi u v vb kb S fit
  exact realize p F tb ub stock safe

end Motion

end OAI.Geometry.Langlands.EF.Shrink
