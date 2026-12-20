module
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Prefix
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C15.SumCut
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

/-!
# Price reduction on tensor prefixes

Relays advance tensor flags, so become integral for modified
bundles taking into account a price gain. Then they act on tensor
prefixes with prices reduced correspondingly (dual convention).
If both output prefixes are empty, get alignment. Also get
alignment if the second is empty and the first misses a marked
test kernel.

Uses exact (not strict) matched rectangles and hence mesh slack
2η rather than 3η, and non-strict price inequality.
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

private lemma Coh.Place.hi_shifted {W : Coh} [W.Metric] [W.Strict]
    (v : W.Place) (A : W.C.Ob) (t s : ℝ) :
    W.hi (v.shift t A) s = W.hi A (s - v.weight*t) := by
  have e : ((W.D A).shift (v.weight*t)).Same (W.D (v.shift t A)) :=
    ⟨fun _ => (v.reg_shift _).symm, fun hx => (v.deg_shift t hx).symm⟩
  rw [Coh.hi, ← e.hi, Deg.hi_shift]

private lemma advancer {W : Coh} [W.Metric] {X Y X' Y' : W.G.Ob}
    {x : X.Flag} {y : Y.Flag} {x' : X'.Flag} {y' : Y'.Flag}
    (hx : Simple x) {f : W.G.Arr} (tg : f.tgt = X'*Y') {t s}
    (h : ∀ a b, f.map (x.atCut a * y.atCut (t-a)) ≤
      X'.cross Y' (x'.atCut b) (y'.atCut (s-b))) :
    f.map ((X.tensorFlag Y x y).atCut t) ≤ (X'.tensorFlag Y' x' y').atCut s := by
  apply ((via_lFlag X Y).simple hx).rec_cut_cadd (X.rFlag Y y) t
    (fun U => f.map U.val ≤ _)
  · intro a
    change f.map ((X.lFlag Y x).atCut a ⊓ (X.rFlag Y y).atCut _) ≤ _
    rw [atCut_lFlag, atCut_rFlag, Cut.exchange (x.atCut_le _) (y.atCut_le _)]
    let U : Obj (X'*Y').Flag :=
      ⟨f.map (x.atCut a * y.atCut (t-a)), tg ▸ map_le_full ..⟩
    change U ≤ cut (X'.tensorFlag Y' x' y') s
    apply le_cut_cadd_iff.mpr
    intro b
    change U.val ≤ (X'.lFlag Y' x').atCut b ⊔ (X'.rFlag Y' y').atCut _
    rw [atCut_lFlag, atCut_rFlag]
    exact h a b
  · intro U V hu hv
    change f.map (U.val ⊔ V.val) ≤ _
    rw [map_sup]
    exact sup_le hu hv

@[expose] public section
noncomputable section
namespace Mix.Market.Move
open LitMult

variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} {S : Market M}
variable (m : S.Move)

def gain := S.R*((m.e:ℝ) - 2*S.η)

variable [W.Zonal]

private abbrev srcFlag : m.srcX.Flag :=
  Ob.tensorFlag _ _ (S.grid m.p m.w) (S.grid m.q m.z)

private abbrev dstFlag : m.dstX.Flag :=
  Ob.tensorFlag _ _ (S.grid m.p m.w') (S.grid m.q m.z')

variable [BackAPI] [PacketAPI]
variable [T.Laws] [M.Laws] [M.Action] [M.Energy] [M.Transfer]
variable [Arithmetic] [WallGeometry]
variable {m} {f : W.G.Arr}

private lemma Relay.advance (hf : m.Relay f) (t) :
    f.map (m.dstFlag.atCut t) ≤ m.srcFlag.atCut (t + m.gain) := by
  apply advancer (S.mesh m.p m.posW').rf.simple hf.typed.tgt
  intro a b
  by_cases ha : (S.grid m.p m.w').atCut a = ⊥
  · rw [ha, Cut.bot_mul_cut, map_bot]
    exact bot_le
  by_cases hb : (S.grid m.q m.z').atCut (t-a) = ⊥
  · rw [hb, Cut.mul_bot_cut, map_bot]
    exact bot_le
  rcases le_or_gt b 0 with h|h
  · rw [S.cell_lo m.p m.posW h, cross_full_left _ (F.atCut_le ..)]
    change _ ≤ m.srcX.full
    exact hf.typed.tgt ▸ map_le_full ..
  rcases le_or_gt (t + m.gain - b) 0 with h'|h'
  · rw [S.cell_lo m.q m.posZ h', cross_full_right (F.atCut_le ..)]
    change _ ≤ m.srcX.full
    exact hf.typed.tgt ▸ map_le_full ..
  obtain ⟨r,hr,rw,r₁,r₂⟩ := S.cell_gen m.p m.posW' ha
  obtain ⟨s,hs,sz,s₁,s₂⟩ := S.cell_gen m.q m.posZ' hb
  obtain ⟨i,_,_,i₁,i₂⟩ := S.cell_test m.p m.posW h
  obtain ⟨j,_,_,j₁,j₂⟩ := S.cell_test m.q m.posZ h'
  rw [r₂, s₂, i₂, j₂]
  apply hf.rectangle hr hs rw sz
  have l : S.R*((i:ℝ)+j) ≤ S.R*((r:ℝ)+s+m.e) := by
    unfold gain at j₁
    linear_combination r₁ + s₁ + i₁ + j₁
  exact_mod_cast (mul_le_mul_iff_right₀ S.pos).mp l

open Coh.FlagLattice
variable [Coh.FlagLattice]

private lemma Relay.smaller (hf : m.Relay f) :
    W.Integral (S.hull m.p m.w' * S.hull m.q m.z')
      (S.v.shift (-m.gain) ((W.place none).shift m.toll (S.hull m.p m.w * S.hull m.q m.z))) f := by
  have a := (S.mesh m.p m.posW).rf
  have b := (S.mesh m.q m.posZ).rf
  have a' := (S.mesh m.p m.posW').rf
  have b' := (S.mesh m.q m.posZ').rf
  have h := (api W).rTensor a b
  have hl := (W.place none).isLine m.toll
  have g := (api W).rLine h hl
  have h' := (api W).integral ((api W).rTensor a' b') ((api W).rShift g (-m.gain))
    S.v hf.integral (fun t => by rw [atCut_shift, sub_neg_eq_add]; exact hf.advance t)
  rw [(api W).scoreShift g, (api W).line h _ hl, (api W).tensor a b, (api W).tensor a' b'] at h'
  exact h'

/-- Price test, divided by R. -/
def Pays (m : S.Move) (s t u v : ℝ) : Prop :=
  s+t - (1-(δ:ℝ))*m.e + 2*S.η ≤ u+v

open Coh.TensorCompat

private lemma Relay.reduce (hf : m.Relay f) {s t u v} (pay : m.Pays s t u v) :
    f.back.map (S.H m.p m.w s * S.H m.q m.z t) ≤
      (S.xob m.p m.w').back.cross (S.xob m.q m.z').back (S.H m.p m.w' u) (S.H m.q m.z' v) := by
  have a := S.bundle m.p m.posW
  have b := S.bundle m.q m.posZ
  have a' := S.bundle m.p m.posW'
  have b' := S.bundle m.q m.posZ'
  have typed :
      f :ₒ W.η.ob (S.hull m.p m.w') * W.η.ob (S.hull m.q m.z') ⟶
        W.η.ob (S.hull m.p m.w) * W.η.ob (S.hull m.q m.z) := by
    rw [S.eta_hull m.p m.posW', S.eta_hull m.q m.posZ',
      S.eta_hull m.p m.posW, S.eta_hull m.q m.posZ]
    exact hf.typed
  rw [← S.eta_hull m.p m.posW', ← S.eta_hull m.q m.posZ', H, H, H, H,
    ← perp_cross_mul (a.hi_le_full _) (b.hi_le_full _),
    ← perp_mul_cross (a'.hi_le_full _) (b'.hi_le_full _),
    typed.back_map_le_iff]
  refine (map_mono f (hi_mul a' b' _ _)).trans ?_
  refine (hf.smaller.map_hi _).trans (le_trans ?_ (hi_cross a b _ _))
  rw [S.v.hi_shifted, (W.place none).hi_shifted, S.weight, W.place_weight]
  apply (a.mul b).good.antitone_hi
  unfold toll gain
  unfold Pays at pay
  have := S.pos
  have := m.pos
  linear_combination S.R*pay + (m.e:ℝ)*S.cost

variable [M.Restores] (m)

/-- Alignment by price reduction. -/
lemma align {s t u v} (pay : m.Pays s t u v)
    (a : S.H m.p m.w' u = ⊥) (b : S.H m.q m.z' v = ⊥) :
    M.Stripe S.c m.p m.q m.w m.z (S.H m.p m.w s) (S.H m.q m.z t) m.e := by
  apply m.stripe (S.regular m.p m.posW s).le (S.regular m.q m.posZ t).le
  intro f hf
  simpa [a,b] using hf.reduce pay

/-- Alignment also for an intersection test in the first slot. -/
lemma align_pencil {s t u} (pay : m.Pays s t u 0) {d : Coord} {r : ℚ} {x}
    (hr : 0 ≤ r) (hw : d.deg * r < m.w')
    (a : S.H m.p m.w' u ⊓ (M.test m.p (S.form m.p m.w') d x r).ker = ⊥) :
    M.Stripe S.c m.p m.q m.w m.z (S.H m.p m.w s ⊓ (M.test m.p (S.form m.p m.w) d x r).ker)
      (S.H m.q m.z t) m.e := by
  have l := (S.regular m.q m.posZ t).le
  apply m.stripe (inf_le_of_left_le (S.regular m.p m.posW s).le) l
  intro f hf
  have b := hf.reduce pay
  rw [S.dead m.q m.posZ' le_rfl, cross_bot_right] at b
  apply bot_unique
  refine (le_inf ((map_mono _ (mul_le_mul' inf_le_left le_rfl)).trans b)
    ((map_mono _ (mul_le_mul' inf_le_right l)).trans (hf.pencil x hr hw))).trans ?_
  have k : (M.test m.p (S.form m.p m.w') d x r).ker ≤ (S.xob m.p m.w').back.full := by
    simpa [test] using! (M.test m.p (S.form m.p m.w') d x r).ker_le_full
  rw [← Cut.inf_mul_cut (S.regular m.p m.posW' u).le k le_rfl, a, Cut.bot_mul_cut]

end Mix.Market.Move
end
end
end OAI.NumberTheory.BSD.RADCOM
