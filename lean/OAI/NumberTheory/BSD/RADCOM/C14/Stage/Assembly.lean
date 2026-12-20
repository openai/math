module
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Torch
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Shale
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Bank
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Spans
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect

/-!
# Assembly of StageExit

The summit applies the joint translation estimates. Then combine Shelf,
Shale, Climb for the geometry.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage

open Sheet OAI.NumberTheory.ShaFiniteness Filter Mix Translation Terrain Cones
open Finset (univ)

open Coh
section
variable {W : Coh} [W.Coords]
variable {p : Param} {a : ℕ} {k : Fin p.d → Post a} {pr : Nat.Primes}

lemma tag {E : Curve} (hk : Spread k) (s : Labels E p) (i : Fin p.d) (r : E.dyadic) :
    (Pairing.offset (Y p.d) (mate k) (off k s)).tag (y i) r =
      r + E.stageSites p s i := by
  have eq : mate k (y i) = spike k i := mate_y k i
  change r + off k s (mate k (y i)) = _
  rw [eq, off_spike hk]

variable [Duo.API] [BackAPI]

lemma test {E : Curve} {V : Vt W p E.dyadic} {H : Hz W p E.dyadic} {l : Loom W E.dyadic}
    (hv : V.Good) (hh : H.Good) (hk : Spread k) (link : Duo.Link V H l y (spike k))
    {L : Lodge W (Labels E p)} (lg : L.Good (W.place pr)) (c e : ℝ) (B : Box) (u : ℝ) :
    (W.η.ob (l.obj B u * (L.pkt * L.sep))).perp
      (l.pairedTest B u (Y p.d) (mate k) (W.η.ob (L.pkt * L.sep))
        univ (off k) (primal L) e (slope c)) =
      blend V H L.K (E.stageSites p) c e B u := by
  rw [Loom.pairedTest, W.η.ob_mul (W.η.dom_all _) (W.η.dom_all _), perp_fmeet]
  refine Finset.sup_congr rfl fun r _ => ?_
  have hperp := Duo.API.cone hv hh link B u (.offset (Y p.d) (mate k) (off k r)) (Y p.d)
    rfl (mate_y k) _ (tag hk r) e (Terrain.slope c)
  rw [Ob.perp_cross_mul, hperp, primal, (lg.regular_K r).perp_orth]
  · unfold Net.cone Net.span
    refine csInf_le (OrderBot.bddBelow _) ?_
    exact Or.inl rfl
  · exact (lg.regular_K r).reg.le

variable [Duo.Advance]
variable {T : Tower} {M : Mix T W a} {C c b : ℝ} {Ps : GoodSet}
variable {t : Fin p.d → ℚ} {w : ℚ} {L : Lodge W (Labels T.E p)}

lemma summit {V : Vt W p T.E.dyadic} {l : Loom W T.E.dyadic}
    (hv : V.Good) (hk : Spread k) (h : Secure M p k t pr L)
    (link : Duo.Link V (actual M p k t) l y (spike k))
    (j : Joint M Ps C l k w p.A0) (wide : Wide p w c b) (hc : C ≤ p.t) :
    ∃ e, Summit L V (actual M p k t) (T.E.stageSites p) w c e := by
  let B := active p c
  have wt := wide.weight
  have reg := h.lodge.pkt.mul h.lodge.sep
  have eq : ((p.A0:ℚ):ℝ) = A p := Rat.cast_natCast _
  obtain ⟨e,he,le⟩ := j.amplified (K := primal L) (B := B) (N := powCount p)
    (by rw [active_h p wt.le]; exact div_pos wt p.P_pos)
    (slope_le p wt) reg.neutral reg.pos
    (fun r _ => (h.lodge.regular_K r).reg)
    (gate_pos p) (by rw [eq]; linarith [gate_small p, A_pos p])
    (by norm_num) h.budget
    (by rw [eq, show (10:ℝ)^10 = 1e10 by norm_num]; exact powers p)
    (by rw [eq, active_nuLo p wt, one_div, div_inv_eq_mul,
      show (10:ℝ)^8 = 1e8 by norm_num]; exact wide.width)
  have zone : ZoneOK p e := ⟨he.1.le,he.2.le⟩
  refine ⟨e,zone,?_,?_⟩
  · intro r B' hB'
    refine Duo.Advance.show_advances p.d_pos hv h.site.toGood link
      ((j.law (off k r)).generic B' 0)
      wide.pos (A_pos p) rfl (mate_y k) (fun _ => rfl) (fun _ => eq)
      _ (tag hk r) zone.pos
      (exp_bounds wt hB' B'.band.hi_mem_cc).2 ?_
    intro t ht
    linarith [zone.pos, he.2, wide.small hB' ht]
  · have host : V.D.S B B.mass * (actual M p k t).E = l.obj B B.mass := by
      rw [Drum.S, link.rf, link.hz]
      rfl
    dsimp only
    rw [host, ← test hv h.site.toGood hk link h.lodge]
    refine ⟨le.reg.regular_perp, ?_⟩
    rw [le.reg.cost_perp]
    refine le.le.trans (mul_le_mul_of_nonneg_right ?_ (W.r_nonneg _))
    have cost : B.nuLo * B.h / B.ell = 10 / p.P := by
      rw [active_nuLo p wt, active_h p wt.le, active_ell]
      field_simp
      ring
    rw [cost]
    exact amplified p hc

variable [PacketAPI] [Shale] [Climb]

lemma run {i : Fin a} (hk : PostsOK k i) (noon : Noon T.E p L)
    (h : Secure M p k t pr L) (translation : At M Ps C)
    (mem : pr ∈ Ps) (lp : logPrime pr ≤ p.T * p.P) (hc : C ≤ p.t) :
    L.Escarp p pr := by
  apply Climb.escarp h.lodge lp _ _ h.site
  intro w hw
  obtain ⟨b,hb⟩ := translation i p.d_pos hw t
  obtain ⟨q,mem',ne⟩ := Ps.exists_mem_ne pr
  have cliff : Cliff (b.packets Ps pr q p.d).vert L.rel (T.E.stageSites p) pr w := by
    rw [noon.orbit]
    exact Shale.cliff _ (PacketAPI.good hb.toVertical hw mem mem' ne.symm)
  have link : Duo.Link (b.packets Ps pr q p.d).vert (actual M p k t)
      (b.loom M k t p.A0) y (spike k) :=
    ⟨rfl, rfl, y_injective, spike_inj hk.spread, represents_backdrop .., hb.represents pr q⟩
  exact ⟨_, cliff, fun _ _ wide => summit cliff.toGood hk.spread h link
    (hb.joint hk (Nat.cast_pos.mpr p.A0_pos)) wide hc⟩

end

public theorem assembly [Duo.API] [Duo.Advance] [BackAPI] [PacketAPI]
    [Shale] [Climb] [Shelf] [Book.EncAPI] [Affordable.API] [Beacon.JetBeacon]
    [Beacon.Lit] [Beacon.Flame] : StageExit := by
  constructor
  intro T _ _ _ W _ a M _ _ _ Ps _ sat book good pr mem
  obtain ⟨B, f, h, hB, hf, hh, flash⟩ := torch T.E book
  obtain ⟨C, _, translation⟩ := M.translation Ps
  refine ⟨B, f, h, hB, hf, hh, ?_⟩
  filter_upwards [flash,
    (Param.tendsto_T.atTop_mul_atTop₀ Param.tendsto_P).eventually
      (eventually_ge_atTop (logPrime pr)),
    (tendsto_natCast_atTop_atTop.comp Param.tendsto_t).eventually (eventually_ge_atTop C)]
    with p ⟨g, b, spark, rays, noon⟩ lp hc
  refine ⟨g, b, spark, rays, fun i k hk t => ?_⟩
  exact run hk (noon _) (Shelf.secure M sat p k hk.spread t pr (good pr mem) _ rfl (noon _))
    translation mem lp hc

end OAI.NumberTheory.BSD.RADCOM.C14.Stage
