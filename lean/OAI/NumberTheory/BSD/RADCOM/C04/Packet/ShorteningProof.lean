module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Sheet
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.MarkSteps

/-!
# Shortening and detection — proof

A ray of packet data (on generic or local evaluations). Exact shortening by
rank slopes. Marker-pencil detection by permanence on a strip
(`WallTheory`).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

open Sheet WallDom
variable {E : Curve}

/-- One label's worth of packet cuts through all valid widths, with the
determinant shape shifted along a ray. Actually we assume all dyadic
labels at once to derive their lengths from fan axioms. -/
structure Strand {C : Sheet} (Z : WallRep C ℤ) (ℓ : C.LocLen)
    (s : Finset ℕ) (κ : ℝ) (v : QRow ℕ) (U : HMat ℕ → E.dyadic → ℝ → C.Cut) :
    Prop extends Z.IsDet (.rat s) ℓ s κ where
  ray : (rat s).Ray v
  le {A} : (rat s).Valid A → ∀ g b, U A g b ≤ (Z.X A).full
  fan {A} : (rat s).Valid A → A.PosDefOn s →
    IsFan ⊥ (Z.X A).full (A.span s v) (U A)
  map {A} {k : Wall ℤ} : (rat s).Valid A → (rat s).Step k → ∀ g b,
    (Z.d k A).map (U A g b) ≤ U (A + k.wt) g b
  inf {A t} : (rat s).Valid A → A.PosDefOn s → RatReal t → 0 ≤ t → t ≤ A.span s v →
    ∀ g, U A g (A.span s v - t) ⊓ (Z.into ⟨v,0,t⟩ A).im = ⊥

variable {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ} {t : ℝ}
namespace Strand
variable {C : Sheet} {Z : WallRep C ℤ} {ℓ : C.LocLen} {κ : ℝ}
    {U : HMat ℕ → E.dyadic → ℝ → C.Cut}
    [ℓ.Strict] (h : Strand Z ℓ s κ v U) (a : (rat s).Valid A)
include h a

lemma rank (g b) :
    ℓ (U A g b) = κ * ((A - max b 0 • v.sq).restr s).detP := by
  by_cases pd : A.PosDefOn s
  · have span := pd.span_pos h.ray.cols h.ray.ne
    have e := (h.fan a pd).rank_clip ((h.isLocal a).isStrictOn bot_le).toIsValOn g b
    rw [ℓ.zero, sub_zero, ← LocLen.obj, h.len a] at e
    rw [pd.detP_restr_sub, ← mul_assoc]
    rcases le_total (max b 0) (A.span s v) with hb | hb
    · rw [min_eq_left hb] at e
      rw [max_eq_left (sub_nonneg.mpr ((div_le_one span).mpr hb)), mul_sub, mul_one]
      rw [← e, sub_sub_cancel]
    · rw [min_eq_right hb, div_self span.ne', mul_one] at e
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div span).mpr hb)), mul_zero]
      exact sub_eq_self.mp e
  · rw [le_bot_iff.mp ((h.le a g b).trans (h.zero_of_not_posDef a pd).le), ℓ.zero]
    rw [HMat.detP_eq_zero.mpr ?_, mul_zero]
    intro pos
    exact pd ((HMat.posDef_restr_iff.mp pos).of_le
      (sub_le_self _ (smul_nonneg (le_max_right ..) v.sq_nonneg)))

lemma rank_difference (pd : A.PosDefOn s)
    (a' : (rat s).Valid (A - t • v.sq))
    (ht : 0 ≤ t) (lt : t < A.span s v) (g) {b}
    (hb : b ≤ A.span s v - t) :
    ℓ (U A g b) - ℓ (U A g (A.span s v - t)) = ℓ (U (A - t • v.sq) g b) := by
  have span := ht.trans_lt lt
  have bound (x) (hx : x ≤ A.span s v) :
      0 ≤ 1 - x / A.span s v := sub_nonneg.mpr ((div_le_one span).mpr hx)
  have hmax : max b 0 ≤ A.span s v - t := max_le hb (sub_nonneg.mpr lt.le)
  rw [h.rank a, h.rank a, h.rank a', max_eq_left (sub_nonneg.mpr lt.le),
    sub_sub, ← add_smul, pd.detP_restr_sub, pd.detP_restr_sub, pd.detP_restr_sub,
    max_eq_left (bound _ (hmax.trans (sub_le_self _ ht))),
    max_eq_left (bound _ (sub_le_self _ ht)),
    max_eq_left (bound _ (by linarith only [hmax])),
    sub_div, div_self span.ne', add_div]
  ring

variable [WallTheory]

lemma into (r : RatReal t) (ht : 0 ≤ t) (g b) :
    (Z.into ⟨v,0,t⟩ A).comap (U A g b) = U (A - t • v.sq) g b := by
  let k : Wall ℤ := ⟨v,0,t⟩
  let f := Z.into k A
  have on := axes_on s false
  have step : (rat s).Step k := ⟨h.ray,r,ht⟩
  have a' := on.back a step
  have src : f.src = Z.X (A - k.wt) := (h.typed.into on.toClosed a step).src
  have lower : U (A - k.wt) g b ≤ f.comap (U A g b) := by
    apply (Arr.map_le_iff_le_comap (by rw [src]; exact h.le a' g b)).mp
    exact (h.map a' step g b).trans (by rw [sub_add_cancel])
  by_cases pd' : (A - t • v.sq).PosDefOn s
  swap
  · refine le_antisymm ((f.comap_le_full ..).trans ?_) lower
    rw [src, h.zero_of_not_posDef a' pd']
    exact bot_le
  have pd := pd'.of_le (sub_le_self _ (smul_nonneg ht v.sq_nonneg))
  have lt := (pd.posDefOn_sub_iff h.ray.cols h.ray.ne).mp pd'
  have mono : f.Mono := h.into_mono on a step
  have crit : f.comap (U A g (A.span s v - t)) = ⊥ := by
    apply (mono.map_inj (f.comap_le_full _) bot_le).mp
    rw [Arr.map_comap, Arr.map_bot, inf_comm]
    exact h.inf a pd r ht lt.le g
  have anti := (h.fan a pd).anti g
  rcases le_total (A.span s v - t) b with hb | hb
  · exact le_antisymm ((f.comap_mono (anti hb)).trans (crit.le.trans bot_le)) lower
  have loc := (h.isLocal a).of_le (h.le a g b)
  refine (ℓ.eq_of_le (loc.comap mono) lower ?_).symm
  have e := ℓ.gap_comap_le f loc (loc.comap mono) (U A g (A.span s v - t))
  rw [crit, ℓ.gap_bot, ℓ.gap_of_ge (anti hb), h.rank_difference a pd a' ht lt g hb] at e
  exact e

lemma comap (r : RatReal t) (ht : 0 ≤ t) (g b) :
    (Z.d ⟨v,0,t⟩ A).comap (U (A + t • v.sq) g b) = U A g b := by
  let k : Wall ℤ := ⟨v,0,t⟩
  have step : (rat s).Step k := ⟨h.ray,r,ht⟩
  have e := h.into ((axes_closed ..).step a step) r ht g b
  rw [Z.into_at k, show t • v.sq = k.wt from rfl, add_sub_cancel_right] at e
  exact e

omit a
lemma strip (g b) : Z.Strip (.rat s) ℓ s κ (fun A => U A g b)
    ⟨v,0,1⟩ (max b 0) where
  le a := h.le a g b
  stable a k := h.map a k g b
  step := ⟨h.ray,RatReal.one,zero_le_one⟩
  pos := zero_lt_one
  comap a := h.comap a .one zero_le_one g b
  len a := h.rank a g b

end Strand

variable {W : Coh} {P : GoodSet} {c : ℝ}

section
variable [W.Zonal] [W.RRegular P] {q : PacketRF W P E}
    (h : q.Core s c) (hv : PacketRow s v) (B : Box) (w : ℝ)
include h hv

lemma generic :
    Strand (q.toWallRep.map (W.gv P (.slot B w))) (Length.loc W.G)
      s (c * B.mass) v (fun A => q.cut A B w v) where
  toIsDet := (h.wall_slot B w).toDet
  ray := hv.ray
  le a := h.le a hv B w
  fan a pd := (h.packet a pd hv).fan B w
  map a k := h.map_wall a k hv B w
  inf a pd r ht le := h.inf a pd hv r ht le B w

lemma special {p : Nat.Primes} {d} (hp : p ∈ P) (hd : 0 ≤ d) :
    Strand (q.toWallRep.map (W.localV P (.slot B w) (W.place p) d)) W.charge.loc
      s (d * (c * B.mass)) v (fun A => q.spec p d A B w v) where
  toIsDet := h.wall_localV B w p hd
  ray := hv.ray
  le a := by
    simp only [WallRep.map_X, W.ob_localV]
    exact h.spec_le a hv p hd B w
  fan a pd := by
    simp only [WallRep.map_X, W.ob_localV]
    exact (h.packet a pd hv).spec_fan hp hd B w
  map a k := by
    simp only [WallRep.map_d, W.arr_localV]
    exact h.map_wall_spec a k hv p hd B w
  inf a pd r ht le := by
    simp only [WallRep.into, WallRep.map_d, W.arr_localV]
    exact h.inf_spec a pd hv r ht le hp hd B w

end

public theorem shortening [WallTheory] : Shortening where
  shorten h a hv r ht B w g b := (generic h hv B w).comap a r ht g b
  shorten_spec h a hv r ht hp hd B w g b := by
    simpa only [WallRep.map_d, Coh.arr_localV] using
      (special h hv B w hp hd).comap a r ht g b
  through h hv hb B w g := by
    rename_i b
    have z := generic h hv B w
    have st := z.strip g b
    refine ⟨_, _, z.laws.sub (axes_closed ..) st.toSubsys,
      st.cover z.toIsDet (axes_on ..), ?_, st.incl z.typed,
      fun _ a => Ob.im_incl (st.le a)⟩
    intro A a
    rw [WallRep.sub_X, Ob.rk_sub (st.le a), ← sub_eq_neg_add]
    simpa only [max_eq_left hb] using! st.len a
  detect {W} _ {P} _ {_ _ _} _ {m s _ _ _ _ _ _} h M a hv hH hS pen B w g b := by
    have z := generic h hv B w
    have pc := markClosed_rat false (Finset.Subset.refl s)
    exact (z.strip g b).detect (m := m.map (W.gv P (.slot B w)))
      z.toIsDet (axes_on ..) pc (markSteps_axes ..)
      (M.laws.map _ (axes_closed ..) pc h.wall.laws.typed)
      (M.cover.map _)
      (fun _ _ _ x y f => M.map_cut x y f hv trivial ..)
      a hH hS pen
  detect_spec {W} _ {P} _ {_ _ _} _ {m s _ _ _ _ _ _} {p d}
      h M a hv hH hS pen hp hd B w g b := by
    have z := special h hv B w hp hd
    have pc := markClosed_rat false (Finset.Subset.refl s)
    simpa only [MarkMap.map_apply, W.arr_localV] using
      (z.strip g b).detect (m := m.map (W.localV P (.slot B w) (W.place p) d))
        z.toIsDet (axes_on ..) pc (markSteps_axes ..)
        (M.laws.map _ (axes_closed ..) pc h.wall.laws.typed)
        (M.cover.map _)
        (by
          intro _ _ _ x y f
          rw [MarkMap.map_apply, W.arr_localV]
          exact M.map_spec h x y (pc.valid x y) f hv trivial p hd ..)
        a hH hS pen

end OAI.NumberTheory.BSD.RADCOM.PacketRF
