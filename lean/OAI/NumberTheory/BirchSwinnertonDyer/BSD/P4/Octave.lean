module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter.Scale

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid

/-!
# The octave estimate on short doubled legs

At p, on a slot supported on a doubled horizontal leg of width
at most log p, increasing pole order by n has price between
p^(n/(b log p)) and p^(n/(a log p)), up to O(1), for physical
frequencies in [a,b).

Proof: two octave completions. On each phase pick the octave's
frequency, giving the action of [p-flat] to the Frobenius power
there. Modulo the squared leg equation, (z−p)^2 = 0 for this
Teichmüller z. Its duration is bounded on either side by picking
the appropriate octave.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Sense

open P2 P3 Patch SharedCat LegTwist _root_.MeasureTheory MeasureTheory Common.Hodge
open _root_.CategoryTheory CategoryTheory QSlot

namespace Octave

variable {p : Nat.Primes}

open scoped NNRat

/-- tilting parameter on the first octave above the cutoff c -/
def top (p : Nat.Primes) (c : ℝ) : SimpleFunc (Phase p) (TiltInt p) :=
  (freq p c).map (fun j => pFlatPow p ((p : ℚ≥0) ^ j))

lemma top_ne (c : ℝ) (q : Phase p) : top p c q ≠ 0 := by
  change pFlatPow p _ ≠ 0
  exact fun h => by simpa [h] using v_pFlatPow p ((p : ℚ≥0) ^ freq p c q)

def octave (p : Nat.Primes) (n : ℕ) (c : ℝ) : SimpleFunc (Phase p) (WInt p n) :=
  (top p c).map (WInt.teich p n)

/-- On a doubled leg inside that octave, z−p is square-zero. -/
lemma nil (n : ℕ) (c : ℝ) (l : Cut Leg)
    (hl : l.val ≤ (2 : ℕ) • Leg.band c (c + Phase.period p)) :
    Leg.xiA p n l ∣ (octave p n c - p.val) ^ 2 := by
  have lec := le_add_of_nonneg_right (a := c) (Phase.period_pos p).le
  apply (Leg.xiA_dvd p n l.property hl).trans
  rw [Leg.xiA_nsmul _ _ (Leg.band_nonneg.mpr lec)]
  apply pow_dvd_pow_of_dvd
  rw [SimpleFunc.dvd_iff]
  intro q
  rw [SimpleFunc.sub_apply]
  change WInt.map _ _ (Leg.xi p (Leg.band c (c + Phase.period p)) q) ∣
    WInt.map _ _ (AInf.zPow p ((p : ℚ≥0) ^ freq p c q)) - (p.val : WInt p n)
  rw [Leg.xi_band q lec, freq_add_period, AInf.xiProd_one, ← map_natCast (WInt.map p n),
    ← map_sub]
  exact map_dvd _ (AInf.associated_xi p _).dvd

def fare (p : Nat.Primes) (c : ℝ) (k : ℕ) : Cut (Duration p) :=
  Duration.valuationCut ((top p c)^k)

lemma fee (p) (c : ℝ) (k : ℕ) :
    (fare p c k).val =ᵐ[volume] (fun q => k * Real.exp (freqVal q (freq p c q)) * Phase.period p) := by
  have x (q : Phase p) :
      Duration.exponentOf (((top p c)^k) q).val = k * (p : ℝ)^(freq p c q) := by
    apply WithTop.coe_injective
    rw [SimpleFunc.pow_apply, Duration.coe_exponentOf (by simp [top_ne])]
    rw [SubmonoidClass.coe_pow, AddValuation.map_pow]
    change k • Tilt.v (pFlatPow p _).val = _
    rw [v_pFlatPow, ← WithTop.coe_nsmul]
    simp
  filter_upwards [Duration.valuationCut_ae ((top p c)^k)] with q hq
  rw [fare, hq, x, Phase.delta, exp_freqVal, Real.exp_neg]
  ring

/-- Elementary first-order identity in a ring image. -/
lemma premium {R S : Type*} [CommRing R] [Ring S] (f : R →+* S)
    (x y : R) (h : f ((x-y)^2) = 0) (k : ℕ) (j : R) :
    f ((y+j*(x-y))*x^k) = f ((y+(j+k)*(x-y))*y^k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' x, ← mul_assoc,
      show (y+j*(x-y))*x = j*(x-y)^2 + y*(y+(j+1)*(x-y)) by ring, map_mul,
      map_add, map_mul, h, mul_zero, zero_add, map_mul, mul_assoc, ← map_mul, ih,
      ← map_mul]
    congr 1
    push_cast
    ring

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  (S : Sense R p I) {ps : List (Cut (STw p I))} {x : Wrd I}

lemma oct_duration (i : I) (c : ℝ) (k : ℕ)
    (hl : Live (S.X x) [S.net.c i] ps) :
    NatDuration
      (TowerEnd.slot ps hl ((S.sky x).op i ((octave p S.n c)^k)))
      (STw.dur i (fare p c k)) := by
  have e : (octave p S.n c)^k = ((top p c)^k).map (WInt.teich p S.n) := by
    ext
    simp [octave]
  rw [e]
  exact S.teich_duration_slot x i ((top p c)^k) (fun q => by simp [top_ne]) hl

variable {S} {i : I} {l : Cut Leg}

lemma oct_live (hk : QSlot.Killed (S.slot x ps) (legCut i l)) :
    Live (S.X x) [S.net.c i] ps :=
  ((S.moored_leg i l).live x).res (fun _ h => List.mem_singleton.mp h ▸ hk)

lemma oct_nil (c : ℝ) (hl : l.val ≤ (2 : ℕ) • Leg.band c (c + Phase.period p))
    (hk : QSlot.Killed (S.slot x ps) (legCut i l)) :
    TowerEnd.slot ps (oct_live hk)
      ((S.sky x).op i ((octave p S.n c - p.val)^2)) = 0 := by
  have h := (S.xi_duration_slot x i l (oct_live hk)).killed_iff.mp hk
  obtain ⟨u, e⟩ := nil S.n c _ hl
  rw [e, map_mul, map_mul, h]
  exact zero_mul _

lemma oct_upper (d : Cut (STw p I)) (c : ℝ) (k : ℕ)
    (hl : l.val ≤ (2 : ℕ) • Leg.band c (c + Phase.period p))
    (hk : QSlot.Killed (S.slot x ps) (legCut i l))
    (h : d ≤ STw.dur i (fare p c k)) :
    CatCenter.Invertible (Nat.cast (p.val^(k+1))) (increase (S.slot x ps) d) := by
  let f : SimpleFunc (Phase p) (WInt p S.n) →+* End (QSlot (S.X x) ps) :=
    (TowerEnd.slot ps (oct_live hk)).comp ((S.sky x).op i)
  have e := premium f _ _ (oct_nil c hl hk) k (-k)
  rw [neg_add_cancel, zero_mul, add_zero, ← pow_succ', ← Nat.cast_pow, map_natCast,
    ← nsmul_one (p.val^(k+1)), map_mul] at e
  obtain ⟨r,hr⟩ := (oct_duration S i c k (oct_live hk)).reverse _ _ e
  replace hr : ((r.relax (neg_le_neg (show d.val ≤ _ from h))).relax
      (neg_nonpos.mpr d.property)) = _ := (Sat.relax_relax ..).trans hr
  simpa only [CatCenter.Invertible, CatCenter.app_natCast] using Sat.exists_mul_increase hr

lemma oct_lower (d : Cut (STw p I)) (c : ℝ)
    (hl : l.val ≤ (2 : ℕ) • Leg.band c (c + Phase.period p))
    (hk : QSlot.Killed (S.slot x ps) (legCut i l))
    (h : STw.dur i (fare p c S.n) ≤ d) :
    p.val • increase (S.slot x ps) d = 0 := by
  let f : SimpleFunc (Phase p) (WInt p S.n) →+* End (QSlot (S.X x) ps) :=
    (TowerEnd.slot ps (oct_live hk)).comp ((S.sky x).op i)
  have e := premium f _ _ (oct_nil c hl hk) S.n 0
  have e0 : ((p.val : SimpleFunc (Phase p) (WInt p S.n)))^S.n = 0 := by
    ext
    exact WInt.p_pow_zero ..
  rw [e0, mul_zero, _root_.map_zero, zero_mul, add_zero, ← nsmul_eq_mul, map_nsmul] at e
  apply NatTrans.ext
  funext t
  change p.val • (QSlot (S.X x) ps).map (homOfLE _) = 0
  obtain ⟨a,t'⟩ := (oct_duration S i c S.n (oct_live hk)).factor_app t
  have e1 := NatTrans.congr_app e t
  let a' := STw.dur i (fare p c S.n)
  have hz : p.val • inc (QSlot (S.X x) ps) a' t = 0 := by
    rw [← cancel_epi a.hom, Preadditive.comp_nsmul, Limits.comp_zero, ← t']
    exact e1
  have hz2 : t - d.val ≤ t - a'.val := sub_le_sub_left (show a'.val ≤ d.val from h) t
  rw [← homOfLE_comp hz2 (sub_le_self _ a'.property), CategoryTheory.Functor.map_comp,
    ← Preadditive.comp_nsmul]
  unfold inc at hz
  rw [hz, Limits.comp_zero]

/-- Raising at r by width t is invertible up to the upper premium.
Applies on all sensors (even away from r, then actually invertible). -/
public lemma upper {a b : ℝ} {r : Nat.Primes}
    (short : b - a ≤ Real.log r.val)
    (hl : l.val ≤ (2 : ℕ) • Leg.band a b)
    (hk : S.Killed ps (legCut i l)) (t : NNReal) (k : ℕ)
    (h : t.val ≤ k * Real.exp a * Real.log r.val) :
    CatCenter.Invertible (Nat.cast (r.val^(k+1)))
      (increase (S.slot x ps) (STw.ordPin p i (WKey.duration (.finite (ratPlace r)) t))) := by
  by_cases hp : r = p
  · subst r
    rw [ordPin_duration]
    have bound : b ≤ a + Phase.period p := sub_le_iff_le_add'.mp short
    refine oct_upper _ a k
      (hl.trans (nsmul_le_nsmul_right (Leg.band_mono le_rfl bound) _)) (hk x) ?_
    apply (STw.dur i).monotone'
    change Duration.const p t.val ≤ (fare p a k).val
    apply Duration.le_iff.mpr
    filter_upwards [fee p a k] with q hq
    rw [Duration.const_apply, hq]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (freqVal_mem q a).1)
        (by positivity)) (Phase.period_pos p).le)
  · have ne : Place.finite (ratPlace r) ≠ Place.finite (ratPlace p) :=
      fun e => hp (by simpa using Place.finite.inj e)
    suffices IsIso (increase (S.slot x ps) (STw.ordPin p i (WKey.duration (.finite (ratPlace r)) t))) from
      CatCenter.Invertible.of_iso ..
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    exact (S.iso_inc_of_acyclic x
      ((S.acyclic_duration_leg x i ne t l).subperm (List.Perm.swap ..).subperm) hk)

/-- At precision k, the lower price: the increase is zero up to p
whenever its expected divisibility reaches k. -/
public lemma lower {a b : ℝ}
    (short : b - a ≤ Real.log p.val)
    (hl : l.val ≤ (2 : ℕ) • Leg.band a b)
    (hk : S.Killed ps (legCut i l)) (t : NNReal)
    (h : S.n * Real.exp b * Real.log p.val ≤ t.val) :
    p.val • increase (S.slot x ps) (STw.ordPin p i (WKey.duration (.finite (ratPlace p)) t)) = 0 := by
  rw [ordPin_duration]
  have bound : b - Phase.period p ≤ a := sub_le_comm.mp short
  refine oct_lower _ (b - Phase.period p)
    (hl.trans (nsmul_le_nsmul_right
      (Leg.band_mono bound (sub_add_cancel ..).ge) _)) (hk x) ?_
  apply (STw.dur i).monotone'
  change (fare p (b-Phase.period p) S.n).val ≤ Duration.const p t.val
  apply Duration.le_iff.mpr
  filter_upwards [fee p (b-Phase.period p) S.n] with q hq
  rw [Duration.const_apply, hq]
  apply le_trans _ h
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) (Phase.period_pos p).le
  exact (freqVal_mem q _).2.le.trans (sub_add_cancel ..).le

end Octave
end BSD.P4.Sense

/-! ## Price on a visible rung -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 P3 Sense SharedCat LegTwist Log

section
universe h
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
  [Preadditive P] [Preadditive Q]
  {X Y : Obj P} {x y : Q} {F : P ⥤ Q} [F.Additive]
  (r : Viewer F X x) (s : Viewer F Y y)

lemma peer_inv (n : ℕ) {f : X ⟶ Y} (h : CatCenter.Invertible n f) :
    CatCenter.Invertible n (r.peer s f) := by
  simp only [CatCenter.Invertible, CatCenter.app_natCast] at h ⊢
  obtain ⟨g,h₁,h₂⟩ := h
  exact ⟨s.peer r g, by rw [← Viewer.peer_comp, h₁, Viewer.peer_nsmul, Viewer.peer_id],
    by rw [← Viewer.peer_comp, h₂, Viewer.peer_nsmul, Viewer.peer_id]⟩

end

variable {C : Context} {W : WX C} {X Y : Dress C}

lemma peer_raise {z : W.Tray} {d e : W.T} (s : W.Probe)
    (a : (z.box d).Film s.i X) (b : (z.box e).Film s.i Y) (le : d ≤ e) :
    (a.chart s).peer (b.chart s)
        ((Γ (z.skin s)).map (homOfLE ((s.tw W.dial).monotone le))) =
      s.raw.map (X.res Y) := by
  exact (a.peer_send s b ((a.solid.test s).naturality le)).trans
    (congrArg s.raw.map (a.sees.send_raise b.sees le))

section
variable {I T : Type} {P : Type*} [Finite I]
  [Preorder T] [AddCommGroup T] [IsOrderedAddMonoid T]
  [Category.{0} P] [Preadditive P]
  (A : Sh I T (Obj P)) (d : Cut T) (n : ℕ)
  {a b : T}

lemma high (h : CatCenter.Invertible n (QSlot.increase A d))
    (e : a = b - d.val) (l : a ≤ b) :
    CatCenter.Invertible n ((Γ A).map (homOfLE l)) := by
  subst a
  exact h.map (CatCenter.pairs_natCast (((evaluation _ _).obj b) ⋙ sections I _) _)

lemma low (h : n • QSlot.increase A d = 0)
    (e : a = b - d.val) (l : a ≤ b) :
    n • ((Γ A).map (homOfLE l)) = 0 := by
  subst a
  let F := ((evaluation _ _).obj b) ⋙ sections I (Obj P)
  exact (F.map_nsmul ..).symm.trans ((congrArg F.map h).trans (F.map_zero ..))
end

/-- Certificate exposing two dressed cells as a single rise in one tray.
The cuts include a leg l on x; the rise is a pin (at x, p). -/
public structure Rung (C : Context) (X Y : Dress C)
    (p : Nat.Primes) (t : NNReal) (a b : ℝ) where
  short : b - a ≤ Real.log p.val
  W : WX C
  i : W.α
  x : W.I
  l : Cut W.L
  thin : l.val i ≤ (2 : ℕ) • Leg.band a b
  z : W.Tray
  cut : legCut x l ∈ z.ps
  w : Cut W.P
  width : w.val i = (WKey.duration (.finite (ratPlace p)) t).val
  d : W.T
  e : W.T
  rise : e - (pinCut x w).val = d
  src : (z.box d).Film i X
  tgt : (z.box e).Film i Y

namespace Rung
variable {p : Nat.Primes} {t : NNReal} {a b : ℝ}
variable (r : Rung C X Y p t a b)

lemma le : r.d ≤ r.e := r.rise ▸ sub_le_self _ (pinCut r.x r.w).prop

abbrev probe (q : Nat.Primes) (n : ℕ) : r.W.Probe := ⟨r.i,q,n⟩

variable (q : Nat.Primes) (n : ℕ)
local notation "s" => r.probe q n
local notation "u" => Sonde.tw (s) r.W.dial

def leg : Cut Leg := ⟨r.l.val r.i, r.l.prop r.i⟩

lemma killed : (s).sense.Killed ((s).cuts r.W.dial r.z.ps) (legCut r.x r.leg) := by
  intro v
  apply QSlot.killed
  exact (List.mem_map.mpr ⟨_, r.cut, tw_legCut r.W s r.x r.l⟩)

def fee : Cut (STw q r.W.I) :=
  STw.ordPin q r.x (WKey.duration (.finite (ratPlace p)) t)

lemma fee_d : u r.d = u r.e - (r.fee q).val := by
  rw [← r.rise, (u).sub]
  have h : (u).cut (pinCut r.x r.w) = r.fee q := by
    rw [tw_pinCut]
    exact congrArg (STw.ordPin q r.x) (Subtype.ext r.width)
  rw [← h]; rfl

include r in
public lemma upper (k : ℕ) (h : t.val ≤ k * Real.exp a * Real.log p.val) :
    CatCenter.Invertible (Nat.cast (p.val^(k+1)))
      ((Raw.baseChange (C.R.reduce (q.val^n))).map (X.res Y)) := by
  change CatCenter.Invertible _ ((s).raw.map _)
  rw [← peer_raise s r.src r.tgt r.le]
  apply peer_inv
  exact high (r.z.skin s) (r.fee q) _
    (Octave.upper (l := r.leg) r.short r.thin (r.killed q n) t k h) (r.fee_d q n) _

include r in
public lemma lower (h : n * Real.exp b * Real.log p.val ≤ t.val) :
    (Raw.baseChange (C.R.reduce (p.val^n))).map (p.val • X.res Y) = 0 := by
  let v := r.probe p n
  change v.raw.map _ = _
  rw [CategoryTheory.Functor.map_nsmul, ← peer_raise v r.src r.tgt r.le,
      ← Viewer.peer_nsmul]
  refine (congrArg ((r.src.chart v).peer (r.tgt.chart v)) ?_).trans (Viewer.peer_zero ..)
  exact low (r.z.skin v) (r.fee p) _
    (Octave.lower (l := r.leg) r.short r.thin (r.killed p n) t h) (r.fee_d p n) _

end Rung
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
