module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Pairing
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Kernel
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-!
# Comparison on the second interval (before literal calculation)

* Tight cone on each pair;
* big intersections with shared criterion;
* woven comparison, transferring from low vertical to surrogate.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh C14 OAI.NumberTheory.HeckeWeil.AR
attribute [local instance] Coh.blFrac

variable {W : Coh} [W.Zonal] {E : Curve}

public structure Side (P : Packets W 1 E) (C n : ℝ) (B : Box) (X : Wing W E.dyadic) : Prop where
  reg : W.Register X.obj
  sound {q : Nat.Primes} {h : ℝ} : q ∈ P.D.primes → 0 < h →
    (X.bar (W.place q) h).Sound (W.place q) h
  beam : Nonempty (Beam P B X (C*n))

variable [BackAPI] [BackLocal] [DrumAPI]
  {P : Packets W 1 E} {C d n : ℝ} {A B : Box}
  {X Y G : Wing W E.dyadic}

section econ

/- Generic width-change estimates. -/
variable {D : Drum W} (g : D.Good)
  (hw : B.mass ≤ width d)
include g hw

private theorem supporting (low : price d n ≤ B.lowDepth D.p (width d - B.mass)) :
    Supporting (price d n) (D.S B (width d)) := by
  intro U u
  rw [slack, sub_nonneg]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right low (Cut.len_nonneg U)
    _ ≤ _ := g.low_le_drop g.p_mem hw u
    _ ≤ _ := sub_le_self _ (g.cost_nonneg le_rfl (g.regular_map_del u ..))

private theorem economy (l : Large C d) (hn : 0 < n)
    (high : B.highDepth D.p (width d - B.mass) ≤ price d n + 1/10^71 * (d*n))
    {U V : W.G.Back.Cut}
    (u : U ≤ (W.H (D.S B (width d))).full)
    (eq : (D.del D.p B (width d) B.mass).map U = V)
    (r : W.Regular (D.S B B.mass) V)
    (cost : W.cost (D.S B B.mass) V ≤ C*n * W.r (D.S B B.mass)) :
    W.Regular (D.S B (width d)) U ∧
    slack (price d n) (D.S B (width d)) U ≤
      1/10^70 * (d*n * W.r (D.S B (width d))) := by
  subst V
  have reg := g.regular_comap_del r D.p (width d)
  rw [(g.iso_del g.p_mem B hw).mono.comap_map (by rwa [g.src_del])] at reg
  refine ⟨reg,?_⟩
  have de := (g.drop_le_high g.p_mem hw reg).trans
    (mul_le_mul_of_nonneg_right high (Cut.len_nonneg U))
  rw [Drum.drop] at de
  have e := len_mono u
  rw [Ob.len_full, W.rk_H] at e
  have de' := mul_le_mul_of_nonneg_left e (mul_pos l.pos hn).le
  rw [g.rank_S, ← g.rank_S B (width d)] at cost
  have sc : C ≤ 9/10^71 * d := by linarith only [l.high,l.pos]
  rw [slack]
  linarith only [de,de',cost,mul_le_mul_of_nonneg_right sc
    (mul_nonneg hn.le (W.r_nonneg (D.S B (width d))))]

end econ

variable (g : P.Good 1)

section slot

variable (t : Trim P.D d n B)
include g t

private theorem tight (l : Large C d) (x : Side P C n B X)
    (z : Beam P B X (C*n)) :
    Tight (P.wing B (width d)) X P.D.v (d*n) (price d n) (z.cut (width d)) := by
  have hd := mul_pos l.pos t.npos
  have ex := g.drum.extend x.reg
  obtain ⟨r,hc⟩ := economy ex t.small l t.npos t.high (z.le _) (z.rad t.small) z.regular z.cost
  refine ⟨r, ?_, supporting ex t.small t.low, ?_, hc, z.profile _ g.drum.p_mem hd⟩
  · rw [price, width]
    linarith only [t.npos]
  · change slack _ (P.D.S B (width d)) (W.H (P.D.S B (width d))).full ≤ _ * (_ * W.r (P.D.S B _))
    rw [slack, (g.drum.bundle_S ..).cost_full, Ob.len_full, W.rk_H]
    linarith only [t.full, mul_nonneg hd.le (W.r_nonneg (P.D.S B (width d)))]

variable {q : Nat.Primes} (hq : q ∈ P.D.primes) {h : ℝ} (hh : 0 < h)
include hq hh
local notation "u" => (W.place q)

omit hq [BackAPI] [BackLocal] [DrumAPI] in
private theorem vertical :
    ((P.wing B (width d)).bar u h).Sound u h where
  live := (t.positive g).bred (Drum.normal q) hh
  strong i r := (t.positive g).bar (Drum.normal q) hh
    (((g.fam B _).fan (i := 0) (Set.mem_univ _)).le i r)

private theorem caught (l : Large C d) (K : Criterion P d)
    (x : Side P C n B X) {U} (rx : Ready X P.D.v (d*n) U)
    {s : Finset E.dyadic} (hs : Enough s) :
    0.0009 * len ((u).bar h X.obj U) ≤
      len (K.cut q h B ⊛ (u).bar h X.obj U ⊓
        grid ((P.wing B (width d)).bar u h) (X.bar u h) s) := by
  have hd := mul_pos l.pos t.npos
  obtain ⟨z⟩ := x.beam
  have cap := (tight g t l x z).caught (Drum.normal _) hd (t.positive g) rx
    ((g.fam B _).fan (i := 0) (Set.mem_univ _)) ⟨x.reg.bundle,x.reg.pos⟩
    (K.on B) (K.neutral.mul x.reg.neutral) (K.receive hd.le t.score) (Drum.normal q) hh
  exact cap.trans (len_mono (inf_le_inf le_rfl ((z.profile _ hq hh).le_grid s hs)))

end slot

variable {q : Nat.Primes}

public structure Pairing.Correct (R : Pairing E.dyadic q) : Prop where
  enough : Enough R.labels
  cover : R.sectors.sup id = ⊤
  sends : ∀ i ∈ R.labels, ∀ S ∈ R.sectors, S.Sends 1 i (R.g i S)

/-- Surrogate grid. -/
@[expose] public def Pairing.test (R : Pairing E.dyadic q) (h : ℝ) (G X : Wing W E.dyadic) :=
  (R.reed (X.bar (W.place q) h)).woven (G.bar (W.place q) h) σ

variable {n' h : ℝ}
  (ta : Trim P.D d n' A) (tb : Trim P.D d n B)
  (hh : 0 < h) (dn : Link P.D q h A B)

local notation "v" => (W.place q)
local notation "R_" Z:arg => (Place.bred v h Z)

include g hh dn in
omit [DrumAPI] in
private theorem ratio {Z : Wing W E.dyadic} (b : W.Bundle Z.obj) :
    W.bmass (whole ((P.wing A (width d)).bar v h) (Z.bar v h)) =
      0.9 * W.bmass (whole ((P.wing B (width d)).bar v h) (Z.bar v h)) := by
  have eq (F : Box) :
      W.bmass (whole ((P.wing F (width d)).bar v h) (Z.bar v h)) =
        h * (P.D.ρ * F.mass * W.r Z.obj) := by
    change W.bmass (R_ (P.D.S F (width d)) * R_ Z.obj).full = _
    rw [← (v).bred_mul hh.le, (Drum.normal q).bmass_bred hh.le
      ((g.drum.bundle_S ..).mul b), W.r_mul, g.drum.rank_S]
  rw [eq,eq,dn.ratio]
  ring

include g ta tb hh dn

/-- Main local step, reducing to the horizontal test alone. -/
public theorem second
    (l : Large C d) (K : Criterion P d) (small : len (K.cut q h B) ≤ 0.0013)
    (x : Side P C n B X) (y : Side P C n' A Y) (z : Side P C n B G)
    (xy : X.obj.Apart Y.obj) (zx : G.obj.Apart X.obj) (zy : G.obj.Apart Y.obj)
    {U U'} (rx : Ready X P.D.v (d*n) U) (ry : Ready Y P.D.v (d*n') U')
    {k} (hk : k ≤ (R_ X.obj * R_ Y.obj).full)
    {R : Pairing E.dyadic q} (r : R.Correct)
    (lit :
      (Pairing.plain q R.labels).test h G X ⊛ (R_ Y.obj).full ⊓
        R.test h G Y ⊛ (R_ X.obj).full ≤
        (R_ G.obj).full ⊛ k) :
    0.0001 * W.bmass ((v).bar h X.obj U ⊛ (v).bar h Y.obj U') ≤
      W.bmass ((v).bar h X.obj U ⊛ (v).bar h Y.obj U' ⊓ k) := by
  have px : Positive X.obj := ⟨x.reg.bundle,x.reg.pos⟩
  have py : Positive Y.obj := ⟨y.reg.bundle,y.reg.pos⟩
  have a := vertical (q := q) g ta hh
  have b := vertical (q := q) g tb hh
  obtain ⟨beam⟩ := z.beam
  have e := Drum.normal (W := W) q
  refine woven_hit b (z.sound dn.mem hh) (beam.profile _ dn.mem hh)
    ((v).apart_bred hh.le xy) ((v).apart_bred hh.le zx) ((v).apart_bred hh.le zy)
    (px.bar e hh rx.le) (py.bar e hh ry.le) ?_ ?_ (K.le ..) small
    ((Pairing.plain q R.labels).on (X.bar v h))
    (R.on (Y.bar v h)) ?_ ?_ hk lit
  · rw [px.len_bar e hh rx.le, le_div_iff₀ px.pos]
    exact rx.rank
  · rw [py.len_bar e hh ry.le, le_div_iff₀ py.pos]
    exact ry.rank
  · exact (caught g tb dn.mem hh l K x rx r.enough).trans (len_mono (inf_le_inf le_rfl
      (Pairing.grid_le (x.sound dn.mem hh) R.labels)))
  · refine Pairing.transport (y.sound dn.mem hh) a b r.cover (P.D.cross_on ..) ?_
      (g.drum.mono_cross dn.mem hh.le dn.align.cross _)
      ((v).bar_le ..) (K.le ..) (K.map dn.toDown)
      (ratio g hh dn y.reg.bundle) (caught g ta dn.mem hh l K y ry r.enough)
    intro i hi S hS
    exact g.cross dn.toDown (r.sends i hi S hS) _ _ _

end OAI.NumberTheory.BSD.RADCOM.Compare
