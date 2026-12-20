module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Mono
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
import OAI.NumberTheory.BSD.RADCOM.EC.Local.YZ
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Strict

/-! # Carrying a section to the origin for local jet estimates

The cube correction
```
  n θ(P+z) + 2 θ(T+z) + 3 θ(-T+z)
    ≅ n θ(P) + 2 θ(T) + 3 θ(-T) + (n+5) θ(z),    T = nP,
```
including gauge isometry.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
open CategoryTheory AG AG.Space
set_option autoImplicit false

variable {E : Curve} (n : ℕ)

local notation "θ" => E.theta KB
local notation "C" => E.X KB
local notation "R" => LR.self KB

/-! Universal basepoint-rigidified iso on two axes (or pulled to
any test space). It is isometric if we rigidify at any point with
z=0: indeed size is constant, so evaluate there, where source and
target gauge weights coincide. -/

section general
variable {X Y : Space KB} (p z : X ⟶ E.X KB)

private def src : Line X :=
  (n • θ).pull (z + p) +
    ((2 • θ).pull (z + n • p) + (3 • θ).pull (z + -(n • p)))

private def tgt : Line X :=
  ((n+5) • θ).pull z + src n p 0

private lemma pull_src (f : Y ⟶ X) :
    (src n p z).pull f = src n (f ≫ p) (f ≫ z) := by
  simp [src, Line.pull_add, ← Line.pull_comp]

private lemma pull_tgt (f : Y ⟶ X) :
    (tgt n p z).pull f = tgt n (f ≫ p) (f ≫ z) := by
  rw [tgt, Line.pull_add, pull_src, ← Line.pull_comp, Hom.comp_zero, tgt]

private lemma iso_ready [CubeLaw] (o : pt KB ⟶ X) :
    (tgt n p z - src n p z).Ready o := by
  rw [Line.ready_sub, pull_src, pull_tgt]
  constructor
  · simp [src, tgt, theta_pt, Line.pull_nsmul]
  · simp only [tgt, src, zero_add, map_add, Line.pic_pull, map_nsmul, pic_theta_add,
      pic_poincare_neg_right, pic_poincare_nsmul_right, smul_add, add_smul]
    abel

variable {r : RP} (v : Abs r)

private def mass (P Q : C R) : ℝ :=
  (n • θ).gauge v (Q + P) *
    ((2 • θ).gauge v (Q + n • P) * (3 • θ).gauge v (Q + -(n • P)))

variable [X.Group] [X.ProperConnected] [X.ValProper]

private lemma gauge_src (hp : p.Additive) (hz : z.Additive) (x) :
    (src n p z).gauge v x = mass n v (p x) (z x) := by
  rw [src, Line.gauge_add, Line.gauge_add,
    (E.theta_canonical.nsmul _).gauge_pull (hz.add hp),
    (E.theta_canonical.nsmul _).gauge_pull (hz.add (hp.nsmul n)),
    (E.theta_canonical.nsmul _).gauge_pull (hz.add (hp.nsmul n).neg)]
  rfl

private lemma gauge_tgt (hp : p.Additive) (hz : z.Additive) (x) :
    (tgt n p z).gauge v x = ((n+5) • θ).gauge v (z x) * mass n v (p x) 0 := by
  rw [tgt, Line.gauge_add, (E.theta_canonical.nsmul _).gauge_pull hz,
    gauge_src n p _ v hp .zero]
  rfl

private lemma gauge_iso [CubeLaw] (hp : p.Additive) (hz : z.Additive)
    (o : pt KB ⟶ X) (ho : z (o («R» := R) ⟨⟩) = 0) (x : X R) :
    v.abs ((tgt n p z - src n p z).canon o x) *
      (((n+5) • θ).gauge v (z x) * mass n v (p x) 0) =
      mass n v (p x) (z x) := by
  rw [← gauge_tgt n p z v hp hz, ← gauge_src n p z v hp hz,
    ← div_eq_one_iff_eq (Line.gauge_pos ..).ne',
    mul_div_assoc, ← Line.gauge_sub, ← Line.size]
  have eq := Line.size_unit (iso_ready n p z o).canon_mem (Line.canon_isUnit ..) v
  rw [eq, ← eq (o ⟨⟩), Line.size, Line.canon_basepoint, map_one, one_mul,
    Line.gauge_sub, div_eq_one_iff_eq (Line.gauge_pos ..).ne',
    gauge_src n p z v hp hz, gauge_tgt n p z v hp hz, ho, Line.gauge_origin, one_mul]

end general

/-! Fix P. Use unary canon over field of definition. Its norm
relation follows by pulling the universal iso normalized at
(P,0). The auxiliary sections f,g will be normalized to value
one at T,-T to preserve leading coefficient. -/

variable (P : E.Point KB)

private def constP : C ⟶ C :=
  (C).toPt ≫ E.points KB P

private lemma constP_apply (x : C R) : constP P x = P.toProj :=
  value_points P

private def tr : C ⟶ C := 𝟙 C + constP P

private lemma tr_apply (Q : E.Point KB) : tr P («R» := R) Q.toProj = (Q+P).toProj := by
  rw [tr, Hom.add_apply, constP_apply, Point.toProj_add]
  rfl

private def unarySrc : Line C :=
  (n • θ).pull (tr P) +
    ((2 • θ).pull (tr (n • P)) + (3 • θ).pull (tr (-(n • P))))

private def isoLine : Line C := (n+5) • θ - unarySrc n P

private lemma isoLine_eq :
    isoLine n P = tgt n (constP P) (𝟙 C) - src n (constP P) (𝟙 C) := by
  have e0 : src n (constP P) 0 = 0 := by
    rw [constP, ← Hom.comp_zero (C).toPt, ← pull_src]
    simp [src, Line.pull_nsmul, theta_pt]
  rw [isoLine, tgt, e0, add_zero, Line.pull_id]
  simp [unarySrc, tr, src, constP]

private lemma isoLine_ready [CubeLaw] : (isoLine n P).Ready 0 :=
  isoLine_eq n P ▸ iso_ready ..

private lemma iso_gauge [CubeLaw] {r : RP} (v : Abs r) (x : C R) :
    v.abs ((isoLine n P).canon 0 x) * (((n+5) • θ).gauge v x * mass n v P.toProj 0) =
      mass n v P.toProj x := by
  let f := (constP P).pair (𝟙 C)
  let o := (0 : pt KB ⟶ C) ≫ f
  let L := tgt n (fst C C) (snd C C) - src n (fst C C) (snd C C)
  have e : isoLine n P = L.pull f := by
    rw [isoLine_eq, show L = tgt n _ _ - _ from rfl, Line.pull_sub, pull_tgt, pull_src]
    rfl
  have base := iso_ready n (fst C C) (snd C C) o
  rw [e, ← base.comap_canon f rfl, Hom.comap_apply, ← constP_apply P x]
  exact gauge_iso n _ _ v .fst .snd o rfl (f x)

private def carry (f g : (C).Fn) : (C).Fn →ₗ[KB] (C).Fn where
  toFun s := (isoLine n P).canon 0 *
    ((tr P).comap s * ((tr (n • P)).comap f * (tr (-(n • P))).comap g))
  map_add' _ _ := by rw [map_add, add_mul, mul_add]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc, mul_smul_comm]; rfl

private lemma carry_def (f g s) :
    carry n P f g s = (isoLine n P).canon 0 *
      ((tr P).comap s * ((tr (n • P)).comap f * (tr (-(n • P))).comap g)) := rfl

variable {n P} {f g s : (E.X KB).Fn}

private lemma carry_mem [CubeLaw] (hf : f ∈ (2 • θ).sects)
    (hg : g ∈ (3 • θ).sects) (hs : s ∈ (n • θ).sects) :
    carry n P f g s ∈ ((n+5) • θ).sects := by
  rw [carry_def]
  exact (isoLine_ready n P).canon_mul_mem_iff.mpr
    (Line.mul_mem (Line.comap_mem _ _ hs) (Line.mul_mem (Line.comap_mem _ _ hf)
      (Line.comap_mem _ _ hg)))

private lemma jet_tr (i : ℕ) : E.jet 0 i ((tr P).comap s) = E.jet P.toProj i s :=
  (jet_translate 0 _ P.toProj _).trans (by rw [zero_add])

private lemma van_tr {i} (hs : E.Van P.toProj i s) :
    E.Van 0 i ((tr P).comap s) :=
  (van_translate ..).mpr (by simpa using hs)

private lemma carry_van {i} (hs : E.Van P.toProj i s) :
    E.Van 0 i (carry n P f g s) :=
  ((van_tr hs).mul_right _).mul_left _

private lemma carry_jet [CubeLaw]
    (hf : f ∈ (2 • θ).sects) (hg : g ∈ (3 • θ).sects)
    (ef : @f R (n • P).toProj = 1)
    (eg : @g R (-(n • P)).toProj = 1)
    {i} (hs : E.Van P.toProj i s) :
    E.jet 0 i (carry n P f g s) = E.jet P.toProj i s := by
  have h := E.strict_theta KB
  have hL : (isoLine n P).Strict :=
    (h.nsmul _).sub (((h.nsmul _).pull _).add
      (((h.nsmul _).pull _).add ((h.nsmul _).pull _)))
  have h0 : E.jet 0 0 ((isoLine n P).canon 0) = 1 := by
    rw [hL.jet_zero (isoLine_ready n P).canon_mem]
    exact Line.canon_basepoint _ _ («R» := R) ⟨⟩
  rw [carry_def, ((van_tr hs).mul_right _).jet_mul_left, h0, one_mul,
    (van_tr hs).jet_mul_right, van_zero_order.jet_mul_right,
    jet_tr, jet_tr, jet_tr, jet_zero _ hf, jet_zero _ hg,
    ef, eg, mul_one, mul_one]

variable {F : NF}

private lemma tr_over (hp : P ∈ E.rational F) : (tr P).Over F :=
  Hom.Over.id.add (Hom.Over.toPt.comp ((E.over_points_iff P).mpr hp))

private lemma carry_over (hp : P ∈ E.rational F)
    (hf : f.Over F) (hg : g.Over F) (hs : s.Over F) :
    (carry n P f g s).Over F := by
  have a := tr_over hp
  have b := tr_over (nsmul_mem hp n)
  have c := tr_over (neg_mem (nsmul_mem hp n))
  have h : (θ).Over F := E.over_theta
  have hL : (isoLine n P).Over F :=
    (h.nsmul _).sub (((h.nsmul _).pull a).add
      (((h.nsmul _).pull b).add ((h.nsmul _).pull c)))
  exact (hL.canon .zero).mul ((hs.comap a).mul ((hf.comap b).mul (hg.comap c)))

variable (n P f g s)

private lemma carry_size [CubeLaw] {r : RP} (v : Abs r) (Q : E.Point KB) :
    ((n+5) • θ).size v (carry n P f g s) Q.toProj *
      (E.greenV v P ^ n *
        (E.greenV v (n • P) ^ 2 * E.greenV v (-(n • P)) ^ 3)) =
    (n • θ).size v s (Q+P).toProj *
      ((2 • θ).size v f (Q + n • P).toProj *
        (3 • θ).size v g (Q + -(n • P)).toProj) := by
  have em : mass n v P.toProj 0 =
      E.greenV v P ^ n * (E.greenV v (n • P) ^ 2 * E.greenV v (-(n • P)) ^ 3) := by
    simp only [mass, zero_add, ← gauge_theta, Line.gauge_nsmul,
      Point.toProj_neg, Point.toProj_nsmul]
  rw [← em, Line.size, carry_def, Fn.mul_apply, map_mul, mul_comm (v.abs _),
    mul_assoc, mul_assoc, iso_gauge, Fn.mul_apply, Fn.mul_apply,
    Hom.comap_apply, Hom.comap_apply, Hom.comap_apply, tr_apply, tr_apply, tr_apply,
    map_mul, map_mul, mass, Line.size, Line.size, Line.size,
    mul_mul_mul_comm, mul_mul_mul_comm (v.abs (@f R _)) _ (Line.gauge ..)]
  rw [Point.toProj_add, Point.toProj_add, Point.toProj_add, Point.toProj_neg, Point.toProj_nsmul]

/-! ## Choosing auxiliary sections for normalization -/

variable {n P f g s} {r : RP}

private def Aux (P : E.Point KB) (F : NF) (v : Abs r) (n : ℕ) (K : ℝ) : Prop :=
  (K = 1 → ∃ x ∈ F, v.abs x = E.greenV v P ^ n) ∧
  ∃ s ∈ (n • θ).sects, s.Over F ∧ @s R P.toProj = 1 ∧
    ∀ w : Abs r, w.restr F = v.restr F → ∀ Q : E.Point KB,
      (n • θ).size w s Q.toProj ≤ K^2 * E.greenV w P ^ n

private lemma aux_pair (hp : P ∈ E.rational F) (v : Abs r) {K : ℝ} (hK : 0 < K)
    (hf : f ∈ (n • θ).sects) (hg : g ∈ (n • θ).sects)
    (of_ : f.Over F) (og : g.Over F)
    (hb : ∀ (w : Abs r) (Q : E.Point KB),
      let m := max ((n • θ).size w f Q.toProj) ((n • θ).size w g Q.toProj)
      m ≤ K ∧ 1 ≤ K * m) :
    Aux P F v n K := by
  let m := max ((n • θ).size v f P.toProj) ((n • θ).size v g P.toProj)
  have he : ∃ t, (t = f ∨ t = g) ∧ (n • θ).size v t P.toProj = m := by
    rcases max_choice ((n • θ).size v f P.toProj) ((n • θ).size v g P.toProj) with e|e
    · exact ⟨_, .inl rfl,e.symm⟩
    · exact ⟨_, .inr rfl,e.symm⟩
  obtain ⟨t,ht,eq⟩ := he
  have hm : 1 ≤ K * m := (hb v P).2
  let x : KB := @t R P.toProj
  have hne : x ≠ 0 := by
    rw [show x = @t R P.toProj from rfl, ← Line.size_pos_iff (n • θ) v, eq]
    exact pos_of_mul_pos_right (one_pos.trans_le hm) hK.le
  have mem : t ∈ (n • θ).sects := ht.elim (· ▸ hf) (· ▸ hg)
  have ot : t.Over F := ht.elim (· ▸ of_) (· ▸ og)
  have hx : x ∈ F := E.eval_mem mem ot hp
  have ex : v.abs x * E.greenV v P ^ n = m := by
    rw [← eq, size_nsmul_theta]
  constructor
  · rintro rfl
    refine ⟨x⁻¹, inv_mem hx, ?_⟩
    rw [map_inv₀]
    apply inv_eq_of_mul_eq_one_right
    rw [ex]
    rw [one_mul] at hm
    exact hm.antisymm' (hb v P).1
  refine ⟨x⁻¹ • t, Submodule.smul_of_tower_mem _ _ mem, ot.smul (inv_mem hx),
    inv_mul_cancel₀ hne, fun w hw Q => ?_⟩
  rw [Line.size_smul, map_inv₀, AV.restr_eq_iff.mp hw _ hx, E.greenV_congr hp hw,
    inv_mul_le_iff₀ (v.abs.pos hne), mul_left_comm, ex, sq, mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right hK.le hm)
  rcases ht with rfl | rfl
  · exact le_trans (le_max_left ..) (hb w Q).1
  · exact le_trans (le_max_right ..) (hb w Q).1

private lemma aux_two (hp : P ∈ E.rational F) (v : Abs r) :
    Aux P F v 2 (E.geoSlack r) := by
  refine aux_pair hp v (one_pos.trans_le (E.one_le_geoSlack _)) (E.sx_mem KB)
    (Line.pow_mem (E.sz_mem KB) 2) E.over_sx (E.over_sz.pow _) ?_
  intro w Q
  rw [size_nsmul_theta, size_nsmul_theta, Fn.pow_apply, map_pow,
    ← max_mul_of_nonneg _ _ (pow_nonneg (E.greenV_pos w Q).le _), mul_comm]
  exact E.greenV_xz w Q

private lemma aux_three (hp : P ∈ E.rational F) (v : Abs r) :
    Aux P F v 3 (E.geoSlack r ^ 5) := by
  refine aux_pair hp v (pow_pos (one_pos.trans_le (E.one_le_geoSlack _)) _) (E.sy_mem KB)
    (Line.pow_mem (E.sz_mem KB) 3) E.over_sy (E.over_sz.pow _) ?_
  intro w Q
  rw [size_nsmul_theta, size_nsmul_theta, Fn.pow_apply, map_pow,
    ← max_mul_of_nonneg _ _ (pow_nonneg (E.greenV_pos w Q).le _), mul_comm]
  exact E.greenV_yz w Q

public lemma value_greenV (hp : P ∈ E.rational F)
    {p : Nat.Primes} (hg : E.Good p) (v : Abs (some p)) :
    ∃ x ∈ F, v.abs x = E.greenV v P := by
  obtain ⟨x,hx,ex⟩ := (aux_two hp v).1 (E.geoSlack_good hg)
  obtain ⟨y,hy,ey⟩ := (aux_three hp v).1 (by rw [E.geoSlack_good hg, one_pow])
  refine ⟨y / x, div_mem hy hx, ?_⟩
  rw [map_div₀, ex, ey, div_eq_iff (pow_pos (E.greenV_pos ..) _).ne', ← pow_succ']

/-- Linear operator for transporting sections via cube correction. -/
public structure Transport (n : ℕ) (P : E.Point KB) (F : NF)
    {r : RP} (v : Abs r) (K : ℝ) (L : (C).Fn →ₗ[KB] (C).Fn) : Prop where
  mem {s : _} (hs : s ∈ (n • θ).sects) : L s ∈ ((n+5) • θ).sects
  field {s : (C).Fn} (hs : s.Over F) : (L s).Over F
  van {s : _} {i} (hs : E.Van P.toProj i s) : E.Van 0 i (L s)
  jet {s : _} {i} (hs : E.Van P.toProj i s) : E.jet 0 i (L s) = E.jet P.toProj i s
  bound {w : Abs r} (hw : w.restr F = v.restr F) (s : _) (Q : E.Point KB) :
    ((n+5) • θ).size w (L s) Q.toProj ≤
      (E.clip r (Real.exp K) / E.greenV w P ^ n) *
        (n • θ).size w s (Q + P).toProj

public theorem transport [CubeLaw] (E : Curve) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : NF} {P : E.Point KB}, P ∈ E.rational F →
      ∀ (n : ℕ) {r : RP} (v : Abs r), ∃ L, Transport n P F v K L := by
  let B := E.geoSlack none ^ 12
  have hB : 1 ≤ B := one_le_pow₀ (E.one_le_geoSlack _)
  refine ⟨Real.log B, Real.log_nonneg hB, ?_⟩
  intro F P hp n r v
  obtain ⟨f,hf,of_,ef,bf⟩ := (aux_two (nsmul_mem hp n) v).2
  obtain ⟨g,hg,og,eg,bg⟩ := (aux_three (neg_mem (nsmul_mem hp n)) v).2
  refine ⟨carry n P f g, carry_mem hf hg, carry_over hp of_ og, carry_van,
    carry_jet hf hg ef eg, ?_⟩
  intro w hw s Q
  have eq (r : RP) : E.clip r (Real.exp (Real.log B)) = E.geoSlack r ^ 12 := by
    rw [Real.exp_log (one_pos.trans_le hB)]
    cases r with
    | none => rfl
    | some p =>
      by_cases h : E.Good p
      · rw [E.clip_good h, E.geoSlack_good h, one_pow]
      · rw [E.clip_bad h]
        simp [B, geoSlack, h]
  rw [eq, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (E.greenV_pos ..) _)]
  have e := carry_size n P f g s w Q
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos (E.greenV_pos w (n • P)) 2)
    (pow_pos (E.greenV_pos w (-(n • P))) 3))
  rw [mul_assoc, e, mul_comm (E.geoSlack r ^ 12), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Line.size_nonneg ..)
  refine le_trans (mul_le_mul (bf w hw _) (bg w hw _) (Line.size_nonneg ..)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← pow_mul, ← pow_add]

end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
