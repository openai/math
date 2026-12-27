module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Pennon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Shell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Sound

/-!
# Reading off the value at the Laurent point
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

section
variable {n : ℕ}
variable {Φ : Sea p ≃+* ℂ}
variable {J : Subgroup (Gp p)}

/-!
## Edge criterion

Measure only the geometric and mixed components of a degree-two
cochain, modulo boundaries. Write γ' for g⁻¹γg. Thus: we call a class
zero here if the geometric restriction has a primitive a, zero near 1,
and if c(g,γ') − c(γ,g) = g·a(γ') − a(γ) modulo a coboundary in γ.
This is automatic for a full coboundary with the same condition near 1.

Over the Laurent field we will see, via the detector, that even this
readout picks up the insertion of L dlog S. We take the representative
`−κ(S) ∪ L` for this insertion. Its mixed component is +L(g)κ(S)(γ);
equivalently we could read `L ∪ κ(S)`.
-/

def EdgeZero (c : Gust J → Gust J → Zinc p n) : Prop :=
  ∃ a : Billow p → Zinc p n,
    (∀ᶠ t in mist (Billow p), a t = 0) ∧
    (∀ s t, c (billow J s) (billow J t) = s • a t - a (s*t) + a s) ∧
    ∀ g : Gust J, ∃ e : Zinc p n, ∀ t,
      Zinc.chi n g.val * (g • a (roll g t)) - a t =
        t • e - e + (c g (billow J (roll g t)) - c (billow J t) g)

variable {c d : Gust J → Gust J → Zinc p n}

lemma EdgeZero.sub (hc : EdgeZero c) (hd : EdgeZero d) :
    EdgeZero (fun g h => c g h - d g h) := by
  obtain ⟨a,ha,h,h'⟩ := hc
  obtain ⟨b,hb,k,k'⟩ := hd
  refine ⟨fun t => a t - b t, ?_, ?_, ?_⟩
  · filter_upwards [ha,hb] with _ ha hb; simp [ha,hb]
  · intros; dsimp only; rw [h, k, smul_sub]; abel
  · intro g
    obtain ⟨e,he⟩ := h' g
    obtain ⟨f,hf⟩ := k' g
    refine ⟨e-f, fun t => ?_⟩
    rw [smul_sub, smul_sub]
    linear_combination he t - hf t

lemma EdgeZero.mul (hc : EdgeZero c) (x : Zinc p n) (hx : ∀ g : Gust J, g • x = x) :
    EdgeZero (fun g h => x * c g h) := by
  have hy (t : Billow p) : t • x = x := hx (billow J t)
  obtain ⟨a,ha,h,h'⟩ := hc
  refine ⟨fun t => x * a t, ha.mono (fun _ ha => by simp [ha]), ?_, ?_⟩
  · intros; dsimp only; rw [h, smul_mul', hy]; ring
  · intro g
    obtain ⟨e,he⟩ := h' g
    refine ⟨x*e, fun t => ?_⟩
    rw [smul_mul', hx, smul_mul', hy]
    linear_combination x * he t

lemma Rinsed.edge (h : Rinsed c d) : EdgeZero (fun g k => c g k - d g k) := by
  obtain ⟨a,ha,h⟩ := h
  have one (t : Billow p) : Zinc.chi n (billow J t).val = 1 := billow_Zinc_chi t
  refine ⟨fun t => a (billow J t), (tendsto_billow J).eventually ha, ?_, ?_⟩
  · intros; dsimp only; rw [h, one, one_mul, map_mul]; rfl
  · intro g
    refine ⟨a g, fun t => ?_⟩
    dsimp only
    rw [h, h, mul_billow_roll, one]
    change _ = (billow J t • a g - _) + _
    ring

/-- Insertion representative. -/
def insertL (Φ : Sea p ≃+* ℂ) (g h : Gust J) : Zinc p n :=
  -(kappa Φ n (Sea.S p) g * salt n (ell h.val.res))

lemma insertL_billow (g : Gust J) (t : Billow p) :
    insertL (n := n) Φ g (billow J t) = 0 := by
  have : (billow J t).val.res = 1 := billow_res t
  rw [insertL, this, ell_one, salt_zero, mul_zero, neg_zero]

lemma insertL_mixed (g : Gust J) (t : Billow p) :
    insertL (n := n) Φ g (billow J (roll g t)) - insertL Φ (billow J t) g =
      kappa Φ n (Sea.S p) t * salt n (ell g.val.res) := by
  rw [insertL_billow, insertL, zero_sub, neg_neg]; rfl

lemma knock_insert {r : Zinc p n}
    (h : EdgeZero (fun g k : Gust J => r * insertL Φ g k)) :
    Knock Φ J r := by
  obtain ⟨a,ha,h,h'⟩ := h
  beta_reduce at h h'
  refine ⟨a,ha,fun s t => ?_,fun g => ?_⟩
  · specialize h s t
    rw [insertL_billow, mul_zero] at h
    exact by linear_combination h
  · obtain ⟨e,he⟩ := h' g
    refine ⟨e,fun t => ?_⟩
    rw [he, ← mul_sub, insertL_mixed]
    ring

/-! ## Homogeneous value certificates -/

structure Chip (J : Subgroup (Gp p)) (x : Sea p) : Prop where
  bound : ‖x‖ ≤ 1
  mem : x ∈ (algebraMap (Rift p) (Sea p)).range
  fixed (g : Gust J) : g • x = x

variable {x y : Sea p}

lemma Chip.sub (hx : Chip J x) (hy : Chip J y) : Chip J (x-y) where
  bound := (localSubring (Sea p)).sub_mem hx.bound hy.bound
  mem := sub_mem hx.mem hy.mem
  fixed g := by rw [smul_sub, hx.fixed, hy.fixed]

lemma Chip.neg (hx : Chip J x) : Chip J (-x) where
  bound := (norm_neg _).trans_le hx.bound
  mem := neg_mem hx.mem
  fixed g := by rw [smul_neg, hx.fixed]

lemma Chip.mul (hx : Chip J x) (hy : Chip J y) : Chip J (x*y) where
  bound := (norm_mul ..).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx.bound) hy.bound)
  mem := mul_mem hx.mem hy.mem
  fixed g := by rw [smul_mul', hx.fixed, hy.fixed]

lemma Chip.natCast (J : Subgroup (Gp p)) (m : ℕ) : Chip J (m : Sea p) where
  bound := IsUltrametricDist.norm_natCast_le_one ..
  mem := natCast_mem ..
  fixed g := map_natCast (MulSemiringAction.toRingHom _ (Sea p) g) _

lemma Chip.snipped (hx : Chip J x) (g : Gust J) : g • snip n x = snip n x := by
  change g.val • snip n x = _
  simpa only [show g.val • x = x from hx.fixed g] using smul_snip (n := n) g.val x

/-- Value, in homogeneous coordinates (denominator x, numerator y).
Certifying this at all precisions determines a value uniquely (assuming
of course the denominator nonzero). Keeping it homogeneous allows
application with uncleared geometric denominators. -/
structure Value (Φ : Sea p ≃+* ℂ) (c : Gust J → Gust J → Zinc p n)
    (x y : Sea p) : Prop where
  den : Chip J x
  num : Chip J y
  edge : EdgeZero (fun g h => snip n x * c g h - snip n y * insertL Φ g h)

theorem cross_value (hJ : IsOpen (J : Set (Gp p)))
    (hl : ∀ g : Gust J, ‖ell g.val.res‖ ≤ 1) {x' y' : Sea p}
    (h : ∀ n, ∃ c : Gust J → Gust J → Zinc p n, Value Φ c x y ∧ Value Φ c x' y') :
    x * y' = x' * y := by
  obtain ⟨_, hc,hc'⟩ := h 0
  have hxy := hc.den.mul hc'.num
  have hyx := hc'.den.mul hc.num
  have hd := hxy.sub hyx
  obtain ⟨r,hr⟩ := hd.mem
  rw [← hr] at hd
  apply sub_eq_zero.mp
  rw [← hr]
  suffices r = 0 by rw [this, map_zero]
  apply sound Φ J hJ hl ((Sea.norm_rift _).symm.trans_le hd.bound) hd.fixed
  intro n

  obtain ⟨c,v,v'⟩ := h n
  apply knock_insert
  rw [hr, snip_sub hxy.bound hyx.bound, snip_mul v.den.bound v'.num.bound,
    snip_mul v'.den.bound v.num.bound]
  convert (v.edge.mul _ v'.den.snipped).sub (v'.edge.mul _ v.den.snipped) using 1
  ext
  ring

/-! ## The ordered cup value -/
variable {D l l' : ℕ} {m : Sea p}

namespace Loom
variable (A : Loom (Gust J) D m)
include A

lemma thorn_chip (Φ : Sea p ≃+* ℂ) : Chip J (thorn Φ) where
  bound := thorn_le Φ
  mem := by
    obtain ⟨x,hx⟩ := thorn_cp Φ
    exact ⟨_, (IsScalarTower.algebraMap_apply _ (Rift p) _ x).symm.trans hx⟩
  fixed := A.fixed_thorn Φ

lemma wheel_chip (Φ : Sea p ≃+* ℂ) : Chip J (wheel Φ) where
  bound := wheel_le
  mem := by
    unfold wheel
    exact mul_mem (mul_mem (ofNat_mem ..) (pow_mem (natCast_mem ..) _))
      (mul_mem (ofNat_mem ..) (pow_mem (A.thorn_chip Φ).mem _))
  fixed := A.fixed_wheel Φ

lemma splice_eq (g : Gust J) :
    ell g.val.res = (D : ℚ_[p]) * splice D g.val := by
  rw [splice, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr A.ne)]

lemma ell_le (g : Gust J) : ‖ell g.val.res‖ ≤ 1 := by
  rw [A.splice_eq, norm_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)) (A.base_le g)

end Loom

theorem Shuttle.value {A : Loom (Gust J) D m} (W : Shuttle Φ A n l l')
    (hm : m ∈ (algebraMap (Rift p) (Sea p)).range)
    {a b : Gust J → A.I n → ZMod (p.val ^ n)}
    (ha : Tunes Φ W.P.u a) (hb : Tunes Φ W.Q.u b) :
    Value Φ (fun g h => Zinc.cast (spun W.low a b g h))
      (wheel Φ * ((D * l * l' : ℕ) : Sea p)) (-(wheel Φ * m)) := by
  have hw := A.wheel_chip Φ
  have hd := Chip.natCast J (D*l*l')
  refine ⟨hw.mul hd, (hw.mul ⟨A.bound_base,hm,A.fixed_base⟩).neg, ?_⟩
  convert (W.low_result ha hb).edge.mul D
    (fun g => map_natCast (MulSemiringAction.toRingHom _ (Zinc p n) g) _) using 1
  funext g h
  rw [snip_mul hw.bound hd.bound, snip_natCast, Nat.cast_mul, Nat.cast_mul,
    snip_neg, snip_mul hw.bound A.bound_base, insertL, A.splice_eq,
    salt_mul_natCast _ (A.base_le _)]
  ring

/-! ## Arithmetic edge restriction and value -/

/--
w measures the expansion at the arithmetic edge with opposite sign
from the original degree-2 cochain c. Thus c ≡ −w. We assume:

* w is zero whenever the first argument is geometric;
* after multiplication by a clearing period d, the remaining mixed
  component w(g,γ') as a function of γ is H(g) κ(S)(γ), up to
  coboundary; H(g) comes from evaluating the edge at g;
* H is read (after scaling by r) as L times some T, up to coboundary.

Then the value of c is −T/r (in homogeneous coordinates and with
the clearing period included).
-/
lemma arithmetic_value (w : Gust J → Gust J → Zinc p n)
    (hc : Rinsed c (fun g h => -(w g h)))
    (hw : ∀ (t : Billow p) g, w (billow J t) g = 0)
    {d r T : Sea p} (hd : Chip J d) (hr : Chip J r) (hT : Chip J T)
    {H : Gust J → Zinc p n}
    (hedge : ∀ g, ∃ e, ∀ t,
      snip n d * (w g (billow J (roll g t)) - H g * kappa Φ n (Sea.S p) t) =
        t • e - e)
    (b : Zinc p n) (hb : ∀ t : Billow p, t • b = b)
    (hdual : ∀ g, snip n r * H g =
      snip n T * salt n (ell g.val.res) + (g • b - b)) :
    Value Φ c (d*r) (-(d*T)) := by

  have h₁ : EdgeZero (fun g h =>
      snip n (d*r) * w g h - snip n (d*T) * insertL Φ g h) := by
    have fixed {a} (ha : Chip J a) (t : Billow p) : t • snip n a = snip n a :=
      ha.snipped (billow J t)
    refine ⟨fun t => snip n d * b * kappa Φ n (Sea.S p) t, ?_, ?_, ?_⟩
    · exact (mist_zero_kappa (n := n) Φ Sea.S_ne_zero (fun g : Billow p => Zephyr.smul_S g.val)).mono
        (fun _ h => by dsimp only; rw [h, mul_zero])
    · intro s t
      dsimp only
      rw [hw, insertL_billow, smul_mul', smul_mul', fixed hd, hb,
        show s • kappa Φ n (Sea.S p) t = _ from smul_kappa Φ s.val t.val,
        Subgroup.coe_mul, kappa_mul Φ Sea.S_ne_zero (Zephyr.smul_S _) (Zephyr.smul_S _), billow_Zinc_chi]
      ring
    · intro g
      obtain ⟨e,he⟩ := hedge g
      refine ⟨-(snip n r * e), fun t => ?_⟩
      dsimp only
      rw [hw, smul_mul', smul_mul', hd.snipped,
        show g • kappa Φ n (Sea.S p) (roll g t) = _ from smul_kappa Φ g.val _,
        snip_mul hd.bound hr.bound, snip_mul hd.bound hT.bound,
        smul_neg, smul_mul', fixed hr]
      linear_combination
        snip n d * (g • b) * kappa_roll (Φ := Φ) (n := n) g.val t
        - snip n r * he t
        + snip n d * snip n T * insertL_mixed (Φ := Φ) (n := n) g t
        - snip n d * kappa Φ n (Sea.S p) t * hdual g
  refine ⟨hd.mul hr, (hd.mul hT).neg, ?_⟩
  convert (hc.edge.mul _ (hd.mul hr).snipped).sub h₁ using 1
  funext g h
  rw [snip_neg]
  ring

end

/-!
## The Laurent restriction formula by reading off its two values
-/

open Modular.Geo

open Plate Vista CategoryTheory
open scoped _root_.Topology Analytic

variable {Φ : Sea p ≃+* ℂ} {Y : QP ℚ} {x : qq.pt Y} {n : ℕ}
variable {D l l' : ℕ} {m : Sea p} {J : Subgroup (Gp p)}
variable {A : Loom (Gust J) D m} {W : Shuttle Φ A n l l'}

/-! ## Geometric restriction -/

/-- At the Laurent point x, a Betti class and its dlog coefficient H.
Geometric monodromy (in Zinc), up to the period factor,
is H times the Kummer class of S. We write this as a test
on any nibble hearing the Betti class. -/
lemma Whispers.geometric {e : Y.B qq.emb (ZMod (p.val ^ n))} {H : Rift p}
    (h : Whispers Φ x e H) {P : Canopy qq Y} {u} (hu : P.Hears u e) :
    ∃ r : Zinc p n, ∀ (t : Billow p) (a b : Vet P x),
      (whirl Φ t).on _ a.v = b.v →
      snip n (thorn Φ) * (Zinc.cast (a.echo b u) -
        snip n (algebraMap _ (Sea p) H) * kappa Φ n (Sea.S p) t) =
      t • r - r := by
  obtain ⟨hH,v,hv,h⟩ := h
  obtain ⟨r,hr⟩ := hor_kappa Φ n v
  refine ⟨r, fun t a b e => ?_⟩

  let D := algebraMap (Disk p) (Rift p) (Rift.dlog v)
  let f := algebraMap (Rift p) (Sea p)
  have bound : ‖f H - f D‖ ≤ ‖(p : Sea p)^n‖ := by
    rw [← map_sub, ← map_natCast f, ← map_pow]
    exact le_trans ((Sea.norm_rift _).trans_le hv) (Sea.norm_rift _).symm.le
  have eq : snip n (f H) = snip n (f D) := by
    have hl := (Sea.norm_rift _).trans_le hH
    refine (snip_eq_snip hl ?_).mpr bound
    rw [← sub_sub_cancel (f H) (f D)]
    apply (localSubring (Sea p)).sub_mem hl
    exact bound.trans (show _ ≤ 1 from pow_mem (S := localSubring (Sea p)) (natCast_mem ..) n)
  rw [eq, h P u hu t a b e]
  exact hr t

/-! ## Fiber and roots -/

lemma whirl_cycTw (Φ : Sea p ≃+* ℂ) (g : Zephyr p) :
    cycTw ℚ (p.val ^ n) (whirl Φ g).res = chi n g := by
  have h := (whirl Φ g).ring_stdAddChar (1 : ZMod (p.val ^ n))

  rw [mul_one] at h
  apply tooth_injective Φ
  rw [tooth, ← h, ← smul_whirl]
  simpa only [tooth, mul_one] using smul_tooth Φ g (1 : ZMod (p.val ^ n))

abbrev whirling (Φ : Sea p ≃+* ℂ) (J : Subgroup (Gp p)) :=
  (whirl Φ).comp (Gust J).subtype

lemma fly_fixed (hx : ∀ g, (whirling Φ J g).on Y x = x)
    {P : Canopy qq Y} (v : Vet P x) :
    ∀ᶠ g in mist (Gust J), v.fly hx g = v := by
  have hf : (qq.map P.p ⁻¹' {x}).Finite := (P.cov.top qq.emb).finite _
  refine (mist_whirl Φ v.v (Gust J) (hf.subset ?_)).mono (fun _ h => Vet.ext h)
  rintro _ ⟨g,rfl⟩
  exact (v.fly hx g).eqn

lemma tunes_chime {X : QP ℚ} {a : X ⟶ QP.gm ℚ}
    {I : Type} [MulAction (Gust J) I] {y : I → qq.pt X}
    (s : Chime (p.val ^ n) a (whirling Φ J) y (· • ·)) {u : I → Sea p}
    (hu : ∀ i, Φ (u i) = gmVal qq.emb (qq.map a (y i))) :
    Tunes Φ u s.tag := by
  refine ⟨fun i => Φ.symm (s.root i), fun i => ?_, fun g i => ?_⟩
  · rw [← map_pow, s.pow, ← hu, RingEquiv.symm_apply_apply]
  · change g.val • Φ.symm _ = tooth Φ _ * Φ.symm _
    have h : s.root i ≠ 0 := fun e =>
      gmVal_ne _ _ (by rw [← s.pow i, e, zero_pow (NeZero.ne _)])
    rw [smul_whirl, tooth, ← map_mul, s.std, div_mul_cancel₀ _ h]
    rfl

/-! ## Two readings on a single layer -/

variable {z : GalAbs ℚ → Y.B qq.emb (ZMod (p.val ^ n))}

private lemma Pennon.layer (L : Pennon W x z)
    (hΦ : Aligned Φ)
    (hx : ∀ g, (whirling Φ J g).on Y x = x)
    (hm : m ∈ (algebraMap (Rift p) (Sea p)).range)
    {H : Gp p → Rift p}
    (hH : ∀ g, Whispers Φ x (z ((ratPlace p).loc g)) (H g))
    {r T : Sea p} (hr : Chip J r) (hT : Chip J T)
    (b : Zinc p n) (hb : ∀ t : Billow p, t • b = b)
    (hdual : ∀ g : Gust J, snip n r * snip n (algebraMap _ _ (H g.val.res)) =
      snip n T * salt n (ell g.val.res) + (g • b - b)) :
    ∃ c : Gust J → Gust J → Zinc p n,
      Value Φ c (wheel Φ * ((D * l * l' : ℕ) : Sea p)) (-(wheel Φ * m)) ∧
      Value Φ c (thorn Φ * r) (-(thorn Φ * T)) := by
  obtain ⟨P,u,h1,hu,h⟩ := (L.sends.returns L.ink).exists
  rw [mul_assoc, L.twist, mul_one] at h

  obtain ⟨v⟩ : Nonempty (Vet P x) := inferInstance
  obtain ⟨a₁,a₂,β,hβ,h⟩ := h _ hx v (σ := (· • ·)) L.labels L.smul_y
  refine ⟨_, W.value hm (tunes_chime a₁ L.first) (tunes_chime a₂ L.second), ?_⟩
  let w (g k : Gust J) := Zinc.cast <| (v.fly hx g).echo (v.fly hx (g*k))
    (u ((ratPlace p).loc g.val.res))
  refine arithmetic_value w ?_ ?_ (A.thorn_chip Φ) hr hT ?_ b hb hdual
  · refine ⟨fun g => Zinc.cast (β (v.fly hx g)), ?_, ?_⟩
    · filter_upwards [fly_fixed hx v] with g hg
      rw [hg, hβ, map_zero]
    intro g k
    specialize h g k
    have cyc : cycTw ℚ (p.val ^ n) (whirling Φ J g).res = chi n g := whirl_cycTw ..
    rw [cyc, show (whirling Φ J g).res = _ from hΦ.res g] at h
    simp only [L.dye_y] at h
    have sm (z) : g • Zinc.cast (n := n) z = Zinc.cast z := Zinc.smul_cast g.val z
    beta_reduce
    unfold spun
    rw [h, map_add, map_neg, add_sub_cancel_left, map_add, map_sub, map_mul, sm]
    rfl
  · intro t g
    unfold w
    rw [show (billow J t).val.res = 1 from billow_res t, map_one,h1,
      Vet.echo, Nibble.zero_val, map_zero]
  · intro g
    obtain ⟨e,he⟩ := (hH g.val.res).geometric (hu _)
    refine ⟨e,fun t => he t _ _ ?_⟩
    rw [mul_billow_roll, Vet.fly_mul]; rfl

/-! ## Reading the Laurent expansion -/

private abbrev inclR := algebraMap (Rift p) (Sea p)

private lemma chip_incl {r : Rift p} (hr : ‖r‖ ≤ 1) (hf : ∀ g ∈ J, g • r = r) :
    Chip J (inclR r) where
  bound := (Sea.norm_rift _).trans_le hr
  mem := ⟨_,rfl⟩
  fixed g := by
    change g.val • algebraMap _ (Sea p) r = _
    rw [Zephyr.smul_rift, hf _ g.property]

private lemma expansion {H : Gp p → Rift p} {r T b : Rift p}
    (he : ∀ g ∈ J, r * H g = T * algebraMap (Cp p) _
      (algebraMap ℚ_[p] _ (ell g)) + (g • b - b))
    (hl : ∀ g : Gust J, ‖ell g.val.res‖ ≤ 1)
    (hh : ∀ g, ‖H g‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hT : ‖T‖ ≤ 1) (hb : ‖b‖ ≤ 1) (g : Gust J) :
    snip n (inclR r) * snip n (inclR (H g.val.res)) =
      snip n (inclR T) * salt n (ell g.val.res) +
      (g • snip n (inclR b) - snip n (inclR b)) := by
  have ub (y : Rift p) (hy : ‖y‖ ≤ 1) : ‖inclR y‖ ≤ 1 := (Sea.norm_rift _).trans_le hy
  let log := algebraMap ℚ_[p] (Sea p) (ell g.val.res)
  have ul : ‖log‖ ≤ 1 := (norm_algebraMap' ..).trans_le (hl g)

  have ug : ‖g.val • inclR b‖ ≤ 1 := (Zephyr.norm_smul ..).trans_le (ub b hb)
  have ut : ‖inclR T * log‖ ≤ 1 :=
    (norm_mul _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (ub T hT)) ul)
  have us : ‖g.val • inclR b - inclR b‖ ≤ 1 :=
    (localSubring (Sea p)).sub_mem ug (ub b hb)
  have eq : log = inclR (algebraMap (Cp p) _
      (algebraMap ℚ_[p] _ (ell g.val.res))) :=
    (IsScalarTower.algebraMap_apply _ (Cp p) _ _).trans
      (IsScalarTower.algebraMap_apply _ (Rift p) _ _)
  change _ = _ + (g.val • snip n _ - _)
  rw [← snip_mul (ub _ hr) (ub _ (hh _)), salt, ← snip_mul (ub _ hT) ul,
    smul_snip, ← snip_sub ug (ub b hb), ← snip_add ut us, ← map_mul,
    he _ g.property,map_add,map_mul,map_sub,eq]
  rw [show g.val • inclR b = inclR _ from Zephyr.smul_rift _ _]

/-- Restrict to the Laurent point. -/
theorem trims_predicts {z : ∀ n : ℕ, GalAbs ℚ → Y.B qq.emb (ZMod (p.val ^ n))}
    {w : Rift p} (h : Trims Φ x z w) (hΦ : Aligned Φ) {H : Gp p → Rift p}
    (hH : ∀ (g : Gp p) (n : ℕ), Whispers Φ x (z n ((ratPlace p).loc g)) (H g)) :
    Predicts H w := by
  obtain ⟨U,hu,h⟩ := h
  apply predicts_of_open hu
  intro J hopen hJ r T b hr hT hb fr fT dual
  obtain ⟨hx,D,l,l',m,A,hl,hl',hm,step⟩ := h J hJ
  have cm : m ∈ (inclR (p := p)).range := by
    refine ⟨(D : Rift p) * l * l' * w, ?_⟩
    simp only [hm, map_mul, map_natCast]
  have sb (n) (t : Billow p) : t • snip n (inclR b) = snip n (inclR b) := by
    change t.val • snip n (inclR b) = _
    rw [smul_snip]
    exact congrArg (snip n) (billow_smul_rift t b)
  have eq := cross_value hopen A.ell_le (fun n => by
    obtain ⟨W,⟨L⟩⟩ := step n
    exact L.layer hΦ hx cm (fun g => hH g n)
      (chip_incl hr fr) (chip_incl hT fT) _ (sb n)
      (expansion dual A.ell_le (fun g => (hH g n).1) hr hT hb))
  rw [hm] at eq
  apply Sea.injective_rift
  rw [map_mul]
  have ne : wheel Φ * thorn Φ * ((D * l * l' : ℕ) : Sea p) ≠ 0 := mul_ne_zero
    (mul_ne_zero wheel_ne (thorn_ne Φ))
    (Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero A.ne hl) hl'))
  apply mul_left_cancel₀ ne
  simp only [Nat.cast_mul] at eq ⊢
  linear_combination -eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
