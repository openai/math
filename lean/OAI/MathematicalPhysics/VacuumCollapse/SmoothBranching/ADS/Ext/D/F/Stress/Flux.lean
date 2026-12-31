module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Jump

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Opposite transport

For two high frequency packets at approximately opposite momenta, we
evaluate the transport of their energy. One carrier is used for both;
it suffices to have near-TT fields since the TT test discards the
principal symbol even acting on non-TT inputs. The sum momentum can
then be treated as slow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Spool Bare Filter
open scoped Matrix

variable [Zoom]

/-! ## Expansion and TT prices -/

/-- Jet at additional frequency t times p (t includes i). -/
def flash (p : Fin 4 → KC) (d : Fin 4 → Fin 4 → KC) (t : KC) (x : Jet) : Jet :=
  (x.1, fun i => x.2.1 i + (t * p i) • x.1, fun i j =>
    x.2.2 i j +
      t • (d i j • x.1 + p i • x.2.1 j + p j • x.2.1 i) +
      (t ^ 2 * p i * p j) • x.1)

section
variable {p : Fin 4 → KC} {d : Fin 4 → Fin 4 → KC}

theorem count_flash {h r : ℝ} {x : Jet} (hh : 0 ≤ h)
    (hp : Price 0 p) (hd : Price (-h) d) (hx : Count h r x) :
    Count h r (flash p d 1 x) := by
  unfold flash
  refine ⟨hx.zero, price_pi_iff.mpr (fun i => ?_),
    price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_⟩
  · exact (hx.one.apply i).add
      (by simpa using ((hp.apply i).smul hx.zero).mono (by linarith))
  simp only [one_smul,one_pow,one_mul]
  zprice [hh,hp,hd,hx.zero,hx.one,hx.two]

variable [SW.Theory] {g : Jet} {v : Fin 4 → KC}

theorem tt_flash (hs : SW.Setup g.1 g.1⁻¹ p v) (hn : SW.sq g.1⁻¹ p = 0)
    (hd : ∀ i j, d i j = d j i) {x : Jet} (hx : x.1.IsSymm)
    {a} (ha : SW.TT g.1⁻¹ p v a) (Λ μ t) :
    EE.pair a (linear Λ μ g (flash p d t x)) =
      EE.pair a (linear Λ μ g x) +
      t * μ * EE.pair a (SW.mid g.1 g.1⁻¹ g.2.1 p d x.1 x.2.1) := by
  have h := SW.Theory.expanding Λ μ hs.g_symm hs.inv g.2.1 g.2.2 p d hd hx x.2.1 x.2.2 1 t
  simp only [one_smul] at h
  rw [linear, flash]
  dsimp only
  rw [h, EE.pair_sub, EE.pair_add, EE.pair_smul, EE.pair_smul,
    SW.Theory.pair_tt_symbol hs hn ha hx, mul_zero, sub_zero]
  rfl

omit [SW.Theory] in
theorem flash_sub (x y : Jet) : flash p d 1 (x-y) = flash p d 1 x - flash p d 1 y := by
  unfold flash
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
    <;> simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, smul_sub, smul_add]
    <;> abel

variable [Theory] {Λ μ t : KC} {h r s : ℝ}

theorem tt_precision (e : Hearth h Λ μ g)
    (hs : SW.Setup g.1 g.1⁻¹ p v) (hn : SW.sq g.1⁻¹ p = 0)
    (hd : ∀ i j, d i j = d j i) (hp : Price 0 p) (hd' : Price (-dust h) d)
    {x y : Jet} (hx : x.1.IsSymm) (hy : y.1.IsSymm)
    (hx' : Count (dust h) r x) (hxy : Count (dust h) (r + 0.3*h) (x-y))
    {a} (ha : SW.TT g.1⁻¹ p v a) (ha' : Price s a) (ht : Price (-h) t) :
    Price (s+r-0.71*h)
      (EE.pair a (linear Λ μ g (flash p d t x)) -
        t * μ * EE.pair a (SW.mid g.1 g.1⁻¹ g.2.1 p d y.1 y.2.1)) := by
  have hd0 : 0 ≤ dust h := by unfold dust; linarith only [e.pos]
  have term {w : ℝ} {x : Jet} (hx : Count (dust h) w x) :=
    price_pair ha' (linear_price e.base hx)
  let F (x) := EE.pair a (linearMap Λ μ g x)
  have bound : Price (s+r-0.71*h)
      (F x + t * (F (flash p d 1 (x-y)) - F (x-y))) :=
    ((term hx').mono (by unfold dust; linarith only [e.pos])).add
      ((ht.mul ((term (count_flash hd0 hp hd' hxy)).sub (term hxy))).mono
        (by unfold dust; linarith only [e.pos]))
  convert! bound using 1
  unfold F
  rw [flash_sub]
  simp only [map_sub, linearMap_apply, EE.pair_sub, tt_flash hs hn hd hx ha, tt_flash hs hn hd hy ha]
  ring

end

/-! ## Carrier connection -/

variable [Request] [Design] [Forecast]

/-- Carrier: p is normalized, its longitudinal pairing may also be
normalized by scaling v. -/
abbrev pitch (p : Chance.Covector) (z : Place) := KC.ofK ∘ p z

def seam (c : Chance) (p : Chance.Covector) (z : Place) : Fin 4 → Fin 4 → KC :=
  fun i => c.dp i (pitch p) z

variable [ArcTheory] {p : Chance.Covector} {z : Place}

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem pitch_hol (hp : HolAt p z) : HolAt (pitch p) z :=
  holAt_pi_iff.mpr (fun i => (hp.apply i).linear (Algebra.linearMap K KC))

section
variable (c : Chance) {P Q : Chance.Covector} {t : KC} {f : Place → KM}

/-- Flash under the soft connection. -/
theorem flash_pack (hp : HolAt p z) (hQ : HolAt Q z) (hf : HolAt f z)
    (he : ∀ᶠ x in nhdsZ z, ∀ i, KC.I * pitch P x i = KC.I * pitch Q x i + t * pitch p x i) :
    c.pack P f z = flash (pitch p z) (seam c p z) t (c.pack Q f z) := by
  have hop x (hx : ∀ i, KC.I * pitch P x i = KC.I * pitch Q x i + t * pitch p x i)
      (f : Place → KM) (i) :
      c.der P i f x = c.der Q i f x + t • pitch p x i • f x := by
    change _ + (KC.I * pitch P _ _) • _ = _
    rw [hx, add_smul, ← add_assoc, mul_smul t]
    rfl
  have hx := of_eventually_nhdsZ he
  unfold Chance.pack flash
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · dsimp only
    rw [mul_smul]; exact hop _ hx f i
  have hy := (pitch_hol hp).apply j
  have hz := hy.smul' hf
  have e : c.der P j f =ᶠ[nhdsZ z] fun x => c.der Q j f x + t • pitch p x j • f x :=
    he.mono (fun _ hy => hop _ hy f j)
  have eq1 :
      c.der Q i (fun x => pitch p x j • f x) z =
        seam c p z i j • f z + pitch p z j • c.der Q i f z := by
    unfold Chance.der seam Chance.dp
    rw [hy.difZ_smul' hf, (pitch_hol hp).difZ_apply, smul_add, smul_comm (KC.I * _), add_assoc]
  dsimp only
  rw [hop _ hx, c.der_congr e rfl, hop _ hx,
    c.der_add (c.holAt_der hf hQ j) ((HolAt.const t).smul' hz), c.der_const_smul hz, eq1]
  module

end

section
omit [Request] [Design] [Forecast]

/-- Matrix pairing over K. -/
def pairK : KM →ₗ[K] KM →ₗ[K] KC :=
  LinearMap.mk₂ K EE.pair EE.add_pair
    (fun k a b => by rw [← algebraMap_smul KC k a, EE.smul_pair, Algebra.smul_def k])
    EE.pair_add
    (fun k a b => by rw [← algebraMap_smul KC k b, EE.pair_smul, Algebra.smul_def k])

variable {g x y : Place → KM}

theorem holAt_energy (hg : HolAt g z) (hd : (g z).det ≠ 0)
    (hx : HolAt x z) (hy : HolAt y z) :
    HolAt (fun u => energy (g u) (x u) (y u)) z :=
  let hi := hg.matrix_invZ hd
  ((hi.mul hx).mul hi).bilinear hy pairK

theorem difZ_energy (hg : HolAt g z) (hd : (g z).det ≠ 0)
    (hx : HolAt x z) (hy : HolAt y z) (v) :
    difZ (fun u => energy (g u) (x u) (y u)) z v =
      dEnergy (g z) (difZ g z v) (x z) (difZ x z v) (y z) (difZ y z v) := by
  have hi := (hg.hasDifZ v).matrix_invZ hd
  have ha : HasDifZ (fun u => EE.raise ((g u)⁻¹) (x u)) z v
      (EE.linRaise ((g z)⁻¹) (difZ g z v) (x z) (difZ x z v)) := by
    apply ((hi.matMulZ (hx.hasDifZ v)).matMulZ hi).congr_value
    rw [add_mul,EE.linRaise,EE.linInv,EE.raise,EE.raise]
    abel
  exact (ha.bilinear (hy.hasDifZ v) pairK).difZ

theorem sym_difZ (hx : HolAt x z) (hs : ∀ᶠ u in nhdsZ z, (x u).IsSymm) (v) :
    (difZ x z v).IsSymm := by
  let L : KM →ₗ[K] KM := ⟨⟨Matrix.transpose, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have he : (fun u => L (x u)) =ᶠ[nhdsZ z] x := hs
  exact (hx.difZ_linear L v).symm.trans (difZ_congr he v)

end

section
variable (c : Chance) {g x y : Place → KM} (Q : Chance.Covector)

theorem sym_der (hx : HolAt x z) (hs : ∀ᶠ u in nhdsZ z, (x u).IsSymm) (i) :
    (c.der Q i x z).IsSymm :=
  (sym_difZ hx hs _).add ((of_eventually_nhdsZ hs).smul _)

theorem der_energy (hg : HolAt g z) (hd : (g z).det ≠ 0)
    (hx : HolAt x z) (hy : HolAt y z) (i) :
    c.der Q i (fun u => energy (g u) (x u) (y u)) z =
      dEnergy (g z) (c.der 0 i g z) (x z) (c.der 0 i x z) (y z) (c.der Q i y z) := by
  rw [c.der_zero_left, c.der_zero_left]
  unfold Chance.der Chance.dp
  rw [difZ_energy hg hd hx hy, dEnergy,dEnergy,EE.pair_add,EE.pair_smul,add_assoc]
  rfl

theorem der_stays (hg : HolAt g z) (hd : (g z).det ≠ 0)
    (hp : HolAt p z) (hx : HolAt x z)
    (ht : ∀ᶠ u in nhdsZ z, x u *ᵥ ((g u)⁻¹ *ᵥ pitch p u) = 0) :
    SW.stays ((g z)⁻¹) (c.pack 0 g z).2.1 (pitch p z) (seam c p z) (x z) (c.pack Q x z).2.1 := by
  intro i
  unfold Chance.pack; simp only [c.der_zero_left]
  rw [Chance.der, Matrix.add_mulVec, Matrix.smul_mulVec, of_eventually_nhdsZ ht,
    smul_zero, add_zero]
  let v := c.velocity i
  have hi := (hg.hasDifZ v).matrix_invZ hd
  have h := ((hx.hasDifZ v).mulVecZ (hi.mulVecZ ((pitch_hol hp).hasDifZ v))).difZ
  exact h.symm.trans ((difZ_congr ht v).trans (difZ_const ..))

end

/-! ## Flux law -/

section
variable (c : Chance)

def transport (p Q : Chance.Covector) (f : Place → KC) (z : Place) :=
  spill (c.met z) (c.spot z).2.1 (pitch p z) (seam c p z) * f z +
    ((c.met z)⁻¹ *ᵥ pitch p z) ⬝ᵥ fun i => c.der Q i f z

theorem transport_const (p Q : Chance.Covector) {f : Place → KC} (hf : HolAt f z) (k : KC) :
    transport c p Q (fun u => k • f u) z = k • transport c p Q f z := by
  simp only [transport,c.der_const_smul hf]
  rw [mul_smul_comm, smul_add, ← dotProduct_smul]; rfl

def subprincipal (p : Chance.Covector) (Q : Chance.Covector) (f : Place → KM) (z : Place) :=
  SW.mid (c.met z) (c.met z)⁻¹ (c.spot z).2.1 (pitch p z) (seam c p z)
    (f z) (c.pack Q f z).2.1

structure Breeze (Λ : KC) (p : Chance.Covector) (v : Fin 4 → KC) (h : ℝ) (z : Place) : Prop where
  hearth : Hearth h Λ (c.volume z) (c.spot z)
  vol : ExactPrice 0 (c.volume z)
  hol : HolAt c.met z
  sym : ∀ᶠ u in nhdsZ z, (c.met u).IsSymm
  crest : HolAt p z
  setup : SW.Setup (c.met z) (c.met z)⁻¹ (pitch p z) v
  null : SW.sq (c.met z)⁻¹ (pitch p z) = 0
  closed (i j) : seam c p z i j = seam c p z j i
  p0 : Price 0 (pitch p z)
  p1 : Price (-dust h) (seam c p z)
  brass : ExactPrice (-h) (c.brass : KC)

/-- NearTT envelope and its TT part, with residual modulation Q. -/
structure Envelope (p : Chance.Covector) (v : Fin 4 → KC) (h : ℝ) (z : Place)
    (t : KC) (P Q : Chance.Covector) (r : ℝ) (x x' : Place → KM) : Prop where
  hol : HolAt x z
  hol' : HolAt x' z
  slow : HolAt Q z
  phase : ∀ᶠ u in nhdsZ z, ∀ i, KC.I * pitch P u i = KC.I * pitch Q u i + t * pitch p u i
  symm : (x z).IsSymm
  sym : ∀ᶠ u in nhdsZ z, (x' u).IsSymm
  trans : ∀ᶠ u in nhdsZ z, x' u *ᵥ ((c.met u)⁻¹ *ᵥ pitch p u) = 0
  tt : SW.TT (c.met z)⁻¹ (pitch p z) v (x' z)
  count : Count (dust h) r (c.pack Q x z)
  error : Count (dust h) (r + 0.3*h) (c.pack Q x z - c.pack Q x' z)

variable {c} {v : Fin 4 → KC} {Λ t : KC} {P Q S : Chance.Covector} {h r s : ℝ}
variable {x x' y y' : Place → KM}

omit [ArcTheory] in
theorem Envelope.price_tt (hx : Envelope c p v h z t P Q r x x') (hh : 0 < h) :
    Price r (x' z) := by
  rw [← sub_sub_cancel (x z) (x' z)]
  exact hx.count.zero.sub (hx.error.zero.mono (by linarith))

namespace Breeze

variable (b : Breeze c Λ p v h z)
include b

omit [ArcTheory] in
theorem det : (c.met z).det ≠ 0 := b.hearth.base.metric.isUnit_det.ne_zero

theorem mid_pair [MotionTheory]
    (hx : Envelope c p v h z t P 0 r x x') (hy : Envelope c p v h z (-t) S Q s y y') :
    EE.pair (x' z) (subprincipal c p Q y' z) +
      EE.pair (y' z) (subprincipal c p 0 x' z) =
      -2 * transport c p Q (fun u => energy (c.met u) (x' u) (y' u)) z := by
  simp only [transport, der_energy c Q b.hol b.det hx.hol' hy.hol']
  exact tt_flux b.setup b.null (sym_der c 0 b.hol b.sym) hx.tt hy.tt
    (sym_der c 0 hx.hol' hx.sym) (sym_der c Q hy.hol' hy.sym)
    (der_stays c 0 b.hol b.det b.crest hx.hol' hx.trans)
    (der_stays c Q b.hol b.det b.crest hy.hol' hy.trans)

variable [SW.Theory] [Theory]

theorem read (hx : Envelope c p v h z t P Q r x x') (ht : Price (-h) t)
    {a} (ha : SW.TT (c.met z)⁻¹ (pitch p z) v a) (ha' : Price s a) :
    Price (s+r-0.71*h)
      (EE.pair a (c.lin Λ P x z) - t * c.volume z * EE.pair a (subprincipal c p Q x' z)) := by
  rw [Chance.lin, flash_pack c b.crest hx.slow hx.hol hx.phase]
  exact tt_precision b.hearth b.setup b.null b.closed b.p0 b.p1 (y := c.pack Q x' z)
    hx.symm hx.tt.1.1 hx.count hx.error ha ha' ht

variable [MotionTheory]

theorem pair
    (hx : Envelope c p v h z t P 0 r x x') (hy : Envelope c p v h z (-t) S Q s y y')
    (ht : Price (-h) t) :
    Price (s+r-0.71*h)
      (EE.pair (x' z) (c.lin Λ S y z) - EE.pair (y' z) (c.lin Λ P x z) -
        (2 * t * c.volume z) *
          transport c p Q (fun u => energy (c.met u) (x' u) (y' u)) z) := by
  have hx' := b.read hx ht hy.tt (hy.price_tt b.hearth.pos)
  have hy' := b.read hy ht.neg hx.tt (hx.price_tt b.hearth.pos)
  rw [add_comm r s] at hy'
  convert! hy'.sub hx' using 1
  linear_combination -t * (c.volume z) * b.mid_pair hx hy

/-- Specialized: the first packet is a singleton, the second its
coatom return. -/
theorem stress (C : KC)
    (hx : Envelope c p v h z (KC.I * c.brass) P 0 0 x x')
    (hy : Envelope c p v h z (-(KC.I * c.brass)) S Q (-1.05*h) y y')
    (hnil : EE.pair (y' z) (c.lin Λ P x z) = 0)
    (hinhom : Price (-1.99*h)
      (EE.pair (x' z) (c.lin Λ S y z) - 2 * c.volume z * c.brass^2 * C)) :
    Price (0.01*h)
      (transport c p Q
        (fun u => (-(c.brass : KC)⁻¹) • energy (c.met u) (x' u) (y' u)) z - KC.I * C) := by
  have hol := holAt_energy b.hol b.det hx.hol' hy.hol'
  rw [transport_const c p Q hol, smul_eq_mul]
  have hi : Price 0 KC.I := by zprice []
  have pair := b.pair hx hy (by simpa using hi.mul b.brass.price)
  rw [hnil, sub_zero] at pair
  have diff := hinhom.sub (pair.mono (by linarith only [b.hearth.pos]))
  have two : ExactPrice 0 (2:KC) := by
    simpa only [map_ofNat] using ExactPrice.complex (show (2:ℂ) ≠ 0 by norm_num)
  have ih := ((two.mul b.vol).mul (b.brass.pow 2)).inv.price
  have val := (hi.mul ih).mul diff
  convert! val.mono (show 0.01*h ≤ _ by push_cast; linarith only) using 1
  have bn := b.brass.low.ne_zero
  have vn := b.vol.low.ne_zero
  field_simp
  ring_nf
  simp only [KC.I_sq]
  ring

end Breeze
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
