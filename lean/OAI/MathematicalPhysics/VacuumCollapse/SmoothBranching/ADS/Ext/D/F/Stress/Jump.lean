module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Brazier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Twisted jets

At a charge the differentiated wave is twisted with a formal exponential.
We compute the commutation term (the `jump`) exactly, then take its
leading piece in `fringe`. Also, pricing lemmas to take leading pieces
of lane jets at high frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Spool Bare

variable {σ : Type} (pin : σ)

/-- Insert a pin. -/
def bump {V} [Zero V] (f : MI σ → V) (d : MI σ) :=
  if d pin = 0 then 0 else f (d - MI.basis pin)

theorem pre_under {d : MI σ} (hd : d pin ≠ 0) :
    Under pin (d - MI.basis pin) d := by
  simpa only [one_smul] using
    Under.sub (j := 1) (Finset.mem_range.mpr (by omega))

theorem pre_lt {d : MI σ} (hd : d pin ≠ 0) :
    d - MI.basis pin < d := by
  refine lt_of_le_of_ne (pre_under pin hd).le ?_
  intro h
  have he := congrFun h pin
  simp at he
  omega

theorem bump_rule {V : Type} [Zero V] {f : MI σ → V} {d : MI σ}
    {P : V → Prop} (hp : P 0) (hh : ∀ c < d, Under pin c d → P (f c)) :
    P (bump pin f d) := by
  unfold bump; split
  · exact hp
  next hd => exact hh _ (pre_lt pin hd) (pre_under pin hd)

variable [Zoom]

/-- Commutation term. A1,A2 are the jets, already twisted after
differentiation, at one and two degrees back. -/
def jump (s : Fin 4 → KC) (ds : Fin 4 → Fin 4 → KC) (a b : Jet) : Jet :=
  (0, fun i => -(s i • a.1), fun i j =>
    -(s i • a.2.1 j + s j • a.2.1 i + ds i j • a.1 + s j • s i • b.1))

@[simp] theorem jump_nil (s ds) : jump s ds 0 0 = 0 := by simp [jump]; exact ⟨rfl,rfl⟩

@[simp] theorem jump_zero (a b : Jet) : jump 0 0 a b = 0 := by simp [jump]; exact ⟨rfl,rfl⟩

/-! ## Commutation -/

section
open Finset Filter

def roll (X : Cyl → KC) (Y : MI σ → Cyl → KM) (d : MI σ) (z : Cyl) : KM :=
  shift pin (X z) (fun e => Y e z) d

variable {X : Cyl → KC} {z : Cyl} {d : MI σ} {Y : MI σ → Cyl → KM}

theorem holAt_divided (h : HolAt X z) (n : ℕ) :
    HolAt (fun z => divided n (X z)) z := by
  unfold divided
  simp only [div_eq_mul_inv]
  exact (h.pow _).mul (.const _)

theorem holAt_roll (h : HolAt X z) (hy : ∀ e ≤ d, HolAt (Y e) z) :
    HolAt (roll pin X Y d) z := by
  unfold roll shift
  exact .sum (fun _ _ => (holAt_divided h _).smul' (hy _ tsub_le_self))

variable [ArcTheory]

theorem difZ_divided (h : HolAt X z) (n : ℕ) (v) :
    difZ (fun z => divided (n+1) (X z)) z v = difZ X z v * divided n (X z) := by
  unfold divided
  simp only [div_eq_mul_inv]
  rw [(h.pow _).difZ_mul (.const _), difZ_const, h.difZ_pow, Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n+1 : ℕ) : KC) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp
  simp

theorem difZ_roll (h : HolAt X z) (hy : ∀ e ≤ d, HolAt (Y e) z) (v) :
    difZ (roll pin X Y d) z v =
      roll pin X (fun e w => difZ (Y e) w v) d z +
        difZ X z v • bump pin (fun e => roll pin X Y e z) d := by
  unfold roll shift
  rw [HolAt.difZ_sum (fun n _ => (holAt_divided h n).smul' (hy _ tsub_le_self))]
  have hn n := (holAt_divided h n).difZ_smul' (hy (d - n • MI.basis pin) tsub_le_self) v
  simp_rw [hn]
  rw [Finset.sum_add_distrib, add_comm, add_right_inj, Finset.sum_range_succ']
  simp only [divided_zero, difZ_const, zero_smul, add_zero]
  unfold bump; split
  next he => rw [he, range_zero, sum_empty, smul_zero]
  next he =>
    have hlen : (d - MI.basis pin) pin + 1 = d pin := by simp; omega
    dsimp only
    rw [hlen, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [difZ_divided h, mul_smul, succ_nsmul', tsub_tsub]

variable [Request] [Design] [Forecast] (c : Chance) [Finite σ]

theorem jet_roll (h : HolAt X z) (hy : ∀ e ≤ d, HolAt (Y e) z)
    (U : MI σ → Jet)
    (hu : U = shift pin (X z) (fun e => c.jet (Y e) z)) :
    U d = c.jet (roll pin X Y d) z +
      jump (fun i => dx c i X z) (fun i j => dx c i (dx c j X) z)
        (bump pin U d) (bump pin (bump pin U) d) := by
  by_cases hd : d pin = 0
  · have er : roll pin X Y d = Y d := funext fun _ => shift_base hd
    rw [er, bump, ite_eq_left hd, bump, ite_eq_left hd, jump_nil, add_zero, hu, shift_base hd]
  have m (L : Jet →ₗ[KC] KM) (e) :
      L (U e) = shift pin (X z) (fun r => L (c.jet (Y r) z)) e := by
    rw [hu, map_shift]
  have h0 (e) : (U e).1 = roll pin X Y e z :=
    m (LinearMap.fst ..) e
  have h1 (e i) : (U e).2.1 i = roll pin X (fun r => dx c i (Y r)) e z :=
    m ((LinearMap.proj i).comp ((LinearMap.fst ..).comp (LinearMap.snd ..))) e
  have h2 (i j) : (U d).2.2 i j = roll pin X (fun r => dx c i (dx c j (Y r))) d z :=
    m ⟨⟨fun x => x.2.2 i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ d

  rw [bump, ite_eq_right hd, bump, ite_eq_right hd]
  let r := d - MI.basis pin
  have hr (e) (he : e ≤ r) := hy e (he.trans tsub_le_self)
  unfold Chance.jet jump dx at *
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact (h0 d).trans (add_zero _).symm
  · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h1, h0,
      difZ_roll pin h hy, bump, ite_eq_right hd, add_neg_cancel_right]
  · let s := step c i
    let t := step c j
    have ev : ∀ᶠ w in nhdsZ z, ∀ e ≤ d, HolAt (Y e) w := by
      have hf : (Set.Iic d).Finite :=
        (d.box.finite_toSet).subset (fun _ he => MI.mem_box.mpr he)
      exact (Filter.eventually_all_finite hf).mpr (fun e he => (hy e he).eventually)
    have hh : (fun w => difZ (roll pin X Y d) w t) =ᶠ[nhdsZ z]
        (fun w => roll pin X (fun e z => difZ (Y e) z t) d w +
          difZ X w t • roll pin X Y r w) := by
      filter_upwards [ev, h.eventually] with w hy h
      rw [difZ_roll pin h hy, bump, ite_eq_right hd]
    have hrz := holAt_roll pin h hr
    have hxy e he := (hy e he).holAt_difZ_const t
    have hdd := (holAt_roll pin h hxy).difZ_add ((h.holAt_difZ_const t).smul' hrz) s

    have hb : (bump pin U r).1 = bump pin (fun e => roll pin X Y e z) r := by
      unfold bump
      split
      · rfl
      · exact h0 _
    simp only [Prod.snd_add, Pi.add_apply, h2, h1, h0]
    rw [difZ_congr hh, hdd, (h.holAt_difZ_const t).difZ_smul' hrz,
      difZ_roll pin h hxy, bump, ite_eq_right hd, difZ_roll pin h hr, hb, smul_add]
    dsimp only [s,t,r]
    abel

end

/-! ## High-frequency lane jets -/

section

/-- Linear in the amplitude. -/
def plane (p : Fin 4 → KC) : KM →ₗ[KC] Jet where
  toFun := ray p
  map_add' _ _ := Prod.ext rfl (Prod.ext
    (funext fun _ => smul_add ..) (funext fun _ => funext fun _ => smul_add ..))
  map_smul' _ _ := Prod.ext rfl (Prod.ext
    (funext fun _ => smul_comm ..) (funext fun _ => funext fun _ => smul_comm ..))

theorem plane_apply (p : Fin 4 → KC) (a : KM) : plane p a = ray p a := rfl

variable {h t r : ℝ} {p p' : Fin 4 → KC}

theorem count_plane (hp : Price (-h) p) {a : KM} (ha : Price r a) :
    Count h r (plane p a) := by
  refine ⟨ha, price_pi_iff.mpr (fun i => ?_),
    price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_⟩ <;>
    simp only [plane_apply, ray] <;> zprice [hp,ha]

theorem count_plane_sub (hp : Price (-h) p) (hp' : Price (-h) p')
    (he : Price (-t) (p - p')) {a : KM} (ha : Price r a) :
    Count h (r + h - t) (plane p a - plane p' a) := by
  rw [plane_apply, plane_apply]
  refine ⟨?_, price_pi_iff.mpr (fun i => ?_),
    price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_⟩ <;> simp only [ray, Prod.fst_sub,
      Prod.snd_sub, sub_self, Pi.sub_apply, ← sub_smul]
  · exact Price.zero
  · rw [← mul_sub, ← Pi.sub_apply]
    zprice [he,ha]
  · rw [show -(p i * p j) - -(p' i * p' j) =
        -(p i * (p-p') j) - (p-p') i * p' j by simp only [Pi.sub_apply]; ring]
    zprice [hp,hp',he,ha]

theorem count_constant {a : KM} (ha : Price r a) : Count h r (constant a) :=
  ⟨ha, Price.zero, Price.zero⟩

theorem count_sub_constant (ht : t ≤ h) {a : Jet} (ha : Count t r a) :
    Count h (r + h - t) (a - constant a.1) := by
  rw [constant]
  exact ⟨by simp, by simpa using ha.one.mono (by linarith),
    by simpa using ha.two.mono (by linarith)⟩

variable [Request] [Design] [Forecast] [ArcTheory]
variable {c : Chance} {P : Chance.Covector} {z : Place} {g : Place → KM}

/-- The modulated jet minus its frozen plane. -/
theorem count_pack_plane (ht : t ≤ h) (hg : HolAt g z) (hP : HolAt P z)
    (hg' : Count t r (c.pack 0 g z))
    (hp : Price (-h) (P z)) (hd : ∀ i j, Price (-h-t) (c.dp i (P · j) z)) :
    Count h (r+h-t) (c.pack P g z - plane (KC.ofK ∘ P z) (g z)) := by
  have c0 : Price r (g z) := hg'.zero
  have c1 (i) : Price (r-t) (c.dp i g z) := by
    simpa [Chance.pack] using hg'.one.apply i
  have c2 (i j) : Price (r-2*t) (c.dp i (c.dp j g) z) := by
    simpa [Chance.pack] using (hg'.two.apply i).apply j
  rw [plane_apply]
  constructor
  · simp [Chance.pack, ray]
  · rw [price_pi_iff]
    intro i
    simpa [Chance.pack, ray, Chance.der] using (c1 i).mono (by linarith)
  rw [price_pi_iff]
  intro i
  rw [price_pi_iff]
  intro j
  rw [ray]
  simp only [Prod.snd_sub, Pi.sub_apply, Function.comp_apply, c.pack_dd hg hP, neg_smul,
    mul_smul, sub_neg_eq_add, sub_add_cancel]
  zprice [c0,c1 i,c1 j,c2 i j,hp,hd i j,ht]

end

/-! ## Jump estimates -/

section

/-- A derivative of the twist exponent, and its derivative. -/
structure Smoke where
  s : Fin 4 → KC
  ds : Fin 4 → Fin 4 → KC

namespace Smoke

def ash (v : Smoke) (a b : Jet) : Jet := jump v.s v.ds a b
def q (v : Smoke) := KC.I • v.s

structure Costs (v : Smoke) (t : ℝ) : Prop where
  s : Price (-t) v.s
  ds : Price (-2*t) v.ds

variable {h t r : ℝ} {p : Fin 4 → KC} {v : Smoke} {a b : Jet}

theorem Costs.ash (hv : v.Costs t) (ht : t ≤ h)
    (ha : Count h r a) (hb : Count h r b) :
    Count h (r+h-t) (v.ash a b) := by
  unfold Smoke.ash jump
  refine ⟨Price.zero, price_pi_iff.mpr (fun i => ?_),
    price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_⟩
  · exact ((hv.s.apply i).smul ha.zero).neg.mono (by linarith)
  · dsimp only
    zprice [ha.one,ha.zero,hb.zero,hv.s,hv.ds,ht]

/-- After removing the second-order fringe, the jump can be priced
with the cheaper derivative fee. -/
theorem Costs.sub_fringe (hv : v.Costs t) {s} (hs : s ≤ r)
    {c : KM} (ha : Price r a.1) (hb : Price r b.1)
    (hd : Price (s-t) (a-plane p c).2.1) :
    Count t s (v.ash a b - fringe p v.q c) := by
  unfold Smoke.ash jump fringe
  constructor
  · simp
  · refine price_pi_iff.mpr fun i => ?_
    simpa using ((hv.s.apply i).smul ha).neg.mono (by linarith)
  refine price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => ?_
  let u := (a-plane p c).2.1

  convert! (show Price (s-2*t)
      (-(v.s i • u j + v.s j • u i + v.ds i j • a.1 + v.s j • v.s i • b.1))
      from by
        change Price (s-t) u at hd
        zprice [hv.s,hv.ds,ha,hb,hd,hs]) using 1
  simp only [u, plane_apply, ray, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply,
    q, Pi.smul_apply, smul_eq_mul]
  module

end Smoke
end

/-! ## TT drift suppression

Write h for the hard derivative fee (the negative price of the
brass frequency). Operands with no hard charge pay only a tiny soft
derivative fee, dust. At a nonzero hard charge for the nonlinear
invoice, one important part is the one-charge contribution together
with the commutator. It can exceed hard transport scale by a small
power. But in its transverse tests, at a singleton, one has the key
cancellation: the effect of the soft insertion on the eikonal symbol
is undone by the phase shift. We'll use this calculation in several
places. It takes place even in the presence of other resonant effects.
-/

open scoped Matrix

theorem price_pair {x y : KM} {p q} (hx : Price p x) (hy : Price q y) :
    Price (p+q) (EE.pair x y) :=
  Price.sum fun i _ => Price.sum fun j _ => ((hx.apply i).apply j).mul ((hy.apply i).apply j)

theorem price_energy {g x y : KM} {p q} (hi : Price 0 g⁻¹)
    (hx : Price p x) (hy : Price q y) :
    Price (p+q) (energy g x y) := by
  rw [energy, EE.raise]
  exact price_pair (by simpa using (hi.mul hx).mul hi) hy

abbrev dust (h : ℝ) := 0.0001*h

structure Hearth (h : ℝ) (Λ μ : KC) (g : Jet) : Prop where
  pos : 0 < h
  base : Ground 0 (dust h) Λ μ g

namespace Hearth
variable {h : ℝ} {Λ μ : KC} {g : Jet} (e : Hearth h Λ μ g)
include e

theorem dusty : dust h ≤ h := by unfold dust; linarith only [e.pos]

theorem ground : Ground 0 h Λ μ g := e.base.weaken e.dusty

theorem inv : Price 0 g.1⁻¹ := by simpa using e.base.inv

theorem vol : Price 0 μ := by simpa using e.base.vol

theorem cosmo {k} (hk : k ≤ 0.99*h) :
    Price (k-2*h) Λ :=
  e.base.cosmo.mono (by unfold dust; linarith only [e.pos,hk])

theorem slow {k} (hk : k ≤ 0.99*h) :
    Count h k (g - constant g.1) :=
  (count_sub_constant e.dusty e.base.jet).mono (by unfold dust; linarith only [e.pos,hk])

theorem two [MotionTheory] {p q k : ℝ} (hk : k ≤ 0.99*h)
    {x y x' y' : Jet}
    (hx : Count h p x) (hy : Count h q y)
    (hx' : Count h p x') (hy' : Count h q y')
    (hxx : Count h (p+k) (x-x')) (hyy : Count h (q+k) (y-y')) :
    Price (p+q+k-2*h)
      (vertex Λ μ g ![x,y] - μ • Bare.flat g.1 ![x',y']) := by
  rw [show p+q = ∑ i : Fin 2, ![p,q] i by rw [Fin.sum_univ_two]; rfl]
  apply Bare.principal e.ground (e.cosmo hk) (e.slow hk) <;>
    exact Fin.forall_fin_two.mpr ⟨by assumption, by assumption⟩

end Hearth

def echo (v : Smoke) (g : KM) (p : Tree.V KC) (s : KM) : KC :=
  2 * Tree.dot g p v.q -
    ((g⁻¹ *ᵥ p) ⬝ᵥ (s *ᵥ (g⁻¹ *ᵥ p)))

namespace Hearth
variable [Theory] [MotionTheory] {h : ℝ} {Λ μ : KC} {g : Jet} (e : Hearth h Λ μ g)
include e

theorem damp {r : ℝ} {p : Tree.V KC} (hp : Price (-h) p)
    {v : Smoke} (hv : v.Costs (dust h))
    {y : Jet} (hy : Count (dust h) (0.99*h) y) (hys : y.1.IsSymm)
    (he : Price (-0.6*h) (echo v g.1 p y.1))
    {x : Jet} (hx : Count h r x)
    {c : KM} (hc : Tree.Polar g.1 p c)
    (hc' : Price r c)
    (hxc : Count h (r+0.38*h) (x-plane p c))
    {z : Jet} (hz : Price r z.1)
    {a : KM} (ha : Tree.Polar g.1 p a) (ha' : Price 0 a) :
    Price (r-0.65*h)
      (EE.pair a ((2:KC) • vertex Λ μ g ![x,y] + linear Λ μ g (v.ash x z))) := by
  -- The transformed soft amplitude kills the TT drift.
  let vtx := Bare.flat g.1 ![plane p c,constant y.1]
  let fr := fringe p v.q c
  let L := linearMap Λ μ g
  have px : Price (r-0.65*h) (vertex Λ μ g ![x,y] - μ • vtx) := by

    have hyy : Count h (0.99*h+0.38*h) (y - constant y.1) :=
      (count_sub_constant e.dusty hy).mono (by unfold dust; linarith only [e.pos])
    exact (e.two (by linarith only [e.pos]) hx (hy.weaken le_rfl e.dusty)
      (count_plane hp hc') (count_constant hy.zero) hxc hyy).mono (by linarith only [e.pos])
  have pf : Price (r-0.65*h) (L (v.ash x z)-L fr) := by
    rw [← map_sub]
    have hb : Count (dust h) (r-0.62*h) (v.ash x z - fr) :=
      hv.sub_fringe (by linarith only [e.pos]) hx.zero hz
        (hxc.one.mono (by unfold dust; linarith only [e.pos]))
    exact (linear_price e.base hb).mono (by unfold dust; linarith only [e.pos])
  rw [show (2:KC) • vertex Λ μ g ![x,y] + linear Λ μ g (v.ash x z) =
      ((2:KC) • (vertex Λ μ g ![x,y] - μ • vtx) + (L (v.ash x z)-L fr)) +
      (μ • (2:KC) • vtx + L fr) by
    rw [smul_sub, smul_comm μ]; simp only [L, linearMap_apply]; abel, EE.pair_add]
  refine Price.add ?_ ?_
  · simpa using price_pair ha' ((Brazier.price_twice px).add pf)
  dsimp only [vtx, fr, L]
  rw [EE.pair_add, EE.pair_smul, plane_apply,
    flat_soft e.base.metric ha hc hys, linearMap_apply, tt_fringe Λ μ e.base.metric ha hc]
  have pε : Price (r-0.65*h) (μ * energy g.1 a c * echo v g.1 p y.1) :=
    ((e.vol.mul (price_energy e.inv ha' hc')).mul he).mono (by linarith only [e.pos])

  convert! pε using 1; unfold echo; ring

end Hearth

namespace Brazier

variable {pin} [Finite σ] {r : Register}
variable (b : Brazier r pin)

def lin : Jet →ₗ[KC] KM := linearMap b.Λ b.vol b.g

def ash (v : Smoke) (w : Charge r) (d : MI σ) : Jet :=
  v.ash (bump pin (b.fuel w) d) (bump pin (bump pin (b.fuel w)) d)

/-- The part of the source we can tolerate as error in hard transport. -/
def flow (v : Smoke) (w : Charge r) (d : MI σ) : KM :=
  b.low w d + b.lin (b.ash v w d)

structure Kindled (h : ℝ) (d : MI σ) : Prop where
  hearth : Hearth h b.Λ b.vol b.g
  warm : b.Warm
  stock : b.Stock d

/-- Hard cap on a charged jet, with a saving for non-plane parts. -/
structure Bake (h : ℝ) (p : Tree.V KC) (s : ℝ) (y : Jet) : Prop where
  count : Count h s y
  plane : Count h (s + 0.7*h) (y - Stress.plane p y.1)

/-- Precision chosen uniformly for SAN and Ready (we won't optimize). -/
structure Glazed (h : ℝ) (p : Tree.V KC) (s : ℝ) (y : Jet) : Prop extends Bake h p s y where
  approx : Tree.sq b.g.1 p = 0 → ∃ c, Tree.Polar b.g.1 p c ∧ Price (s + 0.38*h) (y.1 - c)

/-- Soft cap. -/
structure Tender (h : ℝ) (c : MI σ) : Prop where
  all : Count (dust h) (0.99*h) (b.fuel 0 c)
  little : c ≠ MI.basis pin → Count (dust h) (1.7*h) (b.fuel 0 c)

/-- The cancellation input if the hard charge is a singleton. -/
structure Moist (h : ℝ) (v : Smoke) (p : Tree.V KC) : Prop where
  tender : b.Tender h (MI.basis pin)
  symm : (b.fuel 0 (MI.basis pin)).1.IsSymm
  echo : Price (-0.6*h) (Stress.echo v b.g.1 p (b.fuel 0 (MI.basis pin)).1)

variable {b}
variable {d : MI σ} {w : Charge r} {p : Tree.V KC}
variable {h s : ℝ} {y : Jet} {v : Smoke}

section
omit [Finite σ]

theorem tender_nil {c} (hy : b.fuel 0 c = 0) : b.Tender h c :=
  ⟨hy ▸ Count.nil, fun _ => hy ▸ Count.nil⟩

theorem Bake.mono (hy : Bake h p s y) {r} (hr : r ≤ s) : Bake h p r y :=
  ⟨hy.count.mono hr, hy.plane.mono (by gcongr)⟩

theorem Bake.zero : Bake h p s 0 := ⟨.nil, by simp⟩

theorem Glazed.mono (hy : b.Glazed h p s y) {r} (hr : r ≤ s) :
    b.Glazed h p r y where
  toBake := hy.toBake.mono hr
  approx hn :=
    let ⟨c, hc, he⟩ := hy.approx hn
    ⟨c, hc, he.mono (by gcongr)⟩

theorem Glazed.zero : b.Glazed h p s 0 where
  toBake := .zero
  approx hn := ⟨0, ⟨hn, rfl, by simp, by simp [EE.pair]⟩, by simp⟩

theorem Glazed.choose (hy : b.Glazed h p s y) (hh : 0 < h) (hp : Price (-h) p)
    (hn : Tree.sq b.g.1 p = 0) :
    ∃ c, Tree.Polar b.g.1 p c ∧ Price s c ∧ Count h (s + 0.38*h) (y - plane p c) := by
  obtain ⟨c,hc,he⟩ := hy.approx hn
  refine ⟨c, hc, ?_, ?_⟩
  · rw [← sub_sub_cancel y.1 c]
    exact hy.count.zero.sub (he.mono (by linarith))
  rw [← sub_add_sub_cancel y (plane p y.1) (plane p c), ← map_sub]
  exact (hy.plane.mono (by linarith)).add (count_plane hp he)

theorem ash_count (hh : 0 < h) (hv : v.Costs (dust h))
    (hu : ∀ c < d, Under pin c d → Count h s (b.fuel w c)) :
    Count h (s+h-dust h) (b.ash v w d) :=
  hv.ash (by unfold dust; linarith) (bump_rule pin .nil hu)
    (bump_rule pin .nil (fun _ hc h => bump_rule pin .nil
      (fun _ hc' h' => hu _ (hc'.trans hc) (h'.trans h))))

/-- Refill the hard cap. The commutation terms here are estimates
on the jet itself, not the tested equation. -/
theorem bake (hh : 0 < h) (hp : Price (-h) p) (hv : v.Costs (dust h))
    {r'} (hs : s ≤ r' + 0.29*h)
    (hu : ∀ c < d, Under pin c d → Count h r' (b.fuel w c))
    (hz : Price s (b.fuel w d).1)
    (he : Count h (s + 0.7*h)
      (b.fuel w d - b.ash v w d - plane p (b.fuel w d).1)) :
    Bake h p s (b.fuel w d) := by
  have err : Count h (s + 0.7*h) (b.fuel w d - plane p (b.fuel w d).1) := by
    rw [← sub_add_cancel (b.fuel w d - plane p (b.fuel w d).1) (b.ash v w d),
      sub_right_comm]
    exact he.add ((ash_count hh hv hu).mono (by unfold dust; linarith))
  refine ⟨?_,err⟩
  rw [← sub_add_cancel (b.fuel w d) (plane p (b.fuel w d).1)]
  exact (err.mono (by linarith)).add (count_plane hp hz)

end

namespace Kindled

variable [Theory] [MotionTheory] (e : b.Kindled h d)
include e

theorem low (hw : w ≠ 0) (ht : ∀ c < d, b.Tender h c)
    (hu : ∀ c < d, Count h s (b.fuel w c)) :
    Price (s-1.02*h) (b.low w d) :=
  (e.warm.price_low e.hearth.ground hw (by linarith only [e.hearth.pos])
    (fun c hc => (ht c hc).all.weaken le_rfl e.hearth.dusty) hu).mono
      (by linarith only [e.hearth.pos])

theorem low_zero (ht : ∀ c < d, b.Tender h c) :
    Price (1.97*h) (b.low 0 d) :=
  (e.warm.price_low_zero e.hearth.base (by linarith only [e.hearth.pos])
    (fun c hc => (ht c hc).all)).mono (by unfold dust; linarith only [e.hearth.pos])

theorem flow (hw : w ≠ 0) (hv : v.Costs (dust h))
    (ht : ∀ c < d, b.Tender h c)
    (hu : ∀ c < d, Count h s (b.fuel w c)) :
    Price (s-1.02*h) (b.flow v w d) := by
  have ha := ash_count e.hearth.pos hv (fun c hc _ => hu c hc)
  exact (e.low hw ht hu).add ((linear_price e.hearth.ground ha).mono
    (by unfold dust; linarith only [e.hearth.pos]))

/-- Cancellation in drift, at singleton momentum p. -/
theorem muted (hw : w ≠ 0) (hv : v.Costs (dust h))
    (ht : ∀ c < d, b.Tender h c)
    (hp : Price (-h) p)
    (hm : MI.basis pin ≤ d → b.Moist h v p)
    (hu : ∀ c < d, b.Glazed h p s (b.fuel w c))
    {a : KM} (ha : Tree.Polar b.g.1 p a) (ha' : Price 0 a) :
    Price (s-0.65*h) (EE.pair a (b.flow v w d)) := by
  have hc c h := (hu c h).count
  have hl := e.warm.price_low_sub e.hearth.ground hw e.stock
    (by linarith only [e.hearth.pos]) (by linarith only [e.hearth.pos])
    (fun c hc => (ht c hc).all.weaken le_rfl e.hearth.dusty)
    (fun c hc hn => ((ht c hc).little hn).weaken le_rfl e.hearth.dusty) hc
  rw [Brazier.flow, ← sub_add_cancel (b.low w d) (b.lead w d), add_assoc, EE.pair_add]
  refine ((price_pair ha' hl).mono (by linarith only [e.hearth.pos])).add ?_
  rw [lead, ash, bump, bump]
  split
  · simp [Smoke.ash, EE.pair]
  next hn =>
    rw [e.warm.couple_symm]
    obtain ⟨ht, hs, he⟩ := hm (MI.basis_le_iff.mpr (Nat.pos_of_ne_zero hn))
    have hr := pre_lt pin hn
    obtain ⟨c,hc',hc'',hxc⟩ := (hu _ hr).choose e.hearth.pos hp ha.null
    exact e.hearth.damp hp hv ht.all hs he (hc _ hr) hc' hc'' hxc
      (bump_rule pin .nil (fun _ h _ => hc _ (h.trans hr))).zero ha ha'

/-- The multi-charge return price when each hard response has been
suppressed. It suffices to count two of the inputs as hard. -/
theorem san_many (ht : ∀ c < d, b.Tender h c)
    (hu : ∀ c < d, ∀ q, q ≠ 0 → Count h (10*h) (b.fuel q c)) :
    Price (18*h) (b.many w d) := by
  apply Price.sum
  intro n hn
  apply e.warm.price_manyN
  intro q hq c hc u hv
  obtain ⟨i,j,ne,hi,hj⟩ := (mem_big.mp hq).2
  have lt k := (split_lt hv (Finset.mem_Icc.mp hn).1 k).trans_le hc.le
  have g : b.Solid h := e.hearth.ground
  rw [show 18*h = 10*h + 10*h - 2*h by ring]
  refine g.pair ne (hu _ (lt i) _ hi) (hu _ (lt j) _ hj) (fun k _ _ => ?_)
  by_cases hk : q k = 0
  · rw [hk]
    exact (ht _ (lt k)).all.weaken (by linarith only [e.hearth.pos]) e.hearth.dusty
  exact (hu _ (lt k) _ hk).mono (by linarith only [e.hearth.pos])

end Kindled

theorem soft_eq (b : Brazier r pin) (d) :
    b.fire 0 d = b.many 0 d + b.low 0 d := by
  have he : b.twist 0 = 0 := by simp [twist]
  simpa [he] using b.shift_fire 0 d

end Brazier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
