module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.SlabFGStamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
First we collect tools for fields in the collar (including shifts
and periodic solutions), then we treat a complementary region for
regaining regularity. Both are essentially local in time.

# Working with solutions in the collar

We make tools for using the indicial solver:
gauge fixing to the radial condition, normal jets and wall
compatibility, and shifts of solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealLinear

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

variable {d : Day} {l l' : Lace} {s t : Set (KV 4)} {x : KV 4}
variable {f g : Field4} {v : Arrow} {p q ℓ : ℝ} {n : ℕ}

/-- Admissible field: regularity/price, symmetry. -/
structure Roll (l : Lace) (s : Set (KV 4)) (p : ℝ) (f : Field4) : Prop where
  fr : Fringe (l.pad s) p f
  sym ⦃y⦄ : y ∈ s → (f y).IsSymm

theorem Levelled.roll (lev : Levelled s f) (hf : Fringe (l.pad s) p f) :
    Roll l s p f := ⟨hf, fun _ hx => (lev _ hx).symm⟩

namespace Roll

theorem zero : Roll l s p 0 := Levelled.zero.roll .zero

variable (hf : Roll l s p f)
include hf

theorem price (hx : x ∈ s) : Price p (f x) := hf.fr.price hx

theorem mono (le : q ≤ p) : Roll l s q f := ⟨hf.fr.mono le, hf.sym⟩

theorem restrict (le : l'.pad t ≤ l.pad s) : Roll l' t p f :=
  ⟨hf.fr.restrict le, fun _ hx => hf.sym (Pad.subset le hx)⟩

theorem crop (sub : t ⊆ s) : Roll l t p f := hf.restrict (Lace.pad_set sub)

theorem congr (e : EqOn f g s) : Roll l s p g :=
  ⟨hf.fr.congr e, fun _ hx => e hx ▸ hf.sym hx⟩

theorem add (hg : Roll l s p g) : Roll l s p (f+g) :=
  ⟨hf.fr.zplus hg.fr, fun _ hx => (hf.sym hx).add (hg.sym hx)⟩

theorem sub (hg : Roll l s p g) : Roll l s p (f-g) :=
  ⟨hf.fr.zminus hg.fr, fun _ hx => (hf.sym hx).sub (hg.sym hx)⟩

theorem sum (hg : Roll l s q g) : Roll l s (min p q) (f+g) :=
  (hf.mono (min_le_left ..)).add (hg.mono (min_le_right ..))

theorem dif (hg : Roll l s q g) : Roll l s (min p q) (f-g) :=
  (hf.mono (min_le_left ..)).sub (hg.mono (min_le_right ..))

theorem mask {a : KV 4 → K} (ha : Fringe (l.pad s) 0 a) :
    Roll l s p (fun x => a x • f x) :=
  ⟨(ha.smul hf.fr).zleft, fun _ hx => (hf.sym hx).smul _⟩

variable [Tools]

theorem hol (h : Brim l s) (hx : x ∈ s) : HolAt f x := hf.fr.holAt h.cozy hx

theorem vary (h : Reach d l s) : Roll l s (p-2*l.fee) (vary d f) :=
  ⟨h.fr_vary hf.fr, fun _ hx =>
    h.symm_vary (h.sub hx) (h.sym hf.fr (fun _ hy => hf.sym hy) hx)⟩

theorem coated (h : Brim l s) (n : ℕ) : Roll l s p (coat n f) :=
  ⟨fr_coat h hf.fr n, fun _ hx => (hf.sym hx).smul _⟩

end Roll

variable [Tools]

theorem Reach.roll_gauge (h : Reach d l s) (hv : Fringe (l.pad s) p v) :
    Roll l s (p-l.fee) (gauge d v) :=
  ⟨h.fr_gauge hv, fun _ hx => h.symm_gauge (h.sub hx) _⟩

namespace Reach

variable (h : Reach d l s)
include h

theorem vary_eq (hf : Roll l s p f) (e : EqOn f g s) : EqOn (vary d f) (vary d g) s :=
  fun _ hx => (locally_vary d).eq h.toBrim hf.fr hx e

theorem vary_add (hf : Roll l s p f) (hg : Roll l s q g) :
    EqOn (vary d (f+g)) (vary d f + vary d g) s :=
  fun _ hx => (locally_vary d).add (hf.hol h.toBrim hx) (hg.hol h.toBrim hx)

theorem vary_sub (hf : Roll l s p f) (hg : Roll l s q g) :
    EqOn (vary d (f-g)) (vary d f - vary d g) s :=
  fun _ hx => (locally_vary d).sub (hf.hol h.toBrim hx) (hg.hol h.toBrim hx)

theorem drain_eq (hf : Roll l s p f) (e : EqOn f g s) : EqOn (drain d f) (drain d g) s :=
  fun _ hx => (locally_drain d).eq h.toBrim hf.fr hx e

theorem drain_add (hf : Roll l s p f) (hg : Roll l s q g) :
    EqOn (drain d (f+g)) (drain d f + drain d g) s :=
  fun _ hx => (locally_drain d).add (hf.hol h.toBrim hx) (hg.hol h.toBrim hx)

theorem drain_sub (hf : Roll l s p f) (hg : Roll l s q g) :
    EqOn (drain d (f-g)) (drain d f - drain d g) s :=
  fun _ hx => (locally_drain d).sub (hf.hol h.toBrim hx) (hg.hol h.toBrim hx)

open EE.Spot

theorem rain_gauge (hv : Fringe (l.pad s) p v) (n : ℕ) :
    Rain s n (p-l.fee) (gauge d (coat n v)) := by
  intro x hx a ha
  have b := fr_coat h.toBrim hv n
  have l₀ := h.level_rain (rain_coat hv n) hx ha
  have t : Price (p-l.fee+n*a) (eul (coat n v) x) := by
    rw [eul_coat (h.exact hx) (hv.holAt h.cozy hx)]
    exact rain_coat (fr_step h.toBrim hv (.natCast n)) n x hx a ha
  have pv := l₀.price.mono (show p-l.fee+n*a ≤ _ by rlinear [h.fit.fee])
  have dvp : Price (p-l.fee+n*a) (z x • dv (coat n v) x) := by
    refine price_pi_iff.mpr fun i => ?_
    have j := h.fr_z.price hx
    have k := j.smul (tang_price h.toBrim b hx l₀ (basis_price i))
    rw [smul_sub, smul_comm _ (_ ⬝ᵥ _), ← eul] at k
    rw [Pi.smul_apply, dv_dif (b.holAt h.cozy hx)]
    exact price_recover (((h.dot hx (basis_price i)).smul t).mono (zero_add _).ge)
      (k.mono (by unfold Lace.fee; rlinear []))
  exact (h.fr_tug_g (.const pv) (.const dvp)).price hx

end Reach

namespace Bay

variable (h : Bay d l s ℓ)
include h

omit [Tools] in
theorem thick : 0 < ℓ := lt_of_le_of_lt h.fit.r0 h.gap

theorem gauge_vac (hv : Fringe (l.pad s) p v) : EqOn (vary d (gauge d v)) 0 s :=
  fun _ hx => h.vac_gauge hv hx ((h.priceZ hx).mono (h.rate.trans h.gap.le))

/-- Find radial gauge. The correction has the same weighted vanishing as
the variation we are gauging. -/
theorem radialize (hn : 0 < n) (hf : Roll l s p f) (r : Rain s n q f) :
    ∃ v : Arrow, Fringe (l.pad s) q v ∧ Levelled s (f - gauge d (coat n v)) := by
  obtain ⟨e, j⟩ := coat_peel h.toZone hf.fr r
  obtain ⟨v, hv, k⟩ := h.grab_solve hn (h.fr_button j)
  refine ⟨v, hv, fun x hx => h.flat_button (h.sub hx)
    ((hf.sym hx).sub (h.symm_gauge (h.sub hx) _)) ?_⟩
  rw [Pi.sub_apply, (button_linear ..).map_sub, ← grab, k hx, ← e hx, coat,
    (button_linear ..).map_smul, coat, sub_self]

end Bay

omit [Tools] in
theorem grip (g : Levelled s (f - gauge d v)) :
    EqOn (grab d v) (fun y => button d y (f y)) s := by
  intro x hx
  rw [grab, eq_comm, ← sub_eq_zero, ← (button_linear ..).map_sub, button,
    show chin _ (f x - gauge d v x) = _ from (g x hx).chin, Matrix.mulVec_zero]

theorem Zone.uncoat_lev (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (lev : Levelled s (coat n f)) : Levelled s f := by
  have e := lev.planed
  rw [plane_coat] at e
  exact (h.lev_plane f).congr
    ((div_coat n h (fr_coat h.toBrim hf n) (h.fr_plane hf) e.symm).symm.trans
      (div_coat n h (fr_coat h.toBrim hf n) hf (fun _ _ => rfl)))

theorem Zone.rstrip (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (r : Rain s n q f) : Rain s n (p-n*l.c) f :=
  (rain_coat (fr_peel h hf n) n).congr (coat_peel h hf r).1

namespace Bay

variable (h : Bay d l s ℓ)
include h

theorem rain_test (hf : Fringe (l.pad s) p f) (lev : Levelled s f) :
    ∃ r, Rain s 4 r (test d (coat 3 f)) := by
  have b : Balanced l s ℓ (p-l.c) f :=
    ⟨hf.mono (by rlinear [h.fit.rc, h.fit.r0]),
      (fr_rad h.toBrim hf).mono (by rlinear [h.thick])⟩
  have a := rain_coat (h.fr_lead hf) 4
  have j := (a.mono (min_le_left _ _)).sub
    (rain_zero.sub ((h.skid₂_gain b lev).mono (min_le_right ..)))
  rw [skid₂, zero_sub, sub_neg_eq_add, add_sub_cancel] at j
  exact ⟨_, j⟩

theorem fourth_est {r : ℝ} (hf : Fringe (l.pad s) p f)
    (lev : Levelled s f) (rf : Rain s 4 r f)
    (small : Fringe (l.pad s) q (test d f)) :
    Fringe (l.pad s) (q-4*l.c) f := by
  obtain ⟨e₀, j⟩ := coat_peel h.toZone hf rf
  change EqOn (coat (3+1) (peel 4 f)) f s at e₀
  rw [coat_add] at e₀
  have u := fr_coat h.toBrim j 1
  have lu := h.uncoat_lev u (lev.congr e₀.symm)
  obtain ⟨w, wr⟩ := h.rain_test u lu
  have k := h.rstrip
    (small.congr fun _ hx => (locally_test d).eq h.toBrim hf hx e₀.symm) wr
  push_cast at k
  exact (fr_coat h.toBrim (h.test_est (q := q-4*l.c) h.zero u lu
    (k.mono (by rlinear [h.thick])) (fun _ _ hz => by
      rw [coat, hz, pow_one, zero_smul]; exact .zero)).base 3).congr e₀

theorem fourth_vary {r : ℝ} (hf : Roll l s p f)
    (rf : Rain s 4 r f) (small : Fringe (l.pad s) q (test d f)) :
    Fringe (l.pad s) (q-4*l.c-2*l.fee) (vary d f) := by
  obtain ⟨v, hv, lev⟩ := h.radialize (by decide : 0 < 4) hf rf
  have u := fr_coat h.toBrim hv 4
  have g := h.roll_gauge u
  have e : EqOn (vary d (f - gauge d (coat 4 v))) (vary d f) s :=
    (h.vary_sub hf g).trans fun _ hx => by
      rw [Pi.sub_apply, h.gauge_vac u hx, Pi.zero_apply, sub_zero]
  have rk := (rf.mono (show r-l.fee ≤ _ by rlinear [h.fit.fee])).sub (h.rain_gauge hv 4)
  refine (h.fr_vary (h.fourth_est (hf.dif g).fr lev rk (small.congr ?_))).congr e
  exact fun _ hx => by rw [test, test, e hx]

end Bay

/-! ## Tangential solutions -/

structure Sails (d : Day) (l : Lace) (s : Set (KV 4)) (p : ℝ) (u : Field4) : Prop where
  fr : Fringe (l.pad s) p u
  lev : Levelled s u
  eqn : EqOn (test d (coat 3 u)) 0 s

variable {c : K}

omit [Tools] in
theorem coat_nil {B : Type} [AddCommGroup B] [Module K B] (n : ℕ) :
    coat n (B := B) 0 = 0 := funext fun _ => smul_zero _

theorem Bay.sail (h : Bay d l s ℓ) (hc : Anchor s c)
    (hf : Fringe (l.pad s) p f) (lev : Levelled s f) :
    ∃ u, Sails d l s p u ∧ Trace s c u f := by
  obtain ⟨u, b, l, tr, e⟩ := h.test_solve (f := 0) hc .zero hf .zero lev
  rw [coat_nil] at e
  exact ⟨u, ⟨b.base, l, e⟩, tr⟩

namespace Sails

theorem zero : Sails d l s p 0 :=
  ⟨.zero, .zero, by rw [coat_nil]; exact fun _ _ => (locally_test d).zero⟩

variable (hf : Sails d l s p f)
include hf

omit [Tools] in
theorem restrict (le : l'.pad t ≤ l.pad s) : Sails d l' t p f :=
  ⟨hf.fr.restrict le, fun _ hx => hf.lev _ (Pad.subset le hx), hf.eqn.mono (Pad.subset le)⟩

theorem roll (h : Brim l s) : Roll l s p (coat 3 f) :=
  (hf.lev.roll hf.fr).coated h _

theorem sub (hg : Sails d l s q g) (h : Brim l s) :
    Sails d l s (min p q) (f-g) := by
  refine ⟨hf.fr.zdif hg.fr, hf.lev.sub hg.lev, ?_⟩
  intro x hx
  rw [coat_sub,
    (locally_test d).sub ((hf.roll h).hol h hx) ((hg.roll h).hol h hx),
    hf.eqn hx, hg.eqn hx, sub_self, Pi.zero_apply]

theorem mark (h : Bay d l s ℓ) (hc : Anchor s c)
    (seed : ∀ x ∈ s, z x = c → Price q (f x)) :
    Fringe (l.pad s) q f :=
  (h.test_est hc hf.fr hf.lev (rain_zero.congr hf.eqn.symm) seed).base

theorem unique (h : Bay d l s ℓ) (hc : Anchor s c)
    (hg : Sails d l s q g) (tr : Trace s c f g) : EqOn f g s :=
  h.test_unique hc hf.fr hg.fr hf.lev hg.lev (hf.eqn.trans hg.eqn.symm) tr

end Sails

structure Forced (d : Day) (l : Lace) (s : Set (KV 4)) (p : ℝ) (f u : Field4) : Prop where
  fr : Fringe (l.pad s) p u
  lev : Levelled s u
  eqn : EqOn (test d (coat 3 u)) (fun x => -readout d x (f x)) s
  start : ∀ x ∈ s, z x = 0 → u x = 0

theorem Bay.force (h : Bay d l s ℓ) (hf : Roll l s p f) (r : Rain s 4 q f) :
    ∃ u, Forced d l s q f u := by
  let g := fun x => - readout d x (f x)
  have lev : Levelled s g := by
    intro x hx
    unfold g
    rw [← zero_sub]
    exact Flat.zero.sub (h.flat_readout (h.sub hx) (hf.sym hx))
  have r' : Rain s 4 q g :=
    fun x hx a ha => (h.price_readout (h.sub hx) (r x hx a ha)).neg
  obtain ⟨e, b⟩ := coat_peel h.toZone (h.fr_readout hf.fr).neg r'
  obtain ⟨u, hu, lu, tr, eu⟩ := h.test_solve (p := q) h.zero
    (b.mono (by rlinear [h.thick])) .zero (h.uncoat_lev b (lev.congr e.symm)) .zero
  exact ⟨u, hu.base, lu, eu.trans e, tr⟩

namespace Forced

variable {u : Field4} (hu : Forced d l s p f u)
include hu

omit [Tools] in
theorem crop (sub : t ⊆ s) : Forced d l t p f u :=
  ⟨hu.fr.restrict (Lace.pad_set sub), fun _ hx => hu.lev _ (sub hx), hu.eqn.mono sub,
    fun _ hx => hu.start _ (sub hx)⟩

theorem roll (h : Brim l s) : Roll l s p (coat 3 u) :=
  (hu.lev.roll hu.fr).coated h _

theorem silent (h : Bay d l s ℓ) (e : EqOn f 0 s) :
    EqOn (coat 3 u) 0 s := by
  have k : Sails d l s p u := ⟨hu.fr, hu.lev, hu.eqn.trans fun x hx => by
    dsimp only
    rw [e hx, Pi.zero_apply, (readout_linear ..).map_zero, neg_zero]⟩
  rw [← coat_nil 3]
  exact coat_congr _ (k.unique (q := 0) h h.zero .zero hu.start)

theorem residual (h : Reach d l s) (hf : Roll l s q f) :
    Gathers s (f + vary d (coat 3 u)) := by
  intro x hx
  refine ⟨(hf.sum ((hu.roll h.toBrim).vary h)).sym hx,
    (h.readout_zero (h.sub hx)).mp ?_⟩
  rw [Pi.add_apply, (readout_linear ..).map_add, ← test, hu.eqn hx]
  exact add_neg_cancel _

end Forced

theorem Sails.residual (hf : Sails d l s p f) (h : Reach d l s) :
    Gathers s (vary d (coat 3 f)) :=
  fun _ hx => ⟨((hf.roll h.toBrim).vary h).sym hx,
    (h.readout_zero (h.sub hx)).mp (hf.eqn hx)⟩

/-! ## Wall jet -/

variable {μ : KV 4 → Potential K}

theorem Zone.jet_rain (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (e : ∀ x ∈ s, z x = 0 → ∀ i < n, inwardJet i f x = 0) :
    Rain s n (p - n*l.c) f :=
  (rain_coat (fr_peel h hf n) n).congr (peel_jet n h hf e).symm

theorem Zone.prints (h : Zone l s) (allWall : ∀ x, z x = 0 → x ∈ s)
    (hf : Fringe (l.pad s) p f) (e : EqOn g (coat 3 f) s)
    (tr : Trace s 0 f (Wall.stress d.seed.drum 0 μ)) :
    Prints d μ g := by
  intro x hz n hn
  have hx := allWall x hz
  change iterZ n g x (fun _ => inward x) = _
  split
  · subst n
    rw [jet_lead 3 h.toBrim hf e hx hz, tr x hx hz]
    norm_num [Nat.factorial]
  · exact jet_low (by omega : n < 3) h.toBrim hf e hx hz

/-- Compatibility with an a priori solution through a narrow wall
collar. This gets mileage out of a lift which may have very poor bounds
on its values; we just need its error and its jet. -/
theorem Bay.compatible {r : ℝ} (h : Bay d l s ℓ)
    (hf : Roll l s p f) (hg : Roll l s q g)
    (pf : Prints d μ f) (pg : Prints d μ g)
    (test0 : EqOn (test d f) 0 s)
    (good : Fringe (l.pad s) r (vary d g)) :
    Fringe (l.pad s) (r-4*l.c-2*l.fee) (vary d f) := by
  have diff := hf.dif hg
  have rain : Rain s 4 (min p q - ↑(4:ℕ)*l.c) (f-g) := by
    refine h.jet_rain diff.fr fun x hx hz i hi => ?_
    calc
      _ = inwardJet i f x - inwardJet i g x :=
        (hf.hol h.toBrim hx).iterZ_sub (hg.hol h.toBrim hx) ..
      _ = 0 := by rw [pf x hz i (by omega), pg x hz i (by omega), sub_self]
  have k : Fringe (l.pad s) r (test d (f-g)) := by
    have a : Fringe (l.pad s) r (test d g) := h.fr_readout good
    refine a.neg.congr fun x hx => ?_
    rw [(locally_test d).sub (hf.hol h.toBrim hx) (hg.hol h.toBrim hx),
      test0 hx, Pi.zero_apply, zero_sub]
  refine ((h.fourth_vary diff rain k).zplus (good.mono
    (by rlinear [h.fit.fee, h.fit.r0, h.fit.rc]))).congr fun x hx => ?_
  rw [Pi.add_apply, h.vary_sub hf hg hx, Pi.sub_apply, sub_add_cancel]

/-! ## Shifts -/

section
omit [Tools]
open EE.Spot WAction

theorem shift_add (a : K) (x y : KV 4) : shiftT a (x+y) = shiftT a x + y := by
  rw [shift_eq, shift_eq, add_right_comm]

variable {a : K}

theorem dif_shift {f g : KV 4 → K} (e : ∀ y, f y = g (shiftT a y))
    (x v : KV 4) : difZ f x v = difZ g (shiftT a x) v :=
  difZ_congr_line (.of_forall fun _ => by rw [e, shift_add])

theorem D_shift {f g : KV 4 → K} (e : ∀ y, f y = g (shiftT a y))
    (i : Fin 4) (x : KV 4) : Cal.D i f x = Cal.D i g (shiftT a x) :=
  dif_shift e x (Pi.single i 1)

theorem inward_shift (a : K) (x : KV 4) : inward (shiftT a x) = inward x := rfl

theorem rad_omega_shift (a : K) (x : KV 4) : rad omega (shiftT a x) = rad omega x := by
  rw [rad, rad, inward_shift]
  exact (dif_shift (a := a) (f := omega) (g := omega) (fun _ => rfl) _ _).symm

theorem contract_shift (a t : K) (x : KV 4) :
    contract t (shiftT a x) = shiftT a (contract t x) := by
  unfold contract setZ
  rw [shift_add]
  rfl

theorem chord_shift (a : K) (x : KV 4) : chord (shiftT a x) = chord x := by
  simp only [chord, soak, contract_shift, rad_omega_shift]

theorem dz_shift (a : K) (x : KV 4) : dz K omega x = dz K omega (shiftT a x) := by
  funext i
  unfold dz
  refine D_shift ?_ _ _
  exact fun _ => rfl

theorem ddz_shift (a : K) (x : KV 4) : ddz K omega x = ddz K omega (shiftT a x) := by
  unfold ddz
  ext i j
  simp only [Matrix.of_apply]
  exact D_shift (fun y => congrFun (dz_shift a y) j) _ _

theorem dm_shift (e : ∀ y, f y = g (shiftT a y)) (x : KV 4) :
    dm f x = dm g (shiftT a x) := by
  unfold dm
  ext i j k
  simp only [Matrix.of_apply]
  refine D_shift ?_ _ _
  intro y
  rw [e]

theorem ddm_shift (e : ∀ y, f y = g (shiftT a y)) (x : KV 4) :
    ddm f x = ddm g (shiftT a x) := by
  funext i j
  exact congrFun (dm_shift (f := fun y => dm f y j) (g := fun y => dm g y j)
    (fun y => congrFun (dm_shift e y) j) x) i

theorem wjet_shift (e : ∀ y, f y = g (shiftT a y)) (x : KV 4) :
    wjet omega f x = wjet omega g (shiftT a x) := by
  unfold wjet jet
  rw [dm_shift e, ddm_shift e, e, dz_shift a, ddz_shift a]
  rfl

theorem dv_shift (v : Arrow) (a : K) (x : KV 4) :
    dv (v ∘ shiftT a) x = dv v (shiftT a x) := by
  funext i j
  unfold dv
  refine D_shift ?_ _ _
  exact fun _ => rfl

namespace Sheet

variable (h : Sheet d) (ha : Slides d.booth.period a)
include h ha

theorem g_shift (x : KV 4) : d.g x = d.g (shiftT a x) := by
  rw [shift_eq]
  exact (h.ground.stored.tile (.vec4 ha .zero .zero .zero) x).symm

theorem readout_shift (x : KV 4) : readout d (shiftT a x) = readout d x := by
  rw [readout, readout, inward_shift, chord_shift, ← h.g_shift ha]

theorem vary_shift (f : Field4) (x : KV 4) :
    vary d (f ∘ shiftT a) x = vary d f (shiftT a x) := by
  have e : ∀ y, (f ∘ shiftT a) y = f (shiftT a y) := fun _ => rfl
  unfold vary dB dT data
  rw [wjet_shift (h.g_shift ha), wjet_shift e, h.g_shift ha]
  rfl

theorem test_shift (f : Field4) (x : KV 4) :
    test d (f ∘ shiftT a) x = test d f (shiftT a x) := by
  rw [test, test, h.vary_shift ha, h.readout_shift ha]

theorem gauge_shift (v : Arrow) (x : KV 4) :
    gauge d (v ∘ shiftT a) x = gauge d v (shiftT a x) := by
  unfold gauge swing tug tilt
  rw [dv_shift, dm_shift (h.g_shift ha), h.g_shift ha, inward_shift, chord_shift, dz_shift a]
  rfl

theorem drain_shift (f : Field4) (x : KV 4) :
    drain d (f ∘ shiftT a) x = drain d f (shiftT a x) := by
  have e : ∀ y, (f ∘ shiftT a) y = f (shiftT a y) := fun _ => rfl
  rw [drain, ← siphon_eq, ← siphon_eq]
  unfold first
  rw [dm_shift (h.g_shift ha), h.g_shift ha, dm_shift e, dz_shift a]
  rfl

end Sheet

theorem Lace.Near.shift {y : KV 4} (g : l.Near x y) (a : K) :
    l.Near (shiftT a x) (shiftT a y) where
  high := by rw [shift_eq, shift_eq, add_sub_add_right_eq_sub]; exact g.high
  zed := g.zed

theorem map_shift (m : MapsTo (shiftT a) s t) :
    (l.pad s).Map (l.pad t) (shiftT a) where
  lift := (LiftsOn.id.add (.const (line a))).congr (fun _ _ => (shift_eq ..).symm)
  path p :=
    ⟨⟨(p.plot.1.add (.const _)).congr (fun _ _ => (shift_eq ..).symm),
      fun _ ht => Lace.Near.shift (p.plot.2 ht) a⟩,
      fun _ ht => m (p.maps ht)⟩

theorem Sails.shift (hf : Sails d l t p f)
    (h : Sheet d) (ha : Slides d.booth.period a) (m : MapsTo (shiftT a) s t) :
    Sails d l s p (f ∘ shiftT a) where
  fr := hf.fr.comp (map_shift m)
  lev _ hx := hf.lev _ (m hx)
  eqn _ hx := (h.test_shift ha (coat 3 f) _).trans (hf.eqn (m hx))

end

/-! ## Periodicity

We need tiles only for shifts by the period in t (trueSpace).
-/

def Loops (d : Day) (s : Set (KV 4)) {B : Type} (f : KV 4 → B) :=
  ∀ ⦃a⦄, Slides d.booth.period a → EqOn (f ∘ shiftT a) f s

def Roads (d : Day) (s : Set (KV 4)) :=
  ∀ ⦃a⦄, Slides d.booth.period a → MapsTo (shiftT a) s s

section
omit [Tools]

namespace Loops

variable {B : Type} {u v : KV 4 → B}

theorem tiles (g : Loops d s u) : TilesOn d.booth.trueSpace s u := by
  intro a ha x hx
  rw [add_slide ha]
  exact g (ha 0) hx

theorem from_tiles (h : TilesOn d.booth.trueSpace s u) : Loops d s u := by
  intro a ha x hx
  rw [Function.comp_apply, shift_eq]
  exact h (.vec4 ha .zero .zero .zero) hx

theorem crop (g : Loops d s u) (sub : t ⊆ s) : Loops d t u :=
  fun _ ha => (g ha).mono sub

theorem plus [Add B] (g : Loops d s u) (k : Loops d s v) : Loops d s (u+v) :=
  fun _ ha _ hx => congrArg₂ (·+·) (g ha hx) (k ha hx)

theorem sub [Sub B] (g : Loops d s u) (k : Loops d s v) : Loops d s (u-v) :=
  fun _ ha _ hx => congrArg₂ (·-·) (g ha hx) (k ha hx)

theorem mask [SMul K B] (g : Loops d s u) {a : KV 4 → K} (k : Loops d s a) :
    Loops d s (fun x => a x • u x) :=
  fun _ ha _ hx => congrArg₂ (· • ·) (k ha hx) (g ha hx)

theorem coated [AddCommGroup B] [Module K B] (g : Loops d s u) (n : ℕ) :
    Loops d s (coat n u) :=
  g.mask (a := fun x => z x ^ n) (fun _ _ _ _ => rfl)

end Loops

end

theorem Loops.vary (loop : Loops d s f) (h : Reach d l s) (hf : Roll l s p f) :
    Loops d s (vary d f) := by
  intro a ha x hx
  exact (h.vary_shift ha f x).symm.trans (h.vary_eq hf (loop ha).symm hx).symm

theorem Loops.gauge (loop : Loops d s v) (h : Reach d l s) (hv : Fringe (l.pad s) p v) :
    Loops d s (gauge d v) := by
  intro a ha x hx
  exact (h.gauge_shift ha v x).symm.trans
    ((locally_gauge d).eq h.toBrim hv hx (loop ha).symm).symm

namespace Bay

variable (h : Bay d l s ℓ) (road : Roads d s)
include h road

theorem loops_fix (hn : 0 < n)
    (loop : Loops d s f) (hv : Fringe (l.pad s) p v)
    (lev : Levelled s (f - gauge d (coat n v))) : Loops d s v := by
  intro a ha
  refine h.grab_unique hn (hv.comp (map_shift (road ha))) hv ?_
  refine (grip ?_).trans (grip lev).symm
  intro x hx
  rw [Pi.sub_apply, ← loop ha hx]
  change Flat _ (_ - gauge d (coat n v ∘ shiftT a) _)
  rw [h.gauge_shift ha]
  exact lev _ (road ha hx)

theorem loops_sail (hf : Sails d l s p f)
    (base : ∀ a, Slides d.booth.period a → Trace s 0 (f ∘ shiftT a) f) :
    Loops d s f :=
  fun a ha => (hf.shift h.toSheet ha (road ha)).unique h h.zero hf (base a ha)

theorem loops_forced (hu : Forced d l s p f g) (loop : Loops d s f) :
    Loops d s g := by
  intro a ha
  refine h.test_unique h.zero (hu.fr.comp (map_shift (road ha))) hu.fr
    (fun _ hx => hu.lev _ (road ha hx)) hu.lev ?_ ?_
  · intro x hx
    have mx := road ha hx
    calc
      _ = test d (coat 3 g) (shiftT a x) := h.test_shift ha (coat 3 g) _
      _ = _ := by
        rw [hu.eqn mx, hu.eqn hx]
        dsimp only
        rw [← loop ha hx, h.readout_shift ha]
        rfl
  · intro x hx hz
    exact (hu.start _ (road ha hx) hz).trans (hu.start x hx hz).symm

end Bay

end

/-!
# Regaining regularity off the collar

After solving at the wall, the issue is potentially excessive
short-scale variation in z in the interior. While purely radial
high frequency is not characteristic here, there are gauge solutions!
We clear out variation in the radial components by gauge changes
(using finite steps, with no transport to long distances). Then
the equations allow regularization of the rest.

Smoothing tool: grid interpolation, sampling only at z-values
between us and the boundary. No commutation estimates needed.
-/

open scoped KArith TensorLinear

open ZoomCalc
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

variable {l : Lace} {s : Set (KV 4)} {x : KV 4} {ℓ p q : ℝ}

def slot (ℓ : ℝ) : Set (KV 4) := {x | High ℓ (z x)}

/-- Zero near the wall. -/
def Hush {B : Type} [Zero B] (s : Set (KV 4)) (ℓ : ℝ) (f : KV 4 → B) :=
  EqOn f 0 (s ∩ slot ℓ)

theorem Hush.here {B : Type} [Zero B] {f : KV 4 → B} (g : Hush s ℓ f)
    (hx : x ∈ s) (hz : High ℓ (z x)) : f x = 0 :=
  g ⟨hx, hz⟩

theorem Brim.slot (h : Brim l s) (le : ℓ ≤ l.c) : Brim l (s ∩ slot ℓ) where
  fit := h.fit
  cl _ _ hx n := ⟨h.cl hx.1 n, n.share h.fit.u0 le hx.2⟩
  exact _ hx := h.exact hx.1

variable [Tools]

theorem Zone.slot (h : Zone l s) (le : ℓ ≤ l.c) : Zone l (s ∩ slot ℓ) where
  toBrim := h.toBrim.slot le
  contract _ _ hx hb := ⟨h.contract hx.1 hb, show High _ _ from by
    rw [h.z_contract hx.1 hb]
    exact ((price_t hb).mul_high hx.2).mono (zero_add _).ge⟩

namespace Hush

section
omit [Tools]

variable {B : Type} [AddCommGroup B] {f g : KV 4 → B}

theorem zero : Hush s ℓ (B := B) 0 := fun _ _ => rfl

theorem add (a : Hush s ℓ f) (b : Hush s ℓ g) : Hush s ℓ (f+g) :=
  fun _ hx => by rw [Pi.add_apply, a hx, b hx, Pi.zero_apply, add_zero]

theorem sub (a : Hush s ℓ f) (b : Hush s ℓ g) : Hush s ℓ (f-g) :=
  fun _ hx => by rw [Pi.sub_apply, a hx, b hx, Pi.zero_apply, sub_self]

end

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f : KV 4 → B} (a : Hush s ℓ f)
include a

omit [Prices B] [Cart B] in
theorem through {C : Type} [AddCommGroup C] [Module K C]
    {T : (KV 4 → B) → KV 4 → C} (L : ∀ x, Local T x)
    (h : Brim l s) (le : ℓ ≤ l.c) : Hush s ℓ (T f) :=
  fun x hx => ((L x).congr (f := 0) (g := f) (.const 0) ((h.slot le).evs hx |>.mono (fun _ hy => (a hy).symm))
    ).symm.trans (L x).zero

theorem rad (h : Brim l s) (le : ℓ ≤ l.c) : Hush s ℓ (rad f) :=
  a.through (fun _ => locally_rad) h le

theorem primitive (h : Zone l s) (le : ℓ ≤ l.c) : Hush s ℓ (prim f) := by
  intro x hx
  rw [prim, soak_congr (h.slot le) a 1 hx, soak]
  simp only [Pi.zero_apply, smul_zero, integralZ_zero]

variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem unwrap (h : Zone l s) (le : ℓ ≤ l.c) (hf : Fringe (l.pad s) p f) (n : ℕ) :
    ∃ v, Fringe (l.pad s) (p - n*ℓ) v ∧ EqOn (coat n v) f s ∧ Hush s ℓ v := by
  have r : Rain s n (p - n*ℓ) f := by
    intro x hx b hb
    by_cases hz : High ℓ (z x)
    · rw [a.here hx hz]
      exact .zero
    · exact (hf.price hx).mono (by
        rlinear [mul_le_mul_of_nonneg_left (hb.price.le hz) (Nat.cast_nonneg n)])
  obtain ⟨e, hv⟩ := coat_peel h hf r
  refine ⟨_, hv, e, ?_⟩
  refine div_coat n (h.slot le) (hf.restrict (Lace.pad_set inter_subset_left))
    (.zero (p := 0)) ?_
  rwa [coat_nil]

end Hush

/-! ## Depth mean value estimate -/

section

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem mean_price {a b : K} {f f' : K → B} (le : a ≤ b)
    (hf : LiftsOn f (Icc a b)) (dif : ∀ t ∈ Ioo a b, HasDifZ f t 1 (f' t))
    (hp : ∀ t ∈ Ioo a b, Price p ((b-a) • f' t)) :
    Price p (f b - f a) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [sub_self]; exact .zero
  have g t (ht : t ∈ Ioo a b) :
      HasDifZ (fun u => Cart.coord (f u)) t 1 (Cart.coord (f' t)) := by
    intro q
    obtain ⟨r, h⟩ := dif t ht q
    refine ⟨r, fun c hc nz => ?_⟩
    rw [← map_sub, ← map_smul, ← map_sub]
    exact Cart.price_coord.mpr (h c hc nz)
  refine Cart.price_iff.mpr fun i => ?_
  obtain ⟨t, ht, e⟩ := mean_valueZ lt (hf.coord.apply i) (fun t ht => (g t ht).apply i)
  have k := Cart.price_iff.mp (hp t ht) i
  rw [map_smul] at k
  rw [map_sub, Pi.sub_apply, e]
  rw [mul_comm]
  exact k

theorem Zone.price_gap {f : KV 4 → B} (h : Zone l s)
    (hf : Fringe (l.pad s) p f) (hr : Fringe (l.pad s) q (rad f))
    (hx : x ∈ s) {a : K} (ha : a ∈ Icc 0 1)
    (gap : Price ℓ (z x - a*z x)) :
    Price (q+ℓ) (f x - f (SlabFG.contract a x)) := by
  have m := Icc_subset_Icc ha.1 (le_refl 1)
  have n := Ioo_subset_Icc_self.trans m
  rw [show f x = f (SlabFG.contract 1 x) by rw [contract_one]]
  refine mean_price ha.2 ((lift_contract h hf hx).mono (by rwa [unitZ_set_k]))
    (fun _ ht => t_contract_comp h.toBrim hx (n ht)
      (hf.holAt h.cozy (h.contract hx (n ht)))) ?_
  intro t ht
  rw [smul_smul, sub_mul, one_mul, add_comm]
  exact gap.smul (hr.price (h.contract hx (n ht)))

end

/-! ## Two meshes -/

abbrev Lace.polish (l : Lace) : Lace := ⟨l.r, l.u, l.u⟩

structure Loft (l : Lace) (s : Set (KV 4)) (ℓ : ℝ) : Prop extends Zone l.polish s where
  rl : l.r ≤ ℓ
  gap : ℓ < l.u
  uc : l.u ≤ l.c
  half : s ⊆ plus ℓ

namespace Loft

variable (h : Loft l s ℓ)
include h

section
omit [Tools]

theorem lc : ℓ ≤ l.c := h.gap.le.trans h.uc

theorem l0 : 0 ≤ ℓ := h.fit.r0.trans h.rl

theorem relax {y : KV 4} (n : l.Near x y) : l.polish.Near x y :=
  n.mono le_rfl le_rfl h.uc

theorem rough : Zone l s where
  fit := ⟨h.fit.r0, h.fit.u0, h.rl.trans h.lc, h.uc⟩
  cl _ _ hx n := h.cl hx (h.relax n)
  exact := h.exact
  contract := h.toZone.contract

theorem pads : l.pad s ≤ l.polish.pad s :=
  fun _ p => ⟨⟨p.plot.1, fun _ ht => h.relax (p.plot.2 ht)⟩, p.maps⟩

theorem fee : l.fee = l.u := max_eq_right h.fit.rc

end

end Loft

/-! ## Grid -/

namespace Grid

section
omit [Tools]

variable {j i : K}

def unit (l : Lace) (x : KV 4) := z x / mon l.u

def index (l : Lace) (x : KV 4) := (exists_nearest (unit l x)).choose

theorem nearest (l : Lace) (x : KV 4) : Nearest (unit l x) (index l x) :=
  (exists_nearest _).choose_spec

def cell (l : Lace) (j : K) : Set (KV 4) :=
  {x | ∃ a, High 0 a ∧ |unit l x-j| ≤ 1/2 + a}

theorem mem_cell (nx : Nearest (unit l x) j) : x ∈ cell l j :=
  ⟨0, .zero, by rw [add_zero]; exact nx.abs⟩

theorem width (m : x ∈ cell l j) : |unit l x-j| ≤ 3/4 := by
  obtain ⟨a, ha, le⟩ := m
  have k := ((Price.ofNat 4).mul_high ha).abs_lt_mon
  rw [add_zero, mon_zero] at k
  change |4*a| < 1 at k
  exact le.trans (by karith [(abs_lt.mp k).2])

def site (l : Lace) (j c : K) := max ((j-c)*mon l.u) 0

def gate (l : Lace) (j : K) (x : KV 4) :=
  K.smoothTransition (4 * (unit l x-j))

theorem gate_next (hi : IntK i) (hj : IntK j) (lt : i < j)
    (mi : x ∈ cell l i) (mj : x ∈ cell l j) :
    gate l i x = 1 ∧ gate l j x = 0 ∧ site l i 1 = site l j 2 := by
  have a := hi.add_one_le hj lt
  have b := (abs_le.mp (width mi)).2
  have c := (abs_le.mp (width mj)).1
  have e : i + 1 = j := by
    by_contra ne
    karith [(hi.add .one).add_one_le hj (lt_of_le_of_ne a ne), b, c]
  exact ⟨K.smoothTransition.one_of_one_le (by karith [a, c]),
    K.smoothTransition.zero_of_nonpos (by karith [a, b]),
    by rw [site, site, show j - 2 = i - 1 by karith [e]]⟩

variable {c : K}

theorem site_mix (hc : c ∈ Icc 1 2) (m : x ∈ cell l j) :
    ∃ t ∈ Icc (0 : K) 1, site l j c = t * z x ∧
      (0 < z x → Price l.u (z x - t * z x)) := by
  have e : unit l x * mon l.u = z x := div_mul_cancel₀ _ (mon_pos _).ne'
  obtain ⟨a, b⟩ := abs_le.mp (width m)
  have pos := mon_pos l.u
  have lo : (j-c)*mon l.u ≤ z x := by karith [e, a * pos, hc.1 * pos, pos]
  have hi : z x ≤ (j-c)*mon l.u + 3*mon l.u := by karith [e, b * pos, hc.2 * pos, pos]
  by_cases hz : 0 < z x
  · have lz : site l j c ≤ z x := max_le lo hz.le
    have e' := div_mul_cancel₀ (site l j c) hz.ne'
    refine ⟨site l j c / z x, ⟨div_nonneg (le_max_right _ _) hz.le, (div_le_one hz).mpr lz⟩, e'.symm, fun _ => ?_⟩
    rw [e']
    have h : _ ≤ site l j c := le_max_left _ _
    exact ((Price.ofNat 3).mul (ExactPrice.mon l.u).price |>.mono (zero_add _).ge).of_le
      (sub_nonneg.mpr lz) (show z x - site l j c ≤ 3 * mon l.u by karith [hi, h])
  · exact ⟨0, left_mem_Icc.mpr zero_le_one,
      by rw [site, max_eq_right (lo.trans (not_lt.mp hz)), zero_mul], fun a => (hz a).elim⟩

variable {B : Type} [AddCommGroup B] [Module K B]

def sample (l : Lace) (f : KV 4 → B) (j c : K) (x : KV 4) :=
  f (setZ (site l j c) x)

def blend (l : Lace) (f : KV 4 → B) (j : K) (x : KV 4) :=
  sample l f j 2 x + gate l j x • (sample l f j 1 x - sample l f j 2 x)

def smooth (l : Lace) (f : KV 4 → B) (x : KV 4) :=
  blend l f (index l x) x

variable {f : KV 4 → B}

theorem blend_next (hi : IntK i) (hj : IntK j) (lt : i < j)
    (mi : x ∈ cell l i) (mj : x ∈ cell l j) :
    blend l f i x = blend l f j x := by
  obtain ⟨a, b, e⟩ := gate_next hi hj lt mi mj
  rw [blend, blend, a, b, one_smul, zero_smul, add_zero, add_sub_cancel,
    sample, sample, e]

theorem blend_eq (hj : IntK j) (m : x ∈ cell l j) :
    blend l f j x = smooth l f x := by
  have n := nearest l x
  rcases lt_trichotomy j (index l x) with a | rfl | a
  · exact blend_next hj n.int a m (mem_cell n)
  · rfl
  · exact (blend_next n.int hj a (mem_cell n) m).symm

end
end Grid

namespace Loft

open Grid

variable (h : Loft l s ℓ) {j c : K}
include h

theorem cell_brim (j : K) : Brim l.polish (s ∩ cell l j) where
  fit := h.fit
  exact _ hx := h.exact hx.1
  cl x y hx n := by
    refine ⟨h.cl hx.1 n, ?_⟩
    have hz : High l.u (z y - z x) :=
      n.zed le_rfl ((h.fr_z.price hx.1).mono (sub_self _).le)
    have hu : High 0 (unit l y - unit l x) := by
      rw [unit, unit, ← sub_div]
      exact (hz.div (ExactPrice.mon _).low).mono (sub_self _).ge
    obtain ⟨a, ha, b⟩ := hx.2
    exact ⟨_, ha.add hu.abs, by karith [b, abs_sub_le (unit l y) (unit l x) j]⟩

theorem fr_unit : Fringe (l.polish.pad s) (0 - l.u) (unit l) :=
  h.fr_z.div (.const (ExactPrice.mon _).price) (fun _ _ => (ExactPrice.mon _).low)

theorem fr_gate (j : K) :
    Fringe (l.polish.pad (s ∩ cell l j)) 0 (gate l j) := by
  obtain ⟨p, hp⟩ := exists_price j
  have b := (h.fr_unit.restrict (Lace.pad_set (inter_subset_left (t := cell l j)))).zdif
    (.const hp)
  refine ((Fringe.const (.ofNat 4)).mul (b.reprice (q := 0) ?_)).zleft.smoothTransition
  exact fun _ hx => Price.one.of_abs_le ((width hx.2).trans (by rw [abs_one]; karith))

theorem moved (hc : c ∈ Icc 1 2) (hx : x ∈ s ∩ cell l j) :
    setZ (site l j c) x ∈ s ∧ z (setZ (site l j c) x) = site l j c := by
  obtain ⟨t, ht, e, _⟩ := site_mix hc hx.2
  rw [e]
  exact ⟨h.toZone.contract hx.1 ht, h.z_contract hx.1 ht⟩

theorem lift_site {A R : Type} [Reps A R] {U : Set A}
    {x : A → KV 4} {j : A → K} (lx : LiftsOn x U) (lj : LiftsOn j U)
    (m : MapsTo x U s) (c : K) :
    LiftsOn (fun a => setZ (site l (j a) c) (x a)) U := by
  have t : LiftsOn (fun a => site l (j a) c) U :=
    ((lj.sub (.const _)).mul (.const _)).max (.const _)
  exact lx.add (((lifts_z lx).sub t).smul
    ((SpoolTheory.fringe_dr.restrict h.ring).lift.comp lx m))

theorem map_site (hc : c ∈ Icc 1 2) (j : K) :
    (l.polish.pad (s ∩ cell l j)).Map (l.pad s) (setZ (site l j c)) := by
  refine ⟨h.lift_site .id (.const _) (fun _ hx => hx.1) _, fun p =>
    ⟨⟨?_, ?_⟩, fun _ ht => (h.moved hc (p.maps ht)).1⟩⟩
  · exact p.plot.1.add ((((h.cell_brim j).fr_z.arc p).sub (.const _)).smul
      ((SpoolTheory.fringe_dr.restrict (h.cell_brim j).ring).arc p))
  · intro t ht
    obtain ⟨a, e⟩ := h.moved hc p.zero
    exact Lace.Near.same_z
      (high_setZ h.fit.r0 (h.exact p.zero.1) (p.plot.2 ht).high (e ▸ h.fr_z.price a)
        (by rw [sub_self]; exact .zero))
      ((h.moved hc (p.maps ht)).2.trans e.symm)

omit h [Tools] in
private theorem c1 : (1 : K) ∈ Icc 1 2 := left_mem_Icc.mpr (by karith)
omit h [Tools] in
private theorem c2 : (2 : K) ∈ Icc 1 2 := right_mem_Icc.mpr (by karith)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
variable {f : KV 4 → B} (hf : Fringe (l.pad s) p f)
include hf

theorem lift_smooth : LiftsOn (smooth l f) s := by
  apply liftsOn_of_nearest h.fr_unit.lift
  let u := {x : KV 4 × K | x.1 ∈ s ∧ Nearest (unit l x.1) x.2}
  have a (c) (hc : c ∈ Icc (1:K) 2) :
      LiftsOn (fun x => sample l f x.2 c x.1) u :=
    hf.lift.comp (h.lift_site LiftsOn.id.fst LiftsOn.id.snd (fun _ hx => hx.1) c)
      (fun _ hx => (h.moved hc ⟨hx.1, mem_cell hx.2⟩).1)
  have b : LiftsOn (fun x => gate l x.2 x.1) u :=
    ((LiftsOn.const _).mul ((h.fr_unit.lift.comp LiftsOn.id.fst
      (fun _ hx => hx.1)).sub LiftsOn.id.snd)).smoothTransition
  have k : LiftsOn (fun x => blend l f x.2 x.1) u :=
    (a _ c2).add (b.smul ((a _ c1).sub (a _ c2)))
  exact k.congr (fun _ hx => blend_eq hx.2.int (mem_cell hx.2))

omit [AddCommGroup B] [Module K B] [Cart B] [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
theorem fr_sample (hc : c ∈ Icc 1 2) (j : K) :
    Fringe (l.polish.pad (s ∩ cell l j)) p (sample l f j c) :=
  hf.comp (h.map_site hc j)

theorem fr_smooth : Fringe (l.polish.pad s) p (smooth l f) := by
  have cell' (j) (hj : IntK j) :
      Fringe (l.polish.pad (s ∩ cell l j)) p (smooth l f) :=
    ((h.fr_sample hf c2 j).add ((h.fr_gate j).smul
      ((h.fr_sample hf c1 j).sub (h.fr_sample hf c2 j))).zleft).congr
      (fun _ hx => blend_eq hj hx.2)
  exact .mesh (h.lift_smooth hf)
    (fun x hx => (cell' _ (nearest l x).int).price ⟨hx, mem_cell (nearest l x)⟩)
    (fun x hx => (cell' _ (nearest l x).int).hol (h.cell_brim _).cozy
      ⟨hx, mem_cell (nearest l x)⟩)

variable (a : Hush s ℓ f)
include a

omit hf [Prices B] [Arcs B] [Cart B] [Reps B R] [AddCommGroup R] [Module ℝ R]
  [RepsCart B R] in
theorem hush_smooth : Hush s ℓ (smooth l f) := by
  intro x hx
  have e (c) (hc : c ∈ Icc (1:K) 2) : sample l f (index l x) c x = 0 := by
    obtain ⟨t, ht, g, _⟩ := site_mix hc (mem_cell (nearest l x))
    rw [sample, g]
    exact a ((h.toZone.slot h.gap.le).contract hx ht)
  rw [smooth, blend, e _ c2, e _ c1, sub_self, smul_zero, add_zero, Pi.zero_apply]

variable (hr : Fringe (l.pad s) q (rad f))
include hr

theorem gap_sample (hc : c ∈ Icc 1 2) (hx : x ∈ s ∩ cell l j) :
    Price (q+l.u) (f x - sample l f j c x) := by
  obtain ⟨t, ht, e, g⟩ := site_mix hc hx.2
  rw [sample, e]
  rcases h.half hx.1 with pos | hush
  · exact h.rough.price_gap hf hr hx.1 ht (g pos)
  · rw [a.here hx.1 hush, show f (setZ _ _) = 0 from
      a ((h.toZone.slot h.gap.le).contract ⟨hx.1, hush⟩ ht), sub_self]
    exact .zero

theorem gap_smooth : Fringe (l.pad s) (q+l.u) (f - smooth l f) := by
  refine (hf.zdif ((h.fr_smooth hf).restrict h.pads)).reprice fun x hx => ?_
  let m := mem_cell (nearest l x)
  have a₂ := h.gap_sample hf a hr c2 ⟨hx, m⟩
  have b := a₂.sub (h.gap_sample hf a hr c1 ⟨hx, m⟩)
  rw [sub_sub_sub_cancel_left] at b
  rw [Pi.sub_apply, smooth, blend, ← sub_sub]
  exact a₂.sub ((((h.fr_gate _).price ⟨hx, m⟩).smul b).mono (zero_add _).ge)

theorem rad_smooth : Fringe (l.polish.pad s) q (rad (smooth l f)) := by
  have sm := h.fr_smooth hf
  refine (fr_rad h.toBrim sm).reprice fun x hx => ?_
  let j := index l x
  have m : x ∈ s ∩ cell l j := ⟨hx, mem_cell (nearest l x)⟩
  have left := h.fr_sample hf c2 j
  have sm' := sm.restrict (Lace.pad_set (inter_subset_left (t := cell l j)))
  have k := fr_rad (h.cell_brim j) ((sm'.zdif left).reprice
    (q := q+l.u) fun y hy => by
      have d := (h.gap_sample hf a hr c2 hy).sub ((h.gap_smooth hf a hr).price hy.1)
      rwa [Pi.sub_apply, sub_sub_sub_cancel_left] at d)
  have t := k.price m
  rw [(h.cell_brim j).rad_sub sm' left m, Pi.sub_apply,
    show rad (sample l f j 2) x = 0 from rad_set (h.exact hx) _ f, sub_zero] at t
  exact t.mono (add_sub_cancel_right ..).ge

theorem rad_gap : Fringe (l.pad s) q (rad (f - smooth l f)) :=
  (hr.zminus ((h.rad_smooth hf a hr).restrict h.pads)).congr
    (h.rough.rad_sub hf ((h.fr_smooth hf).restrict h.pads)).symm

omit hr

/-- Regularize almost to the price predicted by the derivative,
allowing for a already regular term therein. -/
theorem improve {g : KV 4 → B} {t : ℝ} (hg : Fringe (l.polish.pad s) q g)
    (b : Hush s ℓ g) (le : p ≤ t+l.u) (ok : Fringe (l.pad s) t (rad f - g)) :
    ∃ v, Fringe (l.polish.pad s) p v ∧ Hush s ℓ v ∧
      Fringe (l.pad s) (t+l.u) (f-v) ∧ Fringe (l.pad s) t (rad (f-v)) := by
  have u := fr_prim h.toZone hg
  have uf := u.restrict h.pads
  have au := b.primitive h.toZone h.gap.le
  have e := hf.zdif uf
  have er : Fringe (l.pad s) t (rad (f-prim g)) :=
    ok.congr fun x hx => by rw [h.rough.rad_sub hf uf hx, Pi.sub_apply,
      Pi.sub_apply, rad_prim h.toZone hg hx]
  have gap := h.gap_smooth e (a.sub au) er
  have rg := h.rad_gap e (a.sub au) er
  rw [sub_sub] at gap rg
  refine ⟨_, ?_, au.add (h.hush_smooth (a.sub au)), gap, rg⟩
  have v := h.fr_smooth e
  refine ((u.mono (min_le_right ..)).zplus v).reprice fun x hx => ?_
  have k := (hf.price hx).sub ((gap.price hx).mono le)
  rwa [Pi.sub_apply, sub_sub_cancel] at k

end Loft

/-! ## Gauge improvement -/

structure SailLoft (d : Day) (l : Lace) (s : Set (KV 4)) (ℓ : ℝ) : Prop
    extends Loft l s ℓ, Reach d l.polish s

def buttons (d : Day) (f : Field4) : Arrow := fun x => button d x (f x)

def loopback (d : Day) (v : Arrow) : Field4 :=
  fun x => EE.sym (inward x) (d.g x *ᵥ v x)

variable {d : Day} {v : Arrow} {f g : Field4}

omit [Tools] in
theorem Hush.buttons (a : Hush s ℓ f) (d : Day) : Hush s ℓ (buttons d f) :=
  fun _ hx => by rw [SlabFG.buttons, a hx, Pi.zero_apply, (button_linear ..).map_zero, Pi.zero_apply]

omit [Tools] in
theorem Hush.loopback (a : Hush s ℓ v) (d : Day) : Hush s ℓ (loopback d v) :=
  fun _ hx => by
    rw [SlabFG.loopback, a hx, Pi.zero_apply, Matrix.mulVec_zero, Pi.zero_apply]
    tensor_linear unfolding [EE.sym]

theorem Reach.loopback (h : Reach d l s) (hv : Fringe (l.pad s) p v) :
    Roll l s p (loopback d v) :=
  ⟨fr_sym h.fr_inward (((h.fr_g.restrict h.pad).mulVec hv).zleft), fun _ _ => by
    unfold SlabFG.loopback Matrix.IsSymm
    tensor_linear unfolding [EE.sym]⟩

theorem Reach.button_loop (h : Reach d l s) (hx : x ∈ s) (v : Arrow) :
    button d x (SlabFG.loopback d v x) = v x := by
  rw [button, SlabFG.loopback, chin_sym (inward_dot (h.exact hx)), Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (h.metric (h.sub hx)).isUnit_det, Matrix.one_mulVec]

omit [Tools] in
theorem price_strip {B : Type} [Prices B] [MulAction K B] [PriceSMul K B]
    {u : K} {v : B} (h : Low p u) (k : Price q (u • v)) : Price (q-p) v := by
  rw [← inv_smul_smul₀ h.ne_zero v]
  exact (h.inv.smul k).mono (by rlinear [])

namespace SailLoft

variable (h : SailLoft d l s ℓ)
include h

omit [Tools] in
theorem reach : Reach d l s where
  toSheet := h.toSheet
  toBrim := h.rough.toBrim
  sub := h.sub
  rate := h.rate

theorem grab_rad (hv : Fringe (l.pad s) (p-ℓ) v) (hc : Fringe (l.pad s) p (coat 1 v)) :
    Fringe (l.pad s) (p-ℓ) (rad (coat 1 v)-grab d v) := by
  have b := ((fr_bar h.reach.fr_inward).mulVec hv).zleft
  refine ((fr_rad h.reach.toBrim hc).zdif (h.reach.fr_grab hv)).reprice fun x hx => ?_
  obtain ⟨a, hz, lev⟩ : ∃ a, Price a (z x) ∧ Level l x (p-a) v := by
    by_cases hz : Price ℓ (z x)
    · exact ⟨ℓ, hz, fun _ n _ => hv.price (h.reach.cl hx n)⟩
    obtain ⟨a, ha⟩ := exists_exact (Low.of_not hz).ne_zero
    refine ⟨a, ha.price, fun y n e => price_strip ha.low ?_⟩
    have k := hc.price (h.reach.cl hx n)
    rwa [coat, pow_one, e] at k
  have k := (h.reach.sharp_grab hx hv hz lev).mono (show p-ℓ ≤ _ by rlinear [h.rl])
  rw [Pi.sub_apply, rad_coat (h.exact hx) (hv.holAt h.reach.cozy hx) 0, coat_zero,
    step, Nat.cast_zero, zero_add, one_smul]
  refine price_recover k.sub_symm ?_
  rw [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]
  exact (hv.price hx).sub (b.price hx)

/-- Improve the transverse components, up to gauge. No control of the
rest of the variation needed here. -/
theorem gauge_step (hf : Fringe (l.pad s) p (buttons d f)) (a : Hush s ℓ f) :
    ∃ u v, Roll l.polish s p u ∧ Hush s ℓ u ∧ Fringe (l.pad s) (p+l.u-ℓ) v ∧ Hush s ℓ v ∧
      Fringe (l.pad s) (p+l.u-ℓ) (buttons d (f-u-gauge d v)) := by
  have pr := fr_prim h.rough hf
  have hu := (a.buttons d).primitive h.rough h.lc
  have e := rad_prim h.rough hf
  have t := hf.congr e.symm
  have s' := h.fr_smooth pr
  have b := h.hush_smooth hu
  have g := h.gap_smooth pr hu t
  obtain ⟨v, hv, c, hush⟩ := (hu.sub b).unwrap h.rough h.lc g 1
  rw [Nat.cast_one, one_mul] at hv
  refine ⟨_, _, h.toReach.loopback (h.rad_smooth pr hu t),
    (b.rad h.toBrim h.gap.le).loopback _, hv, hush,
    (h.grab_rad hv (g.congr c.symm)).congr ?_⟩
  intro x hx
  rw [buttons, Pi.sub_apply, h.reach.rad_congr c hx,
    h.reach.rad_sub pr (s'.restrict h.pads) hx, Pi.sub_apply, e hx, Pi.sub_apply,
    Pi.sub_apply, (button_linear ..).map_sub, (button_linear ..).map_sub, h.button_loop hx]
  rfl

/-! ## Tangential improvement -/

theorem tang_step (hf : Fringe (l.pad s) p f) (lev : Levelled s f)
    (a : Hush s ℓ f) (hr : Fringe (l.pad s) (p-ℓ) (rad f))
    (hg : Fringe (l.polish.pad s) q g) (b : Hush s ℓ g)
    (ok : Fringe (l.pad s) p (g + vary d f)) :
    ∃ u, Fringe (l.polish.pad s) p u ∧ Levelled s u ∧ Hush s ℓ u ∧
      Fringe (l.pad s) (p+l.u-ℓ) (f-u) ∧
      Fringe (l.pad s) (p+l.u-ℓ-ℓ) (rad (f-u)) := by
  have hs : Hush s ℓ (fun x => -readout d x (g x)) :=
    fun _ hx => by
      dsimp only
      rw [b hx, Pi.zero_apply, (readout_linear ..).map_zero, neg_zero]
  obtain ⟨w, hw, e, aw⟩ := hs.unwrap h.toZone h.gap.le (h.fr_readout hg).neg 2
  have ar := a.rad h.reach.toBrim h.lc
  have bound : Fringe (l.pad s) (p-2*ℓ) (rad (rad f) - w) := by
    refine ((fr_rad h.reach.toBrim hr).zdif (hw.restrict h.pads)).reprice fun x hx => ?_
    by_cases hz : High ℓ (z x)
    · rw [((ar.rad h.reach.toBrim h.lc).sub aw).here hx hz]
      exact .zero
    obtain ⟨c, hc⟩ := exists_exact (Low.ne_zero hz)
    have le := hc.price.le hz
    refine (price_strip (q := p-2*ℓ+2*c) (hc.low.pow 2) ?_).mono
      (by push_cast; rlinear [])
    have k := (h.reach.sharp_test hx hf lev hc.price
      (fun _ n _ => hf.price (h.reach.cl hx n))
      (fun _ n _ => hr.price (h.reach.cl hx n))
      (by rlinear [h.rl]) (by rlinear [le])).mono
      (show p-2*ℓ+2*c ≤ _ by rlinear [h.rl])
    have j := h.price_readout (h.sub hx) (ok.price hx)
    rw [Pi.add_apply, (readout_linear ..).map_add, ← test] at j
    have d₁ := (j.mono (by rlinear [le])).sub k
    rw [sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right] at d₁
    have d₂ := d₁.add (((Price.ofNat 2 : Price 0 (2:K)).smul (hc.price.smul (hr.price hx))).mono
      (by rlinear [le]))
    rw [ind, eul, add_assoc, sub_add_cancel] at d₂
    rw [Pi.sub_apply, smul_sub, ← coat, ← coat, e hx]
    dsimp only
    rw [sub_neg_eq_add, add_comm _ (readout d x (g x))]
    exact d₂
  obtain ⟨v, hv, av, ev, _⟩ := h.improve hr ar hw aw (by rlinear [h.gap]) bound
  obtain ⟨u, hu, au, du, ru⟩ := h.improve hf a hv av (by rlinear [h.gap]) ev
  have E : EqOn (plane (f-u)) (f-plane u) s := by
    intro x hx
    rw [plane_sub, Pi.sub_apply, lev.planed hx, Pi.sub_apply]
  refine ⟨_, h.fr_plane hu, h.lev_plane _, ?_,
    ((h.reach.fr_plane du).congr E).mono (by rlinear [h.gap]),
    ((h.reach.fr_plane ru).congr
      ((h.reach.rad_plane du).symm.trans (h.reach.rad_congr E))).mono (by rlinear [])⟩
  intro x hx
  rw [plane, au hx, Pi.zero_apply, (plaque_linear _).map_zero]

/-! ## Regaining regularity -/

variable {k u : Field4} {r t : ℝ}

theorem transfer (hk : Roll l.polish s p k) (hf : Roll l s q f)
    (hu : Roll l.polish s r u)
    (ok : Fringe (l.pad s) t (g + vary d k + vary d f)) :
    Fringe (l.pad s) t (g + vary d (k+u) + vary d (f-u)) := by
  refine ok.congr fun x hx => ?_
  simp only [Pi.add_apply, h.vary_add hk hu hx,
    h.reach.vary_sub hf (hu.restrict h.pads) hx, Pi.sub_apply]
  abel

theorem costly (hf : Roll l s p f) (hu : Roll l s q u)
    (vu : Fringe (l.pad s) t (vary d u))
    (ok : Fringe (l.pad s) t (g + vary d f)) :
    Fringe (l.pad s) t (g + vary d (f-u)) := by
  refine (ok.zminus vu).congr fun x hx => ?_
  rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, h.reach.vary_sub hf hu hx, Pi.sub_apply,
    add_sub_assoc]

theorem rough_rad (hf : Fringe (l.pad s) p f) (a : Hush s ℓ f) :
    Fringe (l.pad s) (p-l.u-ℓ) (rad f) := by
  refine (fr_rad h.reach.toBrim hf).reprice fun x hx => ?_
  by_cases hz : High ℓ (z x)
  · rw [(a.rad h.reach.toBrim h.lc).here hx hz]
    exact .zero
  rw [← h.fee]
  exact price_strip hz ((fr_eul h.reach.toBrim hf).price hx)

theorem transverse (hf : Roll l s p f) (a : Hush s ℓ f)
    (ok : Fringe (l.pad s) q (g + vary d f))
    (lo : p ≤ q) (hi : q ≤ p + d.k - 2*l.u) :
    ∃ f k, Roll l s (p-ℓ) f ∧ Hush s ℓ f ∧ Levelled s f ∧
      Roll l.polish s p k ∧ Hush s ℓ k ∧
      Fringe (l.pad s) (q - 2*l.u) (g + vary d k + vary d f) := by
  let P (r) := ∃ f k, Roll l s (p-ℓ) f ∧ Hush s ℓ f ∧
    Fringe (l.pad s) r (buttons d f) ∧
    Roll l.polish s p k ∧ Hush s ℓ k ∧
    Fringe (l.pad s) q (g + vary d k + vary d f)
  have endgame : P q := by
    refine ladder P (sub_pos.mpr h.gap) ?_ lo ?_
    · have z : vary d 0 = 0 := funext fun _ => (locally_vary d).zero
      exact ⟨_, 0, hf.mono (by rlinear [h.l0]), a, h.reach.fr_button hf.fr,
        .zero, .zero, by rwa [z, add_zero]⟩
    rintro r rr ⟨f, k, hf, a, hb, hk, b, ok⟩ t _ lt
    obtain ⟨u, v, hu, au, hv, av, e⟩ := h.gauge_step hb a
    have j := hf.dif (hu.restrict h.pads)
    have w := h.reach.roll_gauge hv
    have good := (h.reach.price_gauge hv).mono
      (show q ≤ _ by rlinear [hi, h.gap, h.fee, rr.1])
    exact ⟨_, _, (j.dif w).mono (by rlinear [rr.1, h.l0, h.fee]),
      (a.sub au).sub (av.through (fun _ => locally_gauge d) h.reach.toBrim h.lc),
      e.mono (by rlinear [lt]), hk.add (hu.mono rr.1), b.add au,
      h.costly j w good (h.transfer hk hf hu ok)⟩
  obtain ⟨f, k, hf, a, hb, hk, b, ok⟩ := endgame
  have w := h.reach.loopback hb
  have g' := hf.dif w
  refine ⟨_, _, g'.mono (by rlinear [lo, h.l0]), a.sub ((a.buttons d).loopback d),
    ?_, hk, b, h.costly hf w ((w.vary h.reach).fr.mono (by rlinear [h.fee]))
      (ok.mono (by rlinear [h.fit.u0]))⟩
  intro x hx
  refine h.flat_button (h.sub hx) (g'.sym hx) ?_
  rw [Pi.sub_apply, (button_linear ..).map_sub, h.button_loop hx, buttons, sub_self]

/-- Regain regularity. -/
theorem regain (hf : Roll l s p f) (a : Hush s ℓ f)
    (hg : Fringe (l.polish.pad s) r g) (b : Hush s ℓ g)
    (ok : Fringe (l.pad s) q (g + vary d f))
    (lo : p + 2*l.u ≤ q) (hi : q ≤ p + d.k - 2*l.u) :
    ∃ k, Roll l.polish s (p-ℓ-l.u) k ∧ Hush s ℓ k ∧
      Fringe (l.polish.pad s) (q - 4*l.u) (g + vary d k) := by
  have u0 : 0 ≤ l.u := h.fit.u0
  let P (t) := ∃ f k, Fringe (l.pad s) t f ∧ Hush s ℓ f ∧ Levelled s f ∧
    Fringe (l.pad s) (t-ℓ) (rad f) ∧ Roll l.polish s (p-ℓ-l.u) k ∧ Hush s ℓ k ∧
    Fringe (l.pad s) (q - 2*l.u) (g + vary d k + vary d f)
  have endgame : P (q - 2*l.u) := by
    refine ladder P (lo := p-ℓ-l.u) (sub_pos.mpr h.gap) ?_ (by rlinear [lo, h.l0, u0]) ?_
    · obtain ⟨f, k, hf, a, lev, hk, c, e⟩ := h.transverse hf a ok (by rlinear [lo, u0]) hi
      exact ⟨_, _, hf.fr.mono (by rlinear [u0]), a, lev, h.rough_rad hf.fr a,
        hk.mono (by rlinear [u0, h.l0]), c, e⟩
    rintro t tt ⟨f, k, hf, a, lev, hr, hk, c, e⟩ t' _ lt
    obtain ⟨u, hu, lu, au, du, ru⟩ := h.tang_step hf lev a hr
      (hg.zsum (hk.vary h.toReach).fr)
      (b.add (c.through (fun _ => locally_vary d) h.toBrim h.gap.le)) (e.mono tt.2)
    exact ⟨_, _, du.mono (by rlinear [lt]), a.sub au, lev.sub lu, ru.mono (by rlinear [lt]),
      hk.add ((lu.roll hu).mono tt.1), c.add au,
      h.transfer hk (lev.roll hf) (lu.roll hu) e⟩
  obtain ⟨f, k, hf, _, _, _, hk, c, e⟩ := endgame
  have b₂ := (e.zdif (h.reach.fr_vary hf)).mono
    (show q-4*l.u ≤ _ by rlinear [h.fee, u0])
  rw [add_sub_cancel_right] at b₂
  exact ⟨_, hk, c, (hg.zsum (hk.vary h.toReach).fr).reprice fun _ hx => b₂.price hx⟩

end SailLoft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG
