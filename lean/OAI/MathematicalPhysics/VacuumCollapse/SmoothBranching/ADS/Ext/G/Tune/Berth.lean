module

import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke

/-!
# Calibrated chart

AdS. Completion of gauge and chart choice (`aria`). This includes:

* the gauge step is a diffeomorphism of a slightly wider region
  (deck: `fleet` on the body side, `harbor` on the core side);
* quantitative wall and clock behavior, Jacobians;
* all intervening maps regular at a common width `beam`;
* conformal relation;
* transfer of pocket motions;
* globally periodic caching scheme; closing the `Aria` contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Deck region

The body gauge correction is a diffeomorphism on a deck extending
through a small wall halo. It and its inverse are close to identity,
with first derivatives.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

/-- Compact annulus width in macro units. -/
abbrev fender : ℝ := E+W

/-- Deck width, including through the wall. -/
abbrev beam : ℝ := s 869

variable {x y z : KV 4}

def lip : K := size * (3 + 7*Aurora.gap)
def roof : K := K.pi/2 + mon beam

/-- Radii allowing moves of width `fender` without crossing the deck lip. -/
structure Brim (x : KV 4) : Prop where
  fits (t : K) : High fender (t - srad x) → lip ≤ t

/-- Also allow beam moves at the wall. -/
structure Deck (x : KV 4) : Prop extends Brim x where
  upper (t : K) : High beam (t - srad x) → t ≤ roof

lemma fender_beam : fender ≤ beam := by eprice []

lemma high_srad_sub [AxK.Theory] {p : ℝ} (h : y ∈ disc p x) :
    High p (srad y - srad x) := by
  obtain ⟨_, p, h⟩ := mem_disc.mp h
  exact (price_srad_sub h).high p

lemma exact_gap : ExactPrice W Aurora.gap := .mon _

namespace Brim

lemma change (h : Brim x) (d : High fender (srad y - srad x)) : Brim y :=
  ⟨fun t a => h.fits t (a.sub_trans d)⟩

lemma near [AxK.Theory] (h : Brim x) (d : y ∈ disc fender x) : Brim y :=
  h.change (high_srad_sub d)

lemma lower (h : Brim x) : lip ≤ srad x :=
  h.fits _ (by rw [sub_self]; exact .zero)

lemma lip_ok : 3 * size ≤ lip := by
  rw [lip]
  karith [gap_pos * size_pos]

lemma three (h : Brim x) : 3 * size ≤ srad x := lip_ok.trans h.lower

lemma r_lower (h : Brim x) : 3 + 7*Aurora.gap ≤ r x :=
  le_div_iff₀' size_pos |>.mpr h.lower

lemma pos (h : Brim x) : 0 < srad x := by karith [h.three, size_pos]

lemma low (h : Brim x) : Low E (srad x) := by kgrow [h.three, size_ex, size_pos]

lemma here (h : Brim x) {ρ : ℝ} (hx : ExactPrice ρ (srad x)) (hu : r x ≤ 1.5*rc) :
    Here ρ x :=
  here_of_bounds hx (by karith [h.r_lower, gap_pos]) hu

lemma cases (h : Brim x) : (∃ ρ, Here ρ x) ∨
    (∀ y, High fender (srad y - srad x) → rc ≤ r y) := by
  rcases le_total (r x) (1.5*rc) with g|g
  · obtain ⟨ρ, hx⟩ := exists_exact h.pos.ne'
    exact .inl ⟨_, h.here hx g⟩
  right
  intro y hy
  have e : |srad y - srad x| ≤ 0.5 * rc * size := by
    kgrow [hy, size_ex, rc_ex, size_pos, rc_pos]
  rw [r, le_div_iff₀ size_pos] at g ⊢
  karith [g, (abs_le.mp e).1]

lemma of_lower (hl : size * (3 + 7.01*Aurora.gap) ≤ srad x) : Brim x where
  fits t ht := by
    have e : |t - srad x| ≤ size * Aurora.gap * 0.01 := by
      kgrow [ht, size_pos, size_ex, exact_gap, gap_pos]
    rw [lip]
    karith [hl, (abs_le.mp e).1]

end Brim

lemma pi_l : 3 < K.pi := by kgrow [Real.pi_gt_d2]
lemma pi_u : K.pi < 3.16 := by kgrow [Real.pi_lt_d2]

namespace Deck

lemma of_bounds (hl : Brim x) (hu : srad x ≤ K.pi/2 + mon (s 870)) :
    Deck x where
  toBrim := hl
  upper t ht := by
    have e : t - srad x ≤ mon beam / 2 := by kgrow [ht]
    have d : mon (s 870) ≤ mon beam / 2 := by kgrow []
    rw [roof]
    karith [hu, e, d]

lemma of_small (hl : Brim x) (hu : srad x ≤ 1) : Deck x :=
  of_bounds hl (hu.trans (by karith [pi_l, mon_pos (s 870)]))

lemma change (h : Deck x) (d : High beam (srad y - srad x)) : Deck y where
  toBrim := h.toBrim.change (d.mono fender_beam)
  upper t a := h.upper t (a.sub_trans d)

lemma same (h : Deck x) (e : srad y = srad x) : Deck y :=
  h.change (by rw [e, sub_self]; exact .zero)

lemma near [AxK.Theory] (h : Deck x) (d : y ∈ disc beam x) : Deck y :=
  h.change (high_srad_sub d)

lemma le_roof (h : Deck x) : srad x ≤ roof :=
  h.upper _ (by rw [sub_self]; exact .zero)

lemma roof_le : roof ≤ 1.6 := by
  have e : mon beam ≤ 0.001 := by kgrow []
  rw [roof]
  karith [pi_u, e]

lemma le (h : Deck x) : srad x ≤ 1.6 := h.le_roof.trans roof_le

lemma price (h : Deck x) : Price 0 (srad x) := by kgrow [h.le, h.pos]

lemma small_rev (xe : srad x ≤ 0.8) (d : High fender (srad y - srad x)) :
    srad y ≤ 1 := by
  have a : srad y - srad x ≤ 0.1 := by kgrow [d]
  karith [a, xe]

lemma fender_move (h : Deck x) (xe : srad x ≤ 0.8)
    (d : High fender (srad y - srad x)) : Deck y :=
  of_small (h.toBrim.change d) (small_rev xe d)

lemma body [Beacon] [Aurora] [Aurora.OK] (h : Deck x) : x ∈ bodyWide := by
  constructor
  · rw [lo, Aurora.OK.gap]
    exact le_trans (by rw [lip]; karith [gap_pos * size_pos]) h.lower
  · exact h.le_roof.trans (add_le_add_right (by kgrow []) _)

end Deck

lemma off_far (h : 0.001 ≤ srad x) : rc ≤ r x := by
  rw [r, le_div_iff₀ size_pos]
  exact le_trans (by kgrow [size_ex, rc_ex]) h

/-! ## Lifting fixed points with uniform contraction -/

section
lemma fixed_lift {A R B S : Type} [Reps A R] [Reps B S] {U : Set A} [AddCommGroup B]
    [Module K B] [Prices B] [Arcs B] [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : A → B → B} {s : A → Set B} {p d : ℝ} {g : A → B}
    (hd : 0 < d)
    (hb : ∀ x ∈ U, BasinZ (f x) (s x))
    (hl : ∀ x ∈ U, PriceLip d (f x) (s x))
    (hg : ∀ x ∈ U, g x ∈ s x)
    (hp : ∀ x ∈ U, Price p (f x (g x) - g x))
    (hg' : LiftsOn g U)
    (hf : ∀ y, LiftsOn y U → (∀ x ∈ U, y x ∈ s x) → LiftsOn (fun x => f x (y x)) U) :
    LiftsOn (fun x => fixedZ (f x) (s x)) U := by
  apply LiftsOn.limit
  intro q
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/d)
  refine ⟨_, ?_, fun x hx =>
    ((hb x hx).price_iterate (hl x hx) (hg x hx) (hp x hx) n).sub_symm.mono
      (by karith [(div_lt_iff₀ hd).mp hn])⟩
  clear hn
  induction n with
  | zero => exact hg'
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hf _ ih fun x hx => (hb x hx).mapsTo.iterate n (hg x hx)
end

/-! ## Inverting the gauge -/

lemma small_jac [ArcTheory] {p q : ℝ} {f : KV 4 → KV 4}
    (hf : Hol f (disc p x)) (hx : ∀ y ∈ disc p x, Price q (f y - y)) :
    Price (q-p) (Jac f x - 1) := by
  have h := hf.at_disc mem_disc_self
  intro i j
  have e := price_jac (hf.sub Hol.id) hx i j
  rw [Jac_entry (h.sub HolAt.id), h.difZ_sub HolAt.id, difZ_id, Pi.sub_apply,
    Pi.single_apply] at e
  rwa [Matrix.sub_apply, Jac_entry h, Matrix.one_apply]

abbrev quiet : ℝ := 2.999*E
abbrev costShift : ℝ := quiet - fender

lemma fender_small : fender < quiet := by eprice []

variable [Beacon] [Voice] [Tide.GaugeTheory]

def rudder (x y : KV 4) := x - offset y
def unshift (x : KV 4) := fixedZ (rudder x) (disc fender x)

lemma rudder_sub (x y : KV 4) : rudder x y - x = -offset y := by
  rw [rudder, sub_right_comm, sub_self, zero_sub]

variable [AxK.Theory] [Aurora] [Aurora.OK] [Loom] [Dress] [Seat] [Voice.OK]

namespace Brim

lemma offset_price (h : Brim x) : Price quiet (offset x) := by
  rcases h.cases with ⟨ρ, hx⟩|hx
  · exact hx.offset_price
  · rw [offset_off (hx x (high_srad_sub mem_disc_self))]
    exact .zero

lemma shift_price (h : Brim x) : Price quiet (shift x - x) := by
  rw [shift, add_sub_cancel_left]
  exact h.offset_price

lemma shift_near (h : Brim x) : shift x ∈ disc fender x :=
  h.shift_price.high fender_small

lemma shifted (h : Brim x) : Brim (shift x) := h.near h.shift_near

lemma rudder_price (h : Brim x) (d : y ∈ disc fender x) :
    Price quiet (rudder x y - x) := by
  rw [rudder_sub]
  exact (h.near d).offset_price.neg

omit [Voice] [Tide.GaugeTheory] [Aurora] [Aurora.OK] [Loom] [Dress] [Seat] [Voice.OK] in
lemma land (h : Brim x) : x ∈ land := by
  left
  rw [srad_inner]
  karith [h.r_lower, gap_pos]

variable [ArcTheory] [ElemTheory]

lemma offset_hol (h : Brim x) : Hol offset (disc fender x) := by
  rcases h.cases with ⟨ρ, hx⟩|hx
  · exact hx.offset_disc.mono (disc_anti (by eprice [hx.bounds.2]))
  · exact (Hol.const 0).congr fun _ d => (offset_off (hx _ (high_srad_sub d))).symm

lemma shifted_hol (h : Brim x) : Hol shift (disc fender x) :=
  Hol.id.add h.offset_hol

lemma rudder_hol (h : Brim x) : Hol (rudder x) (disc fender x) :=
  (Hol.const _).sub h.offset_hol

lemma rudder_lip (h : Brim x) : PriceLip costShift (rudder x) (disc fender x) :=
  h.rudder_hol.priceLip_disc_sub (fun _ => h.rudder_price)

lemma basin (h : Brim x) : BasinZ (rudder x) (disc fender x) :=
  .of_hol h.rudder_hol (fun _ => h.rudder_price) fender_small

lemma unshift_near (h : Brim x) : unshift x ∈ disc fender x :=
  h.basin.mem

lemma unshift_price (h : Brim x) : Price quiet (unshift x - x) :=
  (h.basin.price_fixed_iff mem_disc_self).mpr (h.rudder_price mem_disc_self)

lemma unshifted (h : Brim x) : Brim (unshift x) := h.near h.unshift_near

lemma shift_unshift (h : Brim x) : shift (unshift x) = x :=
  (sub_eq_iff_eq_add.mp h.basin.fixed).symm

lemma unshift_shift (h : Brim x) : unshift (shift x) = x :=
  h.shifted.basin.eq (mem_disc.mp h.shift_near).sub_symm (add_sub_cancel_right ..)

lemma unshift_off (h : Brim x) (hx : rc ≤ r x) : unshift x = x := by
  simpa only [shift_off hx] using h.unshift_shift

lemma unshifted_hol (h : Brim x) : Hol unshift (disc fender x) :=
  hol_fixedZ (fun _ d => (h.near d).basin) ⟨_, .id, fun _ _ => mem_disc_self⟩
    (fun _ a m => a.fst.sub (h.offset_hol a.snd
      (fun _ ht => disc_subset (m ht).1 (m ht).2)))

end Brim

lemma Deck.shifted (h : Deck x) : Deck (shift x) := by
  rcases le_total (srad x) 0.8 with e|e
  · exact h.fender_move e (high_srad_sub h.shift_near)
  · rwa [shift_off (off_far (by karith [e]))]

variable [ArcTheory] [ElemTheory]

lemma Deck.unshifted (h : Deck x) : Deck (unshift x) := by
  rcases le_total (srad x) 0.8 with e|e
  · exact h.fender_move e (high_srad_sub h.unshift_near)
  · rwa [h.toBrim.unshift_off (off_far (by karith [e]))]

lemma unshift_lift : LiftsOn unshift {x | Brim x} :=
  fixed_lift (sub_pos.mpr fender_small) (fun _ h => Brim.basin h)
    (fun _ h => Brim.rudder_lip h) (fun _ _ => mem_disc_self)
    (fun _ h => Brim.rudder_price h mem_disc_self) .id
    (fun _ hg d => LiftsOn.id.sub (offset_lift.comp hg
      (fun _ h => (Brim.near h (d _ h)).land)))

lemma Brim.shift_jac (h : Brim x) : Price costShift (Jac shift x - 1) :=
  small_jac h.shifted_hol fun _ d => (h.near d).shift_price

lemma Brim.unshift_jac (h : Brim x) : Price costShift (Jac unshift x - 1) :=
  small_jac h.unshifted_hol fun _ d => (h.near d).unshift_price

end

/-!
# Wall transformation and passage through deck
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

variable {x y z : KV 4}

/-- A gate at deck width, between beam-wide domains. -/
structure Gate (f : KV 4 → KV 4) (U V : Set (KV 4)) : Prop where
  thick : ∀ x ∈ U, disc beam x ⊆ U
  maps : Set.MapsTo f U V
  lift : LiftsOn f U
  hol : ∀ x ∈ U, Hol f (disc beam x)
  jac : ∀ x ∈ U, Price 0 (Jac f x)

variable {U V U' : Set (KV 4)} {f g : KV 4 → KV 4} {p : ℝ}

lemma price_dif [ArcTheory] (h : HolAt f x) (j : Price 0 (Jac f x)) {v}
    (hv : Price p v) : Price p (difZ f x v) := by
  rw [← jac_mulVec h, ← zero_add p]
  exact j.mulVec hv

lemma carry [ArcTheory] (h : Hol f (disc p x))
    (j : ∀ y ∈ disc p x, Price 0 (Jac f y)) :
    Set.MapsTo f (disc p x) (disc p (f x)) := by
  intro y hy
  have d := h.high_sub_of_difZ
    (fun _ hz _ => price_dif (h.at_disc hz) (j _ hz)) hy mem_disc_self (mem_disc.mp hy)
  rw [zero_add] at d
  exact d

namespace Gate

lemma atZ (h : Gate f U V) (hx : x ∈ U) : HolAt f x :=
  (h.hol x hx).at_disc mem_disc_self

lemma reg (h : Gate f U V) : RegularZ beam f U :=
  ⟨h.lift.mono (fun _ ⟨_, ha, d⟩ => h.thick _ ha d), h.hol⟩

variable [ArcTheory]

lemma pass (h : Gate f U V) (hx : x ∈ U) :
    Set.MapsTo f (disc beam x) (disc beam (f x)) :=
  carry (h.hol x hx) (fun _ d => h.jac _ (h.thick _ hx d))

lemma comp (hg : Gate g V U') (hf : Gate f U V) : Gate (fun x => g (f x)) U U' where
  thick := hf.thick
  maps := hg.maps.comp hf.maps
  lift := hg.lift.comp hf.lift hf.maps
  hol _ hx := (hg.hol _ (hf.maps hx)).comp (hf.hol _ hx) (hf.pass hx)
  jac _ hx := by
    rw [jac_comp (hf.atZ hx) (hg.atZ (hf.maps hx))]
    have d := (hg.jac _ (hf.maps hx)).mul (hf.jac _ hx)
    rwa [zero_add] at d

end Gate

def fleet : Set (KV 4) := {x | Deck x}

lemma fleet_thick [AxK.Theory] (x : KV 4) (hx : x ∈ fleet) : disc beam x ⊆ fleet :=
  fun _ d => Deck.near hx d

lemma of_jac_small {A : KMat 4 4} (h : Price costShift (A - 1)) : Price 0 A := by
  have d := (h.mono (sub_nonneg.mpr fender_small.le)).add (Price.one (A := KMat 4 4))
  rwa [sub_add_cancel] at d

section
variable [Beacon] [Voice] [Tide.GaugeTheory] [AxK.Theory]
variable [Aurora] [Aurora.OK] [Loom] [Dress] [Seat] [Voice.OK] [ArcTheory] [ElemTheory]

lemma shift_gate : Gate shift fleet fleet where
  thick := fleet_thick
  maps := fun _ => Deck.shifted
  lift := shift_lift.mono (fun _ h => (Deck.toBrim h).land)
  hol _ h := (Deck.toBrim h).shifted_hol.mono (disc_anti fender_beam)
  jac _ h := of_jac_small (Deck.toBrim h).shift_jac

lemma unshift_gate : Gate unshift fleet fleet where
  thick := fleet_thick
  maps := fun _ => Deck.unshifted
  lift := unshift_lift.mono (fun _ => Deck.toBrim)
  hol _ h := (Deck.toBrim h).unshifted_hol.mono (disc_anti fender_beam)
  jac _ h := of_jac_small (Deck.toBrim h).unshift_jac

end

/-! ## Radial maps -/

variable {a b t : K} {v : KV 4}

lemma rad_dot (x v : KV 4) : dr x ⬝ᵥ v = sdir x ⬝ᵥ ksp v :=
  calc
    _ = ktx 0 (sdir x) ⬝ᵥ ktx (v 0) (ksp v) := by rw [ktx_ksp]; rfl
    _ = _ := by rw [ktx_dotProduct, zero_mul, zero_add]

lemma dr_pair (x : KV 4) : dr x = ktx 0 (sdir x) := rfl
lemma sdir_eq (x : KV 4) : sdir x = ksp (dr x) := by rw [dr_pair, ksp_ktx]

lemma spatial (h : 0 < srad x) : srad x • sdir x = ksp x :=
  smul_inv_smul₀ h.ne' _

def back (x : KV 4) (t r : K) : KV 4 :=
  ktx t (r • sdir x)

lemma back_same (h : 0 < srad x) : back x (x 0) (srad x) = x := by
  rw [back, spatial h, ktx_ksp]

lemma back_space (x : KV 4) (t r : K) : ksp (back x t r) = r • sdir x := ksp_ktx ..

section
variable {X : Type} [Add X] [SMul K X] {w u : X} {f : X → K}
  {g : X → KV 3} {v : KV 3} {k : X → KV 4} {z : KV 4}

lemma ktx_diff (h : HasDifZ f w u a) (i : HasDifZ g w u v) :
    HasDifZ (fun x => ktx (f x) (g x)) w u (ktx a v) := by
  rw [hasDifZ_pi_iff]
  intro j
  cases j using Fin.cases with
  | zero => exact h
  | succ j =>
    simp only [ktx_succ]
    exact i.apply _

lemma ksp_diff (h : HasDifZ k w u z) :
    HasDifZ (fun x => ksp (k x)) w u (ksp z) :=
  hasDifZ_pi_iff.mpr fun _ => h.apply _

end

lemma time_diff : HasDifZ (fun x => x 0) x v (v 0) := by
  have e : HasDifZ (fun x => x) x v v := .id
  have d := e.apply 0
  exact d

variable [AxK.Theory]

lemma dir_dot (h : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  have e := dr_dot_self h
  rwa [rad_dot, ← sdir_eq] at e

lemma back_rad (h : 0 < srad x) (ha : 0 < a) : srad (back x t a) = a := by
  rw [srad, back_space, smul_dotProduct, dotProduct_smul, dir_dot h, smul_eq_mul,
    smul_eq_mul, mul_one, ← pow_two, K.sqrt_sq ha.le]

lemma back_dir (h : 0 < srad x) (ha : 0 < a) : sdir (back x t a) = sdir x := by
  rw [sdir, back_rad h ha, back_space, inv_smul_smul₀ ha.ne']

lemma dir_price (x : KV 4) : Price 0 (sdir x) := by rw [sdir_eq]; exact (price_dr x).ksp

lemma hol_dir (h : Low p (srad x)) : Hol sdir (disc p x) := by
  intro _ a m
  exact ((hol_dr h a m).ksp).congr fun _ _ => (sdir_eq _).symm

lemma rad_at (h : 0 < srad x) : HolAt srad x :=
  let ⟨_, l⟩ := exists_low h.ne'
  ⟨_, hol_srad l⟩

section
variable [ArcTheory]

lemma rad_diff (h : 0 < srad x) (v : KV 4) : HasDifZ srad x v (dr x ⬝ᵥ v) := by
  rw [← difZ_srad h]
  exact (rad_at h).hasDifZ v

lemma dir_diff (h : 0 < srad x) (v : KV 4) :
    HasDifZ sdir x v ((srad x)⁻¹ • (ksp v - (dr x ⬝ᵥ v) • sdir x)) := by
  have d := ((rad_diff h v).inv h.ne').smul (ksp_diff HasDifZ.id)
  rw [div_eq_mul_inv, ← inv_pow, neg_mul, neg_smul, neg_add_eq_sub] at d
  rw [smul_sub, sdir, ← mul_smul, ← mul_smul,
    show (srad x)⁻¹ * (dr x ⬝ᵥ v) * (srad x)⁻¹
      = (dr x ⬝ᵥ v) * ((srad x)⁻¹)^2 by karith]
  exact d

lemma back_diff (h : 0 < srad x) {u r : KV 4 → K}
    (hu : HasDifZ u x v a) (hr : HasDifZ r x v b) :
    HasDifZ (fun z => back z (u z) (r z)) x v
      (ktx a ((r x / srad x) • ksp v +
        (b - r x / srad x * (dr x ⬝ᵥ v)) • sdir x)) := by
  have d := hr.smul (dir_diff h v)
  rw [← mul_smul, ← div_eq_mul_inv, smul_sub, ← mul_smul,
    add_sub_left_comm, ← sub_smul] at d
  exact ktx_diff hu d

end

omit [AxK.Theory] in
lemma dot_price {n : ℕ} {x y : KV n} (h : Price 0 x) (k : Price p y) :
    Price p (x ⬝ᵥ y) := by
  rw [← zero_add p]
  exact .sum fun _ _ => (h.apply _).mul (k.apply _)

lemma rad_dot_price (x : KV 4) (h : Price p v) : Price p (dr x ⬝ᵥ v) :=
  dot_price (price_dr x) h

lemma rot_dot (a : K) (x y) : rot a x ⬝ᵥ rot a y = x ⬝ᵥ y := by
  rw [← rotM_mulVec _ y, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, transpose_rotM, rotM_mulVec, rot_neg_rot]

lemma rot_arc {z} {f : K → K} {g : K → KV 4} (hf : Arc f) (hg : Arc g)
    (hm : Set.MapsTo f delta (disc 0 z)) :
    Arc (fun t => rot (f t) (g t)) := by
  have h := hol_rot z (hf.pair hg) (fun _ ht => ⟨hm ht, trivial⟩)
  exact h

lemma angle_move [ArcTheory] (ph : 0 < p) (h : Price p (a-b)) (k : Price 0 v) :
    Price p (rot a v - rot b v) := by
  have hv : Hol (fun z => rot z v) (disc 0 b) := fun _ h m =>
    rot_arc h (.const v) m
  exact (hv.price_sub_disc (fun z _ => price_rot z k) (h.high ph) mem_disc_self h).mono
    (by karith)

lemma shift_simplify (x y : KV 4) (t : K) :
    shiftT t x - shiftT t y = x - y := by
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, add_sub_add_right_eq_sub]

lemma angle_move' [ArcTheory] (ph : 0 < p) (h : Price p (a-b)) (k : Price 0 (ksp v)) :
    Price p (rot a v - rot b v) := by
  rw [← shift_simplify _ _ (-v 0), ← rot_shiftT, ← rot_shiftT]
  apply angle_move ph h
  rw [shiftT, add_neg_cancel]
  exact Price.zero.ktx k

lemma rot_diff [ArcTheory] {f : KV 4 → KV 4} (z : K) (h : HasDifZ f x v y) :
    HasDifZ (fun x => rot z (f x)) x v (rot z y) := by
  have hz : HolAt (rot z) (f x) := ⟨0, (hol_rot_const _).mono (Set.subset_univ _)⟩
  rw [← rotM_mulVec _ y, ← jac_rot _ (f x), jac_mulVec hz]
  exact h.comp hz

/-! ## Radial coordinate change at the wall -/

omit [AxK.Theory] in
lemma atan_cos_lower (ha : 0 ≤ a) (h : a ≤ 2) : 0.4 ≤ K.cos (K.arctan a) := by
  rw [K.cos_arctan, le_div_iff₀ (K.sqrt_one_add_sq_pos a)]
  apply (sq_le_sq₀ (mul_nonneg (by karith) (K.sqrt_nonneg _)) (by karith)).mp
  rw [mul_pow, K.sq_sqrt (by karith [sq_nonneg a])]
  karith [ha*h, h]

omit [AxK.Theory] in
lemma atan_growth (hb : 0 ≤ b) (h : b ≤ a) (ha : a ≤ 2) :
    0.3 * (a-b) ≤ 2*K.arctan a - 2*K.arctan b := by
  have f := mul_le_mul (atan_cos_lower (hb.trans h) ha) (atan_cos_lower hb (h.trans ha))
    (by karith) (K.cos_arctan_pos a).le
  have c := K.abs_sin_le_abs (K.arctan a - K.arctan b)
  rw [abs_of_nonneg (sub_nonneg.mpr (K.arctan_strictMono.monotone h)),
    K.sin_sub, K.sin_arctan', K.sin_arctan'] at c
  karith [h, h*f, (abs_le.mp c).2]

def scale (x : KV 4) : K := 2 / (1+(srad x)^2)

def spread (x : KV 4) : K := coreChi x / srad x

lemma chi_upper (x) : coreChi x ≤ 2*srad x := by
  have h := K.abs_arctan_le_abs (srad x)
  rw [abs_of_nonneg (srad_nonneg x)] at h
  exact mul_le_mul_of_nonneg_left (abs_le.mp h).2 (by karith)

lemma chi_lower (h : srad x ≤ 2) : 0.3 * srad x ≤ coreChi x := by
  simpa only [coreChi, K.arctan_zero, mul_zero, sub_zero] using
    atan_growth le_rfl (srad_nonneg x) h

section
omit [AxK.Theory]

lemma chi_pos (h : 0 < srad x) : 0 < coreChi x :=
  mul_pos (by karith) (K.arctan_pos.mpr h)

lemma chi_unit : coreChi x ≤ K.pi/2 ↔ srad x ≤ 1 := by
  conv_rhs => rw [← K.arctan_strictMono.le_iff_le, K.arctan_one]
  rw [coreChi]
  constructor <;> intro h <;> karith [h]

lemma chi_le_two (h : coreChi x ≤ K.pi/2 + 0.1) : srad x ≤ 2 := by
  have e := atan_growth (a := 2) (b := 1) (by karith) (by karith) le_rfl
  rw [K.arctan_one] at e
  rw [coreChi] at h
  exact K.arctan_strictMono.le_iff_le.mp (by karith [h, e])

lemma chi_rim {u : K} (hu : 0 ≤ u) (hu' : u ≤ 0.1)
    (h : coreChi x ≤ K.pi/2 + u) : srad x ≤ 1 + 4*u := by
  rcases le_total (srad x) 1 with g|g
  · karith [g, hu]
  have e := atan_growth (by karith) g (chi_le_two (by karith [h, hu']))
  rw [K.arctan_one] at e
  rw [coreChi] at h
  karith [h, e, hu]

lemma denom_pos (x : KV 4) : 0 < 1+(srad x)^2 := by karith [sq_nonneg (srad x)]

lemma scale_pos (x : KV 4) : 0 < scale x := div_pos (by karith) (denom_pos _)

lemma scale_KSph (x : KV 4) : KSph.factor (ksp x) = scale x := by
  rw [scale, srad, K.sq_sqrt]
  · rfl
  · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma kZ_scale (x : KV 4) : kZ x = scale x - 1 := congrArg (· - 1) (scale_KSph x)

lemma kZ_poly (x : KV 4) : kZ x * (1 + (srad x)^2) = 1 - (srad x)^2 := by
  rw [kZ_scale, scale, sub_mul, div_mul_cancel₀ _ (denom_pos _).ne']
  karith

lemma cos_chi (x : KV 4) : K.cos (coreChi x) = kZ x := by
  rw [coreChi, K.cos_two_mul, K.cos_arctan, K.sin_arctan,
    div_pow, div_pow, K.sq_sqrt (denom_pos x).le, one_pow, ← sub_div,
    div_eq_iff (denom_pos x).ne', kZ_poly]

end

lemma chi_price (h : ExactPrice p (srad x)) (h' : srad x ≤ 2) :
    ExactPrice p (coreChi x) := by kgrow [h, chi_lower h', chi_upper x]

structure Round (x : KV 4) : Prop where
  pos : 0 < srad x
  two : srad x ≤ 2

omit [AxK.Theory] in
lemma Round.rad (h : Round x) : Price 0 (srad x) := by kgrow [h.pos, h.two]

omit [AxK.Theory] in
lemma Round.scale_ex (h : Round x) : ExactPrice 0 (scale x) := by
  rw [scale]
  zprice +sign [h.rad]

lemma Round.spread_ex (h : Round x) : ExactPrice 0 (spread x) := by
  obtain ⟨p, hp⟩ := exists_exact h.pos.ne'
  rw [← sub_self p]
  exact (chi_price hp h.two).div hp

/-! ## Leading spatial action of the Jacobian -/

def fan (x v : KV 4) : KV 3 :=
  spread x • ksp v + ((scale x - spread x) * (dr x ⬝ᵥ v)) • sdir x

lemma fan_rad (h : 0 < srad x) (v) :
    sdir x ⬝ᵥ fan x v = scale x * (dr x ⬝ᵥ v) := by
  rw [fan, dotProduct_add, dotProduct_smul, dotProduct_smul, dir_dot h, rad_dot,
    smul_eq_mul, smul_eq_mul]
  karith

lemma ksp_dt : ksp dt = 0 := by
  rw [dt_eq]
  funext i
  rw [ksp_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  rfl

lemma fan_dt (x) : fan x dt = 0 := by
  rw [fan, rad_dot, ksp_dt, dotProduct_zero, mul_zero, zero_smul, smul_zero, add_zero]

lemma Round.coeff (h : Round x) (hx : Price p (dr x ⬝ᵥ v)) :
    Price p (((scale x - spread x) * (dr x ⬝ᵥ v)) • sdir x) :=
  (((h.scale_ex.price.sub h.spread_ex.price).mul hx).smul (dir_price _)).mono (by karith)

lemma Round.fan_price (h : Round x) (hv : Price p v) : Price p (fan x v) :=
  ((h.spread_ex.price.smul hv.ksp).mono (by karith)).add (h.coeff (rad_dot_price _ hv))

lemma Round.fan_back (h : Round x) (hv : Price p (fan x v)) : Price p (ksp v) := by
  have a := dot_price (dir_price x) hv
  rw [fan_rad h.pos] at a
  have b := h.scale_ex.low.inv.mul a
  rw [inv_mul_cancel_left₀ h.scale_ex.ne_zero, neg_zero, zero_add] at b
  have e := h.spread_ex.low.inv.smul (hv.sub (h.coeff b))
  rwa [fan, add_sub_cancel_right, inv_smul_smul₀ h.spread_ex.ne_zero, neg_zero, zero_add] at e

variable [Voice]

def twist (x : KV 4) : K := Voice.chart.yaw * x 0

def chief (x v : KV 4) : KV 4 := rot (twist x) (ktx (v 0) (fan x v))

omit [AxK.Theory] in
lemma chief_time (x v : KV 4) : chief x v 0 = v 0 := rfl

lemma Round.chief_price (h : Round x) (hv : Price p v) : Price p (chief x v) :=
  price_rot _ ((hv.apply _).ktx (h.fan_price hv))

lemma Round.chief_back (h : Round x) (hv : Price p (chief x v)) : Price p v := by
  have a := price_rot (-twist x) hv
  rw [chief, rot_neg_rot, price_ktx] at a
  have b := a.1.ktx (h.fan_back a.2)
  rwa [ktx_ksp] at b

omit [AxK.Theory] in
lemma wall_time (x : KV 4) : Voice.chart.wall x 0 = Voice.chart.lam * x 0 := rfl

lemma wall_rad (h : 0 < srad x) : srad (Voice.chart.wall x) = coreChi x := by
  rw [wall, srad_rot]
  exact back_rad h (chi_pos h)

lemma wall_dr (h : 0 < srad x) :
    dr (Voice.chart.wall x) = rot (twist x) (dr x) := by
  change dr (rot (twist x) (back x _ (coreChi x))) = _
  rw [dr_rot, dr_pair, back_dir h (chi_pos h), ← dr_pair]

lemma chief_rad (h : 0 < srad x) (v) :
    dr (Voice.chart.wall x) ⬝ᵥ chief x v = scale x * (dr x ⬝ᵥ v) := by
  rw [chief, wall_dr h, rot_dot, rad_dot, ksp_ktx, fan_rad h]

omit [Voice] in
lemma rot_void (z : K) : rot z 0 = 0 := by rw [← rotM_mulVec, Matrix.mulVec_zero]

lemma chief_dt (x) : chief x dt = dt := by
  rw [chief, fan_dt, dt_zero]
  have e := rot_shiftT (twist x) 1 0
  rw [rot_void, shiftT_eq_add_smul, one_smul, zero_add] at e
  have d : dt = ktx 1 0 := by rw [← dt_zero, ← ksp_dt, ktx_ksp]
  rwa [← d]

/-! ## Differentiating the wall prescription -/

def lock (x y : KV 4) :=
  rot (twist x) (back y (y 0 + (Voice.chart.lam - 1) * x 0) (coreChi y))

variable [ArcTheory] [ElemTheory]

omit [Voice] in
lemma chi_diff (h : 0 < srad x) (v : KV 4) :
    HasDifZ coreChi x v (scale x * (dr x ⬝ᵥ v)) := by
  rw [scale, div_mul_eq_mul_div, mul_div_assoc]
  exact (rad_diff h v).arctan.const_smul (2:K)

lemma lock_diff (h : 0 < srad x) (v : KV 4) :
    HasDifZ (lock x) x v (chief x v) := by
  have d := back_diff h (time_diff.add (HasDifZ.const ((Voice.chart.lam - 1) * x 0))) (chi_diff h v)
  rw [add_zero] at d
  rw [chief, fan, sub_mul]
  exact rot_diff _ d

omit [Voice] in
lemma hol_chi (hp : 0 ≤ p) (h : Low p (srad x)) :
    Hol coreChi (disc p x) :=
  (Hol.const _).mul ((hol_arctan _).comp (hol_srad h) (fun _ d => (high_srad_sub d).mono hp))

lemma lock_hol (hp : 0 ≤ p) (h : Low p (srad x)) :
    Hol (lock x) (disc p x) :=
  fun _ a m => hol_rot_const _
    (((a.apply 0).add (.const _)).ktx ((hol_chi hp h a m).smul (hol_dir h a m)))
    (fun _ _ => trivial)

variable [Beacon] [Loom] [Dress] [Seat] [Voice.OK]

omit [ArcTheory] [ElemTheory] [AxK.Theory] in
lemma twist_price (h : Price p (y 0 - x 0)) :
    Price (pre + p) (twist y - twist x) := by
  rw [twist, twist, ← mul_sub]
  exact Voice.OK.chart_and_metric.yaw.mul h

lemma wall_hol (hp : 0 ≤ p) (h : Low p (srad x)) :
    Hol Voice.chart.wall (disc p x) := by
  intro z a m
  have hz : Arc (fun u => twist (z u)) := .mul (.const _) (a.apply 0)
  exact rot_arc hz
    (((Arc.const _).mul (a.apply 0)).ktx ((hol_chi hp h a m).smul (hol_dir h a m)))
    (z := twist x) (fun _ hu => (twist_price ((mem_disc.mp (m hu)).price.apply 0)).high
      (add_pos_of_pos_of_nonneg pre_pos hp))

omit [ElemTheory] in
lemma freeze (hp : 0 ≤ p) (h : Price p (y 0 - x 0)) :
    Price (pre + p) (Voice.chart.wall y - lock x y) := by
  have t := Voice.OK.chart_and_metric.lam.mul h
  have t' : Price (pre + p) (Voice.chart.lam * y 0 - (y 0 + (Voice.chart.lam-1)*x 0)) := by
    rw [show Voice.chart.lam * y 0 - _ = (Voice.chart.lam-1)*(y 0 - x 0) by karith]
    exact t
  have χ : Price 0 (coreChi y) := by rw [coreChi]; zprice [Price.arctan (srad y)]
  rw [wall, lock, back]
  refine Price.sub_trans (angle_move' (add_pos_of_pos_of_nonneg pre_pos hp) (twist_price h) ?_) ?_
  · rw [ksp_ktx]
    exact (χ.smul (dir_price y)).mono (by karith)
  · rw [← rot_sub, ← ktx_sub, sub_self]
    exact price_rot _ (t'.ktx Price.zero)

lemma Round.wall_action (h : Round x) (hv : Price 0 v) :
    Price pre (Jac Voice.chart.wall x *ᵥ v - chief x v) := by
  obtain ⟨q, hq⟩ := exists_low h.pos.ne'
  have q0 := h.rad.le hq
  have a := wall_hol q0 hq
  have b := lock_hol q0 hq
  have e := (a.sub b).price_difZ_disc
    (fun _ d => freeze q0 ((mem_disc.mp d).price.apply 0)) mem_disc_self hv
  have c := a.at_disc mem_disc_self
  rwa [c.difZ_sub (b.at_disc mem_disc_self), (lock_diff h.pos v).difZ, ← jac_mulVec c,
    add_zero, add_sub_cancel_right] at e

end

/-!
# Transit to the core chart

Gates in both directions. We keep the intermediate gates, before
the body gauge change: these are even radius-to-radius.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

variable {x y v : KV 4}

/-- Spatial proximity. -/
def Close (p : ℝ) (x y : KV 4) : Prop := Price p (ksp x - ksp y)

variable [AxK.Theory] {p q : ℝ}

lemma rot_period {n : K} (h : IntK n) (x) : rot (n * (2*K.pi)) x = x :=
  calc
    _ = rot 0 x := by
      simp only [rot, K.sin_int_mul_two_pi h, K.cos_int_mul_two_pi h, K.sin_zero, K.cos_zero]
    _ = x := rot_zero _

lemma Close.rad (h : Close p x y) : Price p (srad x - srad y) := by
  have e := Price.ktx (t := x 0 - x 0) (by rw [sub_self]; exact .zero) h
  rw [ktx_sub, ktx_ksp] at e
  have d := price_srad_sub e
  rwa [show srad (ktx (x 0) (ksp y)) = srad y by rw [srad, ksp_ktx]; rfl] at d

lemma Close.dir (h : Close (p+q) x y) (hx : Low p (srad x)) (hy : 0 < srad y) :
    Price q (sdir x - sdir y) := by
  have hx' := lt_of_le_of_ne (srad_nonneg x) (Ne.symm hx.ne_zero)
  have d := h.rad.smul (dir_price y)
  rw [add_zero, sub_smul, spatial hy] at d
  have e := hx.inv.smul (Price.sub_trans h d.sub_symm)
  rwa [neg_add_cancel_left, ← spatial hx', ← smul_sub, inv_smul_smul₀ hx.ne_zero] at e

lemma Close.dr (h : Close (p+q) x y) (hx : Low p (srad x)) (hy : 0 < srad y) :
    Price q (dr x - dr y) := by
  rw [dr_pair, dr_pair, ← ktx_sub, sub_self]
  exact Price.zero.ktx (h.dir hx hy)

open Launch

variable [Beacon] [Aurora] [Aurora.OK]

omit [AxK.Theory] in
lemma edge7 : edge 7 = lip / 2 := by rw [edge, Aurora.OK.gap]; rfl

omit [AxK.Theory] in
lemma edge6 : size ≤ edge 6 := by
  rw [edge, Aurora.OK.gap]
  karith [size_pos, size_pos * gap_pos]

omit [AxK.Theory] in
lemma edge7_le : edge 7 ≤ 2*size := by
  have e : Aurora.gap ≤ 0.1 := by kgrow [exact_gap]
  rw [edge7, lip]
  karith [size_pos*e, size_pos]

omit [AxK.Theory] in
lemma core_round (hy : y ∈ coreWide) : Round y :=
  ⟨size_pos.trans_le (edge6.trans hy.1),
   chi_le_two (hy.2.trans (add_le_add (le_refl _) (by kgrow [])))⟩

omit [AxK.Theory] in
lemma core_low (hy : y ∈ coreWide) : Low E (srad y) := by
  kgrow [edge6.trans hy.1, size_ex, size_pos]

abbrev signal : ℝ := 0.4 * s 600

omit [AxK.Theory] [Beacon] [Aurora] [Aurora.OK] in
lemma signal_pos : 0 < signal := by eprice []

variable [Voice]

local notation "T" => Voice.chart
local notation "V" => Voice.chart.pull
local notation "B" => Voice.chart.push

/-- The deck in core coordinates. -/
structure Bay (y : KV 4) : Prop where
  core : y ∈ coreWide
  deck : Deck (B y)

def harbor : Set (KV 4) := {y | Bay y}

omit [AxK.Theory] in
lemma Bay.round (h : Bay y) : Round y := core_round h.core

variable [Loom] [Dress] [Seat] [Voice.OK]

omit [AxK.Theory] [Aurora] [Aurora.OK] in
lemma perf : Voice.Performance := Voice.OK.chart_and_metric

-- From here we keep the local geometry block's common inputs
-- on deck lemmas. This is internal to assembling the nest.

set_option linter.unusedSectionVars false

lemma Deck.undo (h : Deck x) : B (V x) = x :=
  (perf.push_pull _ h.body).2

lemma Deck.bay (h : Deck x) : Bay (V x) :=
  ⟨(perf.push_pull _ h.body).1, h.undo.symm ▸ h⟩

lemma Bay.undo (h : Bay y) : V (B y) = y :=
  (perf.pull_push _ h.core).2

namespace Deck

lemma wall_pos (h : Deck x) : 0 < srad ((T).wall (V x)) := by
  rw [wall_rad h.bay.round.pos]
  exact chi_pos h.bay.round.pos

lemma close (h : Deck x) (px : Price p (srad x)) :
    Close (p + signal) x ((T).wall (V x)) := by
  have d := px.smul (perf.place _ h.body)
  rwa [smul_inv_smul₀ h.pos.ne', ksp_sub] at d

lemma chi_gap (h : Deck x) (px : Price p (srad x)) :
    Price (p + signal) (srad x - coreChi (V x)) := by
  have d := (h.close px).rad
  rwa [wall_rad h.bay.round.pos] at d

lemma chi_exact (h : Deck x) (px : ExactPrice p (srad x)) :
    ExactPrice p (coreChi (V x)) := by
  have d := px.sub ((h.chi_gap px.price).high (lt_add_of_pos_right _ signal_pos))
  rwa [sub_sub_cancel] at d

lemma core_exact (h : Deck x) (px : ExactPrice p (srad x)) :
    ExactPrice p (srad (V x)) :=
  let ⟨_, py⟩ := exists_exact h.bay.round.pos.ne'
  (chi_price py h.bay.round.two).uniq (h.chi_exact px) ▸ py

lemma dr_close (h : Deck x) : Price signal (dr x - dr ((T).wall (V x))) :=
  let ⟨_, px⟩ := exists_exact h.pos.ne'
  (h.close px.price).dr px.low h.wall_pos

lemma edge (h : Deck x) : Launch.edge 7 ≤ srad (V x) := by
  rcases le_total (r x) 5 with g|g
  · rw [edge7]
    karith [h.lower, perf.near _ h.body g]
  obtain ⟨p, px⟩ := exists_exact h.pos.ne'
  have e : srad x - coreChi (V x) ≤ srad x * 0.1 := by kgrow [h.pos, px, h.chi_gap px.price]
  rw [r, le_div_iff₀ size_pos] at g
  karith [e, g, chi_upper (V x), edge7_le, size_pos]

lemma near_exact (h : Deck x) (g : r x ≤ 10) : ExactPrice E (srad x) := by
  rw [r, div_le_iff₀ size_pos] at g
  kgrow [h.low, h.pos, g, size_ex]

lemma chi_through (h : Deck x) {u : K} (hu : K.pi/2 ≤ u) (hx : srad x ≤ u) :
    coreChi (V x) ≤ u := by
  rcases le_total (r x) 10 with g|g
  · exact le_trans (by kgrow [h.chi_exact (h.near_exact g)]) hu
  · exact (perf.away _ h.body g) ▸ hx

lemma through (h : Deck x) (hx : srad x ≤ K.pi/2) : srad (V x) ≤ 1 :=
  chi_unit.mp (h.chi_through le_rfl hx)

lemma core_roof (h : Deck x) : coreChi (V x) ≤ roof :=
  h.chi_through (le_add_of_nonneg_right (mon_pos _).le) h.le_roof

end Deck

lemma Bay.edge (h : Bay y) : Launch.edge 7 ≤ srad y := h.undo ▸ h.deck.edge

lemma Bay.roof (h : Bay y) : coreChi y ≤ roof := h.undo ▸ h.deck.core_roof

lemma Bay.max_rad (h : Bay y) : srad y ≤ 1 + mon (s 866) :=
  (chi_rim (mon_pos beam).le (by kgrow []) h.roof).trans
    (add_le_add (le_refl _) (by kgrow []))

lemma Bay.core_thick (h : Bay y) : disc beam y ⊆ coreWide := by
  intro z d
  have g := high_srad_sub d
  constructor
  · have e : srad y - srad z ≤ size * Aurora.gap / 2 := by
      kgrow [g.sub_symm, size_ex, exact_gap, size_pos, gap_pos]
    have i := h.edge
    rw [edge7, lip] at i
    rw [Launch.edge, Aurora.OK.gap]
    karith [e, i]
  · have p : Price beam (coreChi z - coreChi y) := by
      rw [coreChi, coreChi, ← mul_sub]
      zprice [g.price.arctan_sub]
    have e : coreChi z - coreChi y + mon beam ≤ mon (s 850) := by
      kgrow [p.add (Price.mon beam)]
    have i := h.roof
    rw [Tune.roof] at i
    rw [hi]
    karith [e, i]

lemma Bay.same_rad (h : Bay y) (e : srad x = srad y) :
    Bay x ∧ srad (B x) = srad (B y) := by
  have g : x ∈ coreWide := by
    obtain ⟨l, u⟩ := h.core
    constructor
    · rwa [e]
    · rwa [coreChi, e, ← coreChi]
  have i := perf.pull_push _ g
  have j : srad (B x) = srad (B y) := by
    apply perf.injective i.1 h.deck.body
    rw [← perf.radius_eq _ i.1, ← perf.radius_eq _ h.deck.body, i.2, h.undo, e]
  exact ⟨⟨g, h.deck.same j⟩, j⟩

/-! ## Jacobian control -/

omit [AxK.Theory] [Beacon] [Aurora] [Aurora.OK] [Voice] [Loom] [Dress] [Seat] [Voice.OK] in
lemma price_push_test {A : KMat 4 4} (h : ∀ v, Price 0 v → Price 0 (A *ᵥ v)) :
    Price 0 A := by
  intro i j
  have d := (h _ (single_price j)).apply i
  simpa using d

variable [ArcTheory] [ElemTheory]

lemma chief_gap (h : y ∈ coreWide) (hv : Price 0 v) :
    Price signal (Jac B y *ᵥ v - chief y v) := by
  have d := (perf.jac _ h).mulVec hv
  rw [Matrix.sub_mulVec, add_zero] at d
  exact d.sub_trans (((core_round h).wall_action hv).mono (by eprice []))

lemma push_jac (h : y ∈ coreWide) : Price 0 (Jac B y) := by
  refine price_push_test (fun v hv => ?_)
  have d := ((chief_gap h hv).mono signal_pos.le).add ((core_round h).chief_price hv)
  rwa [sub_add_cancel] at d

lemma push_back (h : y ∈ coreWide) (hv : Price 0 (Jac B y *ᵥ v)) :
    Price 0 v := by
  by_contra hn
  have vn : v ≠ 0 := by intro e; rw [e] at hn; exact hn .zero
  obtain ⟨q, hq⟩ := exists_exact vn
  have g : 0 < -q := neg_pos_of_neg (lt_of_not_ge (fun hz => hn (hq.price.mono hz)))
  have e := (ExactPrice.mon (-q)).smul hq
  rw [neg_add_cancel] at e
  have j := (Price.mon (-q)).smul hv
  rw [← Matrix.mulVec_smul, add_zero] at j
  have d := (j.high g).sub ((chief_gap h e.price).high signal_pos)
  rw [sub_sub_cancel] at d
  obtain ⟨_, hp, d⟩ := d
  exact hp.not_ge (((core_round h).chief_back d).le e.low)

lemma Bay.hol (h : Bay y) : Hol B (disc beam y) :=
  (perf.push.hol _ h.core).mono (disc_anti (by eprice []))

lemma Bay.near (h : Bay y) (d : x ∈ disc beam y) : Bay x where
  core := h.core_thick d
  deck := h.deck.near (carry h.hol (fun _ d => push_jac (h.core_thick d)) d)

lemma push_gate : Gate B harbor fleet where
  thick _ h := fun _ => Bay.near h
  maps := fun _ => Bay.deck
  lift := perf.push.liftsOn.mono (fun _ => Bay.core)
  hol _ := Bay.hol
  jac _ h := push_jac (Bay.core h)

lemma Deck.hol (h : Deck x) : Hol V (disc beam x) :=
  (perf.pull.hol _ h.body).mono (disc_anti (by eprice []))

lemma Deck.push_pull (h : Deck x) : Jac B (V x) * Jac V x = 1 := by
  rw [← jac_comp (h.hol.at_disc mem_disc_self) (push_gate.atZ h.bay), ← jac_id x]
  exact jac_congr ((eventually_high_nhdsZ beam).mono fun _ d => (h.near d).undo)

lemma pull_gate : Gate V fleet harbor where
  thick := fleet_thick
  maps := fun _ => Deck.bay
  lift := perf.pull.liftsOn.mono (fun _ => Deck.body)
  hol _ := Deck.hol
  jac _ h := by
    refine price_push_test (fun v hv => push_back (Deck.bay h).core ?_)
    rwa [Matrix.mulVec_mulVec, Deck.push_pull h, Matrix.one_mulVec]

/-! ## The calibrated chart -/

variable [Tide.GaugeTheory]

def chart : Weave where
  pull x := V (shift x)
  push x := unshift (B x)
  yaw := (T).yaw
  lam := (T).lam

lemma chart_pull : Gate chart.pull fleet harbor := pull_gate.comp shift_gate

lemma chart_push : Gate chart.push harbor fleet := unshift_gate.comp push_gate

lemma Deck.to_core (h : Deck x) : Bay (chart.pull x) := chart_pull.maps h

lemma Deck.inverse (h : Deck x) : chart.push (chart.pull x) = x := by
  change unshift (B (V (shift x))) = x
  rw [h.shifted.undo, h.toBrim.unshift_shift]

lemma Bay.inverse (h : Bay y) : chart.pull (chart.push y) = y := by
  change V (shift (unshift (B y))) = y
  rw [h.deck.toBrim.shift_unshift, h.undo]

lemma Deck.jac (h : Deck x) : Jac chart.pull x = Jac V (shift x) * Jac shift x :=
  jac_comp (f := shift) (g := V) (x := x) (shift_gate.atZ h) (pull_gate.atZ h.shifted)

lemma Bay.chief_gap' (h : Bay y) (hv : Price 0 v) :
    Price signal (Jac chart.push y *ᵥ v - chief y v) := by
  have e : Jac chart.push y = Jac unshift (B y) * Jac B y :=
    jac_comp (f := B) (g := unshift) (x := y) (push_gate.atZ h) (unshift_gate.atZ h.deck)
  have d := h.deck.unshift_jac.mulVec ((push_gate.jac _ h).mulVec hv)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, ← e] at d
  exact (d.mono (by eprice [])).sub_trans (chief_gap h.core hv)

namespace Deck

lemma pull_shift (h : rc ≤ r x) : chart.pull x = V x := congrArg V (shift_off h)

lemma time (h : Deck x) :
    Price signal (x 0 - chart.lam * chart.pull x 0) := by
  have d := h.shift_price.sub_symm.apply 0
  exact (d.mono (by eprice [])).sub_trans (perf.time _ h.shifted.body)

lemma pull_through (h : Deck x) (hx : srad x ≤ K.pi/2) :
    srad (chart.pull x) ≤ 1 := by
  apply h.shifted.through
  rcases le_total (srad x) 0.8 with a|a
  · exact (small_rev a (high_srad_sub h.shift_near)).trans (by karith [pi_l])
  · rwa [shift_off (off_far (by karith [a]))]

lemma wall (h : Deck x) (hx : 0.4 ≤ srad x) :
    chart.wall (chart.pull x) = x := by
  rw [pull_shift (off_far (by karith [hx]))]
  exact perf.wall _ h.body hx

lemma antipode (h : Deck x) : chart.pull (parity x) = parity (chart.pull x) := by
  change V (shift (parity x)) = _
  rw [shift_even h.toBrim.land]
  exact perf.antipode _ h.shifted.body

end Deck

/-! ## Clock period -/

variable {j : K}

lemma screw_period (hj : IntK j) (x) :
    Voice.screw (j * Dress.D) x = shiftT (j * clocks.period) x := by
  have t : j * Dress.D * (T).short = j * clocks.period := by
    change _ = j * ((T).lam * (Dress.D*K.pi))
    rw [short]
    karith
  have a : j * Dress.D * (T).angle = (j * ((T).yaw * Dress.D / 2)) * (2*K.pi) := by
    rw [angle]; karith
  rw [Voice.screw, t, a, rot_period (hj.mul perf.closure)]

variable [DressBasic]

lemma Dress_int : IntK Dress.D := by
  have d := DressBasic.timing.even.add DressBasic.timing.even
  rwa [add_halves] at d

lemma Deck.period_shift (h : Deck x) (hj : IntK j) :
    shift (shiftT (j * clocks.period) x) = shiftT (j * clocks.period) (shift x) := by
  rw [← screw_period hj, ← screw_period hj]
  exact shift_screw h.toBrim.land _ (hj.mul Dress_int)

lemma Deck.pull_period (h : Deck x) (hj : IntK j) :
    chart.pull (shiftT (j * clocks.period) x) = shiftT (j * loop) (chart.pull x) := by
  change V (shift _) = _
  rw [h.period_shift hj]
  exact perf.deck _ h.shifted.body _ hj

end

/-!
# The compactifying factor and pocket motions
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

variable {x y : KV 4}

/-! ## A safe denominator -/

lemma kZ_lift [AxK.Theory] : Lifts kZ := by
  simp only [show kZ = _ from funext kZ_scale]
  simp only [scale]
  exact ((LiftsOn.const _).div ((LiftsOn.const _).add (model_srad.lifts.pow _))
    (fun _ _ => (denom_pos _).ne')).sub (.const _)

lemma kZ_price (x : KV 4) : Price 0 (kZ x) := by rw [← cos_chi]; exact Price.cos _

def safe (z : K) := z + 2 * K.smoothTransition (2 - 4*z)

lemma safe_eq {z} (h : 0.5 ≤ z) : safe z = z := by
  rw [safe, K.smoothTransition.zero_of_nonpos (by karith [h]), mul_zero, add_zero]

lemma safe_ex (x : KV 4) : ExactPrice 0 (safe (kZ x)) := by
  have e : 0.25 ≤ safe (kZ x) := by
    rcases le_total (kZ x) 0.25 with h|h
    · rw [safe, K.smoothTransition.one_of_one_le (by karith [h]), kZ_scale]
      karith [scale_pos x]
    · rw [safe]
      karith [h, K.smoothTransition.nonneg (2-4*kZ x)]
  have p : Price 0 (safe (kZ x)) := by rw [safe]; zprice [kZ_price x, Price.smoothTransition (2-4*kZ x)]
  kgrow [p, e]

lemma safe_lift : Lifts safe :=
  .add .id (.mul (.const _) (.smoothTransition (.sub (.const _) (.mul (.const _) .id))))

lemma safe_arc [ElemTheory] {z : K → K} (a : Arc z) (p : ∀ t ∈ delta, Price 0 (z t)) :
    Arc (fun t => safe (z t)) :=
  a.add (.mul (.const _)
    (((Arc.const _).sub (.mul (.const _) a)).smoothTransition (fun t ht => by
      zprice [p t ht, p 0 zero_mem_delta])))

lemma kZ_arc [ArcTheory] {z : K → KV 4}
    (a : Arc z) (p : ∀ t ∈ delta, Price 0 (srad (z t))) :
    Arc (fun t => kZ (z t)) := by
  have e t (ht : t ∈ delta) : ExactPrice 0 (1 + ksp (z t) ⬝ᵥ ksp (z t)) := by
    have h : 0 ≤ ksp (z t) ⬝ᵥ ksp (z t) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [← K.sq_sqrt h, ← srad]
    zprice +sign [p t ht]
  exact ((Arc.const _).div ((Arc.const _).add (a.ksp.dotZ a.ksp))
    (fun _ h => (e _ h).price) (e 0 zero_mem_delta).low).sub (.const _)

/-! ## Ratio -/

variable [AxK.Theory] [Aurora] [Beacon] [Voice] [Tide.GaugeTheory]
variable [Aurora.OK] [Loom] [Dress] [Seat] [Voice.OK] [ArcTheory] [ElemTheory]

-- Again internal lemmas in common context.

set_option linter.unusedSectionVars false

local notation "V" => Voice.chart.pull
local notation "A" => chart.pull

namespace Deck

lemma gap (h : Deck x) : Price signal (srad x - coreChi (A x)) := by
  have d := price_srad_sub h.shift_price
  exact (d.sub_symm.mono (by eprice [])).sub_trans
    ((h.shifted.chi_gap h.shifted.price).mono (by karith))

lemma mismatch (h : Deck x) : Price signal (omega x - kZ (A x)) := by
  rw [← cos_chi]
  exact h.gap.cos_sub

lemma rosy (h : Deck x) (g : srad x ≤ 0.2) : 0.5 ≤ kZ (A x) := by
  have d := small_const h.mismatch signal_pos
  rw [omega] at d
  karith [d, h.pos, g, h.pos*g, (abs_le.mp (K.abs_one_sub_cos_le (srad x))).2]

lemma rose_eq (h : Deck x) (g : 0.2 ≤ srad x) : omega x = kZ (A x) := by
  have d : 10 ≤ r x := by rw [r, le_div_iff₀ size_pos]; kgrow [g, size_ex]
  rw [omega, pull_shift (off_far (by karith [g])), perf.away _ h.body d, cos_chi]

lemma conformal (h : Deck x) : omega x = chart.ratio x * kZ (A x) := by
  rw [ratio]
  split
  · rename_i g
    exact (div_mul_cancel₀ _ (by karith [h.rosy g])).symm
  · rename_i g
    rw [one_mul]
    exact h.rose_eq (le_of_not_ge g)

lemma factor_eq (h : Deck x) :
    chart.ratio x = 1 + (omega x - kZ (A x)) / safe (kZ (A x)) := by
  rw [ratio]
  split
  · rename_i g
    rw [safe_eq (h.rosy g), sub_div, div_self (by karith [h.rosy g]), add_sub_cancel]
    rfl
  · rename_i g
    rw [h.rose_eq (le_of_not_ge g), sub_self, zero_div, add_zero]

lemma factor_price (h : Deck x) : Price signal (chart.ratio x - 1) := by
  have d := h.mismatch.mul (safe_ex (A x)).low.inv
  rw [h.factor_eq, add_sub_cancel_left, div_eq_mul_inv]
  exact d.mono (by karith)

lemma unit (h : Deck x) : ExactPrice 0 (chart.ratio x) :=
  unit_ex h.factor_price signal_pos

lemma away (h : Deck x) (g : 0.01 ≤ z x) :
    0.001 ≤ kZ (A x) ∧ srad (A x) ≤ 0.999 := by
  have d := small_const h.gap.neg signal_pos
  rw [z] at g
  have u : srad (A x) ≤ 1 := h.pull_through (by karith [g])
  have e := K.abs_arctan_sub_arctan_le 1 (srad (A x))
  rw [K.arctan_one, abs_of_nonneg (sub_nonneg.mpr u)] at e
  rw [coreChi] at d
  have v : srad (A x) ≤ 0.996 := by karith [d, g, (abs_le.mp e).2]
  refine ⟨?_, by karith [v]⟩
  rw [kZ_scale, scale, le_sub_iff_add_le, le_div_iff₀ (denom_pos _)]
  karith [v, v*(srad_nonneg (A x))]

end Deck

lemma ratio_lift : LiftsOn chart.ratio fleet := by
  have u : LiftsOn omega fleet :=
    (model_srad.lifts.mono (Set.subset_univ fleet)).cos
  have g := kZ_lift.comp chart_pull.lift (fun _ _ => trivial)
  exact ((LiftsOn.const 1).add ((u.sub g).div (safe_lift.comp g (fun _ _ => trivial))
    (fun _ _ => (safe_ex _).ne_zero))).congr (fun _ h => (Deck.factor_eq h).symm)

lemma ratio_arc {z : K → KV 4}
    (m : ∀ t ∈ delta, Deck (z t))
    (r : Arc (fun t => srad (z t)))
    (a : Arc (fun t => A (z t))) :
    Arc (fun t => chart.ratio (z t)) := by
  have u : Arc (fun t => omega (z t)) :=
    r.cos fun _ ht => (m _ ht).price.sub (m _ zero_mem_delta).price
  have b := kZ_arc a fun _ ht => (m _ ht).to_core.round.rad
  exact ((Arc.const 1).add ((u.sub b).div (safe_arc b (fun _ _ => kZ_price _))
    (fun _ _ => (safe_ex _).price) (safe_ex _).low)).congr
      (fun _ ht => (m _ ht).factor_eq.symm)

lemma ratio_regular : RegularZ beam chart.ratio fleet where
  lifts := ratio_lift.mono (fun _ ⟨_, h, d⟩ => Deck.near h d)
  hol x h _ a m := ratio_arc (fun _ ht => Deck.near h (m ht))
    (hol_srad ((Deck.toBrim h).low.mono (by eprice [])) a m)
    (chart_pull.hol x h a m)

/-! ## Metric identity -/

def suit := chart.weft (Launch.central Dress.z₀)

variable {ρ : ℝ}

lemma Here.le (h : Here ρ x) : srad x ≤ 0.2 := by kgrow [h.ex, h.lower]

lemma factors (u : Here ρ x) :
    chart.factor x =
      wrap x * ((wrap (shift x))⁻¹ * Voice.chart.factor (shift x)) := by
  rw [factor, factor, ratio, ratio, ite_eq_left u.le, ite_eq_left u.shifted.le, div_pow, div_pow]
  change wrap x / kZ (A x)^2 = _ * (_ * (wrap (shift x) / kZ (A x)^2))
  rw [← mul_div_assoc, inv_mul_cancel₀ u.shifted.wrap_ex.ne_zero, mul_one_div]

lemma Deck.compact (h : Deck x) (u : Here ρ x) : suit x = compact x := by
  simp only [suit, Tune.compact, phys, Voice.g, weft, h.jac, Matrix.transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  rw [factors u, mul_smul, mul_smul]
  rfl

lemma suit_off (h : ∀ᶠ y in nhdsZ x, rc ≤ r y) :
    suit x = Voice.g x := by
  have e := h.mono fun _ => Deck.pull_shift
  simp only [suit, Voice.g, weft, factor, ratio, jac_congr e, of_eventually_nhdsZ e]

/-! ## Pocket motions -/

/-- Used at compact radii at most 4.5 (with a little extra room). -/
structure Locker (x : KV 4) : Prop extends Deck x where
  short : ∀ t : K, High fender (t - srad x) → t ≤ size * 4.9

lemma Deck.lock (h : Deck x) (g : r x ≤ 4.5) : Locker x where
  toDeck := h
  short t d := by
    rw [r, div_le_iff₀ size_pos] at g
    have a : t - srad x ≤ 0.1 * size := by kgrow [d, size_ex, size_pos]
    karith [a, g, size_pos]

namespace Locker

lemma five (h : Locker x) : r x ≤ 5 :=
  (div_le_iff₀ size_pos).mpr ((h.short _ (high_srad_sub mem_disc_self)).trans
    (by karith [size_pos]))

lemma here (h : Locker x) : Here E x :=
  h.toBrim.here (h.near_exact (h.five.trans (by karith)))
    (h.five.trans (by kgrow [rc_ex, rc_pos]))

lemma change (h : Locker x) (d : High fender (srad y - srad x)) : Locker y where
  toDeck := h.fender_move (h.here.le.trans (by karith)) d
  short t f := h.short t (f.sub_trans d)

lemma moved {θ} (h : Locker x) (m : Move E x θ y) : Locker y := h.change m.radial

lemma shifted (h : Locker x) : Locker (shift x) :=
  h.change (high_srad_sub h.shift_near)

lemma radius (h : Locker x) : srad x = 2 * srad (V x) :=
  perf.near _ h.body h.five

lemma bowl (h : Locker x) : A x ∈ Launch.bowl := by
  have g := h.shifted.five
  rw [r, div_le_iff₀ size_pos, h.shifted.radius] at g
  exact shell_iff.mpr ⟨h.to_core.edge, show srad (V (shift x)) ≤ _ from by karith [g, size_pos]⟩

lemma voice_fly (h : Locker x) : Fly E x V :=
  fly_of_band h.here (perf.pull_wide _ h.here.body h.five)

lemma pull_fly (h : Locker x) : Fly E x A :=
  fun _ _ fl => h.voice_fly (fl.shifted h.here)

lemma jac_fly (h : Locker x) : Fly E x (Jac A) :=
  h.pull_fly.jac E_pos

lemma ratio_fly (h : Locker x) : Fly E x chart.ratio :=
  fun _ _ fl => ratio_arc (fun _ ht => (h.moved (fl.move _ ht)).toDeck)
    (h.here.srad_fly fl) (h.pull_fly fl)

lemma reset (h : Locker x) (t : K) : Locker (ktx t (ksp x)) :=
  h.change (by rw [srad, ksp_ktx, ← srad, sub_self]; exact .zero)

lemma time_same (h : Locker x) (k : Locker y) (e : x 0 = y 0) : V x 0 = V y 0 :=
  perf.time_only _ h.here.body _ k.here.body h.five k.five e

lemma slot (h : Locker x) (k : Locker y) (t : High pitch (y 0 - x 0)) :
    High pitch (V y 0 - V x 0) := by
  let f s := s - chart.lam * V (ktx s (ksp x)) 0
  have a : Hol f (disc (c 190) (x 0)) := by
    intro z u m
    have fl : Flight E x (fun _ => 0) (fun i => ktx (z i) (ksp x)) :=
      ⟨.const _, u.ktx (.const _), fun _ d =>
        ⟨.zero, m d, by rw [neg_zero, rot_zero, ksp_ktx, sub_self]; exact .zero⟩⟩
    exact u.sub (.mul (.const _) ((h.voice_fly fl).apply 0))
  have l := a.priceLip_disc (p := signal) (fun s _ => perf.time _ (h.reset s).body)
  have w := (l.high (t.mono (by eprice [])) mem_disc_self t).mono
    (by eprice [] : pitch ≤ _)
  unfold f at w
  rw [(h.reset _).time_same k rfl, ktx_ksp, sub_sub_sub_comm, ← mul_sub] at w
  have e := t.sub w
  rw [sub_sub_cancel] at e
  have ex : ExactPrice 0 chart.lam := lam_ex
  have g := ex.low.inv.mul_high e
  rwa [inv_mul_cancel_left₀ ex.ne_zero, neg_zero, zero_add] at g

lemma slot' (h : Locker x) (k : Locker y) (t : High pitch (y 0 - x 0)) :
    High pitch (A y 0 - A x 0) :=
  h.shifted.slot k.shifted
    (((k.shift_price.apply 0).high (by eprice [])).sub_trans
      (t.sub_trans ((h.shift_price.apply 0).high (by eprice [])).sub_symm))

lemma facing (h : Locker x) (θ : K) (hp : Price signal (twist (A x) - θ)) :
    Price signal (dr x - rot θ (dr (A x))) := by
  have d : Price signal (dr x - dr (shift x)) :=
    Close.dr (show Close (E+signal) x (shift x) from
      h.shift_price.sub_symm.ksp.mono (by eprice [])) h.low h.shifted.pos
  have g := d.sub_trans h.shifted.dr_close
  rw [wall_dr h.shifted.bay.round.pos] at g
  exact g.sub_trans (angle_move signal_pos hp (price_dr _))

lemma radius_gap (h : Locker x) : High fender (srad x - 2*srad (A x)) := by
  change High _ (_ - 2 * srad (V (shift x)))
  rw [← h.shifted.radius]
  exact (high_srad_sub h.shift_near).sub_symm

lemma yaw_angle {θ} (h : Locker x) (m : Move E x θ y) (t : High pitch (y 0 - x 0)) :
    High W (dr (A y) - dr (rot θ (A x))) := by
  have k := h.moved m
  have d : High W (rot (-θ) (dr y) - dr x) := by
    rw [← dr_rot]
    obtain ⟨p, hp, mp⟩ := m.space
    have g : Close p x (rot (-θ) y) := mp.sub_symm
    rw [show p = E+(p-E) by karith] at g
    have e := g.dr (p := E) (q := p-E)
    have s : 0 < srad (rot (-θ) y) := by rw [srad_rot]; exact k.pos
    exact ((e h.low s).high (by eprice [hp])).sub_symm
  let z := twist (A x)
  have dy := k.facing z ((twist_price (h.slot' k t).price).mono (by eprice []))
  have dx := h.facing z (by dsimp [z]; rw [sub_self]; exact .zero)
  have a := price_rot (-θ) dy.sub_symm
  rw [rot_sub] at a
  have b := ((a.high (by eprice [])).sub_trans d).sub_trans (dx.high (by eprice []))
  obtain ⟨p, hp, b⟩ := b
  have j := price_rot (θ-z) b
  rw [rot_sub, ← rot_add, ← rot_add, ← rot_add,
    show θ-z + -θ + z = 0 by karith, sub_add_cancel, rot_zero, ← dr_rot] at j
  exact j.high hp

lemma sky_move {θ} (h : Locker x) (m : Move E x θ y) (t : High pitch (y 0 - x 0)) :
    High fender (ksp (A y) - ksp (rot θ (A x))) := by
  have k := h.moved m
  have pos : 0 < srad (rot θ (A x)) := by rw [srad_rot]; exact h.to_core.round.pos
  have drad := k.radius_gap.sub_symm.sub_trans (m.radial.sub_trans h.radius_gap)
  rw [← mul_sub] at drad
  have e : High fender (srad (A y) - srad (A x)) := by zprice [drad]
  have v := (h.yaw_angle m t).ksp
  rw [ksp_sub, ← sdir_eq, ← sdir_eq] at v
  have r : Price E (srad (A y)) := (k.shifted.core_exact k.shifted.here.ex).price
  have j := r.smul_high v
  have d := e.smul_price (dir_price (rot θ (A x)))
  rw [smul_sub] at j
  rw [add_zero, sub_smul] at d
  rw [← spatial pos, ← spatial k.to_core.round.pos, srad_rot]
  exact j.sub_trans d

end Locker

open Launch

variable {d : K × K × KV 3}

lemma flight (h : Locker x) (g : d ∈ Aria.motion) : Move E x d.2.1 (Voice.path x d) where
  theta := g.2.1
  time := by
    change High _ (x 0 + _ - x 0)
    rw [add_sub_cancel_left]
    exact g.1.mono (by eprice [])
  space := by
    rw [Voice.path, rot_neg_rot, ksp_ktx, add_sub_cancel_left]
    exact h.here.ex.price.smul_high g.2.2

lemma Locker.on_path {α : Type} [Arcs α] {f : KV 4 → α}
    (h : Locker x) (a : Fly E x f) :
    Hol (fun d => f (Voice.path x d)) Aria.motion := by
  intro z hz m
  refine a ⟨hz.snd.fst, ?_, fun _ ht => flight h (m ht)⟩
  exact rot_arc hz.snd.fst (.ktx (.add (.const _) hz.fst)
    (.add (.const _) (.smul (.const _) hz.snd.snd))) (z := 0)
    (fun _ ht => by rw [mem_disc, sub_zero]; exact (m ht).2.1.mono (by eprice []))

lemma rot_space (θ : K) (x : KV 4) :
    ksp (rot θ (ktx 0 (ksp x))) = ksp (rot θ x) := by
  rw [show ktx 0 (ksp x) = shiftT (-x 0) x from by rw [shiftT, add_neg_cancel],
    rot_shiftT, ksp_shiftT]

variable [Lens]

lemma roll_gap (l : Price signal (Lens.tri - 1)) (p : Price E (ksp y)) (θ : K) :
    Price (signal + E) (rollLens θ (ksp y) - ksp (rot θ y)) := by
  have u : Price signal (Lens.triᵀ - 1) := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub]
    exact fun _ _ => l _ _
  have v := u.mulVec p
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at v
  have a : Price E (Lens.triᵀ *ᵥ ksp y) :=
    from_sub (v.mono (le_add_of_nonneg_left signal_pos.le)) p
  have g := l.mulVec (price_rot θ (Price.zero.ktx a)).ksp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at g
  refine g.sub_trans ?_
  rw [← rot_space θ y, ← ksp_sub, ← rot_sub, ← ktx_sub, sub_self]
  exact (price_rot _ (Price.zero.ktx v)).ksp

def ticket (x : KV 4) (d : K × K × KV 3) : K × K × KV 3 :=
  let y := A x
  let z := A (Voice.path x d)
  (z 0 - y 0, d.2.1, size⁻¹ • (ksp z - rollLens d.2.1 (ksp y)))

lemma ticket_eq (x d) : pose (A x) (ticket x d) = A (Voice.path x d) := by
  simp only [pose, ticket]
  rw [smul_inv_smul₀ size_pos.ne', add_sub_cancel, add_sub_cancel, ktx_ksp]

lemma ticket_maps (l : Price signal (Lens.tri - 1)) (h : Locker x) :
    Set.MapsTo (ticket x) Aria.motion poseSet := by
  intro d g
  have m := flight h g
  have t : High pitch (Voice.path x d 0 - x 0) := by
    change High _ (_ + _ - _)
    rw [add_sub_cancel_left]
    exact g.1
  refine ⟨h.slot' (h.moved m) t, g.2.1.mono (by eprice []), ?_⟩
  have p : Price E (ksp (A x)) :=
    price_srad_iff.mp (h.shifted.core_exact h.shifted.here.ex).price
  have a := (h.sky_move m t).sub_trans
    (((roll_gap l p _).high (by eprice [])).sub_symm)
  rw [Aurora.OK.gap]
  exact (size_ex.low.inv.smul_high a).mono (by eprice [])

lemma ticket_hol (h : Locker x) : Hol (ticket x) Aria.motion := by
  intro z hz m
  have r : Arc (fun t => rollLens (z t).2.1 (ksp (A x))) := by
    unfold rollLens
    exact fun _ => (Arc.const _).dotZ (rot_arc hz.snd.fst (.const _) (z := 0)
      (fun _ ht => by rw [mem_disc, sub_zero]; exact (m ht).2.1.mono (by eprice []))).ksp
  have a := h.on_path h.pull_fly hz m
  exact .pair ((a.apply 0).sub (.const _)) (.pair hz.snd.fst (.smul (.const _) (a.ksp.sub r)))

end

/-!
# Completing the calibrated booth

* Extending periodic fields to full periods.
* Finishing the calibration interface.
-/

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

abbrev quay : ℝ := s 874

variable {x y : KV 4}

def mole : K := size * (3 + 7.2*Aurora.gap)

def head : K := K.pi/2 + mon (s 870)

def slack (x : KV 4) : K :=
  (mon quay)⁻¹ * ((srad x - mole) * (head - srad x))

lemma slide_jac [ArcTheory] [AxK.Theory] {f : KV 4 → KV 4} {s t : K}
    (hx : HolAt f x) (hy : HolAt f (shiftT t x))
    (e : ∀ᶠ z in nhdsZ x, f (shiftT t z) = shiftT s (f z)) :
    Jac f (shiftT t x) = Jac f x := by
  have a : ∀ x t, HolAt (shiftT t) x := by
    intro x t
    refine ⟨0, ?_⟩
    intro _ a _
    have g := hol_shiftT ((Arc.const t).pair a) (fun _ _ => trivial)
    exact g
  have eq := jac_congr (f := fun z => f (shiftT t z)) (g := fun z => shiftT s (f z)) e
  rwa [jac_comp (a _ t) hy, jac_comp hx (a _ s), jac_shiftT, jac_shiftT, mul_one, one_mul] at eq

lemma mole_small : mole ≤ 0.1 := by
  rw [mole]; kgrow [size_ex, exact_gap]

lemma head_big : 1.5 ≤ head := by rw [head]; karith [pi_l, mon_pos (s 870)]

lemma deck_slack (h : 0 ≤ slack x) : Deck x := by
  rw [slack, mul_nonneg_iff_of_pos_left (inv_pos.mpr (mon_pos quay)), mul_nonneg_iff] at h
  rcases h with ⟨l, u⟩|⟨l, u⟩
  · refine Deck.of_bounds (Brim.of_lower ?_) (sub_nonneg.mp u)
    rw [mole] at l
    karith [l, size_pos*gap_pos]
  · exfalso
    karith [mole_small, head_big, l, u]

def birth : Set (KV 4) :=
  {x | size * mark ≤ srad x ∧ srad x ≤ K.pi/2 + 3 * mon hall}

/-- The slack also holds on a neighborhood of the realm. -/
lemma slack_ok [AxK.Theory] (h : x ∈ birth) (d : y ∈ disc quay x) : 1 ≤ slack y := by
  have l : size * Aurora.gap * 0.1 ≤ srad y - mole := by
    have a : srad x - srad y ≤ size * Aurora.gap * 0.1 := by
      kgrow [(high_srad_sub d).sub_symm, size_pos, gap_pos, size_ex, exact_gap]
    have b := h.1
    rw [mark] at b
    rw [mole]
    karith [a, b, size_pos*gap_pos]
  have u : mon (s 870) / 2 ≤ head - srad y := by
    have a : srad y - srad x ≤ mon (s 870) / 4 := by kgrow [high_srad_sub d]
    have b : 3*mon hall ≤ mon (s 870) / 4 := by kgrow []
    rw [head]
    karith [a, b, h.2]
  rw [slack, ← div_eq_inv_mul, one_le_div (mon_pos quay)]
  exact le_trans (by kgrow [size_pos, gap_pos, size_ex, exact_gap])
    (mul_le_mul l u (by karith [mon_pos (s 870)])
      (le_trans (by karith [size_pos*gap_pos]) l))

variable [AxK.Theory]

lemma birth_deck : birth ⊆ fleet :=
  fun _ h => deck_slack (zero_le_one.trans (slack_ok h mem_disc_self))

lemma Deck.fold (h : Deck x) : foldSpace x = x := by
  have e := srad_sq x
  apply foldSpace_small
  intro i hi
  have a : x i ^ 2 ≤ srad x ^ 2 := by
    have p1 := sq_nonneg (x 1)
    have p2 := sq_nonneg (x 2)
    have p3 := sq_nonneg (x 3)
    rw [e]
    fin_cases i
    · exact (hi rfl).elim
    · exact (le_add_of_nonneg_right p2).trans (le_add_of_nonneg_right p3)
    · exact (le_add_of_nonneg_left p1).trans (le_add_of_nonneg_right p3)
    · exact le_add_of_nonneg_left (add_nonneg p1 p2)
  have b := sq_le_sq.mp a
  rw [abs_of_pos h.pos] at b
  karith [b, h.le]

lemma slack_move (h : Deck x) (d : y ∈ disc quay x) : Price 0 (slack y - slack x) := by
  have m : Price 0 mole := by rw [mole]; ezprice [exact_gap, size_ex]
  have n : Price 0 head := by rw [head]; ezprice []
  have g := h.near (disc_anti (by eprice []) d)
  have a := (high_srad_sub d).price
  have t : slack y - slack x =
      (mon quay)⁻¹ * ((srad y - srad x) * ((head - srad x) - (srad y - mole))) := by
    rw [slack, slack]; karith
  rw [t]
  exact ((ExactPrice.mon _).low.inv.mul
    (a.mul ((n.sub h.price).sub (g.price.sub m)))).mono (by karith)

lemma mask_hol [ElemTheory] (h : Deck x) :
    Hol (fun x => K.smoothTransition (slack x)) (disc quay x) := by
  intro z az mz
  have r := hol_srad (h.low.mono (by eprice [])) az mz
  have a : Arc (fun t => slack (z t)) :=
    .mul (.const _) ((r.sub (.const _)).mul ((Arc.const _).sub r))
  exact a.smoothTransition (fun _ ht => (slack_move h (mz ht)).sub_trans
    (slack_move h (mz zero_mem_delta)).sub_symm)

lemma slack_lift : Lifts slack :=
  let r := model_srad.lifts
  .mul (.const _) ((r.sub (.const _)).mul ((LiftsOn.const _).sub r))

section Pack
variable {α : Type} [AddCommGroup α] [Module K α] {f : KV 4 → α}

def dock (f : KV 4 → α) (x : KV 4) :=
  K.smoothTransition (slack x) • f x

def cache (f : KV 4 → α) (x : KV 4) := dock f (foldSpace x)

omit [AxK.Theory] in
lemma dock_zero (h : slack x < 0) : dock f x = 0 := by
  rw [dock, K.smoothTransition.zero_of_nonpos h.le, zero_smul]

lemma cache_thick (f : KV 4 → α) (h : x ∈ birth) (d : y ∈ disc quay x) :
    cache f y = f y := by
  have e := slack_ok h d
  rw [cache, (deck_slack (zero_le_one.trans e)).fold, dock,
    K.smoothTransition.one_of_one_le e, one_smul]

lemma cache_eq (f : KV 4 → α) (h : x ∈ birth) : cache f x = f x :=
  cache_thick _ h mem_disc_self

variable {R : Type} [Reps α R] [Prices α] [Arcs α] [Cart α]
variable [AddCommGroup R] [Module ℝ R] [RepsCart α R]

lemma dock_lift (l : LiftsOn f fleet) : Lifts (dock f) := by
  obtain ⟨g, h⟩ := slack_lift
  obtain ⟨k, m⟩ := l
  refine ⟨fun x => Real.smoothTransition (g x) • k x, fun x _ _ hx => ?_⟩
  have w := h (Set.mem_univ x) hx
  rcases le_or_gt 0 (slack x) with u|u
  · exact w.smoothTransition.smul (m (deck_slack u) hx)
  rw [dock_zero u]
  refine Reads.zero.congr ?_
  exact (w.ev_lt Reads.zero u).mono fun e => by
    dsimp only at e ⊢
    rw [Real.smoothTransition.zero_of_nonpos e.le, zero_smul]

theorem store [ArcTheory] [ElemTheory] (b : Ticks K)
    (p : ∀ x, Deck x → Price 0 (f x))
    (l : LiftsOn f fleet)
    {r : ℝ} (hr : quay ≤ r)
    (a : ∀ x, Deck x → Hol f (disc r x))
    (per : ∀ x, Deck x → ∀ j, IntK j → f (shiftT (j*b.period) x) = f x) :
    Stored 0 r b.spacePer (cache f) := by
  suffices h : Stored 0 r b.trueSpace (dock f) from
    h.wrap b.wrap_space ((by eprice [] : 0 ≤ quay).trans hr)
  refine ⟨?_, ?_, ?_, dock_lift l⟩
  · intro x
    rcases le_or_gt 0 (slack x) with u|u
    · exact ((Price.smoothTransition _).smul (p _ (deck_slack u))).mono (by karith)
    rw [dock_zero u]
    exact .zero
  · intro x
    by_cases h : Deck x
    · exact ((mask_hol h).mono (disc_anti hr)).smul (a _ h)
    refine (Hol.const 0).congr fun y d => (dock_zero (lt_of_not_ge (fun k => h ?_))).symm
    exact (deck_slack k).near
      (disc_anti ((by eprice [] : beam ≤ quay).trans hr) (mem_disc.mp d).sub_symm)
  · intro t ht x
    obtain ⟨j, hj, rfl⟩ := b.slides_trueSpace.mp ht
    let s := j*b.period
    have e : vec4 s 0 0 0 = s • dt := by
      funext i
      fin_cases i
      · exact (mul_one s).symm
      all_goals exact (mul_zero s).symm
    rw [e, ← shiftT_eq_add_smul]
    have d : slack (shiftT s x) = slack x := by rw [slack, srad_shiftT]; rfl
    rcases le_or_gt 0 (slack x) with u|u
    · rw [dock, dock, d]
      rw [show s = _ from rfl, per _ (deck_slack u) j hj]
    rw [dock_zero u, dock_zero (d.trans_lt u)]

end Pack

/-! ## Two fields on the deck -/

open Launch

def pole (x : KV 4) : KS2 := KSph.toSph (sdir x)

lemma pole_val (h : 0 < srad x) : (pole x).val = sdir x :=
  congrArg Subtype.val (KSph.toSph_val_self ⟨_, dir_dot h⟩)

lemma pole_lift : LiftsOn pole {x | 0 < srad x} := by
  obtain ⟨g, h⟩ := model_dr.lifts
  refine ⟨fun x => sph.toSph (sp (g x)), fun x hx _ h' => ?_⟩
  have e := (h hx h').ksp
  rw [← sdir_eq] at e
  exact e.toSph (by
    intro v; have d := dir_dot hx; rw [v, dotProduct_zero] at d; exact zero_ne_one d)

-- Again internal to calibration, we infer the common context.

set_option linter.unusedSectionVars false

variable [Aurora] [Beacon] [Voice] [Loom] [Dress] [Seat]
variable [Tide.GaugeTheory] [Aurora.Sound] [Aurora.OK] [Voice.OK]
variable [ArcTheory] [ElemTheory]

lemma pole_hol (h : Bay x) : Hol pole (disc beam x) := by
  intro z a m
  change Arc (fun t => (pole (z t)).val)
  refine (hol_dir ((core_low h.core).mono (by eprice [])) a m).congr fun _ ht => ?_
  exact (pole_val (h.near (m ht)).round.pos).symm

lemma pole_disc (h : Bay x) (d : y ∈ disc beam x) : pole y ∈ kBall 2 (pole x) := by
  change High 2 ((pole y).val - (pole x).val)
  have k := h.near d
  rw [pole_val k.round.pos, pole_val h.round.pos]
  have c : Close (E+3) y x := (mem_disc.mp d).price.ksp.mono (by eprice [])
  exact (c.dir (core_low k.core) h.round.pos).high (by karith)

variable [DressBasic] {j : K}

lemma Bay.push_period (h : Bay y) (hj : IntK j) :
    chart.push (shiftT (j * loop) y) = shiftT (j * clocks.period) (chart.push y) := by
  have dx : Deck (chart.push y) := chart_push.maps h
  have d := dx.pull_period hj
  rw [h.inverse] at d
  rw [← d]
  exact (dx.same (srad_shiftT _ _)).inverse

lemma Bay.jac_period (h : Bay y) (hj : IntK j) :
    Jac chart.push (shiftT (j * loop) y) = Jac chart.push y := by
  have k := (h.same_rad (srad_shiftT (j * loop) y)).1
  exact slide_jac (s := j * clocks.period) (chart_push.atZ h) (chart_push.atZ k)
    ((eventually_high_nhdsZ beam).mono fun _ d => (h.near d).push_period hj)

def timer (x : KV 4) := Jac chart.push (chart.pull x) *ᵥ dt

lemma timer_price (h : Deck x) : Price signal (timer x - dt) := by
  have d := h.to_core.chief_gap' price_dt
  rwa [chief_dt] at d

lemma timer_store [TransferTheory] [FilterTheory] :
    Stored 0 quay clocks.spacePer (cache timer) := by
  refine store clocks
    (fun _ h => from_sub ((timer_price h).mono signal_pos.le) price_dt)
    ?_ le_rfl ?_ ?_
  · have l := (lift_jac chart_push.lift chart_push.thick chart_push.hol).comp
      chart_pull.lift chart_pull.maps
    exact LiftsOn.pi fun i => LiftsOn.sum (s := Finset.univ)
      (fun j _ => (l.entry i j).mul (.const (dt j)))
  · intro x h
    have v := (hol_jac (chart_push.hol _ h.to_core)).comp
      (chart_pull.hol _ h) (chart_pull.pass h)
    have w : Hol timer (disc beam x) := fun _ a m => (v a m).mulVecZ (.const dt)
    exact w.mono (disc_anti (by eprice []))
  · intro x h j hj
    rw [timer, h.pull_period hj, h.to_core.jac_period hj]; rfl

variable [Lens]

def label (x : KV 4) :=
  chart.lam * (K.pi/2 - Lens.cut (pole (chart.pull x)))

lemma yWall_eq (h : Deck x) (g : 0.4 ≤ srad x) :
    clocks.yWall x = sdir (chart.pull x) := by
  rw [Ticks.yWall]
  have e := h.wall g
  generalize u : chart.pull x = y at *
  have b := h.to_core.round.pos
  rw [u] at b
  rw [← e]
  change sdir (rot (-chart.yaw * (chart.lam * y 0) / chart.lam)
    (rot (chart.yaw * y 0) (back y _ (coreChi y)))) = _
  have l : chart.lam ≠ 0 := lam_pos.ne'
  rw [mul_left_comm, mul_div_cancel_left₀ _ l, neg_mul, rot_neg_rot, back_dir b (chi_pos b)]

variable [Shade] [Spoke]

lemma label_store : Stored 0 quay clocks.spacePer (cache label) := by
  refine store clocks ?_ ?_ le_rfl ?_ ?_
  · intro x h
    change Price _ (Voice.chart.lam * _)
    exact (lam_ex.price.mul (Spoke.cut_price _).sub_symm).mono (by eprice [])
  · have l := pole_lift.comp chart_pull.lift (fun _ h => (Deck.to_core h).round.pos)
    exact .mul (.const _) (.sub (.const _) (Spoke.cut_regular.liftsOn.comp l (fun _ _ => trivial)))
  · intro x h
    have b := h.to_core
    have d := ((Spoke.cut_regular.hol _ trivial).comp (pole_hol b)
      (fun _ => pole_disc b)).comp (chart_pull.hol _ h) (chart_pull.pass h)
    exact (.mul (.const _) (.sub (.const _) d) : Hol label _).mono (disc_anti (by eprice []))
  · intro x h j hj
    rw [label, label, h.pull_period hj, pole, sdir, srad_shiftT, ksp_shiftT]; rfl

/-! ## Aria -/

@[instance_reducible]
def aria : Aria :=
  singing chart (cache label) (cache timer)

theorem aria_sound [TransferTheory] [FilterTheory] [GenericAPI.SizeTheory] :
    letI := aria
    Aria.Sound :=
  singing_sound (Spoke.tablet DressBasic.vol).sure chart (cache label) (cache timer)

section
attribute [local instance] aria

lemma realm : Aria.realm = birth := by
  have e : Aria.realm = clocks.Dom (-1) := rfl
  rw [e, Ticks.Dom, show (8 + (-1)/2:K) = 7.5 by karith, show (2 - -1:K) = 3 by karith]
  rfl

lemma born (h : x ∈ Aria.realm) : x ∈ birth := realm ▸ h

lemma platform (h : x ∈ Aria.realm) : Deck x := birth_deck (born h)

lemma pocket (h : x ∈ Aria.pocket) : Locker x :=
  (platform h.1).lock (h.2.trans (by karith))

lemma agrees (z : KV 4) (hz : z ∈ Aria.zone) (hx : macroAt (polar z) ∈ Aria.realm) :
    bandSky z = (polarJac z)ᵀ * suit (macroAt (polar z)) * polarJac z := by
  have r := rim_zone hz
  have m : mark ≤ z 2 := by
    rw [← r.rad]
    exact (le_div_iff₀' size_pos).mpr (born hx).1
  have u := r.above (le_trans (by rw [mark]; karith [gap_pos]) m)
  rw [band_agrees hz m, (platform hx).compact u.2]

end

theorem aria_ok :
    letI := aria
    Aria.OK := by
  let := aria
  have w : beam ≤ s 880 := by eprice []
  have m : Aria.realm ⊆ fleet := fun _ => platform
  have v : chart.pull '' Aria.realm ⊆ harbor := by
    rintro _ ⟨x, h, rfl⟩
    exact (platform h).to_core
  exact {
    yaw := rfl
    lam := rfl
    rate := rfl
    spin := rfl
    period := rfl
    beats := rfl
    start := rfl
    pitch := rfl
    halo := rfl
    agrees := agrees
    maps := fun _ h => shell_iff.mpr ⟨(platform h).to_core.edge, (platform h).to_core.max_rad⟩
    through := fun _ h k => shell_iff.mpr
      ⟨(platform h).to_core.edge, (platform h).pull_through k⟩
    wall := fun _ h => (platform h).wall
    away := fun _ h => (platform h).away
    pull_reg := (chart_pull.reg.weaken w).mono m
    push_reg := (chart_push.reg.weaken w).mono v
    ratio_reg := (ratio_regular.weaken w).mono m
    inverse := fun _ h _ d => ((platform h).near (disc_anti w d)).inverse
    antipode := fun _ h => (platform h).antipode
    deck := fun _ h _ => (platform h).pull_period
    pull_jac := fun _ h => chart_pull.jac _ (m h)
    push_jac := fun _ h => chart_push.jac _ ((platform h).to_core)
    conformal := fun _ h => (platform h).conformal
    unit := fun x h => by
      obtain ⟨l, u⟩ := unit_mem (platform h).factor_price signal_pos
      exact ⟨le_trans (by karith) l, u.trans (by karith)⟩
    to_bowl := fun _ h => (pocket h).bowl
    ratio_slow := fun _ h => (pocket h).on_path (pocket h).ratio_fly
    jac_slow := fun _ h => (pocket h).on_path (pocket h).jac_fly
    motion_lift := fun x h =>
      ⟨ticket x, ticket_maps (Spoke.tri_price.mono (by eprice [])) (pocket h),
        ticket_hol (pocket h), fun _ _ => (ticket_eq _ _).symm⟩
    label := fun x h u => by
      change cache label x = _ * (_ - Lens.cut (KSph.toSph (clocks.yWall x)))
      rw [cache_eq label (born h), yWall_eq (platform h) (le_trans (by karith) u)]
      rfl
    T := fun _ h => cache_eq timer (born h)
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.aria
  SmoothBranching.ADS.Ext.G.Tune.aria_sound SmoothBranching.ADS.Ext.G.Tune.aria_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune
