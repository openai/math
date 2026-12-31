module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed.Draft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard

/-!
# Mixed diagonal method (ADS hcell)

* Exact width and price accounting for diagonal `blot` and its inverse.
* `actor`: residual operator (scaled system minus diagonal).
* `irregular`: inversion and joint liftability by Neumann series,
  assuming `Desk.Rebate` (residual gain).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Pack Hunt
open scoped Matrix ComplexConjugate

/-!
## Bookkeeping of a diagonal operator

Still at a `Desk`. We pass to radiation coordinates each time
we apply the ray-wise multiplier `draft` (and its inverse).
The row tubes separate there (in retarded time) and have
a liftable decomposition even over varying words.

We thus also have an exact preconditioner, respecting tube
conditions at every required width. We prepare for a Neumann
argument in these coordinates with the supremum radiation price.
-/

section

open scoped Stitch

variable [Request] [Design] [Block] [Loom] [Through]

section

variable {p : ℝ} {s : RayRow} {g : Film}

omit [Through] [Loom] in
theorem screen_multiply (h : ScreenTube p s g) {f : K → K} (hf : Ribbon p f) :
    ScreenTube p s (fun x => f x.2.1 • g x) where
  lifts := (LiftsOn.id.snd.fst.post hf.lifts).smul h.lifts
  periodic t φ z k hk := by dsimp only; rw [hf.periodic _ hk,h.periodic t _ z hk]
  support t φ z hn := h.support _ _ _ fun hz => hn <| by rw [hz,smul_zero]
  hol x := by
    intro y ay my
    have a := hf.hol x.2.1 ay.snd.fst fun t ht => (my ht).2.fst
    exact (a.smul (h.hol x ay my)).congr (fun _ _ => smul_comm _ _ _)

end

namespace Desk
open scoped ZoomCalc.KGrow

variable (D : Desk)

/-- Pick the row of a radiation signal by retarded time. -/
def tag (w : Word) (t : K) : Bool :=
  decide (mon (1/2) < |t - D.C.time w|)

/-- Diagonal (false) and inverse (true). -/
def rate (w : Word) (e : Bool) (inv : Bool) (φ : K) : K :=
  if inv then (D.draft w e φ)⁻¹ else D.draft w e φ

def rateFilm (w : Word) (inv : Bool) : Film →ₗ[K] Film where
  toFun g x := D.rate w (D.tag w x.1) inv x.2.1 • g x
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' a g := funext fun z => smul_comm _ a (g z)

def film : Rad →ₗ[K] Film :=
  (radiationLinear D.frm).restrictScalars K

def read : Film →ₗ[K] Rad :=
  (unradiationLinear D.frm).restrictScalars K

def weighRow (w : Word) (inv : Bool) : Rad →ₗ[K] Rad :=
  D.read ∘ₗ D.rateFilm w inv ∘ₗ D.film

def blot (inv : Bool) : Sheaf →ₗ[K] Sheaf where
  toFun X w := D.weighRow w inv (X w)
  map_add' x y := funext fun w => map_add (D.weighRow w inv) (x w) (y w)
  map_smul' a g := funext fun w => map_smul (D.weighRow w inv) a (g w)

variable {p q : ℝ} {e : Bool} {w : Word}

theorem tier (hp : D.r ≤ p) (up : p ≤ auxTop) : Tier p :=
  ⟨D.ready.deck.tier.1.trans hp, by price [up]⟩

theorem buffered (he : e ≤ D.primary) (hp : D.r ≤ p) (up : p ≤ auxTop) :
    D.C.Buffered e p :=
  ⟨D.tier hp up,⟨_,D.basic,he⟩, D.ready.deck.valid.fits,D.ready.deck.drop.mono hp⟩

theorem width (hw : D.C.Positive w) (hp : D.r ≤ p) (up : p ≤ auxTop)
    (ok : w 0 = 0 ∨ D.C.Fits p) :
    D.v.ew w ≤ p ∧ ∀ b, RowGood p (D.C.row b w) := by
  have t := D.tier hp up
  unfold Venue.ew
  split
  next hw0 =>
    refine ⟨hp,fun b => ?_⟩
    rw [← Canopy.drop_row hw0]
    exact D.basic.drop.rowGood t (D.ready.deck.drop.mono hp)
      (Canopy.positive_drop.mpr ⟨hw,hw0⟩) b
  next hw0 =>
    have f := ok.resolve_left hw0
    exact ⟨((D.width_iff p).mp f).2 (hw.1.uses hw0).2.1, D.basic.rowGood t f hw⟩

theorem good_top (hw : D.C.Positive w) (e) : RowGood auxTop (D.C.row e w) :=
  D.basic.rowGood (D.tier D.ready.top le_rfl) D.ready.full hw e

/-- Single component at top. -/
structure Chip (w : Word) (e : Bool) (x : Rad) : Prop where
  index : D.Speck w e
  tube : Tube auxTop (D.C.row e w) x

variable {D} {x y : Rad} {b : Bool} {g : Film} {z : Polar}

namespace Speck
variable (h : D.Speck w e)
include h

theorem also (hb : b ≤ D.primary) : D.Speck w b :=
  ⟨h.pos,h.mix,hb⟩

theorem good : RowGood auxTop (D.C.row e w) := D.good_top h.pos _

theorem screen (u : ScreenTube auxTop (D.C.row e w) g) (hne : g z ≠ 0) :
    Price (D.r-2*D.A) (z.1 - (D.C.row e w).τ) ∧ Price (D.r-2*D.A) z.2.2 := by
  have s := u.support _ _ _ hne
  have l := D.row_freq h.pos.1 e 0
  have go {a} (ha : Price (-auxTop) ((D.C.row e w).F 0 * a)) :
      Price (D.r-2*D.A) a := by
    rw [← inv_mul_cancel_left₀ l.ne_zero a]
    exact (l.inv.price.mul ha).mono (by price [D.funds,D.ew w])
  exact ⟨go s.1,go s.2⟩

theorem tag_of {t} (pt : Price 0.8 (t - (D.C.row e w).τ)) : D.tag w t = e := by
  unfold tag
  cases e with
  | false =>
    rw [decide_eq_false_iff_not,not_lt]
    change |t - (D.C.row false w).τ| ≤ _
    kgrow [pt]
  | true =>
    rw [decide_eq_true_eq]
    have g := h.times (le_antisymm le_top h.ext)
    change mon _ < |t - (D.C.row false w).τ|
    rw [← sub_add_sub_cancel t (D.C.row true w).τ]
    kgrow [g,pt]

theorem mark (u : ScreenTube auxTop (D.C.row e w) g) (hne : g z ≠ 0) :
    D.tag w z.1 = e :=
  h.tag_of ((h.screen u hne).1.mono (by price [D.budget]))

theorem apply_rate (u : ScreenTube auxTop (D.C.row e w) g) (inv z) :
    D.rateFilm w inv g z = D.rate w e inv z.2.1 • g z := by
  change D.rate w (D.tag w z.1) _ _ • g z = _
  by_cases hz : g z = 0
  · rw [hz,smul_zero,smul_zero]
  rw [h.mark u hz]

variable [Mill]

theorem ribbon (inv) : Ribbon (D.v.ew w) (D.rate w e inv) := by
  cases inv
  · exact h.draft_band
  · exact ribbon_inv h.draft_band h.exact_draft

omit [Mill] in
theorem half (inv φ) : D.rate w e inv (φ+K.pi) = D.rate w e inv φ := by
  unfold rate; rw [h.draft_half]

theorem price_rate (inv : Bool) (φ) :
    Price (if inv then 0 else -1) (D.rate w e inv φ) := by
  cases inv
  · exact (h.exact_draft φ).price.mono (by dsimp; price [D.budget,D.ew w])
  · exact (h.exact_draft φ).inv.price.mono (by dsimp; price [D.ew w])

variable [TubeTheory]

theorem weigh_width (hs : RowGood p (D.C.row e w)) (lo : D.v.ew w ≤ p) (up : p ≤ auxTop)
    (hx : Tube p (D.C.row e w) x) (inv) :
    Tube p (D.C.row e w) (D.weighRow w inv x) ∧
    D.film (D.weighRow w inv x) = D.rateFilm w inv (D.film x) := by
  have u : ScreenTube p (D.C.row e w) (D.film x) := hx.radiation hs
  have a : ScreenTube p (D.C.row e w) (D.rateFilm w inv (D.film x)) := by
    rw [funext (h.apply_rate (u.mono up) inv)]
    exact screen_multiply u ((h.ribbon inv).mono lo)
  exact ⟨a.unradiation hs,hs.tubeRules.radiation_unradiation a⟩

end Speck

namespace Chip
variable (h : D.Chip w e x)
include h

theorem smul (a : K) : D.Chip w e (a • x) :=
  ⟨h.index, Tube.locus.smulK h.tube a⟩

theorem good : RowGood auxTop (D.C.row e w) := h.index.good

theorem ess : ess x := h.tube.ess

variable [TubeTheory]

theorem flip : D.Chip w e (rflip x) := ⟨h.index,h.tube.rflip h.good⟩

theorem band : RadBand auxTop x := h.tube.rad h.good

theorem screen : ScreenTube auxTop (D.C.row e w) (D.film x) :=
  h.tube.radiation h.good

theorem read : D.read (D.film x) = x := h.good.tubeRules.unradiation_radiation h.tube

theorem tag (hne : D.film x z ≠ 0) : D.tag w z.1 = e :=
  h.index.mark h.screen hne

theorem pay (px : Price q (D.film x)) : Price (q-20) x := by
  rw [← h.read]
  exact (h.good.tubeRules.price_unradiation h.screen px).mono (by price [])

variable [Mill]

theorem weigh (inv) : D.Chip w e (D.weighRow w inv x) :=
  ⟨h.index,(h.index.weigh_width h.good (D.ew w).2 le_rfl h.tube inv).1⟩

theorem film_weigh (inv) :
    D.film (D.weighRow w inv x) = D.rateFilm w inv (D.film x) :=
  (h.index.weigh_width h.good (D.ew w).2 le_rfl h.tube inv).2

theorem film_weigh_apply (inv z) :
    D.film (D.weighRow w inv x) z = D.rate w e inv z.2.1 • D.film x z := by
  rw [h.film_weigh]
  exact h.index.apply_rate h.screen ..

theorem weigh_twice (inv) :
    D.weighRow w (!inv) (D.weighRow w inv x) = x := by
  apply (((h.weigh inv).weigh (!inv)).read.symm.trans ?_)
  refine Eq.trans ?_ h.read
  apply congrArg D.read
  funext z
  rw [(h.weigh inv).film_weigh_apply,h.film_weigh_apply]
  have nz := (h.index.low_draft z.2.1).ne_zero
  cases inv
  · exact inv_smul_smul₀ nz _
  · exact smul_inv_smul₀ nz _

omit [Mill] in
theorem film_flip (t φ z j) :
    D.film (rflip x) (t,φ,z) j = D.film x (t,φ+K.pi,-z) j.rev :=
  radiation_rflip _ h.ess.helic ..

theorem flip_weigh (inv) :
    rflip (D.weighRow w inv x) = D.weighRow w inv (rflip x) := by
  refine (h.weigh inv).flip.read.symm.trans (Eq.trans ?_ (h.flip.weigh inv).read)
  apply congrArg D.read
  funext ⟨t,φ,z⟩ j
  rw [(h.weigh inv).film_flip,h.film_weigh_apply,h.flip.film_weigh_apply]
  dsimp only [Pi.smul_apply]
  rw [h.index.half,h.film_flip]

end Chip

/-- Aggregate mixed packet (at most two chips). -/
def Sheet (D : Desk) (w) (x : Rad) :=
  x ≠ 0 → D.Speck w false ∧ D.C.Tube D.primary auxTop w x

/-- Component, extracted in radiation coordinates. -/
def scrap (D : Desk) (w : Word) (e : Bool) : Rad →ₗ[K] Rad :=
  let gate : Film →ₗ[K] Film := {
    toFun g z := if D.tag w z.1 = e then g z else 0
    map_add' _ _ := by funext z; dsimp only [Pi.add_apply]; split <;> simp
    map_smul' _ _ := by
      funext z; dsimp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp
  }
  D.read ∘ₗ gate ∘ₗ D.film

theorem Chip.scrap [TubeTheory] (h : D.Chip w e x) (b) :
    D.scrap w b x = if e = b then x else 0 := by
  have a : (fun z => if D.tag w z.1 = b then D.film x z else 0) =
      if e = b then D.film x else 0 := by
    funext z
    by_cases hz : D.film x z = 0
    · split <;> split <;> simp [hz]
    · rw [h.tag hz]; split <;> rfl
  exact (congrArg D.read a).trans (by split; exact h.read; exact map_zero _)

namespace Sheet

theorem zero : D.Sheet w 0 := fun h => (h rfl).elim

variable (h : D.Sheet w x)
include h

theorem induction {P : Rad → Prop} (zero : P 0) (add : ∀ {x y}, P x → P y → P (x+y))
    (chip : ∀ {e x}, D.Chip w e x → P x) : P x := by
  by_cases hn : x = 0
  · exact hn ▸ zero
  obtain ⟨hw,x,y,hx,hy,rfl⟩ := h hn
  exact add (chip ⟨hw,hx⟩) (chip ⟨hw.also le_rfl,hy⟩)

theorem polar_price {z} (hz : polar D.frm x z ≠ 0) : Price (-3) z.1 := by
  by_contra p
  refine hz (h.induction (P := fun x => polar D.frm x z = 0) (by rw [polar_zero]; rfl)
    (fun hx hy => by rw [polar_add,Pi.add_apply,hx,hy,add_zero]) (fun {e x} hx => ?_))
  by_contra hn
  have s := (hx.tube.support _ _ _ hn).1
  have f := (D.row_freq hx.index.pos.1 e z.2.1).price
  apply p
  simpa only [sub_add_cancel] using
    (s.mono (show -3 ≤ _ from by price [])).add (f.mono (by price [D.ew w]))

variable [TubeTheory]

theorem band : RadBand auxTop x :=
  h.induction RadBand.locus.zero (fun hx hy => RadBand.locus.add hx hy) (fun hx => hx.band)

theorem read : D.read (D.film x) = x :=
  h.induction (P := fun x => D.read (D.film x) = x) (by simp)
    (fun hx hy => by rw [map_add,map_add,hx,hy]) (fun hx => hx.read)

theorem scrap_add : D.scrap w false x + D.scrap w true x = x := by
  have a := h.read
  refine Eq.trans ?_ a
  unfold scrap
  dsimp only [LinearMap.coe_comp,Function.comp_apply]
  rw [← map_add]
  apply congrArg D.read
  funext z
  dsimp
  cases D.tag w z.1 <;> simp

theorem chip (hn : D.scrap w e x ≠ 0) : D.Chip w e (D.scrap w e x) := by
  obtain ⟨hw,x,y,hx,hy,rfl⟩ := h (fun hx => hn (by rw [hx,map_zero]))
  have l : D.Chip w false x := ⟨hw,hx⟩
  have r : D.Chip w D.primary y := ⟨hw.also le_rfl,hy⟩
  rw [map_add,l.scrap,r.scrap] at hn ⊢
  by_cases hp : D.primary = e
  · subst e
    rw [ite_eq_left rfl]
    split
    next he => exact ⟨r.index,Tube.locus.add (he ▸ hx) hy⟩
    next => rwa [zero_add]
  · rw [ite_eq_right hp,add_zero] at hn ⊢
    split
    next he => exact he ▸ l
    next he => exact (hn (ite_eq_right he)).elim

theorem scrap_zero (hne : D.tag w z.1 ≠ e) : D.film (D.scrap w e x) z = 0 := by
  by_cases hn : D.scrap w e x = 0
  · rw [hn,map_zero]; rfl
  exact by_contra fun hz => hne ((h.chip hn).tag hz)

theorem scrap_film (e z) :
    D.film (D.scrap w e x) z = if D.tag w z.1 = e then D.film x z else 0 := by
  split
  next hz =>
    have a := congrFun (congrArg D.film h.scrap_add) z
    rw [map_add,Pi.add_apply] at a
    cases e
    · rwa [h.scrap_zero (show _ ≠ true from by rw [hz]; decide),add_zero] at a
    · rwa [h.scrap_zero (show _ ≠ false from by rw [hz]; decide),zero_add] at a
  next hz => exact h.scrap_zero hz

theorem scrap_pay (px : Price p (D.film x)) (e) : Price p (D.film (D.scrap w e x)) := by
  intro z; rw [h.scrap_film]
  split
  · exact px z
  · exact .zero

theorem visible (hz : D.film x z ≠ 0) : D.Chip w (D.tag w z.1) (D.scrap w (D.tag w z.1) x) := by
  refine h.chip fun hn => hz ?_
  have a := h.scrap_film (D.tag w z.1) z
  rw [ite_eq_left rfl,hn,map_zero] at a
  exact a.symm

theorem split {P : Rad → Prop} (px : Price p (D.film x))
    (zero : P 0) (add : ∀ {x y}, P x → P y → P (x+y))
    (chip : ∀ {e x}, D.Chip w e x → Price p (D.film x) → P x) : P x := by
  have a e : P (D.scrap w e x) := by
    by_cases hn : D.scrap w e x = 0
    · exact hn ▸ zero
    exact chip (h.chip hn) (h.scrap_pay px e)
  rw [← h.scrap_add]
  exact add (a false) (a true)

theorem pay (px : Price p (D.film x)) : Price (p-20) x :=
  h.split px .zero Price.add (fun hx => hx.pay)

variable [Mill]

theorem film_weigh (inv) :
    D.film (D.weighRow w inv x) = D.rateFilm w inv (D.film x) :=
  h.induction (P := fun x => D.film (D.weighRow w inv x) = D.rateFilm w inv (D.film x)) (by simp)
    (fun hx hy => by rw [map_add,map_add,hx,hy,map_add,map_add]) (fun hx => hx.film_weigh _)

theorem weigh_twice (inv) :
    D.weighRow w (!inv) (D.weighRow w inv x) = x :=
  h.induction (P := fun x => D.weighRow w (!inv) (D.weighRow w inv x) = x) (by simp)
    (fun hx hy => by rw [map_add,map_add,hx,hy]) (fun hx => hx.weigh_twice _)

theorem flip_weigh (inv) :
    rflip (D.weighRow w inv x) = D.weighRow w inv (rflip x) :=
  h.induction (P := fun x => rflip (D.weighRow w inv x) = D.weighRow w inv (rflip x))
    (by rw [map_zero,show rflip 0 = 0 from rfl,map_zero])
    (fun hx hy => by rw [map_add,rflip_linear.map_add,hx,hy,rflip_linear.map_add,map_add])
    (fun hx => hx.flip_weigh _)

theorem inv_pay (px : Price p (D.film x)) : Price p (D.film (D.weighRow w true x)) := by
  intro z; rw [h.film_weigh]
  change Price p (D.rate w (D.tag w z.1) true z.2.1 • D.film x z)
  by_cases hz : D.film x z = 0
  · rw [hz,smul_zero]; exact .zero
  have a : Price 0 _ := (h.visible hz).index.price_rate true z.2.1
  simpa only [zero_add] using a.smul (px z)

end Sheet

/-! ### Families -/

section

variable {P R : Type} [Reps P R] {U : Set P}

section
omit [Loom] [Through]

theorem lifts_polarPt {r} (lr : LiftsOn r U) {z} (lz : LiftsOn z U) :
    LiftsOn (fun t => polarPt (r t) (z t)) U := by
  refine ((LiftsOn.const 2).mul lz.fst.sqrt).smul ((lr.pair ?_).post lifts_spin)
  let y t := min 1 (max (-1) (z t).2.2)
  let g t := K.sqrt ((1 + K.sqrt (1 - (y t)^2)) / 2)
  have ly : LiftsOn y U := (.min (.const _) (.max (.const _) lz.snd.snd))
  have lg : LiftsOn g U :=
    .sqrt (.div (.add (.const _) (.sqrt (.sub (.const _) (ly.pow _)))) (.const _) (by simp))
  have lh := ly.div ((LiftsOn.const 2).mul lg) (fun t _ => mul_ne_zero (by norm_num)
    (K.sqrt_pos.mpr (div_pos (add_pos_of_pos_of_nonneg zero_lt_one (K.sqrt_nonneg _)) (by norm_num))).ne')
  have l := lz.snd.fst.div (.const 2) (by simp)
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact l.cos.mul lg
  · exact l.sin.mul lg
  · exact l.sin.neg.mul lh
  · exact l.cos.mul lh

def probe (r : KS3) (x : Rad) (z : Polar) (E : K) :=
  KC.phase (-(z.1 * E)) • polar r x (E, z.2)

theorem lifts_probe {r} (lr : LiftsOn r U) {z} (lz : LiftsOn z U)
    {E} (lE : LiftsOn E U) {x} (lx : LiftPacket x U) :
    LiftsOn (fun t => probe (r t) (x t) (z t) (E t)) U :=
  (lz.fst.mul lE).neg.phase.csmul
    (((LiftsOn.const (4*K.pi)).mul lE).sqrt.smul
      (lx.comp (LiftsOn.id.pair (lifts_polarPt lr (lE.pair lz.snd))) (fun _ ht => ht)))

end

namespace Sheet

theorem probe_support (h : D.Sheet w x) {E z} (hn : probe D.frm x z E ≠ 0) :
    Price (-3) E :=
  h.polar_price (z := (E,z.2)) (fun hz => hn (by rw [probe,hz,smul_zero]))

theorem probe_lifts [TubeTheory] (h : D.Sheet w x) (z) : Lifts (probe D.frm x z) :=
  lifts_probe (.const _) (.const _) .id (LiftsOn.id.snd.post h.band.band.lifts)

variable [TubeTheory] [Mill]

theorem film_price (h : D.Sheet w x) (px : Price p x) :
    Price (p - 10) (D.film x) := by
  intro z
  have a : ∀ E, Price (p - 3) (probe D.frm x z E) := by
    intro E
    by_cases hn : probe D.frm x z E = 0
    · rw [hn]; exact .zero
    unfold probe polar
    dsimp only
    have b := h.probe_support hn
    have c := px (polarPt D.frm (E,z.2))
    zprice [b,c]
  have b := price_volumeZ (h.probe_lifts z) a (fun _ => h.probe_support)
  change Price _ ((K.sqrt _)⁻¹ • ∫ᶻ E, probe D.frm x z E)
  have e : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = _; simp
  rw [e] at b
  exact ((show Price 0 (K.sqrt (2*K.pi))⁻¹ from by kgrow []).smul b).mono (by price [])

theorem lifts_film {D : P → Desk} (lr : LiftsOn (fun t => (D t).frm) U) {w : P → Word}
    {x} (lx : LiftPacket x U) (h : ∀ t ∈ U, (D t).Sheet (w t) (x t)) {z} (lz : LiftsOn z U) :
    LiftsOn (fun t => (D t).film (x t) (z t)) U := by
  let f t := probe (D t).frm (x t) (z t)
  have l : LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' U) :=
    lifts_probe (lr.comp LiftsOn.id.fst (fun _ ht => ht)) (lz.comp LiftsOn.id.fst (fun _ ht => ht))
      LiftsOn.id.snd (lx.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ ht => ht))
  let b := mon (-4)
  apply (LiftsOn.const (K.sqrt (2*K.pi))⁻¹).smul
  refine (liftsOn_boxZ (.const (-b)) (.const b) (l.mono (fun _ ht => ht.1))).congr ?_
  intro t ht
  have hb : -b ≤ b := neg_le_self (mon_pos _).le
  refine (volumeZ_eq_boxZ ((h t ht).probe_lifts _) (fun _ => hb) (fun E hn => ?_)).symm
  have p := (h t ht).probe_support hn
  have pe : |E| ≤ b := by unfold b; kgrow [p]
  intro i
  change E ∈ Set.uIcc (-b) b
  rw [Set.uIcc_of_le hb]
  exact abs_le.mp pe

end Sheet

open Ultra in
omit [Loom] [Through] in
theorem lifts_visible {a : P → K} {x : P → Hel}
    (lx : LiftsOn x U) (la : LiftsOn a {t | t ∈ U ∧ x t ≠ 0})
    (pa : ∀ t ∈ U, x t ≠ 0 → Price (-1) (a t)) :
    LiftsOn (fun t => a t • x t) U := by
  obtain ⟨f,lf⟩ := lx
  obtain ⟨g,lg⟩ := la
  refine ⟨fun t => max (-stepR (-2)) (min (stepR (-2)) (g t)) • f t, ?_⟩
  intro t ht y hy
  by_cases hz : x t = 0
  · have m : Moderate (max (-stepR (-2)) (min (stepR (-2)) (g y))) := by
      rw [moderate_iff]
      refine ⟨-2,?_⟩
      filter_upwards with i
      have h := stepR_pos (-2)
      exact abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self h.le) (min_le_left ..)⟩
    obtain ⟨b,hb⟩ := m.exists_value
    simpa only [hz,smul_zero] using hb.smul (lf ht hy)
  · have bound : |a t| ≤ mon (-2) := by kgrow [pa t ht hz]
    have s := Reads.mon (-2)
    have l := s.neg.max (s.min (lg ⟨ht,hz⟩ hy))
    rw [min_eq_right (abs_le.mp bound).2,max_eq_right (abs_le.mp bound).1] at l
    exact l.smul (lf ht hy)

namespace Sheet
variable [TubeTheory]

theorem tag_false (h : D.Sheet w x) (hz : D.film x z ≠ 0) :
    D.tag w z.1 = false ↔ |z.1 - D.C.time w| < mon (1/2) := by
  constructor
  · intro e
    have a := h.visible hz
    rw [e] at a
    have p := (a.index.screen a.screen (z := z)
      (by rw [h.scrap_film,ite_eq_left e]; exact hz)).1
    change |z.1 - (D.C.row false w).τ| < _
    kgrow [p,D.budget]
  · intro h; exact decide_eq_false h.asymm

variable [Mill]

/-- Radiate one component of the multiplier. -/
theorem lifts_line {D : P → Desk} (l : Ticket D U)
    (lr : LiftsOn (fun t => (D t).frm) U) {w} (lw : LiftsOn w U)
    {x} (lx : LiftPacket x U) (h : ∀ t ∈ U, (D t).Sheet (w t) (x t))
    {z} (lz : LiftsOn z U) (inv e) :
    LiftsOn (fun t => (D t).film ((D t).weighRow (w t) inv
      ((D t).scrap (w t) e (x t))) (z t)) U := by
  let b t := (D t).tag (w t) (z t).1
  let a t := if b t = e then (D t).rate (w t) e inv (z t).2.1 else 0
  let V := {t ∈ U | (D t).film (x t) (z t) ≠ 0}
  have vis t (ht : t ∈ V) : (D t).Speck (w t) (b t) := ((h t ht.1).visible ht.2).index
  have la : LiftsOn a V := by
    have sub : V ⊆ U := fun _ ht => ht.1
    have d : Ticket D V := l.comp .id sub
    have s t ht := (vis t ht).pos.1
    have f := d.draft (lw.mono sub) s (lz.mono sub).snd.fst e
    have t := ((lz.mono sub).fst.sub (d.basic_time (lw.mono sub) s)).abs
    apply LiftsOn.glue (fun c t => b t = c) _ (fun _ _ => ⟨_,rfl⟩)
    · intro c
      by_cases he : c = e
      · subst c
        have nz t (ht : t ∈ {t ∈ V | b t = e}) :
            (D t).draft (w t) e (z t).2.1 ≠ 0 := by
          rw [← ht.2]; exact ((vis t ht.1).low_draft _).ne_zero
        cases inv
        · exact (f.mono (fun _ ht => ht.1)).congr fun _ ht => (ite_eq_left ht.2).symm
        · exact ((f.mono (fun _ ht => ht.1)).inv nz).congr fun _ ht => (ite_eq_left ht.2).symm
      · exact (LiftsOn.const 0).congr fun _ ht => (ite_eq_right (ht.2 ▸ he)).symm
    · intro c; cases c
      · exact (DetectOn.lt t (.const _)).congr (fun _ ht => ((h _ ht.1).tag_false ht.2).symm)
      · exact (DetectOn.lt (.const (mon (1/2))) t).congr (fun _ _ => Iff.of_eq decide_eq_true_eq.symm)
  have pa t (ht : t ∈ V) : Price (-1) (a t) := by
    unfold a
    split
    next he =>
      rw [← he]
      exact ((vis t ht).price_rate inv _).mono (by split <;> norm_num)
    next => exact .zero
  refine (lifts_visible (lifts_film lr lx h lz) la (fun t ht hn => pa t ⟨ht,hn⟩)).congr ?_
  intro t ht
  have c : a t • (D t).film (x t) (z t) =
      (D t).rate (w t) e inv (z t).2.1 • (D t).film ((D t).scrap (w t) e (x t)) (z t) := by
    unfold a b
    rw [(h t ht).scrap_film]
    split
    · rfl
    · rw [zero_smul,smul_zero]
  refine c.trans ?_
  by_cases hn : (D t).scrap (w t) e (x t) = 0
  · simp [hn]
  exact ((h t ht).chip hn).film_weigh_apply inv (z t) |>.symm

end Sheet

theorem dummy (D : Desk) : ∃ s : RayRow, s.r = D.frm ∧ RowGood auxTop s := by
  let x := mon (-2*auxTop)
  have h : ExactPrice (-2*auxTop) x := .mon _
  refine ⟨⟨D.frm,0,fun _ => x,fun _ => 0⟩,rfl,
    .zero,fun _ => mon_pos _,h.price,h.inv.price.high (by price []),fun _ => ?_,?_,?_,?_,?_,?_⟩
  · dsimp only; kgrow [h]
  all_goals intros; simp only [sub_self,zero_div] <;> exact .zero

theorem lift_weigh [TubeTheory] [Mill] {D : P → Desk} (l : Ticket D U)
    (lr : LiftsOn (fun t => (D t).frm) U) {w} (lw : LiftsOn w U)
    {x} (lx : LiftPacket x U) (h : ∀ t ∈ U, (D t).Sheet (w t) (x t)) (inv) :
    LiftPacket (fun t => (D t).weighRow (w t) inv (x t)) U := by
  let y e t := (D t).weighRow (w t) inv ((D t).scrap (w t) e (x t))
  have line e : LiftPacket (y e) U := by
    have g t : ∃ s : RayRow, s.r = (D t).frm ∧ RowGood auxTop s ∧
        (t ∈ U → Tube auxTop s (y e t)) := by
      obtain ⟨s,a,b⟩ := (D t).dummy
      by_cases ht : t ∈ U
      · by_cases hn : (D t).scrap (w t) e (x t) = 0
        · exact ⟨s,a,b,fun _ => by unfold y; rw [hn,map_zero]; exact Tube.locus.zero⟩
        have c := ((h t ht).chip hn).weigh inv
        exact ⟨_,rfl,c.good,fun _ => c.tube⟩
      · exact ⟨s,a,b,fun ht' => (ht ht').elim⟩
    choose s r a b using g
    refine (lifts_radiation_iff (fun t _ => a t) ⟨_,fun _ _ => le_rfl⟩
      (lr.congr (fun _ _ => (r _).symm)) b).mp ?_
    simp only [r]
    let V := (Prod.fst : P × Polar → P) ⁻¹' U
    have lf : LiftsOn Prod.fst V := LiftsOn.id.fst
    have mf : Set.MapsTo Prod.fst V U := fun _ ht => ht
    exact Sheet.lifts_line (l.comp lf mf) (lr.comp lf mf) (lw.comp lf mf)
      (x := x ∘ Prod.fst) (lx.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ ht => ht))
      (fun _ ht => h _ ht) LiftsOn.id.snd inv e
  refine ((line false).add (line true)).congr (fun ⟨t,z⟩ ht => ?_)
  exact congrFun ((map_add _ _ _).symm.trans (congrArg ((D t).weighRow _ _) (h t ht).scrap_add)) _

end

/-! ### Full sheaf and width -/

/-- Allowed aperture. -/
structure Range (D : Desk) (e : Bool) (p : ℝ) : Prop where
  ext : e ≤ D.primary
  lower : D.r ≤ p
  upper : p ≤ auxTop

theorem top (D : Desk) : D.Range D.primary auxTop := ⟨le_rfl,D.ready.top,le_rfl⟩

theorem Range.buffered (r : D.Range e p) : D.C.Buffered e p :=
  D.buffered r.ext r.lower r.upper

structure File (D : Desk) (e : Bool) (p : ℝ) (X : Sheaf) : Prop where
  fits : Sheaf.Fits D.C e p X
  mix : D.lamp.Mixed X

abbrev Cabinet (D : Desk) := D.File D.primary auxTop

/-- Radiation films. `Price p (D.films X)` as adapted norm. -/
def films (D : Desk) : Sheaf →ₗ[K] (Word → Film) where
  toFun X w := D.film (X w)
  map_add' X Y := funext fun w => map_add D.film (X w) (Y w)
  map_smul' a X := funext fun w => map_smul D.film a (X w)

variable {X Y : Sheaf}

theorem Cabinet.sheet (hx : D.Cabinet X) (w) : D.Sheet w (X w) :=
  fun hn => ⟨⟨hx.fits.shot hn, fun hw => hn (hx.mix w hw),bot_le⟩,
    hx.fits.tube w auxTop le_rfl (.inr D.ready.full)⟩

section
variable [TubeTheory] [Mill]

namespace Cabinet

variable (hx : D.Cabinet X)
include hx

omit [Mill] in
theorem pay (px : Price p (D.films X)) : Price (p-20) X :=
  fun w => (hx.sheet w).pay (px w)

theorem film_price (px : Price p X) : Price (p-10) (D.films X) :=
  fun w => (hx.sheet w).film_price (px w)

theorem inv_pay (px : Price p (D.films X)) : Price p (D.films (D.blot true X)) :=
  fun w => (hx.sheet w).inv_pay (px w)

theorem twice (inv) : D.blot (!inv) (D.blot inv X) = X :=
  funext fun _ => (hx.sheet _).weigh_twice inv

end Cabinet

omit [TubeTheory] [Mill] [Through] in
theorem jointly {P R : Type} [Reps P R] {U : Set P} {x : P → Sheaf}
    (l : LiftPacket (fun z : P × Word => x z.1 z.2) {z | z.1 ∈ U ∧ IntWord z.2}) :
    Sheaf.Joint x U :=
  l.comp ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd) (fun _ ht => ht)

theorem joint_blot {P R : Type} [Reps P R] {U : Set P} {D : P → Desk}
    (l : Ticket D U) (lr : LiftsOn (fun t => (D t).frm) U)
    {x} (lx : Sheaf.Joint x U) (hx : ∀ t ∈ U, (D t).Cabinet (x t)) (inv) :
    Sheaf.Joint (fun t => (D t).blot inv (x t)) U := by
  let V := {z : P × Word | z.1 ∈ U ∧ IntWord z.2}
  have lf : LiftsOn Prod.fst V := LiftsOn.id.fst
  have mf : Set.MapsTo Prod.fst V U := fun _ ht => ht.1
  change Sheaf.Joint (fun t w => (D t).weighRow w inv (x t w)) U
  apply jointly
  exact lift_weigh (l.comp lf mf) (lr.comp lf mf) LiftsOn.id.snd
    ((lx.compJ lf mf).atWord LiftsOn.id.snd (fun _ ht => ht.2)) (fun _ ht => (hx _ ht.1).sheet _) inv

theorem Cabinet.lifts_blot (hx : D.Cabinet X) (inv) : Sheaf.Lifts (D.blot inv X) :=
  (joint_blot (.const D) (.const _) hx.fits.lifts.joint (fun _ _ => hx) inv).liftsVal
    (Set.mem_univ (0 : K))

end

variable [FitTheory]

theorem File.wide (h : D.File e p X) (r : D.Range e p) : D.Cabinet X :=
  ⟨(h.fits.extend r.ext).mono r.upper,h.mix⟩

theorem Range.solid (r : D.Range e p) : Solid (D.File e p) where
  zero := ⟨.zero,fun _ _ => rfl⟩
  add hx hy := ⟨hx.fits.add hy.fits,fun w hw => by rw [Pi.add_apply,hx.mix w hw,hy.mix w hw,add_zero]⟩
  smul hx a := ⟨hx.fits.smul a,fun w hw => by rw [Pi.smul_apply,hx.mix w hw,smul_zero]⟩
  priced hx := (Sheaf.solid_fits r.buffered).priced hx.fits
  closed := by
    intro X h
    refine ⟨(Sheaf.solid_fits r.buffered).closed ?_, ?_⟩
    · intro a
      obtain ⟨y,hy,p⟩ := h a
      exact ⟨y,hy.fits,p⟩
    · intro w hw
      apply eq_of_price
      intro a
      obtain ⟨y,hy,p⟩ := h a
      rw [← hy.mix w hw]
      exact p w

variable [TubeTheory] [Mill]

theorem File.blot (h : D.File e p X) (r : D.Range e p) (inv) :
    D.File e p (D.blot inv X) := by
  have hx := h.wide r
  have zero w (hz : X w = 0) : D.blot inv X w = 0 := by
    change D.weighRow w inv (X w) = 0
    rw [hz,map_zero]
  refine ⟨⟨fun hn => h.fits.shot (mt (zero _) hn), fun hn => h.fits.odd (mt (zero _) hn),
    fun w => ?_,?_,hx.lifts_blot inv⟩,fun _ hw => zero _ (h.mix _ hw)⟩
  · exact ((hx.sheet w).flip_weigh inv).trans (congrArg _ (h.fits.flip w))
  · intro w q hp ok
    by_cases hz : X w = 0
    · rw [zero w hz]; exact .zero
    have hw := ((hx.sheet w) hz).1
    let b := min q auxTop
    have ok' : w 0 = 0 ∨ D.C.Fits b := by
      rcases le_total q auxTop with e|e
      · simpa [b,min_eq_left e] using ok
      · rw [show b = _ from min_eq_right e]; exact .inr D.ready.full
    have pb := le_min hp r.upper
    have up : b ≤ auxTop := min_le_right ..
    obtain ⟨lo,g⟩ := D.width hw.pos (r.lower.trans pb) up ok'
    obtain ⟨x,y,l,t,eq⟩ := h.fits.tube w b pb ok'
    change D.C.Tube e q w (D.weighRow w inv (X w))
    rw [eq,map_add]
    exact ⟨_,_,(hw.weigh_width (g _) lo up l inv).1.mono (min_le_left ..),
      ((hw.also r.ext).weigh_width (g _) lo up t inv).1.mono (min_le_left ..),rfl⟩

end Desk

end

/-!
## Actor

The residual to estimate; width and lifts.
-/

section

variable [Request] [Design] [Block] [Loom] [Through]

open scoped Stitch
namespace Desk
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable {D : Desk} {w : Word} {e : Bool} {p q : ℝ} {X Y : Sheaf}
  {P R : Type} [Reps P R] {U : Set P}

def actor (D : Desk) (X : Sheaf) :=
  D.ell^2 • D.lamp.mixOp X - D.blot false X

/-! ### Mixed projection -/

def mask (d w : Word) :=
  min 1 (∑ i, ∑ j, (w i * w j * (d i - d j))^2)

theorem mask_eq (hw : IntWord w) (D : Desk) (X) :
    mask D.flag w • X w = D.lamp.mixed X w := by
  unfold mask Stem.mixed
  split
  next h =>
    have z i j : w i * w j * (D.flag i - D.flag j) = 0 := by
      by_cases a : w i = 0
      · simp [a]
      by_cases b : w j = 0
      · simp [b]
      have e : D.flag i = D.flag j := h i j a b
      simp [e]
    simp [z]
  next h =>
    unfold Canopy.Pure at h; push Not at h
    obtain ⟨i,j,a,b,c⟩ := h
    let f i j := w i * w j * (D.flag i - D.flag j)
    have g : IntK (f i j) :=
      ((hw i).mul (hw j)).mul ((D.basic.flag_int i).sub (D.basic.flag_int j))
    have ne : f i j ≠ 0 := mul_ne_zero (mul_ne_zero a b) (sub_ne_zero.mpr c)
    rw [min_eq_left,one_smul]
    refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    rw [sq]
    simpa using IntK.zero.add_one_le (g.mul g) (mul_self_pos.mpr ne)

theorem joint_mixed {D : P → Desk} {X}
    (lf : LiftsOn (fun t => (D t).flag) U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (D t).lamp.mixed (X t)) U := by
  have h : LiftsOn (fun t : P × Word × Sp => mask (D t.1).flag t.2.1)
      {t | t.1 ∈ U ∧ IntWord t.2.1} := by
    unfold mask
    zmove [lf]; zside
  exact (h.smul lx).congr fun _ ht => congrFun (mask_eq ht.2 _ _) _

def send : Sheaf →ₗ[K] Bud where
  toFun X := { (0 : Bud) with X }
  map_add' _ _ := Bud.ext (zero_add _).symm (zero_add _).symm (zero_add _).symm
    (zero_add _).symm (zero_add _).symm rfl
  map_smul' _ _ := Bud.ext (smul_zero _).symm (smul_zero _).symm (smul_zero _).symm
    (smul_zero _).symm (smul_zero _).symm rfl

theorem File.send (hx : D.File e p X) : (send X).Fits D.C e p :=
  ⟨fun hn => (hn rfl).elim,⟨fun _ => rfl,.const _⟩,hx.fits⟩

theorem file_mixed [FitTheory] (hx : Sheaf.Fits D.C e p X) : D.File e p (D.lamp.mixed X) := by
  have imp {w} (hne : D.lamp.mixed X w ≠ 0) : X w ≠ 0 := by
    intro hz; simp [Stem.mixed,hz] at hne
  refine ⟨⟨fun hn => hx.shot (imp hn),fun hn => hx.odd (imp hn),
    fun w => ?_,fun w q hp ok => ?_,?_⟩,fun w h => ite_eq_left h⟩
  · unfold Stem.mixed
    split
    · exact (Sheaf.Fits.zero (C := D.C) (e := e) (p := p)).flip w
    · exact hx.flip w
  · unfold Stem.mixed
    split
    · exact .zero
    · exact hx.tube w q hp ok
  · exact (joint_mixed (D := fun _ => D) (.const _) hx.lifts.joint).liftsVal
      (Set.mem_univ (0 : K))

theorem Range.ready (r : D.Range e p) : D.lamp.Ready D.primary p :=
  { D.ready with
    deck := { D.ready.deck with
      tier := D.tier r.lower r.upper
      drop := D.ready.deck.drop.mono r.lower }
    fits := ⟨fun hn => (hn rfl).elim, D.ready.fits.W.weaken r.lower,D.ready.fits.X.mono r.lower⟩
    top := r.upper }

variable [HighCellarTheory]

theorem Range.laws (r : D.Range e p) : D.lamp.Variations e p :=
  HighCellarTheory.variations r.ready r.ext

theorem File.op [FitTheory] (hx : D.File e p X) (r : D.Range e p) : D.File e p (D.lamp.mixOp X) :=
  file_mixed (r.laws.dG hx.send)

theorem op_add (hx : D.Cabinet X) (hy : D.Cabinet Y) :
    D.lamp.mixOp (X+Y) = D.lamp.mixOp X + D.lamp.mixOp Y := by
  change D.lamp.mixed (D.lamp.dG (send (X+Y))) =
    D.lamp.mixed (D.lamp.dG (send X)) + D.lamp.mixed (D.lamp.dG (send Y))
  rw [map_add,D.top.laws.dG_add hx.send hy.send]
  funext w
  simp only [Stem.mixed,Pi.add_apply]
  split
  · rw [zero_add]
  · rfl

theorem actor_add (hx : D.Cabinet X) (hy : D.Cabinet Y) :
    D.actor (X+Y) = D.actor X + D.actor Y := by
  unfold actor
  rw [op_add hx hy,map_add,smul_add,add_sub_add_comm]

theorem actor_smul (hx : D.Cabinet X) (a : K) : D.actor (a • X) = a • D.actor X := by
  have g : D.lamp.mixOp (a • X) = a • D.lamp.mixOp X := by
    change D.lamp.mixed (D.lamp.dG (send (a • X))) = a • D.lamp.mixed (D.lamp.dG (send X))
    rw [map_smul,D.top.laws.dG_smul hx.send]
    funext w
    simp only [Stem.mixed,Pi.smul_apply]
    split
    · rw [smul_zero]
    · rfl
  unfold actor
  rw [g,map_smul,smul_sub,smul_comm]

variable [TubeTheory] [Mill]

theorem joint_actor {D : P → Desk} {X} (l : Ticket D U) (j : Stem.Joint (fun t => (D t).lamp) U)
    (lx : Sheaf.Joint X U) (hx : ∀ t ∈ U, (D t).Cabinet (X t))
    (px : ∀ t ∈ U, Price q (X t)) : Sheaf.Joint (fun t => (D t).actor (X t)) U := by
  have b : Bud.Joint (fun t => send (X t)) U :=
    ⟨.const _,.const _,.const _, .const _, .const _,lx⟩
  have h := (HighCellarTheory.joint (q := q)
    (fun t ht => ⟨_,_,(D t).top.ready,(hx t ht).send⟩) j b
    (fun t ht => Bud.price_iff.mpr ⟨.zero,.zero,.zero,.zero,.zero,px t ht⟩)).1
  exact ((joint_mixed (D := D) j.flag h).smulJ (l.ell.pow 2)).subJ
    (joint_blot l j.frm lx hx false)

variable [FitTheory]

theorem File.actor (hx : D.File e p X) (r : D.Range e p) : D.File e p (D.actor X) :=
  r.solid.sub (r.solid.smul (hx.op r) _) (hx.blot r false)

end Desk

end

/-!
## Inverting from residual gain
-/

section

variable [Request] [Design] [Block] [Loom] [Through]

open scoped Stitch
open Filter

namespace Desk

/-- Room allowed for mixed estimates. -/
abbrev save (D : Desk) := D.A * c 17

variable {D : Desk} {e : Bool} {p q : ℝ} {X Y Z : Sheaf}

/-- Saving on the residual. -/
def Rebate (D : Desk) : Prop :=
  ∀ {X}, D.Cabinet X → Price 0 (D.films X) → Price D.save (D.films (D.actor X))

def draw (D : Desk) (X Y : Sheaf) :=
  D.blot true (D.ell^2 • X - D.actor Y)

def pages (D : Desk) (X : Sheaf) : ℕ → Sheaf
  | 0 => 0
  | n+1 => D.draw X (D.pages X n)

omit [Block] [Loom] [Through] in
theorem march (p q : ℝ) : ∃ n : ℕ, p ≤ q + n*a₁ := by
  obtain ⟨n,h⟩ := exists_nat_gt ((p-q)/a₁)
  exact ⟨n, by linarith only [(div_lt_iff₀ (by price [])).mp h]⟩

variable [FitTheory] [HighCellarTheory] [Mill] [TubeTheory]

theorem File.draw (hx : D.File e p X) (hy : D.File e p Y) (r : D.Range e p) :
    D.File e p (D.draw X Y) :=
  (r.solid.sub (r.solid.smul hx _) (hy.actor r)).blot r true

theorem File.pages (hx : D.File e p X) (r : D.Range e p) : ∀ n, D.File e p (D.pages X n)
  | 0 => r.solid.zero
  | n+1 => hx.draw (hx.pages r n) r

theorem drawn (hx : D.Cabinet X) (hy : D.Cabinet Y) :
    D.draw X Y = Y ↔ D.lamp.mixOp Y = X := by
  have k := D.top.solid.sub (D.top.solid.smul hx (D.ell^2)) (hy.actor D.top)
  unfold draw
  constructor
  · intro g
    have h := Cabinet.twice k true
    rw [g,actor,sub_sub_eq_add_sub] at h
    exact smul_right_injective _ (pow_ne_zero 2 D.ell_pay.ne_zero)
      (by simpa [add_comm] using (eq_sub_iff_add_eq.mp h))
  · intro g
    rw [actor,g,sub_sub_cancel]
    exact hy.twice false

namespace Rebate
variable (h : D.Rebate)
include h

omit [Mill] [TubeTheory] in
theorem save (hx : D.Cabinet X) (px : Price q (D.films X)) :
    Price (q+a₁) (D.films (D.actor X)) := by
  have n := mon_pos (-q)
  have g : Price 0 (D.films (mon (-q) • X)) := by
    rw [map_smul]; simpa using (Price.mon (-q)).smul px
  have r := h (D.top.solid.smul hx _) g
  rw [actor_smul hx,map_smul] at r
  rw [← inv_smul_smul₀ n.ne' (D.films _)]
  exact ((ExactPrice.mon (-q)).inv.price.smul r).mono (by price [D.budget])

theorem dist (hy : D.Cabinet Y) (hz : D.Cabinet Z) (X)
    (p : Price q (D.films (Y-Z))) :
    Price (q+a₁) (D.films (D.draw X Y - D.draw X Z)) := by
  have d := D.top.solid.sub hy hz
  have e := actor_add d hz
  rw [sub_add_cancel] at e
  unfold draw
  rw [← map_sub,sub_sub_sub_cancel_left,e,← neg_sub,add_sub_cancel_right,
    map_neg,map_neg]
  exact (Cabinet.inv_pay (d.actor D.top) (h.save d p)).neg

theorem uniq (hx : D.Cabinet X) (hy : D.Cabinet Y) (hz : D.Cabinet Z)
    (ey : D.lamp.mixOp Y = X) (ez : D.lamp.mixOp Z = X) : Y = Z := by
  have s : D.Cabinet (Y-Z) := D.top.solid.sub hy hz
  obtain ⟨q,p⟩ := D.top.solid.priced s
  have g (n : ℕ) : Price (q-10+n*a₁) (D.films (Y-Z)) := by
    induction n with
    | zero => simpa using s.film_price p
    | succ n ih =>
      have d := h.dist hy hz X ih
      rw [(drawn hx hy).mpr ey,(drawn hx hz).mpr ez] at d
      simpa only [Nat.cast_succ,add_mul,one_mul,← add_assoc] using d
  exact eq_of_price fun a => by
    obtain ⟨n,hn⟩ := march (a+20) (q-10)
    exact (s.pay (g n)).mono (by price [hn])

section
variable (hx : D.Cabinet X) (px : Price q X)
include hx px

theorem bound (n) : Price (q-10) (D.films (D.pages X n)) := by
  induction n with
  | zero => rw [pages,map_zero]; exact .zero
  | succ n ih =>
    have yn := hx.pages D.top n
    rw [pages,draw]
    apply Cabinet.inv_pay (D.top.solid.sub (D.top.solid.smul hx _) (yn.actor D.top))
    rw [map_sub,map_smul]
    exact (((D.ell_pay.price.pow 2).smul (hx.film_price px)).mono
      (by price [D.budget])).sub ((h.save yn ih).mono (by price []))

theorem paid (n) : Price (q-30) (D.pages X n) :=
  (Cabinet.pay (hx.pages D.top n) (h.bound hx px n)).mono (by price [])

theorem pair (n : ℕ) {i j} (hi : n ≤ i) (hj : n ≤ j) :
    Price (q-30+n*a₁) (D.pages X i - D.pages X j) := by
  suffices Price (q-10+n*a₁) (D.films (D.pages X i - D.pages X j)) from
    (Cabinet.pay (D.top.solid.sub (hx.pages D.top i) (hx.pages D.top j)) this).mono
      (by price [])
  induction n generalizing i j with
  | zero => simpa using (h.bound hx px i).sub (h.bound hx px j)
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [pages,pages, Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact h.dist (hx.pages D.top i) (hx.pages D.top j) X
          (ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj))

theorem cauchy : PriceCauchy (D.pages X) := by
  intro p
  obtain ⟨n,g⟩ := march p (q-30)
  exact ⟨n,fun _ hi _ hj => (h.pair hx px n hi hj).mono g⟩

end

theorem sol (hx : D.Cabinet X) (c : Convs (D.pages X) Y) :
    D.Cabinet Y ∧ D.lamp.mixOp Y = X := by
  have hy : D.Cabinet Y := D.top.solid.limit c (.of_forall (hx.pages D.top))
  have sol : D.draw X Y = Y := by
    apply eq_of_price
    intro p
    obtain ⟨n,d⟩ := eventually_atTop.1 (c (p+30))
    apply Price.sub_trans (b := D.pages X (n+1))
    · rw [pages]
      have hn := hx.pages D.top n
      have g := h.dist hy hn X (Cabinet.film_price (D.top.solid.sub hy hn)
        (d n le_rfl).sub_symm)
      exact (Cabinet.pay (D.top.solid.sub (hx.draw hy D.top) (hx.draw hn D.top)) g).mono
        (by price [])
    · exact (d _ (Nat.le_succ n)).mono (by price [])
  exact ⟨hy,(drawn hx hy).mp sol⟩

abbrev back (D : Desk) := D.lamp.halfBack D.primary

theorem conv (hx : D.Cabinet X) : Convs (D.pages X) (back D X) := by
  obtain ⟨_,p⟩ := D.top.solid.priced hx
  obtain ⟨y,c⟩ := (h.cauchy hx p).complete
  obtain ⟨hy,ey⟩ := h.sol hx c
  have g : Sheaf.Fits D.C D.primary auxTop (back D X) ∧ D.lamp.Mixed (back D X) ∧
      D.lamp.mixOp (back D X) = X := by
    unfold back Stem.halfBack
    exact Classical.epsilon_spec (p := fun y => Sheaf.Fits D.C D.primary auxTop y ∧
      D.lamp.Mixed y ∧ D.lamp.mixOp y = X) ⟨y,hy.fits,hy.mix,ey⟩
  rwa [h.uniq hx ⟨g.1,g.2.1⟩ hy g.2.2 ey]

theorem approx (hx : D.Cabinet X) (px : Price q X) (n : ℕ) :
    Price (q-30+n*a₁) (D.pages X n - back D X) := by
  obtain ⟨j,hj,p⟩ := ((eventually_ge_atTop n).and (h.conv hx (q-30+n*a₁))).exists
  exact (h.pair hx px n le_rfl hj).sub_trans p

theorem half : D.lamp.Half D.primary D.r where
  back {x e p} a b c f m := by
    have r : D.Range e p := ⟨a,b,c⟩
    have hx : D.File e p x := ⟨f,m⟩
    have l := h.conv (hx.wide r)
    have g := r.solid.limit l (.of_forall (hx.pages r))
    exact ⟨g.fits,g.mix,(h.sol (hx.wide r) l).2⟩
  price {x q} f m p :=
    ((h.conv ⟨f,m⟩).price (.of_forall (h.paid ⟨f,m⟩ p))).mono (by price [])
  injective f m eq := by
    have z := D.top.solid.zero
    exact h.uniq z ⟨f,m⟩ z eq (by simpa using (op_add z z).symm)

end Rebate

open Rebate

theorem joint_back (gain : ∀ D : Desk, D.Rebate) {P R : Type} [Reps P R] {U : Set P}
    {D : P → Desk} {X} (l : Ticket D U) (j : Stem.Joint (fun t => (D t).lamp) U)
    (lx : Sheaf.Joint X U) (hx : ∀ t ∈ U, (D t).Cabinet (X t))
    (px : ∀ t ∈ U, Price q (X t)) :
    Sheaf.Joint (fun t => back (D t) (X t)) U := by
  have jp (n) : Sheaf.Joint (fun t => (D t).pages (X t) n) U := by
    induction n with
    | zero => exact LiftsOn.const _
    | succ n ih =>
      simp only [pages,draw]
      have f t ht := (hx t ht).pages (D t).top n
      have p t ht := Rebate.paid (gain _) (hx t ht) (px t ht) n
      exact joint_blot l j.frm ((lx.smulJ (l.ell.pow 2)).subJ (joint_actor l j ih f p))
        (fun t ht => (D t).top.solid.sub ((D t).top.solid.smul (hx t ht) _)
          ((f t ht).actor (D t).top)) true
  apply LiftsOn.limit
  intro p
  obtain ⟨n,g⟩ := march p (q-30)
  exact ⟨_,jp n,fun _ h => ((Rebate.approx (gain _) (hx _ h.1) (px _ h.1) n).mono g) _ _⟩

end Desk

/-! ### From residual gain to irregular theory -/

section
variable {P R : Type} [Reps P R] {U : Set P}
omit [Through]
theorem clamp_vars {x y : P → Vars} (h : Vars.Joint x U) (e : Set.EqOn x y U) :
    Vars.Joint y U := by
  refine ⟨fun i j => (h.m i j).congr ?_, fun i j => (h.f i j).congr ?_,
    fun i j => (h.u i j).congr ?_,h.nu.congr ?_, h.b.congr ?_, h.geo.congr ?_,
    fun j => (h.harm j).congr ?_⟩ <;>
    intro t ht <;> dsimp only
  all_goals first | rw [e ht] | rw [e ht.1]

theorem clamp_seat {x y : P → Seat} (h : Seat.Joint x U) (e : Set.EqOn x y U) :
    Seat.Joint y U := by
  obtain ⟨l,b⟩ := h
  refine ⟨⟨l.ell.congr ?_,l.frm.congr ?_,l.flag.congr ?_,l.τ.congr ?_,l.β.congr ?_,
    l.sign.congr ?_,l.w.congr ?_,l.W.congr ?_,l.χ.congr ?_⟩,clamp_vars b ?_⟩ <;>
    intro t ht <;> dsimp only <;> rw [e ht]

end

section
variable {s : Seat} {primary : Bool} {r sat : ℝ} {z : Vars}

theorem permit_stop (h : s.Hardy primary r sat z) :
    s.Stop primary r sat r z ∧ s.Permit sat r 0 :=
  ⟨⟨h.toSound,le_rfl,h.sat_ge.trans h.sat_le,h.normal.toVisit⟩,
    .zero,fun hn => (hn rfl).elim⟩

def desk [CoverTheory] [ReleaseTheory] (h : s.Hardy primary r sat z) : Desk :=
  ⟨s,primary,r,sat,z,h,
    CoverTheory.frame (permit_stop h).1 (permit_stop h).2,
    (ReleaseTheory.ember h.toHot).ready⟩
end

variable [CoverTheory] [ReleaseTheory]
variable [FitTheory] [HighCellarTheory] [Mill] [TubeTheory]

theorem irregular (g : ∀ D : Desk, D.Rebate) : IrregularTheory where
  half {s primary r sat z} h := by
    let D := desk h
    change (D.ember D.primary D.z).Half _ _
    rw [D.ember_eq]
    exact Desk.Rebate.half (g D)
  joint {P R _ U s z primary x q} ls lz h lx := by
    dsimp only
    intro hy
    classical
    by_cases e : U.Nonempty
    swap
    · exact lx.congr (fun _ ht => (e ⟨_,ht.1⟩).elim)
    let k (t : P) := if t ∈ U then t else e.some
    have eq t (ht : t ∈ U) : k t = t := ite_eq_left ht
    choose r sat a using fun t => h (k t) (by
      unfold k
      split
      · assumption
      · exact e.some_mem)
    let D t := desk (a t)
    have l : Seat.Joint (fun t => s (k t)) U := clamp_seat ls (fun t ht => by rw [eq t ht])
    have v : Vars.Joint (fun t => z (k t)) U := clamp_vars lz (fun t ht => by rw [eq t ht])
    obtain ⟨b,j,_⟩ := CoverTheory.joint (fun t _ => ⟨_,_,_,permit_stop (a t)⟩)
      l v (.const 0)
    change Stem.Joint (fun t => (D t).ember (D t).primary (D t).z) U at j
    simp_rw [Desk.ember_eq] at j
    have tk : Ticket D U := Ticket.get l b j
    have lamp t (ht : t ∈ U) : (s t).form primary 0 ((s t).atZ (z t)) = (D t).lamp := by
      rw [← Desk.ember_eq]
      change _ = (s (k t)).form primary 0 ((s (k t)).atZ (z (k t)))
      rw [eq t ht]
    have c t (ht : t ∈ U) : (D t).Cabinet (x t) := by
      have w := hy t ht
      rw [lamp t ht] at w
      exact ⟨w.1,w.2.1⟩
    refine (Desk.joint_back g tk j lx c (fun _ ht => (hy _ ht).2.2)).congr ?_
    rintro ⟨t,w,y⟩ ht
    dsimp only
    rw [lamp t ht.1]
    rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed
