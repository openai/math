module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadFlood

/-!
# Warping the carrier at the junction

In ADS jbelt we compare widths in several charts at a junction
and the associated carrier phases. In particular we need:

* To decode or encode, with preservation of catalog bands:
  equivalence of the Penrose band assertion to energy
  localization and patch widths **stripped in chart variables**.
  (Thus these bands are accessible even to tape reasoning, where
  we work with scalars prior to making tensorial combinations.)
* For the optical weld: entering a centered Penrose lens at a
  site, we have angular cost width in all directions, on the
  unstripped scalar. This holds even when the field isn't covariant
  under torus shifts.

In both cases it is important that the angular cost doesn't get
spent more than once, even though it comes up in paying a large
phase. We use the test boxes of `Flood`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
section
open scoped KArith

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave}
variable (A : c.Stock s d G v l)
variable {q z u : K4} {δ : K} {r h : ℝ}
variable (B : c.Bud s d G v l m)

/-! ## Patches with energy -/

/-- The key patches here use radial fee given the book sites. -/
abbrev Loom (c : Chamber) (s : Stage) (b : Book) := c.Patch s (b.sites s)

/-- Energy-live condition. -/
abbrev OnLoom (c : Chamber) (s : Stage) (b : Book) (m : Ink b.Wave) (q : K4) :=
  c.LiveAt s b m (q 2)

/-- Hard region. -/
abbrev CoreSpot (c : Chamber) (s : Stage) (q : K4) :=
  Price (s.fy (-0.01)) (c.wand s (q 2))

namespace Stock
include A

theorem on_move (hc : m.card ≤ s.armCap) (p : c.Loom s b h q)
    (mz : z ∈ rindBox s h q) (y : c.OnLoom s b m q) :
    c.OnLoom s b m z :=
  A.ready_nudge hc p.rad y (by
    change Price _ (c.wand s (z 2) - c.wand s (q 2))
    rw [wand_sub]
    exact ((mem_box.mp mz 2).price.div (alpha_exact s).low).neg)

theorem on_iff (hc : m.card ≤ s.armCap) (p : c.Loom s b h q)
    (mz : z ∈ rindBox s h q) :
    c.OnLoom s b m q ↔ c.OnLoom s b m z :=
  ⟨A.on_move hc p mz, A.on_move hc (p.move A.stage mz) (by
    unfold rindBox; rw [box_eq mz]; exact mem_box_self)⟩

theorem core_down (hu : u ∈ s.U) :
    c.CoreSpot s (c.downChart s u) ↔ Price (s.fy (-0.01)) (u 2) :=
  A.price_wand hu (by xpay s.weight_pos [])

theorem core_angle (hu : u ∈ s.U) (hn : Price (s.fy (-0.01)) (u 2)) :
    High (s.fy 0.45) (c.downChart s u 3 - u 3) :=
  (A.axis_angle hu (by xpay s.weight_pos [])
    ((alpha_exact s).price.mul hn)).high (by xpay s.weight_pos [])

theorem core_twig (hu : u ∈ s.U) (hn : Price (s.fy (-0.01)) (u 2)) :
    let q := c.downChart s u
    Price (s.fy 0.4)
      (c.wand s (q 2) * s.twig (q 3) - s.overlapCoord u * s.twig (u 3)) := by
  intro q
  rw [← sub_add_sub_cancel _ (s.overlapCoord u * s.twig (q 3)), ← sub_mul, ← mul_sub]
  exact .add (by simpa using (A.wand_section hu hn).mul (A.twig_price (q 3)))
    (((A.overlap_price.mpr hn).mul
      (A.twig.shift (by xpay s.weight_pos []) (A.core_angle hu hn)).price).mono
      (by xpay s.weight_pos []))

end Stock

/-! ## Phase mismatch -/

/-- Carrier in Penrose coordinates at any label. -/
def slant (s : Stage) (L : Label) (u : K4) :=
  s.scar L (u 0) (u 1) (s.overlapCoord u) (u 3)

/-- Mismatch from the nominal chart skin to the **offset**
Penrose slant. -/
def fray (c : Chamber) (s : Stage) (b : Book) (m : Ink b.Wave) (δ : K) (q : K4) :=
  slant s (b.tine s m δ) (c.upChart s q) - c.skin s (flag s b m) q

namespace Stock
include A

/-- Pen carrier holomorphy as an angle. -/
theorem slant_hol (L : Label) (p : c.Loom s b h q) :
    Hol (fun z => slant s L (c.upChart s z)) (rindBox s h q) := by
  have y := p.hol_channel A.toQuay
  have u := (A.up_hol p.mem).mono
    (p.through.trans (disc_anti (by xpay s.weight_pos [])))
  have g : Set.MapsTo (fun z => c.upChart s z 3) (rindBox s h q)
      (disc (s.fy s.geom) (c.upChart s q 3)) := fun _ mz =>
    A.up_angle p.mem (p.coarse mz)
  exact .sub (.add (.add (.mul (.const _) (u.apply 1)) (.mul (.const _) (u.apply 0)))
    (.mul (.mul (.const _) y.fst) ((A.twig.hol _).comp (u.apply 3) g)))
    (.mul (.const _) ((A.bough.hol _).comp (u.apply 3) g))

theorem fray_hol (p : c.Loom s b h q) :
    Hol (c.fray s b m δ) (rindBox s h q) :=
  (A.slant_hol _ p).sub ((A.skin_hol p.mem _).mono
    (p.coarse.trans (disc_anti (by xpay s.weight_pos []))))

theorem twig_tint (hx : Mist s (garthFee s) u) {t : K}
    (ht : Price (s.peel-s.fy (2.2*s.b')) t) :
    High 0 (t * (s.overlapCoord u * s.twig (u 3))) := by
  have hu : Price (garthFee s - s.peel) (u 2) := by
    simpa only [mul_div_cancel_left₀ _ (alpha_pos s).ne'] using hx.div (alpha_exact s).low
  exact (ht.mul ((A.overlap_price.mpr hu).mul (A.twig_price _))).high
    (by xpay s.weight_pos [])

end Stock

namespace Bud
include B

/-- Without temporal offset, mismatch is negligible already. -/
theorem fray_zero (p : c.Loom s b h q) (y : c.OnLoom s b m q) :
    High 0 (c.fray s b m 0 q) := by
  let u := c.upChart s q
  let L := flag s b m
  have eq : c.fray s b m 0 q =
      L.strut * (s.bough (q 3) - s.bough (u 3)) -
      L.b * (c.wand s (q 2)*s.twig (q 3) - s.overlapCoord u*s.twig (u 3)) := by
    rw [fray,tine_zero,skin,slant,Plane.scar,Plane.scar]
    dsimp only [u,L]; ring
  rw [eq]
  by_cases hs : (b.charge m.word).2 = 0
  · have hs₀ : L.strut = 0 := by
      rw [Label.strut,show L.q = 0 from B.flag_q.mpr hs,zero_mul,zero_div]
    rw [hs₀,zero_mul,mul_sub]
    have g := B.soft_b hs
    exact High.zero.sub
      (((g.mul ((p.ring.div (alpha_exact s).low).mul (B.twig_price _))).high
        (by xpay s.weight_pos [])).sub (B.twig_tint (p.mist B.toQuay) g))
  · have hn := (B.near hs y.2).mono
      (show s.fy (-0.01) ≤ _ by xpay s.weight_pos [])
    have hu : u ∈ s.U := B.up_mem p.mem
    have n : Price (s.fy (-0.01)) (u 2) :=
      (B.core_down hu).mp (by rw [B.down_up p.mem]; exact hn)
    have g := B.core_angle hu n
    have t := B.core_twig hu n
    rw [B.down_up p.mem] at g t
    exact ((B.strut.mul_high
      (B.bough.shift (by xpay s.weight_pos []) g)).mono (by xpay s.weight_pos [])).sub
      ((B.b_price.mul t).high (by xpay s.weight_pos []))

theorem fray_eq (q) :
    let u := c.upChart s q
    c.fray s b m δ q =
      c.fray s b m 0 q + tint s δ * u 0 +
      tint s δ * (s.overlapCoord u * s.twig (u 3)) -
      ((b.tine s m δ).strut - (flag s b m).strut) * s.bough (u 3) := by
  simp only [fray,tine_zero,slant,Plane.scar]
  rw [B.tine_q,tine_b]
  ring

end Bud

namespace Stock
include A

theorem fray_phase (hc : m.card ≤ s.armCap) (p : c.Loom s b h q)
    (y : c.OnLoom s b m q) (hd : Stirred s δ) :
    Hol (fun z => KC.phase (c.fray s b m δ z)) (rindBox s h q) := by
  let B := A.bud y.1 hc
  refine (hol_phase (c.fray s b m δ q)).comp (A.fray_hol p) (fun z mz => ?_)
  rw [mem_disc, B.fray_eq (δ := δ), B.fray_eq (δ := δ),
      sub_sub_sub_comm, add_sub_add_comm, add_sub_add_comm]
  have p' := p.move A.stage mz
  have y' := A.on_move hc p mz y
  have ht := A.tint_price hd
  refine .sub (.add (.add ((B.fray_zero p' y').sub (B.fray_zero p y)) ?_)
    ((A.twig_tint (p'.mist A.toQuay) ht).sub (A.twig_tint (p.mist A.toQuay) ht))) ?_
  · rw [← mul_sub]
    exact (ht.mul_high (A.up0_shift p.mem (by xpay s.weight_pos []) (p.coarse mz))).mono
      (by xpay s.weight_pos [])
  · rw [← mul_sub]
    exact ((B.strut_delta hd).mul_high
      (A.bough.shift le_rfl (mem_disc.mp (A.up_angle p.mem (p.coarse mz))))).mono
      (by xpay s.weight_pos [])

end Stock

/-! ## The catalog band test -/

variable {f : K4 → KC}

/-- Stripped in chart variables, at the nominal frequency. -/
def spun (c : Chamber) (s : Stage) (b : Book) (m : Ink b.Wave) (f : K4 → KC) (q : K4) :=
  KC.phase (-c.skin s (flag s b m) q) * f (c.upChart s q)

/-- Test on a Penrose scalar via final chart patches. -/
structure Laced (c : Chamber) (s : Stage) (b : Book) (m : Ink b.Wave)
    (f : K4 → KC) : Prop where
  active {q : K4} {h : ℝ} : c.Loom s b h q → f (c.upChart s q) ≠ 0 → c.OnLoom s b m q
  hol {q : K4} {h : ℝ} : c.Loom s b h q → Hol (c.spun s b m f) (rindBox s h q)

theorem laced_nil : c.Laced s b m (fun _ => 0) :=
  ⟨fun _ h => (h rfl).elim, fun _ => (Hol.const _).congr (fun _ _ => (mul_zero _).symm)⟩

namespace Stock
include A

/-- A Floquet function stripped with `slant` lives on the slice. -/
theorem spared_slice {L : Label} (hf : Flo L f) (u : K4) :
    KC.phase (-slant s L u) * f u = s.sparedSlice L f (neck s u) := by
  let x := s.nook (neck s u)
  have n : x 2 = u 2 := div_mul_cancel₀ _ (A.ξ_exact _).ne_zero
  have e : x + shift4 (u 0) (u 1) 0 = u := by
    funext i; fin_cases i
    · exact zero_add _
    · exact zero_add _
    · exact (add_zero _).trans n
    · exact add_eq_left.mpr (mul_zero _)
  have g := hf x (u 0) (u 1) 0 IntK.zero
  rw [e,smul_eq_mul] at g
  rw [g, ← mul_assoc, ph, ← KC.phase_add]
  suffices -slant s L u + (L.b * u 0 + L.q * u 1 + 2*K.pi*(L.ell*0)) =
      -s.scar L 0 0 (s.overlapCoord u) (u 3) by rw [this]; rfl
  unfold slant Plane.scar; ring

theorem spun_spared (hf : Flo (b.tine s m δ) f) (q : K4) :
    c.spun s b m f q = KC.phase (c.fray s b m δ q) *
      s.sparedSlice (b.tine s m δ) f (c.channel s q) := by
  rw [channel,← A.spared_slice hf,← mul_assoc,← KC.phase_add,fray]
  rw [sub_add_eq_add_sub,add_neg_cancel,zero_sub]
  rfl

/-- A lit profile passes all patch tests. -/
theorem cane_laced (hc : m.card ≤ s.armCap) (hd : Stirred s δ) (hf : b.Cane s m δ f) :
    c.Laced s b m f := by
  by_cases g : f = fun _ => 0
  · rw [g]; exact laced_nil
  let B := A.bud (hf.sector g) hc
  have w := (A.bark.spared_iff B.sector (stirred_seed hd) B.card hf.reg hf.flo).mpr hf
  have live {q : K4} {h : ℝ} (p : c.Loom s b h q) (n : f (c.upChart s q) ≠ 0) : c.OnLoom s b m q :=
    (A.live_up hc p.mem).mpr ⟨B.sector,(B.energy_tine hd).mp (w.energy _ n)⟩
  refine ⟨live, ?_⟩
  intro q h p
  by_cases y : c.OnLoom s b m q
  · obtain ⟨r,k,e⟩ := p.channel_map A.toQuay
    exact ((A.fray_phase hc p y hd).mul
      ((w.hol k.garth k.rad _).comp (p.hol_channel A.toQuay) e)).congr
      (fun z _ => (A.spun_spared hf.flo z).symm)
  · refine (Hol.const 0).congr fun z mz => ?_
    have u : f (c.upChart s z) = 0 :=
      of_not_not fun n => y ((A.on_iff hc p mz).mpr (live (p.move A.stage mz) n))
    rw [spun,u,mul_zero]

/-- Removing the strip gives global regularity (if stored). -/
theorem laced_reg (hc : m.card ≤ s.armCap) (hl : Lifts f) (hs : s.Stored f)
    (hf : c.Laced s b m f) : Reg f := by
  refine ⟨corn s,hl,fun u => ?_⟩
  by_cases e : ∀ z ∈ disc (corn s) u, f z = 0
  · exact (Hol.const _).congr (fun _ mz => (e _ mz).symm)
  push Not at e
  obtain ⟨u',m',n⟩ := e
  rw [← disc_eq m']
  have g := Quay.mist_pen (show Mist s (garthFee s) u' from hs _ n)
  have p : c.Loom s b (patchMax s) (c.downChart s u') := A.mist_patch (hs _ n)
  let B := A.bud (hf.active p (by rw [A.up_down g]; exact n)).1 hc
  let q := c.downChart s u'
  have ht : Hol (fun z => KC.phase (c.skin s (flag s b m) z)) (disc (chaff s) q) :=
    (hol_phase _).comp ((A.skin_hol p.mem _).mono (disc_anti (by xpay s.weight_pos [])))
      (fun _ mz => mem_disc.mpr (B.skin_rough p.mem (disc_anti (by xpay s.weight_pos []) mz)))
  refine ((ht.mul ((hf.hol p).mono chaff_box)).comp
    ((A.down_hol g).mono (disc_anti (by xpay s.weight_pos []))) (fun _ => A.down_corn g)).congr ?_
  intro z mz
  dsimp only [Function.comp_apply]
  rw [spun,← mul_assoc, ← KC.phase_add,add_neg_cancel,KC.phase_zero,one_mul,
    A.up_down (A.corn_pen g mz)]

theorem spared_spun (hf : Flo (b.tine s m δ) f) {x : K × K}
    (hx : x.1 ∈ s.garth) :
    s.sparedSlice (b.tine s m δ) f x =
      KC.phase (-c.fray s b m δ (c.paint s x)) * c.spun s b m f (c.paint s x) := by
  have h : c.channel s (c.paint s x) = x := by
    rw [channel,paint,A.up_down (Quay.mist_pen (A.mist_nook hx)),A.neck_nook]
  rw [A.spun_spared hf,h,← mul_assoc,← KC.phase_add,neg_add_cancel,KC.phase_zero,one_mul]

/-- Patch tests suffice for catalog bands. -/
theorem laced_cane (hc : m.card ≤ s.armCap) (hd : Stirred s δ)
    (hl : Lifts f) (hf : Flo (b.tine s m δ) f) (hs : s.Stored f)
    (h : c.Laced s b m f) : b.Cane s m δ f := by
  by_cases g : f = fun _ => 0
  · rw [g]; exact A.bark.zero ..
  have live u (n : f u ≠ 0) : Ready s b m (adjusted s u) := by
    have mu : Mist s (garthFee s) u := hs _ n
    exact (A.live_down hc (Quay.mist_pen mu)).mp
      (h.active (A.mist_patch mu) (by rw [A.up_down (Quay.mist_pen mu)]; exact n))
  have sector : b.Sector s m :=
    of_not_not fun hn => g (funext fun u => of_not_not fun n => hn (live u n).1)
  let B := A.bud sector hc
  refine (A.bark.spared_iff sector (stirred_seed hd) B.card (A.laced_reg hc hl hs h) hf).mp
    ⟨fun u n => (B.energy_tine hd).mpr (live u n).2,?_⟩
  intro t r ht hr σ
  let x := (t,σ)
  have d : Mouth s (b.sites s) r x := ⟨ht,hr⟩
  obtain ⟨k,p,e⟩ := d.paint_map A.toQuay
  by_cases y : c.OnLoom s b m (c.paint s x)
  · exact (((phase_hol_neg (A.fray_phase hc p y hd)).mul (h.hol p)).comp
      (d.hol_paint A.toQuay) e).congr
        (fun _ mz => (A.spared_spun hf (d.move A.toQuay mz).garth).symm)
  · refine (Hol.const 0).congr fun z mz => ?_
    have n : f (c.upChart s (c.paint s z)) = 0 :=
      of_not_not fun nz => y ((A.on_iff hc p (e mz)).mpr
        (h.active (p.move A.stage (e mz)) nz))
    rw [A.spared_spun hf (d.move A.toQuay mz).garth,spun,n,mul_zero,mul_zero]

end Stock

/-! ## Through a Penrose lens

Hereafter `spot` is the map from site-centered coordinates to the
chart. A pitch `r` with price −0.01 suffices; points on any such
lens are near the hard region, regardless of energy.
-/

def spot (c : Chamber) (s : Stage) (r : K) (u : K4) :=
  c.downChart s (s.site r u)

/-- The term multiplied by the transverse label. -/
def shaft (s : Stage) (u : K4) :=
  difZ s.ξ (u 3) 1 * u 2 + u 0

/-- Lens. The transverse coordinate in the centered system
is of price zero. -/
structure Spy (s : Stage) (w : K) (u : K4) : Prop where
  pitch : Price (s.fy (-0.01)) w
  center : Price 0 (u 2)

variable {w : K}

namespace Spy

variable (p : Spy s w u)
include p

theorem move (mz : z ∈ disc s.bandN u) : Spy s w z :=
  ⟨p.pitch, by
    have g : Price 0 (z 2 - u 2) := ((mem_disc.mp mz).apply 2).price.mono (bandN_pos _).le
    simpa only [add_sub_cancel] using p.center.add g⟩

include A

theorem radial : Price (s.fy (-0.01)) (s.site w u 2) :=
  (p.center.mono (by xpay s.weight_pos [])).add
    (by simpa using p.pitch.mul (A.ξ_exact _).price)

theorem mist : Mist s (clearFee s) (s.site w u) :=
  ((alpha_exact s).price.mul (p.radial A)).mono (by xpay s.weight_pos [])

theorem garth : Mist s (garthFee s) (s.site w u) :=
  mist_mono (p.mist A) (by xpay s.weight_pos [])

theorem pen : s.site w u ∈ s.U :=
  Quay.mist_pen (p.garth A)

theorem spot_ring : Price (s.fy 0.45) (c.pJ - c.spot s w u 2) :=
  (A.price_axis (p.pen A) (by xpay s.weight_pos [])).mpr
    (((alpha_exact s).price.mul (p.radial A)).mono (by xpay s.weight_pos []))

theorem patch : c.Loom s b (patchMax s) (c.spot s w u) :=
  A.mist_patch (p.garth A)

end Spy

namespace Stock
open scoped DPrice
include A

theorem beacon_core {z : K} (hr : Price (s.fy 0.45) (c.pJ - z)) :
    c.Beacon s (c.ann.x z) := by
  refine A.beacon ((A.haze_pitch (by xpay s.weight_pos [])).mpr
    (hr.mono (by xpay s.weight_pos []))) ?_
  have h : High (s.fy s.w) (c.xJ - c.ann.x z) := by
    rw [Room.xJ,depth_diff]
    exact (hr.mul A.a_price).high (by xpay s.weight_pos [])
  have g := h.abs_lt
    (show Low (s.fy s.w) (c.xJ/2) by zprice [A.center_exact])
  rw [abs_of_pos (half_pos A.center_pos)] at g
  karith [g,le_abs_self (c.xJ-c.ann.x z),A.front_small,A.center_pos]

theorem spy_brink (p : Spy s w u) :
    c.Brink s (b.sites s) (patchMax s) (c.spot s w u) :=
  let g := A.beacon_core (p.spot_ring A)
  (p.patch A).brink g.wake g.front

/-! ### Mapping of lens discs -/

theorem shaft_move (p : Spy s w u) (mz : z ∈ disc s.bandN u) :
    High s.bandN (shaft s z - shaft s u) := by
  have dz := mem_disc.mp mz
  rw [shaft,shaft, add_sub_add_comm,
    ← sub_add_sub_cancel _ (difZ s.ξ (z 3) 1 * u 2), ← mul_sub, ← sub_mul]
  exact .add (.add (by simpa only [zero_add,Pi.sub_apply] using
    (A.xi.slope (z 3)).mul_high (dz.apply 2))
    (by simpa using (A.xi_dif.shift (by xpay s.weight_pos [])
      (show High s.bandN (z 3 - u 3) from dz.apply 3)).mul_price p.center)) (dz.apply 0)

theorem lens_overlap (u : K4) :
    s.overlapCoord (s.site w u) = s.overlapCoord u + w := by
  change (_ + w * s.ξ (u 3)) / s.ξ (u 3) = _
  rw [add_div,mul_div_cancel_right₀ _ (A.ξ_exact _).ne_zero]

theorem lens_pitch (p : Spy s w u) :
    High (patchMax s)
      (c.pJ - c.spot s w u 2 - s.α * (s.overlapCoord u + w)) := by
  have g := ((alpha_exact s).price.mul
    (A.wand_section (p.pen A) (p.radial A))).high
      (show patchMax s < _ by xpay s.weight_pos [])
  rw [mul_sub, wand,mul_div_cancel₀ _ (alpha_pos s).ne'] at g
  rw [← A.lens_overlap]
  exact g

theorem lens_angle (p : Spy s w u) :
    High s.bandN (c.spot s w u 3 - u 3) :=
  (A.core_angle (p.pen A) (p.radial A)).mono (by xpay s.weight_pos [])

theorem lens_coord (p : Spy s w u) (mz : z ∈ disc s.bandN u) :
    High s.bandN (s.overlapCoord z - s.overlapCoord u) := by
  let a := s.overlapCoord u
  have ha : Price 0 a := A.overlap_price.mpr p.center
  have d : High s.bandN (z 3 - u 3) := (mem_disc.mp mz).apply 3
  have e : a * s.ξ (u 3) = u 2 := div_mul_cancel₀ _ (A.ξ_exact _).ne_zero
  have g : High s.bandN (z 2 - a * s.ξ (z 3)) := by
    rw [← sub_add_sub_cancel _ (a * s.ξ (u 3)),← mul_sub,e,← neg_sub (s.ξ (z 3))]
    exact ((mem_disc.mp mz).apply 2).add (by
      simpa using ha.mul_high (A.ξ_grade.shift (by xpay s.weight_pos []) d).neg)
  change High s.bandN (z 2 / s.ξ (z 3) - a)
  simpa only [sub_div,mul_div_cancel_right₀ _ (A.ξ_exact _).ne_zero, sub_zero] using
    g.div (A.ξ_exact (z 3)).low

theorem lens_y0 (p : Spy s w u) (mz : z ∈ disc s.bandN u) :
    High (s.fy (-0.01)) (s.site w z 0 - s.site w u 0) := by
  change High _ (z 0 + w*s.W (z 3) - (u 0 + w*s.W (u 3)))
  rw [add_sub_add_comm,← mul_sub]
  exact .add (((mem_disc.mp mz).apply 0).mono (by xpay s.weight_pos []))
    ((p.pitch.mul_high (A.planeW.shift (by xpay s.weight_pos [])
      ((mem_disc.mp mz).apply 3))).mono (by xpay s.weight_pos []))

theorem lens_y1 (p : Spy s w u) (mz : z ∈ disc s.bandN u) :
    High (s.fy (-0.02)) (s.site w z 1 - s.site w u 1) := by
  change High _ (z 1 - w*shaft s z - w^2/2 * s.bough (z 3) -
    (u 1 - w*shaft s u - w^2/2 * s.bough (u 3)))
  rw [sub_sub_sub_comm, sub_sub_sub_comm (z 1), ← mul_sub, ← mul_sub]
  have a : Price (s.fy (-0.02)) (w^2/2) := by dprice s.weight_pos [p.pitch]
  exact .sub (.sub (((mem_disc.mp mz).apply 1).mono (by xpay s.weight_pos []))
    ((p.pitch.mul_high (A.shaft_move p mz)).mono (by xpay s.weight_pos [])))
    ((a.mul_high (A.bough.shift (by xpay s.weight_pos [])
      ((mem_disc.mp mz).apply 3))).mono (by xpay s.weight_pos []))

theorem lens_dil (p : Spy s w u) (mz : z ∈ disc s.bandN u) :
    dil s.α (s.site w z) ∈ disc s.bandN (dil s.α (s.site w u)) := by
  rw [mem_disc, high_pi_iff]
  intro i
  rw [Pi.sub_apply,dil,dil,← mul_sub]
  have a := (alpha_exact s).price
  fin_cases i
  · exact (a.mul_high (A.lens_y0 p mz)).mono (by xpay s.weight_pos [])
  · exact ((a.pow 2).mul_high (A.lens_y1 p mz)).mono (by norm_num; xpay s.weight_pos [])
  · exact (a.mul (((p.move mz).radial A).sub (p.radial A))).high (by xpay s.weight_pos [])
  · change High _ (1 * (z 3-u 3))
    rw [one_mul]
    exact (mem_disc.mp mz).apply 3

omit A in
private theorem step {a b c d : K} (h : High r (a-b)) (k : High r (c-d))
    (m : High r (b-d)) : High r (a-c) := by
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using (h.add m).sub k

theorem spot_box (p : Spy s w u) :
    Set.MapsTo (c.spot s w) (disc s.bandN u)
      (rindBox s (patchMax s) (c.spot s w u)) := by
  intro z mz
  have px := p.move mz
  refine of_letter_move (c := c) ⟨mem_disc.mpr ?_,mem_disc.mpr ?_⟩
    (A.kit.deploy_cheap.lip (A.dilates (p.pen A)) (by xpay s.weight_pos [])
      (disc_anti (by xpay s.weight_pos []) (A.lens_dil p mz)))
  · apply step (A.lens_pitch px) (A.lens_pitch p)
    rw [← mul_sub,add_sub_add_right_eq_sub,patchMax,add_comm s.bandN]
    exact (alpha_exact s).price.mul_high (A.lens_coord p mz)
  · exact step (A.lens_angle px) (A.lens_angle p) ((mem_disc.mp mz).apply 3)

theorem third_level {g : K → K} (e : Leveled s g) :
    Hol (fun z => g (z 3)) (disc s.bandN u) :=
  (e.hol (u 3)).comp (.apply .id 3)
    (fun _ mz => mem_disc.mpr (((mem_disc.mp mz).apply 3).mono (by xpay s.weight_pos [])))

theorem shaft_hol :
    Hol (shaft s) (disc s.bandN u) :=
  .add (.mul (A.third_level A.xi_dif) (.apply .id 2)) (.apply .id 0)

theorem site_hol :
    Hol (s.site w) (disc s.bandN u) := by
  rw [hol_pi_iff]
  intro i; fin_cases i
  · exact .add (.apply .id 0) (.mul (.const _) (A.third_level A.planeW))
  · exact .sub (.sub (.apply .id 1) (.mul (.const _) A.shaft_hol))
      (.mul (.const _) (A.third_level A.bough))
  · exact .add (.apply .id 2) (.mul (.const _) (A.third_level A.xi))
  · exact .apply .id 3

theorem spot_hol (p : Spy s w u) :
    Hol (c.spot s w) (disc s.bandN u) :=
  (A.proper.deploy_rate.hol _ (A.dilates (p.pen A))).comp
    (hol_pi_iff.mpr fun i => .mul (.const _) (A.site_hol.apply i))
    (fun _ mz => disc_anti (by xpay s.weight_pos []) (A.lens_dil p mz))

end Stock

/-! ### Phase variation through a lens -/

/-- Price bound on the three coefficients of the Penrose carrier after
the site shift. -/
def Focus (s : Stage) (L : Label) (w : K) : Prop :=
  Price (-s.bandN) L.q ∧ Price (-s.bandN) (L.b - L.q*w) ∧
    Price (-s.bandN) (L.strut - L.b*w + L.q*w^2/2)

variable {L : Label}

namespace Stock
include A

theorem slant_eq (u : K4) :
    slant s L u = L.q * u 1 + L.b * shaft s u - L.strut * s.bough (u 3) := by
  unfold slant Plane.scar Plane.twig shaft Stage.overlapCoord
  field_simp [(A.ξ_exact (u 3)).ne_zero]
  ring

theorem slant_site (u : K4) :
    slant s L (s.site w u) =
      L.q * u 1 + (L.b-L.q*w) * shaft s u -
      (L.strut - L.b*w + L.q*w^2/2) * s.bough (u 3) := by
  have e : shaft s (s.site w u) = shaft s u + w*s.bough (u 3) := by
    change difZ s.ξ (u 3) 1 * (u 2 + w * s.ξ (u 3)) + (u 0 + w*s.W (u 3)) = _
    unfold shaft Plane.bough Plane.twig
    ring
  rw [A.slant_eq,e]
  change L.q * (u 1 - w * shaft s u - w^2/2 * s.bough (u 3)) +
    _ - L.strut * s.bough (u 3) = _
  ring

theorem slant_site_phase (p : Spy s w u) (hf : Focus s L w) :
    Hol (fun z => KC.phase (slant s L (s.site w z))) (disc s.bandN u) := by
  simp only [A.slant_site]
  exact phase_hol_sub (phase_hol_add
    (phase_hol_lin hf.1 (.apply .id 1) (u 1)
      (fun _ mz => mem_disc.mpr ((mem_disc.mp mz).apply 1)))
    (phase_hol_lin hf.2.1 A.shaft_hol (shaft s u)
      (fun _ mz => mem_disc.mpr (A.shaft_move p mz))))
    (phase_hol_lin hf.2.2 (A.third_level A.bough) (s.bough (u 3))
      (fun _ mz => mem_disc.mpr (A.bough.shift (by xpay s.weight_pos [])
        ((mem_disc.mp mz).apply 3))))

omit A in
private theorem focus_hard {k} (f : Flank s L k) (h : s.Energy L w) :
    Focus s L w := by
  have g := f.energy.mp h
  have e : L.q * L.pitch = L.b := mul_div_cancel₀ _ f.exact_q.ne_zero
  refine ⟨f.exact_q.price.mono (by karith [f.lo]), ?_, ?_⟩
  · rw [← e, ← mul_sub, ← neg_sub w]
    exact (f.exact_q.price.mul g.neg).mono (by karith [f.lo])
  · have eq : L.strut - L.b*w + L.q*w^2/2 = L.q * (w - L.pitch)^2 / 2 := by
      rw [← e,Label.strut]
      ring
    rw [eq]
    unfold Params.Energy at h
    simpa only [sub_zero] using h.div (show Low 0 (2 : K) by zprice [])

theorem focus_live (p : Spy s w u) (hc : m.card ≤ s.armCap)
    (y : c.OnLoom s b m (c.spot s w u)) :
    Focus s (flag s b m) w := by
  let B := A.bud y.1 hc
  by_cases hs : (b.charge m.word).2 = 0
  · have g := B.soft_b hs
    refine ⟨B.q_price, ?_, ?_⟩
    · rw [A.flag_q.mpr hs,zero_mul,sub_zero]
      exact g.mono (by xpay s.weight_pos [])
    · rw [Label.strut,A.flag_q.mpr hs,zero_mul,zero_mul,zero_div,add_zero,zero_sub]
      exact (g.mul p.pitch).neg.mono (by xpay s.weight_pos [])
  · obtain ⟨_,f⟩ := B.flank hs
    refine focus_hard f (B.energy_move ((A.live_down hc (p.pen A)).mp y).2 ?_)
    change Price 0 (w - s.overlapCoord _)
    rw [A.lens_overlap,← neg_sub,add_sub_cancel_right]
    exact (A.overlap_price.mpr p.center).neg

/-- The requested chart carrier width in site coordinates. -/
theorem skin_site (p : Spy s w u) (hc : m.card ≤ s.armCap)
    (y : c.OnLoom s b m (c.spot s w u)) :
    Hol (fun z => KC.phase (c.skin s (flag s b m) (c.spot s w z))) (disc s.bandN u) := by
  refine (phase_hol_sub (A.slant_site_phase p (A.focus_live p hc y))
    ((A.fray_phase hc (p.patch A) y (show Stirred s 0 from Price.zero)).comp
      (A.spot_hol p) (A.spot_box p))).congr ?_
  intro z mz
  dsimp only
  rw [fray,tine_zero,spot,A.up_down ((p.move mz).pen A),sub_sub_cancel]

theorem foil_site (p : Spy s w u) (hc : m.card ≤ s.armCap)
    (y : c.OnLoom s b m (c.spot s w u)) (a) :
    Hol (fun z => KC.phase (c.foil s v m a (c.spot s w z))) (disc s.bandN u) := by
  simp only [foil_eq]
  have g := (A.clapper_phase (p.patch A).mem m a).comp (.pair (.const a) (A.spot_hol p))
      (fun _ mz => ⟨mem_disc_self,(p.patch A).coarse (A.spot_box p mz)⟩)
  exact phase_hol_add (phase_hol_add (phase_hol_add (A.skin_site p hc y) (.const _)) (.const _))
    g

/-- A field stripped in wake boxes is unconditionally holomorphic
in the site lenses. -/
theorem lens {f : SkyField} (p : Spy s w u) (hc : m.card ≤ s.armCap)
    (hf : c.Rind s v l m f) (a) :
    Hol (fun z => f (a,c.pen s (s.site w z))) (disc s.bandN u) := by
  have b₀ := A.spy_brink p
  by_cases y : c.OnLoom s b m (c.spot s w u)
  · refine ((A.foil_site p hc y a).mul
      ((hf.hol a b₀.wake b₀.husk).comp (.pair (.const _) (A.spot_hol p))
        (fun _ mz => ⟨mem_disc_self,A.spot_box p mz⟩))).congr ?_
    intro z mz
    dsimp only [Function.comp_apply,bast]
    rw [← mul_assoc,← KC.phase_add,add_neg_cancel,KC.phase_zero,one_mul]
    rfl
  · refine (Hol.const 0).congr fun z mz => ?_
    symm
    exact of_not_not fun n => y ((A.on_iff hc (p.patch A) (A.spot_box p mz)).mpr
      (hf.active (A.spy_brink (p.move mz)).wake n))

end Stock

end

/-! ## Reindexing carriers

Still using the same book. At the last band we can put any rind
onto a single local marker (from a marker set for the tier). This
will serve both the high decoder and optical spectrum testing.
-/

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave} {f : SkyField}

theorem Rind.relabel (hf : c.Rind s v l m f) (sec : b.Sector s n)
    (e : n.word = m.word) : c.Rind s v l n f := by
  have a : c.bast s v n f = c.bast s v m f := by
    funext z
    rw [bast,bast,foil,foil,e]
  refine ⟨?_,fun w => ?_,fun x _ _ w h => ?_⟩
  · intro x q w ne
    rw [e]
    exact ⟨sec,(hf.active w ne).2⟩
  · rw [a]; exact hf.beats w
  · rw [a]; exact hf.hol x w h

namespace Stock
variable (A : c.Stock s d G v s.lastBand)
include A

theorem rind_clear (hc : m.card ≤ s.shelves) (hm : b.Clear m) :
    c.Rind s v s.lastBand m 1 := by
  have h : (b.charge m.word).2 = 0 := by rw [A.book.charge_of_clear hm]
  let B : c.Bud s d G v s.lastBand m := ⟨A,hm.sector,hc⟩
  have e : c.bast s v m 1 = fun z => KC.phase (-c.foil s v m z.1 z.2) :=
    funext (fun _ => mul_one _)
  refine ⟨fun _ _ => ⟨B.sector, energy_vacant (A.flag_q.mpr h)⟩,?_,?_⟩
  · intro q _
    obtain ⟨i,g,n⟩ := B.soft_beat h
    let z := KC.phase (c.skin s (flag s b m) q)
    refine ⟨_, A.ear.conjugate (A.ear.mul A.full (A.ear.const _ z) (A.ear.wave g)), fun a => ?_⟩
    rw [e]
    dsimp only [z]
    rw [B.foil_soft h, n, ← KC.phase_add, KC.conj_phase]
  · intro a q r w p
    let g : c.Brink s (b.sites s) r q := ⟨w,p⟩
    rw [e]
    exact (phase_hol_neg (B.foil_soft_phase h (g.mem_Q A.toQuay))).mono g.veranda

/-- Reindex by multiplying by the constant in a clear sector. -/
theorem rind_change (hc : m.card ≤ s.armCap) (hn : n.card ≤ s.armCap)
    (hf : c.Rind s v s.lastBand m f) (he : b.Clear (m + n.flip)) (hs : b.Sector s n) :
    c.Rind s v s.lastBand n f := by
  have g := he.flip
  let o := (m + n.flip).flip
  have t : m.card + o.card ≤ s.shelves := by
    have e : s.armCap + (s.armCap + s.armCap) ≤ s.shelves := by
      rw [← Nat.cast_le (α := ℝ),Nat.cast_add,Nat.cast_add]; xpay []
    simp only [o, Ink.card_flip, Multiset.card_add]
    exact (Nat.add_le_add hc (Nat.add_le_add hc hn)).trans e
  have h := A.rind_mul (m := m) (n := o) (by rwa [Multiset.card_add]) hf
    (A.rind_clear ((Nat.le_add_left ..).trans t) g)
  rw [mul_one] at h
  exact h.relabel hs (by simp only [Ink.word_add,o,Ink.word_flip]; abel)

theorem rind_marker {k : ℕ} {S} (hk : k ≤ s.armCap) (hS : b.Marks s k S)
    (hc : m.card ≤ k) (hf : c.Rind s v s.lastBand m f) :
    ∃ n ∈ S, b.Local s n ∧ c.Rind s v s.lastBand n f := by
  by_cases hs : b.Sector s m
  · obtain ⟨x,y,rfl,hx,hy⟩ := hs
    have h : x.card ≤ k := le_trans (by rw [Multiset.card_add]; exact Nat.le_add_right ..) hc
    obtain ⟨n,sn,ln,e⟩ := hS.cover h hx
    refine ⟨n,sn,ln,A.rind_change (hc.trans hk) ((hS.size sn).trans hk) hf ?_ ln.sector⟩
    rw [add_right_comm]; exact e.add hy
  · refine ⟨0,hS.zero, fun i hi => (Multiset.notMem_zero _ hi).elim,
      A.rind_congr A.rind_zero fun a q w =>
        (of_not_not fun n => hs (hf.active w n).1).symm⟩

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
