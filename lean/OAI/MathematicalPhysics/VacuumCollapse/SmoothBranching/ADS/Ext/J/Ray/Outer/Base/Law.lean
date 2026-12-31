module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Street
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Kernel

/-!
# Preliminary angular localization: work algebra

A work rule for spatial Hamiltonians on the priced belt and band.
We keep track simultaneously of
- analyticity in the window sense (including a uniform fine scale),
- price,
- homogeneity,
- vanishing (or at least axial symmetry) outside the core,
- spectrum under time × axial translations.

For the localized bracket, only the *second* argument has to vanish.
Degree is for spectral word costs, independent of valuation price.
The drift and bracket operations can be defined everywhere, with
the laws that have geometric content required only on the band.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Base

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay

open ZoomCalc Set Filter T.Glide
open scoped Matrix
local notation "Jac" => T.Glide.jac
variable [Zoom] [Request] [Design] [Forecast]

section

variable (s : Base)

def Tags (i : ℕ) (z : Point) := s.small () i (s.tip z.1)

structure Shape (i : ℕ) (f : Graph) : Prop where
  hol {z : Point} : s.Band z → Hol f (s.win z)
  lifts : LiftsOn f s.zone
  deck {z d} : s.Band z → s.t.Deck d → f (z.1+d, z.2) = f z
  range {z : Point} : s.Band z → s.t.Range (s.Tags i z) (fun x => f (walk x z))

structure Sail (i : ℕ) (f : Graph) : Prop extends s.Shape i f where
  conic {z : Point} {m} : s.Band z → 0 < m → ExactPrice 0 m → f (Plate.zoom m z) = m * f z

def Soft (f : Graph) : Prop :=
  ∀ ⦃z⦄, s.Band z → ¬ s.Core z.1 → ∀ a, f (walk (0, a) z) = f z

def Dock (f : Graph) : Prop :=
  ∀ ⦃z⦄, s.Band z → ¬ s.Core z.1 → f z = 0

def Fee (p : ℝ) (f : Graph) : Prop := ∀ ⦃z⦄, s.Band z → Price p (f z)

structure Ship (i : ℕ) (p : ℝ) (f : Graph) : Prop extends s.Sail i f where
  soft : s.Soft f
  fee : s.Fee p f

variable {s} {i j : ℕ} {z : Point} {f g : Graph} {p q : ℝ}

theorem Band.walk_ok (hz : s.Band z) (x) : s.Band (walk x z) := hz.shift rfl

theorem core_walk (s : Base) (x) (z : Point) : s.Core (walk x z).1 ↔ s.Core z.1 := by
  change High _ (z.1 2 + 0 - _) ↔ _
  rw [add_zero]
  rfl

theorem Band.zoom (hz : s.Band z) {m} (hm : ExactPrice 0 m) :
    s.Band (Plate.zoom m z) :=
  ⟨hz.belt, Plate.zoom_mem_band hz.band hm⟩

theorem Dock.soft (hf : s.Dock f) : s.Soft f := by
  intro z hz k a
  rw [hf hz k, hf (hz.walk_ok _) (mt (core_walk ..).mp k)]

theorem Shape.add (hf : s.Shape i f) (hg : s.Shape i g) :
    s.Shape i (f + g) where
  hol hz := (hf.hol hz).add (hg.hol hz)
  lifts := hf.lifts.add hg.lifts
  deck hz hd := by rw [Pi.add_apply, hf.deck hz hd, hg.deck hz hd]; rfl
  range hz := (hf.range hz).add (hg.range hz)

theorem Fee.add (hf : s.Fee p f) (hg : s.Fee p g) : s.Fee p (f + g) :=
  fun _ hz => (hf hz).add (hg hz)

theorem Dock.add (hf : s.Dock f) (hg : s.Dock g) : s.Dock (f + g) :=
  fun _ hz k => by rw [Pi.add_apply, hf hz k, hg hz k, add_zero]

theorem Soft.add (hf : s.Soft f) (hg : s.Soft g) : s.Soft (f + g) :=
  fun _ hz k a => by rw [Pi.add_apply, hf hz k a, hg hz k a]; rfl

theorem Sail.add (hf : s.Sail i f) (hg : s.Sail i g) : s.Sail i (f + g) :=
  ⟨hf.toShape.add hg.toShape, fun hz hp hm => by
    rw [Pi.add_apply, hf.conic hz hp hm, hg.conic hz hp hm, ← mul_add]; rfl⟩

theorem Ship.add (hf : s.Ship i p f) (hg : s.Ship i p g) : s.Ship i p (f + g) :=
  ⟨hf.toSail.add hg.toSail, hf.soft.add hg.soft, hf.fee.add hg.fee⟩

theorem Shape.sub (hf : s.Shape i f) (hg : s.Shape i g) :
    s.Shape i (f - g) where
  hol hz := (hf.hol hz).sub (hg.hol hz)
  lifts := hf.lifts.sub hg.lifts
  deck hz hd := by rw [Pi.sub_apply, hf.deck hz hd, hg.deck hz hd]; rfl
  range hz := (hf.range hz).sub (hg.range hz)

theorem Fee.sub (hf : s.Fee p f) (hg : s.Fee p g) : s.Fee p (f - g) :=
  fun _ hz => (hf hz).sub (hg hz)

theorem Dock.sub (hf : s.Dock f) (hg : s.Dock g) : s.Dock (f - g) :=
  fun _ hz k => by rw [Pi.sub_apply, hf hz k, hg hz k, sub_zero]

theorem Soft.sub (hf : s.Soft f) (hg : s.Soft g) : s.Soft (f - g) :=
  fun _ hz k a => by rw [Pi.sub_apply, hf hz k a, hg hz k a]; rfl

theorem Sail.sub (hf : s.Sail i f) (hg : s.Sail i g) : s.Sail i (f - g) :=
  ⟨hf.toShape.sub hg.toShape, fun hz hp hm => by
    rw [Pi.sub_apply, hf.conic hz hp hm, hg.conic hz hp hm, ← mul_sub]; rfl⟩

theorem Ship.sub (hf : s.Ship i p f) (hg : s.Ship i p g) : s.Ship i p (f - g) :=
  ⟨hf.toSail.sub hg.toSail, hf.soft.sub hg.soft, hf.fee.sub hg.fee⟩

theorem Shape.mul [FourierTheory] (hf : s.Shape i f) (hg : s.Shape j g) :
    s.Shape (i+j) (f * g) where
  hol hz := (hf.hol hz).mul (hg.hol hz)
  lifts := hf.lifts.mul hg.lifts
  deck hz hd := by rw [Pi.mul_apply, hf.deck hz hd, hg.deck hz hd]; rfl
  range hz := (hf.range hz).mul (hg.range hz) (fun _ _ => s.loft.closed.add)

theorem Fee.mul (hf : s.Fee p f) (hg : s.Fee q g) : s.Fee (p+q) (f * g) :=
  fun _ hz => (hf hz).mul (hg hz)

theorem Shape.mono (hf : s.Shape i f) (hi : i ≤ j) : s.Shape j f :=
  {hf with range := fun hz => (hf.range hz).mono (fun _ => s.loft.closed.mono hi)}

theorem Sail.mono (hf : s.Sail i f) (hi : i ≤ j) : s.Sail j f :=
  ⟨hf.toShape.mono hi, hf.conic⟩

theorem Fee.mono (hf : s.Fee p f) (hp : q ≤ p) : s.Fee q f :=
  fun _ hz => (hf hz).mono hp

theorem Ship.mono (hf : s.Ship i p f) (hi : i ≤ j) (hp : q ≤ p) : s.Ship j q f :=
  ⟨hf.toSail.mono hi, hf.soft, hf.fee.mono hp⟩

theorem Dock.zero : s.Dock 0 := fun _ _ _ => rfl

theorem Sail.zero : s.Sail i 0 where
  hol _ := .const _
  lifts := .const _
  deck _ _ := rfl
  range _ := .zero
  conic _ _ _ := (mul_zero _).symm

theorem Fee.zero : s.Fee p 0 := fun _ _ => .zero
theorem Ship.zero : s.Ship i p 0 := ⟨.zero, Dock.zero.soft, .zero⟩

theorem Dock.mul_left (hf : s.Dock f) (g : Graph) : s.Dock (g * f) :=
  fun _ hz k => by rw [Pi.mul_apply, hf hz k, mul_zero]

theorem Dock.smul (hf : s.Dock f) (a : K) : s.Dock (a • f) := hf.mul_left (fun _ => a)

theorem Sail.smul (hf : s.Sail i f) (a : K) : s.Sail i (a • f) where
  hol hz := (Hol.const a).mul (hf.hol hz)
  lifts := (LiftsOn.const a).mul hf.lifts
  deck hz hd := congrArg (a * ·) (hf.deck hz hd)
  range hz := (hf.range hz).const_mul a
  conic hz hp hm := by rw [Pi.smul_apply, smul_eq_mul, hf.conic hz hp hm, mul_left_comm]; rfl

theorem Ship.smul (hf : s.Ship i p f) {a : K} (ha : Price 0 a) : s.Ship i p (a • f) :=
  ⟨hf.toSail.smul a,
    fun _ hz k t => congrArg (a * ·) (hf.soft hz k t),
    fun _ hz => (ha.mul (hf.fee hz)).mono (zero_add _).ge⟩

/-- A scalar coefficient independent of the translation variables,
and homogeneous of degree zero. -/
structure Flat (s : Base) (f : Graph) : Prop where
  hol {z : Point} : s.Band z → Hol f (s.win z)
  lifts : LiftsOn f s.zone
  shift {z : Point} {d : X4} : s.Band z → d 2 = 0 → Turn (d 3) → f (z.1+d, z.2) = f z
  conic {z : Point} {m} : s.Band z → 0 < m → ExactPrice 0 m → f (Plate.zoom m z) = f z

theorem Flat.walk_eq (hf : s.Flat f) (hz : s.Band z) (x) :
    f (walk x z) = f z := hf.shift hz rfl zero_turn

theorem Flat.mul (hf : s.Flat f) (hg : s.Flat g) : s.Flat (f*g) where
  hol hz := (hf.hol hz).mul (hg.hol hz)
  lifts := hf.lifts.mul hg.lifts
  shift hz hr hs := congrArg₂ (· * ·) (hf.shift hz hr hs) (hg.shift hz hr hs)
  conic hz hp hm := congrArg₂ (· * ·) (hf.conic hz hp hm) (hg.conic hz hp hm)

theorem Flat.act (hf : s.Flat f) (hg : s.Sail i g) : s.Sail i (f*g) where
  hol hz := (hf.hol hz).mul (hg.hol hz)
  lifts := hf.lifts.mul hg.lifts
  deck hz hd := congrArg₂ (· * ·) (hf.shift hz hd.pitch hd.circuit) (hg.deck hz hd)
  range hz := by simp only [Pi.mul_apply, hf.walk_eq hz]; exact (hg.range hz).const_mul _
  conic hz hp hm := by
    rw [Pi.mul_apply, hf.conic hz hp hm, hg.conic hz hp hm, mul_left_comm]; rfl

/-! ### Translating and differentiating -/

theorem Band.evt (hz : s.Band z) : ∀ᶠ x in nhdsZ z, s.Band x :=
  ⟨_, fun _ => hz.around⟩

variable [ArcTheory] [PlaneTheory]

def part (v : Point) : Graph →ₗ[K] Graph where
  toFun f z := Picard.rate z v f
  map_add' f g := funext (fun _ => map_add _ f g)
  map_smul' a f := funext (fun _ => map_smul _ a f)

variable {v : Point}

theorem Shape.fine (hf : s.Shape i f) (hz : s.Band z) : Hol f (disc s.fine z) :=
  (hf.hol hz).mono hz.win_fine

theorem Shape.atZ (hf : s.Shape i f) (hz : s.Band z) : HolAt f z :=
  ⟨_, hf.fine hz⟩

theorem Shape.eq (hf : s.Shape i f) (hz : s.Band z) (v) :
    part v f z = difZ f z v := Picard.rate_eq ((hf.atZ hz).hasDifZ v)

private theorem Shape.dif_deck (hf : s.Shape i f) (hz : s.Band z) {d} (hd : s.t.Deck d) (v) :
    difZ f (z.1+d, z.2) v = difZ f z v := by
  have m : HasDifZ (fun x : Point => (x.1+d, x.2)) z v v := by
    simpa using ((HasDifZ.id (x := z) (v := v)).fst.add (HasDifZ.const d)).pair HasDifZ.id.snd
  exact ((m.comp (hf.atZ (hz.shift hd.pitch))).congr
    (g := f) (hz.evt.mono (fun _ hx => hf.deck hx hd))).difZ.symm

theorem Shape.part [TransferTheory] [FilterTheory] [IntegrationTheory]
    (hf : s.Shape i f) (hv : Price 0 v) : s.Shape i (Base.part v f) where
  hol hz := ((hf.hol hz).hol_difZ_const hz.wide v).congr
    (fun _ hx => (hf.eq (Window.ok hx) v).symm)
  lifts := ((hf.lifts.difZ_local (fun _ (hz : s.Band _) =>
    ⟨fun _ => hz.around, hf.fine hz⟩)).comp (LiftsOn.id.pair (.const v))
      (fun _ hx => ⟨hx, trivial⟩)).congr (fun _ hx => (hf.eq hx v).symm)
  deck hz hd := by rw [hf.eq (hz.shift hd.pitch), hf.eq hz, hf.dif_deck hz hd]
  range {z} hz := by
    let a := mon s.fine
    let w := a • v
    have hw : Price s.fine w := ((Price.mon _).smul hv).mono (add_zero _).ge
    have shift (x : Point) (t) (ht : t ∈ delta) : x + t • w ∈ disc s.fine x := by
      rw [mem_disc, add_sub_cancel_left]
      exact ((show High 0 t from ht).smul_price hw).mono (zero_add _).ge
    refine Tempo.Range.deriv (F := fun t x => f (walk x z + t • w)) (v := a⁻¹)
      (fun x => hf.fine (hz.walk_ok x) (.line _ _) (fun t ht => shift _ t ht)) ?_ ?_
    · intro t ht
      have hx := hz.win_fine (shift z t ht)
      have d := s.tip_sub _ _ (Window.seat hx)
      have e (x) : walk x z + t • w = walk x (z+t • w) :=
        Prod.ext (add_right_comm _ _ _) rfl
      simp_rw [e]
      exact (hf.range (Window.ok hx)).mono (fun _ h => s.loft.closed.recenter h d)
    · intro x
      have d : HasDifZ (fun t : K => walk x z + t • w) 0 a⁻¹ v := by
        have nz : a ≠ 0 := (mon_pos _).ne'
        simpa [w, inv_smul_smul₀ nz] using
          (HasDifZ.const (walk x z)).add
            ((HasDifZ.id (x := (0 : K)) (v := a⁻¹)).smul (.const w))
      have k := d.comp (g := f) (by rw [zero_smul, add_zero]; exact hf.atZ (hz.walk_ok x))
      rw [zero_smul, add_zero] at k
      rwa [hf.eq (hz.walk_ok x)]

theorem Shape.part_fee (hf : s.Shape i f) (hp : s.Fee p f) (hv : Price 0 v) :
    s.Fee (p - s.fine) (Base.part v f) := by
  intro z hz
  rw [hf.eq hz]
  exact ((hf.fine hz).price_difZ_disc (fun _ hx => hp (hz.around hx)) mem_disc_self hv).mono
    (by linarith only)

-- This doesn't even require analyticity.

omit [PlaneTheory] [ArcTheory] in
theorem Dock.part (hf : s.Dock f) (v) : s.Dock (Base.part v f) := by
  intro z hz k
  exact Picard.rate_eq ((HasDifZ.const 0).congr
    ⟨s.fine, fun _ hx => (hf (hz.around hx)
      (fun c => k (c.around (High.fst hx).sub_symm))).symm⟩)

theorem Sail.zoom_part (hf : s.Sail i f) (hz : s.Band z) {m : K}
    (hp : 0 < m) (hm : ExactPrice 0 m) (v : Point) :
    part (Plate.zoom m v) f (Plate.zoom m z) = m * part v f z := by
  let h := HasDifZ.id (x := z) (v := v)
  have k : HasDifZ (Plate.zoom m) z v (Plate.zoom m v) :=
    h.fst.pair (h.snd.const_smul m)
  rw [hf.eq (hz.zoom hm), hf.eq hz]
  exact ((k.comp (hf.atZ (hz.zoom hm))).congr
    (hz.evt.mono (fun _ hx => hf.conic hx hp hm))).uniq
      (((hf.atZ hz).hasDifZ v).const_smul m)

/-! ### Drift and bracket -/

def dx (k : Fin 4) := part (E k, 0)

abbrev mom (k : Fin 3) : KV 3 := Pi.single k 1
def dp (k : Fin 3) := part (0, mom k)

def term (f g : Graph) (k : Fin 3) :=
  dp k f * dx k.succ g - dx k.succ f * dp k g

def br (f g : Graph) := ∑ k : Fin 3, term f g k

section
omit [Request] [Design] [Forecast] [PlaneTheory] [ArcTheory]

theorem add_br (f g h : Graph) : br (f+g) h = br f h + br g h := by
  simp only [br, term, map_add, add_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => (sub_add_sub_comm ..).symm)

theorem br_add (f g h : Graph) : br f (g+h) = br f g + br f h := by
  simp only [br, term, map_add, mul_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => (sub_add_sub_comm ..).symm)

theorem smul_br (a : K) (f g : Graph) : br (a • f) g = a • br f g := by
  simp only [br, term, map_smul, smul_mul_assoc, ← smul_sub, Finset.smul_sum]

theorem eX (k) : Price 0 ((E k, 0) : Point) :=
  (price_single k .one).pair .zero

theorem eP (k) : Price 0 ((0, mom k) : Point) :=
  Price.zero.pair (price_single k .one)

end

def D (s : Base) : Picard.Drift Point where
  D g := dx 0 g + br (pil s.spine) g
  br := br
  D_add f g := by rw [map_add, br_add, add_add_add_comm]
  add_br := add_br
  br_add := br_add
  smul_br := smul_br

theorem Sail.dx [TransferTheory] [FilterTheory] [IntegrationTheory]
    (hf : s.Sail i f) (k) : s.Sail i (Base.dx k f) :=
  ⟨hf.part (eX k), fun hz hp hm =>
    by simpa only [Base.dx, Plate.zoom, smul_zero] using hf.zoom_part hz hp hm (E k, 0)⟩

theorem Sail.dp (hf : s.Sail i f) (hz : s.Band z) {m : K}
    (hp : 0 < m) (hm : ExactPrice 0 m) (k) :
    Base.dp k f (Plate.zoom m z) = Base.dp k f z := by
  have d := hf.zoom_part hz hp hm (0, mom k)
  have e : Plate.zoom m (0, mom k) = m • (0, mom k) := Prod.ext (smul_zero m).symm rfl
  rwa [e, hf.eq (hz.zoom hm), (hf.atZ (hz.zoom hm)).difZ_dir_smul,
    ← hf.eq (hz.zoom hm), smul_eq_mul, mul_right_inj' hp.ne'] at d

theorem Sail.br [TransferTheory] [FilterTheory] [IntegrationTheory] [FourierTheory]
    (hf : s.Sail i f) (hg : s.Sail j g) :
    s.Sail (i+j) (Base.br f g) := by
  have h (k) : s.Sail (i+j) (term f g k) := by
    refine ⟨((hf.part (eP k)).mul (hg.dx k.succ).toShape).sub
      ((hf.dx k.succ).toShape.mul (hg.part (eP k))), ?_⟩
    intro z m hz hp hm
    simp only [term, Pi.sub_apply, Pi.mul_apply, hf.dp hz hp hm, hg.dp hz hp hm,
      (hf.dx k.succ).conic hz hp hm, (hg.dx k.succ).conic hz hp hm]
    rw [mul_sub, mul_left_comm _ m, mul_assoc]
  rw [Base.br, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem Shape.fee_br (hf : s.Shape i f) (hg : s.Shape j g)
    (hp : s.Fee p f) (hq : s.Fee q g) :
    s.Fee ((p-s.fine)+(q-s.fine)) (br f g) := by
  have h (k) : s.Fee ((p-s.fine)+(q-s.fine)) (term f g k) :=
    ((hf.part_fee hp (eP k)).mul (hg.part_fee hq (eX k.succ))).sub
      ((hf.part_fee hp (eX k.succ)).mul (hg.part_fee hq (eP k)))
  rw [br, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

omit [ArcTheory] [PlaneTheory] in
theorem Dock.br (hg : s.Dock g) (f : Graph) : s.Dock (Base.br f g) := by
  have h (k) : s.Dock (term f g k) :=
    ((hg.part (E k.succ, 0)).mul_left (dp k f)).sub
      ((hg.part (0, mom k)).mul_left (dx k.succ f))
  rw [Base.br, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

section
omit [Request] [Design] [Forecast] [PlaneTheory]

omit [ArcTheory] in
private theorem dir_expansion (f : Graph) (z : Point) :
    Plate.charVec f z = (E 0, 0) + ∑ k : Fin 3,
      (Plate.dp f z k • (E k.succ, 0) - Plate.dx f z k • (0, mom k)) := by
  rw [Plate.charVec, Fin.sum_univ_three]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero]
    ext k; fin_cases k <;> simp [E] <;> rfl
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_zero, zero_sub, zero_add]
    ext k; fin_cases k <;> simp [mom]

private theorem part_hol (hf : HolAt f z) (v) : part v f z = difZ f z v :=
  Picard.rate_eq (hf.hasDifZ v)

theorem drift_eq (hf : HolAt f z) (hg : HolAt g z) :
    Plate.drift f g z = (dx 0 g + br f g) z := by
  rw [Plate.drift, dir_expansion, hg.difZ_dir_add, hg.difZ_dir_sum, br, dx,
    Pi.add_apply, part_hol hg, Finset.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun k _ => ?_))
  rw [hg.difZ_dir_sub, hg.difZ_dir_smul, hg.difZ_dir_smul]
  simp only [term, dp, dx, Pi.sub_apply, Pi.mul_apply, part_hol hf, part_hol hg]
  rfl

end

theorem Shape.drift_eq (hf : s.Shape i f) (hz : s.Band z) :
    Plate.drift (pil s.spine) f z = s.D.D f z :=
  Base.drift_eq hz.optical.holAt (hf.atZ hz)

/-! ### Inputs and output -/

variable (s)

abbrev start := s.m.v 241.42
abbrev cap := s.m.v 241.44
abbrev initial := s.H - pil s.spine

omit [ArcTheory] [PlaneTheory] in
theorem freq_ne : s.t.freq ≠ 0 := s.input.valid.freq_pos.ne'

omit [PlaneTheory] in
theorem input_range (hz : s.Band z) :
    s.t.Range (s.Tags s.start z) (fun x => s.H (walk x z)) :=
  s.input.periodic.range s.freq_ne s.input.valid.m_int hz.band.ne_zero
    (s.lifts_input.comp (((LiftsOn.const _).add lifts_stepVec).pair (LiftsOn.const _))
      (fun x _ => hz.walk_ok x))
    (fun _ => hz.allowed)

theorem input_sail : s.Sail s.start s.H where
  hol hz := hz.input_hol
  lifts := s.lifts_input
  deck hz hd := s.input.periodic _ hz.band.ne_zero _ hd
  range hz := s.input_range hz
  conic hz hp _ := s.input.conic hz.band.ne_zero hp

section
omit [ArcTheory] [PlaneTheory]

theorem input_soft : s.Soft s.H := by
  intro z hz k a
  by_contra h
  exact k (core_of_hard hz.on hz.band.ne_zero ⟨a, h⟩)

theorem pil_walk (hz : s.Band z) (x) : pil s.spine (walk x z) = pil s.spine z :=
  hz.optical.periodic _ rfl zero_turn

end

variable [FourierTheory]

omit [ArcTheory] [PlaneTheory] in
theorem pil_sail : s.Sail 0 (pil s.spine) where
  hol {z} hz := (s.pil_rate.hol _ hz.air).mono
    ((s.win_subset z).trans (disc_anti (by xpay s.wt [])))
  lifts := s.pil_rate.lifts.mono (fun _ hz => Band.air hz)
  deck hz hd := hz.optical.periodic _ hd.pitch hd.circuit
  range hz := by
    simp only [s.pil_walk hz]; exact Tempo.Range.const (s.loft.closed.zero ..) _
  conic hz hp _ := hz.optical.conic _ hp

theorem start_ship : s.Ship s.start s.T.toScene.fund s.initial :=
  ⟨s.input_sail.sub (s.pil_sail.mono (Nat.zero_le _)),
    s.input_soft.sub (fun _ hz _ _ => s.pil_walk hz _),
    fun _ hz => hz.paid⟩

variable {s}

theorem Sail.D [TransferTheory] [FilterTheory] [IntegrationTheory]
    (hf : s.Sail i f) : s.Sail i (s.D.D f) :=
  (hf.dx 0).add ((s.pil_sail.br hf).mono (Nat.zero_add i).le)

omit [ArcTheory] [PlaneTheory] [FourierTheory] in
theorem Dock.D (hf : s.Dock f) : s.Dock (s.D.D f) :=
  (hf.part _).add (hf.br (pil s.spine))

end

/-! ## Picard; the local task -/

variable (s : Base)

/-- Eligibility for the terminal spectrum. -/
def Eligible (z : Point) (l : Freq) : Prop :=
  s.Tags s.cap z l ∧ (l.2 ≠ 0 → Price (-2*s.ny (s.reach s.δ l)) (s.jet z))

def Legal (f : Graph) : Prop :=
  ∀ ⦃z⦄, s.Band z → s.t.Range (s.Eligible z) (fun x => f (walk x z))

structure Local (i : ℕ) (p : ℝ) (f : Graph) : Prop where
  sail : s.Sail i f
  dock : s.Dock f
  fee : s.Fee p f

/-- Task for the fast averaging step. `b` is the part projected out of f;
g the corresponding generator; their error in the drift equation gains.
The gain may depend on the instance (in particular, on δ). -/
def Patch (r : ℝ) : Prop :=
  ∀ ⦃i⦄, i ≤ s.cap → ∀ ⦃p f⦄, s.Ship i p f →
    ∃ b g, s.Local i p b ∧ s.Local i p g ∧ s.Legal (f - b) ∧
      s.Local i (p+r) (s.D.D g + b)

abbrev grain := s.T.budget 0.1

def target (n : ℕ) := (n : ℝ) * s.grain

def law : Picard.Law Point :=
  fun l i n f => s.Ship i (s.target n) f ∧ (l = true → s.Dock f)

abbrev Works := Picard.Setup s.law s.D s.Legal s.cap

theorem grain_nn : 0 ≤ s.grain := by xpay s.wt []
theorem target_mono : Monotone s.target := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) s.grain_nn

variable {s} {f g : Graph} {i j n : ℕ} {p q r : ℝ}

theorem Legal.add (hf : s.Legal f) (hg : s.Legal g) : s.Legal (f+g) :=
  fun _ hz => (hf hz).add (hg hz)

theorem Local.add (hf : s.Local i p f) (hg : s.Local i p g) : s.Local i p (f+g) :=
  ⟨hf.sail.add hg.sail, hf.dock.add hg.dock, hf.fee.add hg.fee⟩

theorem Local.sub (hf : s.Local i p f) (hg : s.Local i p g) : s.Local i p (f-g) :=
  ⟨hf.sail.sub hg.sail, hf.dock.sub hg.dock, hf.fee.sub hg.fee⟩

theorem Local.mono (hf : s.Local i p f) (hp : q ≤ p) : s.Local i q f :=
  ⟨hf.sail, hf.dock, hf.fee.mono hp⟩

theorem Local.ship (hf : s.Local i p f) : s.Ship i p f :=
  ⟨hf.sail, hf.dock.soft, hf.fee⟩

theorem Local.law (hf : s.Local i p f) (hp : s.target n ≤ p) : s.law true i n f :=
  ⟨(hf.mono hp).ship, fun _ => hf.dock⟩

/-- Boost the gain by iteration. -/
theorem Patch.step (h : s.Patch r) (hr : 0 ≤ r) (hq : s.Patch q) : s.Patch (r+q) := by
  intro i hi p f hf
  obtain ⟨b, g, hb, hg, leg, e⟩ := h hi hf
  let x := s.D.D g + b
  obtain ⟨b', g', hb', hg', leg', e'⟩ := hq hi e.ship
  have le : p ≤ p+r := le_add_of_nonneg_right hr
  refine ⟨b-x+b', g+g', (hb.sub (e.mono le)).add (hb'.mono le), hg.add (hg'.mono le), ?_, ?_⟩
  · rw [show f - (b-x+b') = (f-b)+(x-b') by abel]
    exact leg.add leg'
  · rw [s.D.D_add,
      show s.D.D g + s.D.D g' + (b-x+b') = s.D.D g' + b' by unfold x; abel, ← add_assoc]
    exact e'

theorem Patch.boost (h : s.Patch r) (hr : 0 < r) (q : ℝ) : s.Patch q := by
  have aux (n : ℕ) : s.Patch (((n:ℝ)+1) * r) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ, add_comm _ (1:ℝ), add_mul, one_mul]
      exact h.step hr.le ih
  obtain ⟨n, hn⟩ := exists_nat_gt (q/r)
  have le := (div_lt_iff₀ hr).mp hn
  intro i hi p f hf
  obtain ⟨b, g, hb, hg, l, e⟩ := aux n hi hf
  exact ⟨b, g, hb, hg, l, e.mono (by linarith only [hr, le])⟩

variable [ArcTheory] [PlaneTheory] [FourierTheory]

theorem Patch.works [TransferTheory] [FilterTheory] [IntegrationTheory]
    (h : s.Patch r) (hr : 0 < r) : s.Works where
  widen hf := ⟨hf.1, by simp⟩
  weaken hf hi hn := ⟨hf.1.mono hi (s.target_mono hn), hf.2⟩
  zero := ⟨.zero, fun _ => .zero⟩
  add hf hg := ⟨hf.1.add hg.1, fun he => (hf.2 he).add (hg.2 he)⟩
  smul hf hc := ⟨hf.1.smul hc, fun he => (hf.2 he).smul _⟩
  legal_zero := fun _ _ => .zero
  legal_add := Legal.add
  bracket := by
    intro f g i n m hf hg k _
    let l : s.Local (i+i) ((s.target n - s.fine)+(s.target m-s.fine)) (s.D.br f g) :=
      ⟨hf.1.toSail.br hg.1.toSail, (hg.2 rfl).br f,
        hf.1.fee_br hg.1.toShape hf.1.fee hg.1.fee⟩
    rw [two_mul]
    apply l.law
    unfold target
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
    linarith only [show 2*s.fine ≤ s.grain by xpay s.wt []]
  solve := by
    intro f i n hf _ hi
    obtain ⟨b, g, hb, hg, l, e⟩ := h.boost hr s.grain hi hf.1
    have t := s.target_mono (Nat.sub_le n 1)
    exact ⟨b, g, hb.law t, hg.law t, l, e.law (by simp [target, add_mul])⟩

theorem start_law (s : Base) : s.law false s.start 4 s.initial :=
  ⟨s.start_ship.mono le_rfl (by unfold target; push_cast; xpay s.wt []), by simp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Base
