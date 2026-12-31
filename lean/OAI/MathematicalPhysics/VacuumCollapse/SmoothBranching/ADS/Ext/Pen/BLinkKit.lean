module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotSpot

/-!
# Preparedness of one pen

Compare bchirp on labels, divisors, and almost collinear velocity
families; also on the slotting itself.

This file is vocabulary and some calculations. In particular:

* `Mill.Fine`: the settings and palette are properly manufactured. In
  particular the longitudinal momentum for transaction lanes has
  width 0 except at the optical half, and nonvertex divisors are
  safe (including at that half).
* `Snap.Ready`: adequate quality of the geometry.
* `Snap.Read`: allowed movement along a ruling.
* `Snap.Pale`: condition for absence (or smallness) of recovery
  defects from seeds. Clean apertures and small ruling derivative
  of solo drives.

Other conditions will be needed in the applications, among them
regularity of geometry families, compatibility with earlier charts,
and angular (momentum) conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc

variable [Zoom]

/-- Exact price with positivity. -/
structure Setting (w : ℝ) (c : K) : Prop extends ExactPrice w c where
  pos : 0 < c

/-- Quality of settings. -/
structure Dials.Fine (k : Key) (p : Dials K) : Prop where
  ζ : Setting (k.w 100) p.ζ
  B : Setting (- k.w 1000) p.B
  τ : Setting (k.w 20000) p.τ
  ψ : Setting (- k.w 50000) p.ψ
  off (i) : Setting (- k.w (80000 - i.val * 10000)) (p.off i)
  slot : Setting (- k.w 100000) p.slot
  hc : Setting (k.w 120000) p.hc
  q : Setting (k.w 160000) p.q
  n : Setting (- k.w 200000) p.n
  α : Setting (k.w 400000) p.α
  clip : Setting (k.w 600000) p.clip

/-- Second-moment discriminant tensor. -/
def discr {A : Type} [CommRing A] (t : Velocity A) (w : Weights A) : Mat A :=
  momentA w • momentL t w - Matrix.vecMulVec (momentT t w) (momentT t w)

/-- Approximation as a signed rank-one form with a good coefficient. -/
structure LineLike (k : Key) (Q : Mat K) (d : K) (y : Fin 2 → K) : Prop where
  scalar : ExactPrice 0 d
  direction : Price 0 y
  first : y 0 = 1
  error : Price (k.w 50) (Q - d • Matrix.vecMulVec y y)

namespace Paint

/-- Quality of transaction lanes.
Longitudinal price 0, except for intentional near-degeneracy of
the half in optical lanes. -/
structure Transaction (k : Key) (p : Paint K) : Prop where
  balance : Balance p.t p.wt 0
  repairs : Repairs p.t p.solve p.optic
  long {c : Voice} : c.label ≠ 0 → (p.optic = true → ¬c.label.Half) →
    ExactPrice 0 (momentA (counts p.wt c))
  short {c : Voice} : c.label.Half → p.optic = true →
    ExactPrice (k.w 160000) (momentA (counts p.wt c))
  nonvertex {c : Voice} : c.label ≠ 0 → ¬c.label.Vertex →
    ∃ d y, LineLike k (discr p.t (counts p.wt c)) d y
/-- Format of solo lane paint. -/
structure Solo (p : Paint K) : Prop where
  wt : p.wt = 1
  solve : p.solve = 0
  D : p.D = 0
  optic : p.optic = false

/-- Common tests and quality. -/
structure Fine (k : Key) (solo : Bool) (p : Paint K) : Prop where
  wt : Price 0 p.wt
  t : Price 0 p.t
  solve : Price (- k.w 101) p.solve
  D : Price (k.w 150) p.D
  symm : p.D.IsSymm
  txn : solo = false → p.Transaction k
  solo_ok : solo = true → p.Solo

end Paint

variable {s : Staff}

structure Mill.Fine (k : Key) (p : Mill s K) : Prop where
  dials : p.toDials.Fine k
  paint (l) : (p.paint l).Fine k (s.solo l)
  tests : 1 ≤ p.tests

/-! ## Testing divisors -/

section

omit [Zoom]

variable {A : Type} [CommRing A]

theorem contract_vecMulVec (G : Mat A) (x y : Fin 2 → A) :
    contract G (Matrix.vecMulVec x y) = dotProduct x (G.mulVec y) := by
  simp only [contract, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem contract_sub_right (G Q R : Mat A) :
    contract G (Q - R) = contract G Q - contract G R := by
  simp [contract, mul_sub, Finset.sum_sub_distrib]

theorem contract_smul_right (G : Mat A) (a : A) (Q : Mat A) :
    contract G (a • Q) = a * contract G Q := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem divisor_eq (t : Velocity A) (w : Weights A) (G : Mat A) :
    divisor t w G = contract G (discr t w) := by
  rw [discr, contract_sub_right, contract_smul_right, contract_vecMulVec]
  rfl

end

theorem price_contract {u v : ℝ} {G Q : Mat K} (h : Price u G) (h' : Price v Q) :
    Price (u + v) (contract G Q) :=
  Price.sum fun i _ => Price.sum fun j _ => (h.entry i j).mul (h'.entry i j)

namespace LineLike
variable {k : Key} {Q G : Mat K} {d : K} {y : Fin 2 → K}

/-- Contracting a line-like tensor. The only varying denominator in
the approximate reciprocal is a rank-one contraction. -/
theorem test (h : LineLike k Q d y) (hG : Price (-k.w 5) G)
    (hl : Low (k.w 5) (dotProduct y (G.mulVec y))) :
    Low (k.w 5) (contract G Q) ∧
    Price (k.w 40) (1 - contract G Q * d⁻¹ * (dotProduct y (G.mulVec y))⁻¹) := by
  have he := price_contract hG h.error
  rw [contract_sub_right, contract_smul_right, contract_vecMulVec] at he
  have low := h.scalar.low.mul hl
  rw [zero_add] at low
  have gap := k.gap 40 50 (by decide) (by decide)
  have ge := k.mono (show 5 ≤ 40 by decide)
  constructor
  · have ee : k.w 5 < -k.w 5 + k.w 50 := by linarith only [k.pos 40, ge, gap]
    have hr := low.add (he.high ee)
    rwa [add_sub_cancel] at hr
  · have ee : k.w 40 ≤ -k.w 5 + k.w 50 + -k.w 5 := by linarith only [k.pos 40, ge, gap]
    rw [mul_assoc, ← mul_inv]
    have hr := ((he.mul low.inv).mono ee).neg
    rwa [sub_mul, mul_inv_cancel₀ low.ne_zero, neg_sub] at hr

end LineLike

/-! ## Single-species counts -/

section
omit [Zoom]
variable {A : Type} [CommRing A]

theorem momentA_single (w : Weights A) (i : Fin 24) (r : ℤ) :
    momentA (counts w (Voice.single i r)) = r * w i := by
  simp [momentA, counts, Voice.single, apply_ite]

theorem momentT_single (t : Velocity A) (w : Weights A) (i : Fin 24) (r : ℤ) :
    momentT t (counts w (Voice.single i r)) = ((r : A) * w i) • t i := by
  funext j
  simp [momentT, counts, Voice.single, apply_ite]

theorem momentL_single (t : Velocity A) (w : Weights A) (i : Fin 24) (r : ℤ) :
    momentL t (counts w (Voice.single i r)) =
      ((r : A) * w i) • Matrix.vecMulVec (t i) (t i) := by
  ext a b
  simp [momentL, counts, Voice.single, Matrix.vecMulVec_apply, apply_ite]

theorem discr_single (t : Velocity A) (w : Weights A) (i : Fin 24) (r : ℤ) :
    discr t (counts w (Voice.single i r)) = 0 := by
  rw [discr, momentL_single, momentT_single, momentA_single, sub_eq_zero]
  ext a b
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ac_rfl

end

namespace Paint.Fine

variable {k : Key} {p : Paint K} {solo : Bool}

theorem wt_exact (h : p.Fine k solo) (i : Fin 24) : ExactPrice 0 (p.wt i) := by
  cases solo
  · have hv : (Label.single i 1).Vertex := ⟨i, 1, one_ne_zero, rfl⟩
    have hl := (h.txn rfl).long hv.ne_zero (fun _ hh => hh.not_vertex hv)
    rwa [momentA_single, Int.cast_one, one_mul] at hl
  · rw [(h.solo_ok rfl).wt]
    exact ExactPrice.one

theorem vertex (h : p.Fine k solo) {l : Label} (hl : l.Vertex) :
    ExactPrice 0 (momentA (counts p.wt l.canon)) := by
  rcases hl with ⟨i, r, hr, rfl⟩
  rw [Label.canon_single, momentA_single]
  have he := ExactPrice.real (show (r : ℝ) ≠ 0 by exact_mod_cast hr)
  rw [map_intCast] at he
  exact zero_add (0 : ℝ) ▸ he.mul (h.wt_exact i)

end Paint.Fine

/-! ## Matching with geometry -/

/-- Prices of prepared geometry match the pen. -/
structure Aligned (k : Key) (r : Stave.Gear) (m : Mill s K) : Prop where
  valid : r.Valid
  fine : m.Fine k
  ratio : r.ratio = m.ratio
  entry : r.b ≤ k.w 0
  pitch : r.pitch = k.w 20000
  stitch : r.stitch = k.w 45000

theorem Aligned.badged {k : Key} {r : Stave.Gear} {m : Mill s K}
    (h : Aligned k r m) : m.Badged k r where
  b := h.entry
  pitch := h.pitch
  stitch := h.stitch
  ratio := h.ratio
  B := h.fine.dials.B.toExactPrice
  ψ := h.fine.dials.ψ.toExactPrice
  off j := (h.fine.dials.off j).toExactPrice
  slot := h.fine.dials.slot.toExactPrice
  hc := h.fine.dials.hc.toExactPrice
  n := h.fine.dials.n.toExactPrice
  α := h.fine.dials.α.toExactPrice
  clip := h.fine.dials.clip.toExactPrice
  t i := (h.fine.paint i).t
  wt i := (h.fine.paint i).wt
  solve i := (h.fine.paint i).solve
  D i := (h.fine.paint i).D
  symm i := (h.fine.paint i).symm
  solo i hi := ((h.fine.paint i).solo_ok hi).solve
  balance i hi := ((h.fine.paint i).txn hi).balance
  repairs i hi := ((h.fine.paint i).txn hi).repairs

variable {ρ : Type}

/-- Quality of the geometry, jointly also in spectator parameters. -/
structure Good (r : Stave.Gear) (p : (ρ → K) → Snap s K) (m : (ρ → K) → Mast) : Prop where
  stave : Stave.Quality r (fun v => (p v).nom) (fun v => (p v).stave)
  mast : Mast.Quality r (fun v => (p v).stave) m

/-- A prepared family, with a single material. -/
structure Prepared (k : Key) (r : Stave.Gear) (m : Mill s K)
    (p : (ρ → K) → Snap s K) (mast : (ρ → K) → Mast) : Prop where
  good : Good r p mast
  aligned : Aligned k r m
  mill (v) : (p v).mill = m

/-- A ready snapshot occurs in a prepared family. No conditions on
the glass. -/
def Snap.Ready (k : Key) (p : Snap s K) : Prop :=
  ∃ (ρ : Type) (_ : Finite ρ) (r : Stave.Gear) (m : Mill s K)
    (P : (ρ → K) → Snap s K) (mast : (ρ → K) → Mast) (v : ρ → K),
    Prepared k r m P mast ∧ p = P v

section
variable {k : Key} {r : Stave.Gear} {m : Mill s K}
  {P : (ρ → K) → Snap s K} {mast : (ρ → K) → Mast} {p : Snap s K}

theorem Prepared.ready [Finite ρ] (h : Prepared k r m P mast) (v) :
    (P v).Ready k :=
  ⟨ρ, inferInstance, _, _, _, _, v, h, rfl⟩

theorem Prepared.at (h : Prepared k r m P mast) (v) :
    Aligned k r (P v).mill := by
  rw [h.mill]
  exact h.aligned

theorem Snap.Ready.fine (h : p.Ready k) : p.mill.Fine k := by
  rcases h with ⟨_, _, _, _, _, _, v, h, rfl⟩
  exact (h.at v).fine

end

/-! ## Background tolerance -/

namespace Snap

/-- Nominal metric, as a complex field. -/
def nominal (p : Snap s K) : MF := fun x => (p.nom x).map KC.ofK

/-- Strict value tolerance. -/
def Accepts (k : Key) (p : Snap s K) (g : MF) : Prop :=
  ∀ x ∈ p.area, Price (k.w 800000) (g x - p.nominal x)

/-- Partial derivative. -/
def partialMetric (i : Fin 4) (g : MF) : MF :=
  fun x => difZ g x (Pi.single i 1)

/-- Tolerance in 2-jets. -/
structure Mild (w : ℝ) (p : Snap s K) (g : MF) : Prop where
  value (x) : x ∈ p.area → Price w (g x - p.nominal x)
  first (x) : x ∈ p.area → ∀ i,
    Price w (partialMetric i g x - partialMetric i p.nominal x)
  second (x) : x ∈ p.area → ∀ i j,
    Price w (partialMetric i (partialMetric j g) x -
      partialMetric i (partialMetric j p.nominal) x)

theorem Mild.mono {w w' : ℝ} {p : Snap s K} {g : MF} (h : p.Mild w g)
    (hw : w' ≤ w) : p.Mild w' g where
  value x hx := (h.value x hx).mono hw
  first x hx i := (h.first x hx i).mono hw
  second x hx i j := (h.second x hx i j).mono hw

abbrev Weather (k : Key) (p : Snap s K) (g : MF) : Prop :=
  p.Mild (k.w 700000) g

end Snap

/-! ## Inks -/

/-- Uniform price on the actual lanes. -/
def Ink.Pays (s : Staff) (w : ℝ) (u : Ink K KC) : Prop :=
  ∀ (l : s.Lane) e t y, Price w (u l e t y)

theorem Ink.Pays.zero (s : Staff) (w : ℝ) : (0 : Ink K KC).Pays s w :=
  fun _ _ _ _ => Price.zero

namespace Snap

/-- Offset consistency. -/
structure Periodic (p : Snap s K) (u : Ink K KC) : Prop where
  periodic (l : s.Lane) (e t x) : PeriodicZ (fun z => u l e t (z,x))
  plain (l : s.Lane) (e t z x) : p.stave.tiled = false → u l e t (z,x) = u l e t (0,x)

theorem Periodic.zero (p : Snap s K) : p.Periodic 0 where
  periodic _ _ _ _ _ _ _ := rfl
  plain _ _ _ _ _ _ := rfl

theorem Periodic.eq {p : Snap s K} {u : Ink K KC} (h : p.Periodic u)
    (l : s.Lane) (e t x) {z z'} (hz : IntK (z - z')) : u l e t (z,x) = u l e t (z',x) := by
  have hr := h.periodic l e t x z' _ (cartInt_k.mpr hz)
  rwa [add_sub_cancel] at hr

end Snap

/-! ## Movement and recovery -/

namespace Snap

variable (p : Snap s K)

/-- A reading at a fixed tile shift, from a ruling. We can read from
below where hinge is nonzero, and similarly from above. -/
def Read (clk : K) (x y : K4) : Prop :=
  ∃ e z a s',
    x = (p.stave.wing e).hit z a ∧
    y = (p.stave.wing e).hit z (a.1, s') ∧
    (p.stave.Face e z a ∧ IntK (clk - Wing.sign e * (z - (p.stave.wing e).theta a.1))) ∧
    ((s' < a.2 ∧ (p.stave.wing e).hinge (a.1, s') ≠ 0) ∨
      (a.2 < s' ∧ (p.stave.wing e).hinge (a.1, s') ≠ 1))

/-- Possible reading along some ruling. -/
def Roll (x y : K4) : Prop := ∃ clk, p.Read clk x y

/-- Stability under equipment motion. -/
def Stable (U : Set K4) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → p.Roll x y → y ∈ U

/-- Clean aperture criterion. -/
def Clean (x : K4) : Prop :=
  ∀ e z a, (p.stave.wing e).hit z a = x → p.stave.Face e z a →
    2/5 ≤ (p.stave.wing e).canvas a

/-- Ink along a ruling. Note the **central** point used. -/
def drive (u : Ink K KC) (l : s.Lane) (e t : Bool) (z : K) (L : Launch K) (s : K) : KC :=
  u l e t (z, (p.stave.wing e).chart.pos (L,s))

/-- Recovery test at a point: clean aperture, ruling differentiability
of solo drives, and smallness of the weighted ruling derivatives. -/
structure Pale (w : ℝ) (u : Ink K KC) (d : Drum KC) (x : K4) : Prop where
  clean : p.Clean x
  test (e z a) : (p.stave.wing e).hit z a = x → p.stave.Face e z a →
    ∀ (l : s.Lane), s.solo l = true → ∀ t,
      (∃ v, Hol (p.drive u l e t z a.1) (disc v a.2)) ∧
      Price w (d l e 0 t * difZ (p.drive u l e t z a.1) a.2 1)

variable {p}

theorem Pale.mono {u : Ink K KC} {d : Drum KC} {x : K4} {w w' : ℝ}
    (h : p.Pale w u d x) (hw : w' ≤ w) : p.Pale w' u d x where
  clean := h.clean
  test e z a he ha l hl t :=
    let hf := h.test e z a he ha l hl t
    ⟨hf.1, hf.2.mono hw⟩

end Snap

/-! ## Freeing movement guards -/

/-- Set warp guards to one. -/
def Snap.free {A : Type} [One A] (p : Snap s A) : Snap s A :=
  {p with stave := p.stave.free}

omit [Zoom] in
theorem Snap.free_free {A : Type} [One A] (p : Snap s A) :
    p.free.free = p.free := rfl

theorem Snap.Renders.free {p : Snap s K} {r : Hy (Snap s ℝ)} (h : p.Renders r) :
    p.free.Renders r.free where
  stave := h.stave.free
  __ := h

section
variable {k : Key} {r : Stave.Gear} {m : Mill s K}
  {P : (ρ → K) → Snap s K} {mast : (ρ → K) → Mast}

theorem Good.free (h : Good r P mast) : Good r (fun v => (P v).free) mast where
  stave := h.stave.free
  mast := h.mast.free

theorem Prepared.free (h : Prepared k r m P mast) :
    Prepared k r m (fun v => (P v).free) mast where
  good := h.good.free
  __ := h

theorem Snap.Ready.free {p : Snap s K} (h : p.Ready k) :
    p.free.Ready k := by
  rcases h with ⟨_, _, _, _, _, _, v, h, rfl⟩
  exact h.free.ready v

end

namespace Snap

theorem face_free (p : Snap s K) (e z a) :
    p.free.stave.Face e z a ↔ p.stave.Face e z a :=
  ⟨fun h => { shine := h.shine, offset := h.offset, canvas := h.canvas },
   fun h => { shine := h.shine, offset := h.offset, canvas := h.canvas }⟩

theorem spot_face_free (p : Snap s K) : p.free.face = p.face := by
  funext e q
  exact propext (p.face_free e q.z q.a)

theorem live_free (p : Snap s K) : p.free.live = p.live := by
  funext e i q
  rw [live, spot_face_free]
  rfl

theorem maskFoot_free (p : Snap s K) : p.free.maskFoot = p.maskFoot := by
  funext e x clk
  simp only [maskFoot, spot_face_free]
  rfl

theorem hardFoot_free (p : Snap s K) : p.free.hardFoot = p.hardFoot := by
  funext e i x ct cm
  simp only [hardFoot, live_free]
  rfl

theorem maskFace_free (p : Snap s K) : p.free.maskFace = p.maskFace := by
  funext x ct; simp only [maskFace, maskFoot_free]

theorem hardFace_free (p : Snap s K) : p.free.hardFace = p.hardFace := by
  funext h x ct cm; simp only [hardFace, hardFoot_free]

theorem echo_free (p p' : Snap s K) : p.free.Echo p'.free = p.Echo p' := by
  funext x
  simp only [Echo, spot_face_free, live_free]
  rfl

theorem twin_free (p p' : Snap s K) : p.free.Twin p'.free = p.Twin p' := by
  funext x; simp only [Twin, echo_free]

theorem read_free (p : Snap s K) : p.free.Read = p.Read := by
  funext clk x y
  simp only [Read, face_free]
  rfl

theorem roll_free (p : Snap s K) : p.free.Roll = p.Roll := by
  funext x y
  simp only [Roll, read_free]

theorem stable_free (p : Snap s K) : p.free.Stable = p.Stable := by
  funext U
  simp only [Stable, roll_free]

theorem clean_free (p : Snap s K) : p.free.Clean = p.Clean := by
  funext x
  simp only [Clean, face_free]
  rfl

theorem pale_free (p : Snap s K) : p.free.Pale = p.Pale := by
  funext w u d x
  apply propext
  constructor
  · intro h
    exact ⟨(clean_free p) ▸ h.clean, fun e z a he ha =>
      h.test e z a he ((p.face_free _ _ _).mpr ha)⟩
  · intro h
    exact ⟨(clean_free p).symm ▸ h.clean, fun e z a he ha =>
      h.test e z a he ((p.face_free _ _ _).mp ha)⟩

theorem periodic_free (p : Snap s K) : p.free.Periodic = p.Periodic := by
  funext u
  exact propext ⟨fun h => { h with }, fun h => { h with }⟩

theorem mild_free (p : Snap s K) (w) : p.free.Mild w = p.Mild w := by
  funext g
  exact propext ⟨fun h => { h with }, fun h => { h with }⟩

end Snap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
