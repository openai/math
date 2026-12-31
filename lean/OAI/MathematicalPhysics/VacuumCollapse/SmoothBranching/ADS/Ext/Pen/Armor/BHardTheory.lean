module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLinkCompilerPipes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerRims

/-!
# Hard and mask axes

Here we bundle the two axes (`hard`, `mask`) for a snapshot.
We give their calibration theorem as `Theory`. The properties
cover an algorithm, both for the vacuum response and for optical
lighting; the seed prescription for writing hard waves; and
interface to spot-based grammar closure. The latter uses peeled inputs
and a gilded algebra of coefficients.

See bchirp.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Axis Raw DSL
open scoped Matrix

section

variable [Zoom]

variable {s : Staff} (k : Key) (p : Snap s K)

/-- Hard pen axis (all 23 clocks together). -/
def hard (ct cm : K) : Hornet (Fin 23) where
  plan := hPlan k p ct cm
  μ := hLight p ct cm
  horn := hHorn p ct cm

/-- Mask pen axis. -/
def mask (ct : K) : Hornet (Fin 1) where
  plan := mPlan k p ct
  μ := mLight p ct
  horn := mHorn p ct

theorem hard_free : hard k p.free = hard k p := by
  funext ct cm
  rw [hard, hard, hPlan_free, hLight_free, hHorn_free]

theorem mask_free : mask k p.free = mask k p := by
  funext ct
  rw [mask, mask, mPlan_free, mLight_free, mHorn_free]

theorem hard_plan (ct cm : K) :
    (hard k p ct cm).plan = hPlan k p ct cm := rfl
theorem mask_plan (ct : K) :
    (mask k p ct).plan = mPlan k p ct := rfl
theorem hard_light (ct cm : K) :
    (hard k p ct cm).μ = hLight p ct cm := rfl
theorem mask_light (ct : K) :
    (mask k p ct).μ = mLight p ct := rfl

theorem hard_op (ct cm : K) (o : Use) (κ : Clock (Fin 23)) :
    (hard k p ct cm).op o κ = (hButton p ct cm κ).op o := by cases o <;> rfl
theorem mask_op (ct : K) (o : Use) (κ : Clock (Fin 1)) :
    (mask k p ct).op o κ = (mButton p ct κ).op o := by cases o <;> rfl

/-! ## Writing -/

def write (ct cm : K) (f : Fog s) (d : Drum KC) (u : Ink K KC) (n : Nib s) (j : Bool → ℕ) :
    MP (Fin 23) :=
  fun z => (page p ct cm z.1 z.2 n).write f n d u j

section
variable {p} {ct cm : K} {f : Fog s} {d : Drum KC} {u : Ink K KC} {n : Nib s} {j : Bool → ℕ}

/-- Exact support from choice of blank elsewhere. -/
theorem page_foot {ch x} (h : (page p ct cm ch x n).base ≠ 0) :
    p.hardFoot n.wing n.lane x ct cm := by
  unfold page at h
  split at h
  · split at h
    · assumption
    · exact (h rfl).elim
  · exact (h rfl).elim

theorem write_foot {ch x} (h : write p ct cm f d u n j (ch, x) ≠ 0) :
    p.hardFoot n.wing n.lane x ct cm := by
  apply page_foot (n := n) (ch := ch)
  intro hh
  apply h
  rw [write, Glyph.write, hh, smul_zero]

private theorem write_base_mul (g : Glyph) {b b' : KM} {v : KC} (h : b = v • b') :
    Glyph.write {g with base := b} f n d u j =
      v • Glyph.write {g with base := b'} f n d u j := by
  change (g.dial f n d * g.extra f n u j) • b =
    v • (g.dial f n d * g.extra f n u j) • b'
  rw [h, smul_comm]

private theorem mark_pure (ch) (q : Spot) :
    (mark p 0 ch n q).write f n d u j =
      KC.wave (n.label.band ⬝ᵥ ch) • (mark p 0 0 n q).write f n d u j := by
  refine write_base_mul (g := p.record n.wing n.lane q) ?_
  simp only [Snap.baseScalar, dotProduct_zero, KC.wave_zero, one_mul, ← mul_smul, mul_assoc]

theorem write_pure (ch x) :
    write p ct cm f d u n j (ch, x) =
      waveZ n.label.band ch • write p ct cm f d u n j (0, x) := by
  rw [show waveZ n.label.band ch = KC.wave (n.label.band ⬝ᵥ ch) by
    simp only [waveZ, pairZ_pi, pairZ_k, dotProduct]]
  unfold write page
  split
  · split
    · exact mark_pure ..
    · simp only [Glyph.write, blank, smul_zero]
  · simp only [Glyph.write, blank, smul_zero]

open Classical in
theorem mode_write [FourierTheory] {κ : Clock (Fin 23)} (hκ : CartInt κ) (x) :
    Clock.mode (write p ct cm f d u n j) κ x =
      if κ = n.label.band then write p ct cm f d u n j (0,x) else 0 := by
  rw [Clock.mode_apply, funext (fun ch => write_pure (p := p) (ct := ct) (cm := cm)
    (f := f) (d := d) (u := u) (n := n) (j := j) ch x)]
  refine (fourierCoeffZ_waveZ_smul (write p ct cm f d u n j (0,x)) n.label.whole_band hκ).trans ?_
  congr 1

/-! ## Cuts for each aperture -/

def hCut (p : Snap s K) (cm : K) (e : Bool) (i : s.Lane) : Stave.Cut :=
  fun e' z l => e' = e ∧ ∃ t,
    IntK (cm - p.clkM e (z, (l,0), t)) ∧ (p.badge e i (z, (l,0), t)).OK

def mCut (e : Bool) : Stave.Cut :=
  fun e' _ _ => e' = e

section
variable {e e' : Bool} {i : s.Lane} {x : K4} {q : Spot}

theorem h_allows (hf : p.fit e x ct cm q) (hl : p.live e i q) :
    p.stave.Allows ct (hCut p cm e i) e q.z q.a :=
  ⟨⟨hl.1, hf.2.1⟩, rfl, q.t, hf.2.2, hl.2⟩

theorem m_allows (ht : IntK (ct - p.clkT e q)) (hf : p.face e q) :
    p.stave.Allows ct (mCut e) e q.z q.a :=
  ⟨⟨hf, ht⟩, rfl⟩

theorem of_h_allows {z a} (h : p.stave.Allows ct (hCut p cm e i) e' z a) :
    e' = e ∧ ∃ t,
      p.fit e ((p.wing e).hit z a) ct cm (z,a,t) ∧ p.live e i (z,a,t) := by
  obtain ⟨⟨hf, ht⟩, rfl, t, hm, hb⟩ := h
  exact ⟨rfl, t, ⟨rfl, ht, hm⟩, hf, hb⟩

theorem h_box :
    x ∈ p.stave.box ct (hCut p cm e i) ↔ p.hardFoot e i x ct cm := by
  constructor
  · rintro ⟨e', z, a, ha, rfl⟩
    obtain ⟨rfl, t, ht⟩ := of_h_allows ha
    exact ⟨_, ht⟩
  · rintro ⟨q, hf, hl⟩
    exact ⟨_, _, _, h_allows hf hl, hf.1⟩

theorem m_box :
    x ∈ p.stave.box ct (mCut e) ↔ p.maskFoot e x ct := by
  constructor
  · rintro ⟨e', z, a, ⟨⟨hf, ht⟩, (rfl : e' = e)⟩, rfl⟩
    exact ⟨(z, a, 0), rfl, ht, hf⟩
  · rintro ⟨q, rfl, ht, hf⟩
    exact ⟨_, _, _, m_allows ht hf, rfl⟩

end
end

/-! ## Calibration -/

/-- Control of how the response modes play on the apertures. -/
structure Plating : Prop where
  h_law (ct cm) {κ} : CartInt κ → (hButton p ct cm κ).Law
  m_law (ct) {κ} : CartInt κ → (mButton p ct κ).Law
  h_on (ct cm e) {i h} : Active p.mill.tests h → s.Takes i h →
    (hButton p ct cm h.band).On (hCut p cm e i)
  m_on (ct e) {κ : Clock (Fin 1)} : Alive k (κ 0) →
    (mButton p ct κ).On (mCut e)
  h_pulse {e x ct cm q i h} : Active p.mill.tests h → s.Takes i h →
    p.fit e x ct cm q → p.live e i q →
    (hButton p ct cm h.band).pulse e q.z q.a =
      oscillate (hPixel p e i h q) h (p.rep e i h q)
  m_pulse {ct} {κ : Clock (Fin 1)} {e q} : Alive k (κ 0) →
    IntK (ct - p.clkT e q) → p.face e q →
    (mButton p ct κ).pulse e q.z q.a =
      (mPixel p e q).along.shift (κ 0 : KC)⁻¹
  h_light {e x ct cm q i h} : Active p.mill.tests h → s.Takes i h →
    p.fit e x ct cm q → p.live e i q → ∀ o,
      hLight p ct cm o h.band x = if o = e then hLamp p.mill i h else 0
  m_light {ct} {κ : Clock (Fin 1)} {e q} : Alive k (κ 0) →
    IntK (ct - p.clkT e q) → p.face e q → ∀ o,
      mLight p ct o κ (p.hit e q) = if o = e then mLamp p.mill / (κ 0 : KC) else 0

/-- Seed recipe on the apertures. -/
structure Loom : Prop where
  base (ct cm ch x) {n : Nib s} :
    n.Active → Price (-k.w 500000) (page p ct cm ch x n).base
  flare (ct cm ch x) {n : Nib s} :
    n.Active → Price 0 (page p ct cm ch x n).flare
  record {ct cm x q} {n : Nib s} (ch) :
    n.Active → p.fit n.wing x ct cm q → p.live n.wing n.lane q →
    (page p ct cm ch x n).Matches (p.record n.wing n.lane q)
  inscription {ct cm x q} {n : Nib s} (ch) :
    n.Active → p.fit n.wing x ct cm q → p.live n.wing n.lane q →
    (page p ct cm ch x n).base =
      p.baseScalar n.wing n.lane n.label ch q • ribbon p n q
  pickup (ct cm ch) {n : Nib s} {f : Fog s} {u} :
    n.Active → p.Periodic f.trial → p.Periodic u → ∀ d j x,
    write p ct cm f d u n j (ch, x) = pickupWrite p ct cm ch n f d u j x

theorem Loom.read {k p} (h : Loom (s := s) k p) {ct cm x q} {n : Nib s}
    {f : Fog s} {u}
    (hn : n.Active) (hf : p.Periodic f.trial) (hu : p.Periodic u)
    (hfit : p.fit n.wing x ct cm q) (hl : p.live n.wing n.lane q) (d j ch) :
    write p ct cm f d u n j (ch, x) =
      ((p.record n.wing n.lane q).dial f n d * (p.record n.wing n.lane q).extra f n u j) •
      p.baseScalar n.wing n.lane n.label ch q • ribbon p n q := by
  have hM := h.record ch hn hfit hl
  rw [write, Glyph.write, hM.dial_eq hf, hM.extra_eq hu, h.inscription ch hn hfit hl]

/-- Calibration at a snapshot. Includes `Primed` (oscillator, weather,
stability, optics) and explicit control through the spot apertures.
Combine `h_law` with `h_on`, `h_box`, `h_allows` for hard lane formulas
and support; similarly for mask.
-/
structure Jacket : Prop extends Plating k p, Loom k p where
  h_primed (ct cm) : (hard k p ct cm).Primed k p .hard ct
  m_primed (ct) : (mask k p ct).Primed k p .mask ct
  h_fine (ct cm) {y} :
    Clock.Band (hPlan k p ct cm).range y →
    (∀ κ, (hPlan k p ct cm).Has κ → (hPlan k p ct cm).OnFace κ (Clock.mode y κ)) →
    (∃ t, UniformZ t y) →
    (∀ h, Active p.mill.tests h → p.HSoft k ct cm h (Clock.mode y h.band)) →
    (hPlan k p ct cm).Fine y
  m_fine (ct) {y} :
    Clock.Band (mPlan k p ct).range y →
    (∀ κ, (mPlan k p ct).Has κ → (mPlan k p ct).OnFace κ (Clock.mode y κ)) →
    (∃ t, UniformZ t y) →
    (∀ j, Alive k j → p.MSoft k ct j (Clock.mode y (fun _ => j))) →
    (mPlan k p ct).Fine y
  sliced (ct cm) {n : Nib s} {j} {f : Fog s} {u} :
    n.Takes j → p.Periodic f.trial → p.Periodic u → ∀ d,
    (hPlan k p ct cm).Sliced (write p ct cm f d u n j)
  pale (ct cm) {n : Nib s} {j} {f : Fog s} {u d} {r : ℝ} :
    n.Takes j → p.Periodic f.trial → p.Periodic u →
    ∀ κ, (hPlan k p ct cm).Has κ →
      ∀ w ∈ (hPlan k p ct cm).windows κ, ∀ z ∈ w.S,
      p.Pale (r + k.w 900000) u d (w.chart z) →
      w.Pale z (Clock.mode (write p ct cm f d u n j) κ) r

/-! ## Families -/

/-- Joint lattice lifts of the optical coefficient. -/
structure Lantern {ρ : Type} [Finite ρ] (p : (ρ → K) → Snap s K) : Prop where
  h_lifts (e) : Clock.LiftsSeq (fun κ (z : (ρ → K) × K × K × K4) =>
    hLight (p z.1) z.2.1 z.2.2.1 e κ z.2.2.2)
  m_lifts (e) : Clock.LiftsSeq (fun κ (z : (ρ → K) × K × K4) =>
    mLight (p z.1) z.2.1 e κ z.2.2)

/-- Operational coefficients are gold in appropriate algebras of
spot fields. -/
structure Jewelry {α : Type} (p : α → Snap s K) (m : Mill s K) : Prop where
  mill (a) : (p a).mill = m
  hard {e i h} : h ≠ 0 → s.Takes i h → ∀ P : Gilt p e (some i),
    P.Enamel h.Vertex (fun x => hPixel (p x.1) e i h x.2)
  mask {e} (P : Gilt p e none) :
    P.Enamel True (fun x => mPixel (p x.1) e x.2)

omit [Zoom] in section

theorem sign_ne (t : Bool) : sign t ≠ 0 := by cases t <;> decide

theorem nib_ne (n : Nib s) : n.label ≠ 0 :=
  fun e => sign_ne _ (Label.single_eq_zero.mp e)

theorem nib_vertex (n : Nib s) : n.label.Vertex :=
  ⟨_, _, sign_ne _, rfl⟩

theorem nib_takes {n : Nib s} (hn : n.Active) : s.Takes n.lane n.label := by
  intro hs
  refine ⟨sign n.neg, ?_⟩
  rw [Nib.label, hn hs]

end

theorem Jewelry.ribbon_gold {α : Type} {p : α → Snap s K} {m : Mill s K} (h : Jewelry p m)
    {n : Nib s} (hn : n.Active) (P : Gilt p n.wing (some n.lane)) :
    P.Plate (fun x => ribbon (p x.1) n x.2) := by
  have E := h.hard (nib_ne n) (nib_takes hn) P
  simp only [ribbon, weave, h.mill]
  exact E.back (.smul (E.amp (nib_vertex n)) (E.h (nib_vertex n) _))

end

/-- Calibration theorem for the hard and mask algorithms. -/
class Theory : Prop where
  jacket [Zoom] {s : Staff} {k : Key} {p : Snap s K} :
    p.Ready k → Jacket k p
  lantern [Zoom] {s : Staff} {k r m} {ρ : Type} [Finite ρ] {p : (ρ → K) → Snap s K} {mast} :
    Prepared k r m p mast → Lantern p
  jewelry [Zoom] {s : Staff} {k : Key} {m : Mill s K} {α : Type} {p : α → Snap s K} :
    (∀ a, (p a).Ready k) → (∀ a, (p a).mill = m) → Jewelry p m

/-! ## Footprints as germ conditions -/

variable [Zoom] [SpotTheory] {s : Staff} {k : Key} {p : Snap s K}

theorem h_face_near (hp : p.Ready k) (ct cm κ x) :
    NearZ x {z | x ∈ (hPlan k p ct cm).face κ ↔ z ∈ (hPlan k p ct cm).face κ} := by
  obtain ⟨_, hb⟩ := hp.built
  refine ⟨k.w 400001, fun z hz => ?_⟩
  have hd : (z,ct,cm) ∈ disc (k.w 400001) (x,ct,cm) :=
    High.pair hz (show High _ ((ct,cm)-(ct,cm)) by rw [sub_self]; exact High.zero)
  constructor
  · rintro ⟨h, he, e, i, ht, hf⟩
    exact ⟨h, he, e, i, ht, (hb.spotAPI.hard_wide hd e i).mp hf⟩
  · rintro ⟨h, he, e, i, ht, hf⟩
    exact ⟨h, he, e, i, ht, (hb.spotAPI.hard_wide hd e i).mpr hf⟩

theorem m_face_near (hp : p.Ready k) (ct κ x) :
    NearZ x {z | x ∈ (mPlan k p ct).face κ ↔ z ∈ (mPlan k p ct).face κ} := by
  obtain ⟨_, hb⟩ := hp.built
  refine ⟨k.w 20001, fun z hz => ?_⟩
  have hd : (z,ct) ∈ disc (k.w 20001) (x,ct) :=
    High.pair hz (show High _ (ct-ct) by rw [sub_self]; exact High.zero)
  exact exists_congr fun e => hb.spotAPI.mask_wide hd e

variable {B : Type} [Zero B] {ct cm : K} {y : K4 → B}

theorem h_onFace (hp : p.Ready k) {κ}
    (hy : ∀ x ∉ (hPlan k p ct cm).face κ, y x = 0) :
    (hPlan k p ct cm).OnFace κ y :=
  fun x hx => (h_face_near hp ct cm κ x).mono fun z h =>
    hy z fun hz => hx (h.mpr hz)

theorem m_onFace (hp : p.Ready k) {κ}
    (hy : ∀ x ∉ (mPlan k p ct).face κ, y x = 0) :
    (mPlan k p ct).OnFace κ y :=
  fun x hx => (m_face_near hp ct κ x).mono fun z h =>
    hy z fun hz => hx (h.mpr hz)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor
