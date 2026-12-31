module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame

/-!
# Angular-regular optical requests

Geometric part of one simultaneous correction in the ADS compact WKB
argument (cf. breact). In effect we want to issue an optical demand given
by minus the as-yet uncorrected Hamiltonian, evaluated on a target graph,
with cutoffs.

This is delicate in angle: we only have a sharp regularity statement for
the Hamiltonian **along certain arcs**, near a nominal null shell. Such
arcs will suffice: modify the target graph first (off the demand region)
to stay close to that shell globally, then estimate not only regularity
but also **movement** of momentum on this modified graph under simultaneous
movement of spacetime and spatial angle. In particular a large spatial
regularity fee doesn't undermine the angular gain.

* `Aperture`: regularity with separate angular and positional widths, on
  the sphere.
* `request_aperture`: the masked optical request.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Spectator and spacetime. -/
abbrev Scene := K × K4
/-- Spectator and spacetime, with spatial momentum. -/
abbrev Point := Scene × KV 3

/-- Domain where spatial momentum is Euclidean-unit. -/
def sky : Set Point := {z | z.2 ∈ Tone.sphere}

def sector (r a : ℝ) (z : Point) : Set Point :=
  disc r z.1 ×ˢ (disc a z.2 ∩ Tone.sphere)

structure Aperture (r a : ℝ) (F : Point → K) : Prop where
  lifts : LiftsOn F sky
  hol (z) : z ∈ sky → Hol F (sector r a z)

/-- Nominal root (energy sign). -/
def energy (g : K → Prize.BedFn K) : Point → K :=
  fun z => OpticK.root (g z.1.1 z.1.2) z.2

abbrev Full := K × K4 × K4

/-- Total spacetime momentum on an energy graph `F`. -/
def covector (F : Point → K) (z : Point) : K4 :=
  ktx (-F z) z.2

def place (F : Point → K) (z : Point) : Full :=
  (z.1.1, z.1.2, covector F z)

def shutter (k : K) (W T : Scene → K) (G : Point → K) (z : Point) : K :=
  gate k (W z.1) * gate k (T z.1) * gate k (G z)

lemma on_sphere {P : KV 3} (h : P ∈ Tone.sphere) : ExactPrice 0 P := by
  change P ⬝ᵥ P = 1 at h
  constructor
  · intro i
    apply (Price.one (A := K)).of_abs_le
    rw [← sq_le_sq]
    have b : P i * P i ≤ P ⬝ᵥ P :=
      Finset.single_le_sum (f := fun j => P j * P j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    simpa only [h, sq, one_mul] using b
  · intro hP
    apply (ExactPrice.one (A := K)).low
    rw [← h]
    exact High.sum (fun i _ => by
      simpa only [zero_add] using (high_pi_iff.mp hP i).mul (high_pi_iff.mp hP i))

lemma sector_subset {r a : ℝ} {z : Point} : sector r a z ⊆ sky :=
  fun _ h => h.2.2

namespace Aperture

variable {r a : ℝ} {F G : Point → K}

lemma fst {W : Scene → K} (h : UniformZ r W) :
    Aperture r a (fun z => W z.1) :=
  ⟨h.lifts.comp (.fst .id) (fun _ _ => trivial),
    fun z _ => (h.hol z.1).comp (.fst .id) (fun _ h => h.1)⟩

lemma mono (h : Aperture r a F) {r' a'} (hr : r ≤ r') (ha : a ≤ a') :
    Aperture r' a' F :=
  ⟨h.lifts, fun z hz => (h.hol z hz).mono
    (fun _ h => ⟨disc_anti hr h.1, disc_anti ha h.2.1, h.2.2⟩)⟩

lemma neg (h : Aperture r a F) : Aperture r a (fun z => -F z) :=
  ⟨h.lifts.neg, fun z hz => (h.hol z hz).neg⟩

lemma add (h : Aperture r a F) (k : Aperture r a G) :
    Aperture r a (fun z => F z + G z) :=
  ⟨h.lifts.add k.lifts, fun z hz => (h.hol z hz).add (k.hol z hz)⟩

lemma sub (h : Aperture r a F) (k : Aperture r a G) :
    Aperture r a (fun z => F z - G z) :=
  ⟨h.lifts.sub k.lifts, fun z hz => (h.hol z hz).sub (k.hol z hz)⟩

lemma mul (h : Aperture r a F) (k : Aperture r a G) :
    Aperture r a (fun z => F z * G z) :=
  ⟨h.lifts.mul k.lifts, fun z hz => (h.hol z hz).mul (k.hol z hz)⟩

lemma gated [ElemTheory] (h : Aperture r a F) (p : ∀ z ∈ sky, Price 0 (F z)) (k : K) :
    Aperture r a (fun z => gate k (F z)) :=
  ⟨h.lifts.post (gate_lifts k),
    fun z hz _ ha hx => gate_arc _ (h.hol z hz ha hx) fun _ ht => p _ (sector_subset (hx ht))⟩

end Aperture

/-- Use an energy graph in the plate format. -/
lemma aperture_of_joint {w : ℝ} {F : Plate.Family K} (h : Plate.Joint w F) :
    Aperture w w (fun z => F z.1.1 (z.1.2,z.2)) where
  lifts :=
    h.lifts.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      (fun _ hz => on_sphere hz)
  hol z hz :=
    (h.hol (z.1.1,z.1.2,z.2) (on_sphere hz)).comp
      (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) fun y hy => by
        rw [disc_prod, disc_prod]
        exact ⟨hy.1.fst, hy.1.snd, hy.2.1⟩

lemma price_shutter (k : K) (W T : Scene → K) (G : Point → K) (z : Point) :
    Price 0 (shutter k W T G z) := by
  simpa only [zero_add, shutter] using
    ((gate_price k (W z.1)).mul (gate_price k (T z.1))).mul (gate_price k (G z))

section Shutter

variable {W T : Scene → K} {G : Point → K} {z : Point}

lemma shutter_ne {k : K} (h : shutter k W T G z ≠ 0) :
    100 * W z.1 < k ∧ 100 * T z.1 < k ∧ 100 * G z < k := by
  unfold shutter at h
  obtain ⟨h, hG⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hW, hT⟩ := mul_ne_zero_iff.mp h
  exact ⟨lt_of_not_ge (fun hb => hW (gate_zero hb)),
    lt_of_not_ge (fun hb => hT (gate_zero hb)), lt_of_not_ge (fun hb => hG (gate_zero hb))⟩

lemma shutter_ready (h : shutter 97 W T G z ≠ 0) : shutter 98 W T G z = 1 := by
  obtain ⟨hW, hT, hG⟩ := shutter_ne h
  have : (97:K) = 98 - 1 := by norm_num
  rw [this] at hW hT hG
  rw [shutter, gate_one hW.le, gate_one hT.le, gate_one hG.le, one_mul, one_mul]

end Shutter

/-! ## Momentum estimates -/

lemma high_root [ArcTheory] [Silo.Warden.LowTheory] {a : ℝ} (ha : 0 ≤ a)
    {g g' : KMat 4 4} (hg : Healthy g) (hg' : Healthy g')
    {P P' : KV 3} (hP : ExactPrice 0 P)
    (h : High a (g' - g)) (h' : High a (P' - P)) :
    High a (OpticK.root g' P' - OpticK.root g P) := by
  have s : High a (OpticK.root g' P - OpticK.root g P) :=
    let ⟨_, hp, hb⟩ := h
    ⟨_, hp, hg.root_lip hg' hP hb⟩
  refine High.sub_trans ?_ s
  -- Schwarz in momentum only.
  have band x (hx : x ∈ disc 0 P) : ExactPrice 0 x := by
    simpa only [add_sub_cancel] using hP.add (mem_disc.mp hx)
  have hm : Hol (OpticK.root g') (disc 0 P) :=
    fun _ ha hx => Arc.opticRoot (.const _) ha (fun _ _ => hg') (fun _ ht => band _ (hx ht))
  simpa only [zero_add, sub_zero] using hm.high_sub_disc
    (fun x hx => (hg'.root_exact (band x hx)).price) (h'.mono ha) mem_disc_self h'

variable {F : Point → K} {g : K → Prize.BedFn K} {z : Point} {q : ℝ}

lemma covector_sub (h : Price q (F z - energy g z)) :
    Price q (covector F z - covector (energy g) z) := by
  rw [covector, covector, ← ktx_sub, sub_self, neg_sub_neg]
  exact h.sub_symm.ktx .zero

lemma exact_covector [Silo.Warden.LowTheory] (hg : Healthy (g z.1.1 z.1.2))
    (hz : z ∈ sky) (hq : 0 ≤ q) (h : Price q (F z - energy g z)) :
    ExactPrice 0 (covector F z) := by
  have e : ExactPrice 0 z.2 := on_sphere hz
  have p : Price 0 (energy g z) := (hg.root_exact e).price
  have p' : Price 0 (F z) := by
    simpa only [sub_add_cancel] using (h.mono hq).add p
  exact Prize.hang_band (z := (z.1.2,z.2)) e p'.neg

lemma quad_covector [Silo.Warden.LowTheory] (hg : Healthy (g z.1.1 z.1.2))
    (hz : z ∈ sky) (hq : 0 ≤ q) (h : Price q (F z - energy g z)) :
    Price q (quadForm (g z.1.1 z.1.2) (covector F z)) := by
  let A := (g z.1.1 z.1.2)⁻¹
  let p := covector F z
  let p₀ := covector (energy g) z
  have ha : Price 0 A := hg.inv_price
  have hp : Price 0 p := (exact_covector hg hz hq h).price
  have hd : Price q (p - p₀) := covector_sub h
  have hp₀ : Price 0 p₀ := by
    simpa only [sub_sub_cancel] using hp.sub (hd.mono hq)
  have dq : Price q (p ⬝ᵥ (A *ᵥ p) - p₀ ⬝ᵥ (A *ᵥ p₀)) := by
    have u : Price q (p ⬝ᵥ (A *ᵥ p) - p₀ ⬝ᵥ (A *ᵥ p)) := by
      rw [← sub_dotProduct]
      exact Price.sum (fun i _ => by
        simpa only [add_zero] using (hd i).mul ((ha.mulVec hp) i))
    refine u.sub_trans ?_
    rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    exact Price.sum (fun i _ => by
      simpa only [zero_add] using (hp₀ i).mul ((ha.mulVec hd) i))
  rw [show p₀ ⬝ᵥ (A *ᵥ p₀) = 0 from hg.root_quad z.2, sub_zero] at dq
  exact dq

variable {m r a : ℝ}

lemma covector_move [ArcTheory] [Silo.Warden.LowTheory]
    (ha : 0 ≤ a) (hr : a + m ≤ r) (hq : a < q)
    (hg : ∀ v x, Healthy (g v x)) (hw : UniformZ m (Function.uncurry g))
    (hf : ∀ z ∈ sky, Price q (F z - energy g z))
    (hz : z ∈ sky) {y} (hy : y ∈ sector r a z) :
    High a (covector F y - covector F z) := by
  have hm : m ≤ r := (le_add_of_nonneg_left ha).trans hr
  have hΔ := (hw.hol z.1).high_sub_disc (fun _ _ => (hg _ _).price)
    (disc_anti hm hy.1) mem_disc_self (mem_disc.mp hy.1)
  have hN : High a (energy g y - energy g z) :=
    high_root ha (hg _ _) (hg _ _) (on_sphere hz)
      (hΔ.mono (by linarith only [hr])) (mem_disc.mp hy.2.1)
  have hF : High a (F y - F z) :=
    ((hf y hy.2.2).high hq).sub_trans (hN.sub_trans ((hf z hz).high hq).sub_symm)
  rw [covector, covector, ← ktx_sub, neg_sub_neg]
  exact hF.sub_symm.ktx hy.2.1

/-! ## Reading the Hamiltonian through the moving graph -/

/-- Hypothesis capturing joint representability and a sharper arc property
near the nominal null cone. The widths differ; the smaller one `a`
is used for the momentum only. -/
structure Sharp (g : K → Prize.BedFn K) (r a q : ℝ) (H : Full → K) : Prop where
  lifts : LiftsOn H {y | ExactPrice 0 y.2.2}
  probe {γ : K → Full} :
    Arc γ →
    (∀ t ∈ delta, ExactPrice 0 (γ t).2.2) →
    (∀ t ∈ delta, Price q (quadForm (g (γ t).1 (γ t).2.1) (γ t).2.2)) →
    (∀ t ∈ delta, (γ t).1 ∈ disc r (γ 0).1) →
    (∀ t ∈ delta, (γ t).2.1 ∈ disc r (γ 0).2.1) →
    (∀ t ∈ delta, (γ t).2.2 ∈ disc a (γ 0).2.2) →
    Arc (fun t => H (γ t))

variable [ArcTheory] [Silo.Warden.LowTheory] {H : Full → K}

/-- Pulling back to any sufficiently close graph preserves the angular
regularity. -/
lemma Sharp.aperture (h : Sharp g r a q H)
    (ha : 0 ≤ a) (hr : a + m ≤ r) (hq : a < q)
    (hg : ∀ v x, Healthy (g v x)) (hw : UniformZ m (Function.uncurry g))
    (hF : Aperture r a F) (hf : ∀ z ∈ sky, Price q (F z - energy g z)) :
    Aperture r a (fun z => H (place F z)) where
  lifts := by
    refine h.lifts.comp (f := place F) ?_ (fun z hz =>
      exact_covector (hg _ _) hz (ha.trans hq.le) (hf _ hz))
    have id₀ : LiftsOn id sky := .id
    refine id₀.fst.fst.pair (id₀.fst.snd.pair ?_)
    show LiftsOn (covector F) sky
    apply LiftsOn.pi
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [covector, ktx_zero]
      exact hF.lifts.neg
    | succ i =>
      simp only [covector, ktx_succ]
      exact id₀.snd.apply i
  hol z hz := by
    intro γ hγ hx
    have span t ht := mem_disc.mp (hx (x := t) ht).1
    have move t ht := covector_move ha hr hq hg hw hf hz (hx (x := t) ht)
    have span' t ht := (span t ht).sub_trans (span 0 zero_mem_delta).sub_symm
    refine h.probe (γ := fun t => place F (γ t)) ?_
      (fun t ht => exact_covector (hg _ _) (sector_subset (hx ht))
        (ha.trans hq.le) (hf _ (sector_subset (hx ht))))
      (fun t ht => quad_covector (hg _ _) (sector_subset (hx ht))
        (ha.trans hq.le) (hf _ (sector_subset (hx ht))))
      (fun t ht => (span' t ht).fst)
      (fun t ht => (span' t ht).snd)
      (fun t ht => (move t ht).sub_trans (move 0 zero_mem_delta).sub_symm)
    exact hγ.fst.fst.pair (hγ.fst.snd.pair ((hF.hol z hz hγ hx).neg.ktx hγ.snd))

/-- Cutting back the optical request. The masks in `shutter` restrict the
request to through points. For the gap hypothesis, we budget a slightly
wider collar (98 rather than 97). -/
lemma request_aperture [ElemTheory] {W T : Scene → K} {G : Point → K}
    (hm : 0 ≤ m) (ha : m ≤ a) (hr : a + m ≤ r) (hq : a < q)
    (hg : ∀ v x, Healthy (g v x)) (hw : UniformZ m (Function.uncurry g))
    (h : Sharp g r a q H)
    (hW : UniformZ r W) (hT : UniformZ r T) (hG : Aperture r a G)
    (pW : Price 0 W) (pT : Price 0 T) (pG : ∀ z ∈ sky, Price 0 (G z))
    (hF : Aperture r a F)
    (gap : ∀ z ∈ sky, shutter 98 W T G z ≠ 0 → Price q (F z - energy g z)) :
    Aperture r a (fun z => -(shutter 97 W T G z) * H (place F z)) := by
  have hN : Aperture r a (energy g) :=
    (aperture_of_joint (Prize.joint_N hm hg hw)).mono (by linarith only [hm, ha, hr]) ha
  have hs (k) : Aperture r a (shutter k W T G) :=
    ((Aperture.fst (gate_uniform k hW pW)).mul (Aperture.fst (gate_uniform k hT pT))).mul
      (hG.gated pG k)
  let F' z := energy g z + shutter 98 W T G z * (F z - energy g z)
  have hF' : Aperture r a F' := hN.add ((hs 98).mul (hF.sub hN))
  have gap' z (hz : z ∈ sky) : Price q (F' z - energy g z) := by
    dsimp only [F']
    rw [add_sub_cancel_left]
    by_cases h0 : shutter 98 W T G z = 0
    · rw [h0, zero_mul]; exact .zero
    · simpa only [zero_add] using (price_shutter 98 W T G z).mul (gap _ hz h0)
  have ag (z) :
      -(shutter 97 W T G z) * H (place F z) =
      -(shutter 97 W T G z) * H (place F' z) := by
    by_cases h0 : shutter 97 W T G z = 0
    · simp only [h0, neg_zero, zero_mul]
    · have : F' z = F z := by
        dsimp only [F']
        rw [shutter_ready h0, one_mul, add_sub_cancel]
      simp only [place, covector, this]
  rw [funext ag]
  exact (hs 97).neg.mul (h.aperture (hm.trans ha) hr hq hg hw hF' gap')

/-- Transferring a change of Hamiltonian from nominal to target momenta.
Here we don't need angular regularity; we do need good regularity of
the effective Hamiltonian in *total* momentum. -/
lemma price_transfer {L : Full → KC} {p : ℝ}
    (hp : ∀ y, ExactPrice 0 y.2.2 → Price p (L y))
    (hh : ∀ y, ExactPrice 0 y.2.2 → Hol L (disc r y))
    (hr : 0 ≤ r) (hq : r < q)
    (hz : z ∈ sky) (hg : Healthy (g z.1.1 z.1.2))
    (gap : Price q (F z - energy g z)) :
    Price (p + q - r) (L (place F z) - L (place (energy g) z)) := by
  have h : ExactPrice 0 (place F z).2.2 := exact_covector hg hz (hr.trans hq.le) gap
  have hd : Price q (place F z - place (energy g) z) := by
    refine price_prod_iff.mpr ⟨?_, price_prod_iff.mpr ⟨?_, covector_sub gap⟩⟩ <;> simp [place]
  refine (hh _ h).price_sub_disc (fun y hy => hp _ ?_) mem_disc_self
    (hd.high hq).sub_symm hd
  simpa only [Prod.snd_sub, add_sub_cancel] using
    h.add ((mem_disc.mp hy).snd.snd.mono hr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync
