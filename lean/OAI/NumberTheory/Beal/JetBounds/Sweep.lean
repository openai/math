module

public import OAI.NumberTheory.Beal.JetBounds.Tile
public import OAI.NumberTheory.Beal.JetBounds.Requests
public import OAI.NumberTheory.Beal.JetBounds.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

section

variable {p : Nat.Primes}

/-! ## Rectangles -/

variable {κ : ℝ} {D B : Band} {t u H : ℝ}
variable {b : Budget p} {g : Strip b}

theorem Strip.Flat.cool (hf : g.Flat D t) {d : ℝ} (hd : 0 ≤ d) :
    (g.cool d).Flat D (max (t-d) 0) := by
  refine ⟨le_max_right .., fun r _ => ?_⟩
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  · rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right (le_max_right ..), max_comm]
  · rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr hd)]

theorem Strip.cool_le (g : Strip b) {d : ℝ} (hd : 0 ≤ d) : g.cool d ≤ g := by
  intro r
  rw [g.cool_apply hd]
  exact max_le (g.nonneg r) (sub_le_self _ hd)

theorem Strip.cool_mono {f g : Strip b} (h : f ≤ g) {d : ℝ} (hd : 0 ≤ d) :
    f.cool d ≤ g.cool d := by
  intro r
  rw [f.cool_apply hd, g.cool_apply hd]
  exact max_le_max le_rfl (sub_le_sub_right (h r) _)

/-- Energy requirement for height H on an absolute band. -/
def need (κ : ℝ) (B : Band) (H : ℝ) := κ⁻¹ * B.hi * H

/-- Chart for taking rectangles in a simple absolute band. -/
structure Chart (b : Budget p) (κ : ℝ) (B : Band) (H : ℝ) : Prop where
  pos : 0 < κ
  short : B.hi ≤ p.val * B.lo
  height : 0 ≤ H
  room : need κ B H ≤ b.energy

namespace Chart
variable (C : Chart b κ B H)

def rel (C : Chart b κ B H) (D : Band) : Band := D.scale _ (inv_pos.mpr C.pos)

theorem mem {r : ℝ} : r ∈ C.rel D ↔ κ*r ∈ D := by
  rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]

theorem rel_mono : Monotone C.rel :=
  fun _ _ h _ hr => C.mem.mpr (h (C.mem.mp hr))

theorem simple (h : g.On (C.rel B)) : g.Simple :=
  h.simple (by
    rw [rel, Band.hi_scale, Band.lo_scale, mul_left_comm (p.val:ℝ)]
    exact mul_le_mul_of_nonneg_left C.short (inv_pos.mpr C.pos).le)

@[simp] theorem len : (C.rel D).len = D.len := Band.len_scale ..

def rect (C : Chart b κ B H) (D : Band) (t : ℝ) : Strip b :=
  Strip.rect b (C.rel D) t

theorem flat (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).Flat (C.rel D) t :=
  Strip.rect_flat ht ((mul_le_mul (Band.le_iff.mp (C.rel_mono hd)).2 ht' ht
    (C.rel B).hi_pos.le).trans C.room)

theorem full : (C.rect B H).Simple :=
  C.simple (C.flat le_rfl C.height le_rfl).onBand

theorem mono {D' : Band} (h : D ≤ D') (ht : 0 ≤ t) (hle : t ≤ u) :
    C.rect D t ≤ C.rect D' u :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  (Strip.le_rect (ht.trans hle)).mpr ⟨ho.mono (C.rel_mono h), hc.mono hle⟩

theorem wants (ht : 0 ≤ t) : (C.rect D t).Wants κ D t :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  ⟨hc, fun _ _ hn => ho (mt C.mem.mp hn)⟩

theorem area (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).area = D.len * t := by rw [(C.flat hd ht ht').area, C.len]

theorem area_cool (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H)
    {d : ℝ} (hd' : 0 ≤ d) :
    ((C.rect D t).cool d).area = D.len * max (t-d) 0 := by
  rw [((C.flat hd ht ht').cool hd').area, C.len]

end Chart

end

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith

namespace Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable (T : Frame L.series P b) {x y : W.Val (fun _ => 𝓞 K)}

variable {B : Band} {H : ℝ} (C : Chart b κ B H) (c : Cut)
variable {i : OAI.NumberTheory.Beal.Slot K} {t d : ℝ}

def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : BProbe L.series c.J T.X :=
  T.jet c.J (0,emb v i.σ) 2 (C.rect i.band t)

/-- On literals. -/
def probe (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) := (jet T C c i t).pull T.lit

theorem cap (hi : i.band ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).cap = 2 * (i.band.len * t) := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
    C.area hi ht ht']
  exact (T.jet_le ..).trans (T.F_mono _ (C.mono hi ht ht'))

theorem defect (hi : i.band ≤ B) (hd : 0 ≤ d) (ht : d ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).defect (probe T C c i d) = 2 * (i.band.len * (t-d)) := by
  rw [defect_of_ge, cap T C c hi (hd.trans ht) ht', cap T C c hi hd (ht.trans ht'),
    mul_sub, mul_sub]
  exact pull_mono _ (T.jet_mono _ _ _ (C.mono le_rfl hd ht))

variable {s : Finset (OAI.NumberTheory.Beal.Slot K)}

def cooled (s : Finset (OAI.NumberTheory.Beal.Slot K)) (d : ℝ) : BProbe L.series c.J T.X :=
  s.sup fun i => (jet T C c i H).cool d

theorem cooled_le (inB : ∀ i ∈ s, i.band ≤ B) (d : ℝ) :
    cooled T C c s d ≤ T.block c.J 0 2 (C.rect B H) :=
  Finset.sup_le fun i hi => (cool_le ..).trans <|
    (T.jet_le_block ..).trans (T.block_mono _ _ _ (C.mono (inB i hi) C.height le_rfl))

section
variable (hu : v.abv (discr K) = 1)
variable (inB : ∀ i ∈ s, i.band ≤ B)
variable (apart : (s : Set (OAI.NumberTheory.Beal.Slot K)).Pairwise fun i j => i.σ = j.σ →
  Disjoint (i.band : Set ℝ) (j.band : Set ℝ))
variable (hd : 0 ≤ d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem cap_cooled :
    (cooled T C c s d).cap = 2 * ((∑ i ∈ s, i.band.len) * (H-d)) := by
  rw [cooled, T.additive_slots ((discr_norm v).trans hu) (Nat.zero_le _)
    (by decide : 1 ≤ 2) le_rfl (fun i => emb v i.σ) (fun i => C.rect i.band H)]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
      C.area_cool (inB i hi) C.height le_rfl hd, max_eq_left (sub_nonneg.mpr hd')]
  · exact fun _ _ => cool_le ..
  · intro i hi j hj h eq
    exact (C.flat (inB i hi) C.height le_rfl).onBand.disjoint
      (C.flat (inB j hj) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (apart hi hj h (emb_inj v eq))
          (C.mem.mp h₁) (C.mem.mp h₂))

theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : ∀ z, modO _ (y z) = z) :
    let tap : Read L.series (fun _ => Env.atom c.J (ScaledModel.sweepTile v)) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ s.sup (fun i => (probe T C c i H).read (fun _ z => modO _ (y z)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-d)) := by
  have he : ((s.sup (fun i => probe T C c i H)).cool d) =
      (cooled T C c s d).pull T.lit := by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup]
  dsimp only
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, he,
    T.cost_tile (Nat.zero_le _) le_rfl y hy C.full (cooled_le T C c inB d),
    cap_cooled T C c hu inB apart hd hd', add_comm, scale_apply]
  simp only [mul_assoc]

end

theorem stable (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : (probe T C c i t).Stable :=
  (T.stable_jet _ _ _ _).pull T.literal

def pack [Profiles] (C : Chart b κ B H) (c : Cut) (h : Ready T)
    (hu : v.abv (discr K) = 1) : L.SweepPack c B H where
  N := v.resPrime.val ^ b.n
  jet i t := (probe T C c i t).raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := (T.ceil_jet _ _ _ (C.wants ht).1).pull ht _
  stable i _ a _ _ _ := stable T C c i _ (fun _ => a)
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit (c := c) hx.typed hx.floor
      (h.feeds (Nat.zero_le _) hx (by rw [freq_zero]; exact C.wants ht))
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw, defect T C c hi hd ht ht']
    simp only [mul_assoc]
  joint y hy inB apart hd hd' := joint T C c hu inB apart hd hd' y hy

end Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (c : Cut) (B : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c B H) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ B H) 0 0
  exact ⟨Sweep.pack T ⟨hk, simple, pos.le, room⟩ c h hu⟩

end OAI.NumberTheory.Beal.Jets
