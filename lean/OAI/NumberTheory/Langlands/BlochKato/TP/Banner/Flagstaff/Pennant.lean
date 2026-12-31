module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.ReadOn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Scan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch.Column
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Wise
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read

/-!
# Marker columns on the bench

This is the horizontal part: linearity, raw equation, and recording
the readings at affordable depths in terms of Goalie tails.
Compare `../../Horizontal/ArchProof`. Here we need every batch row,
the yoke insertion, and will use depths cofinal with the schedules.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio Scale

/-!
## Braiding for undotted solutions

Compare `REC.fair_letters`; here we need solutions with no support
restriction, still using the very same leg braiding.
-/

section

open REC CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable {L : Type} [Fintype L]

def letters (C : Matrix J L (F.Op F ∅ 0)) {x} :
    Leaf S F L d x →ₗ[R] Leaf S F J d x :=
  (LinearMap.pi (fun n => cxMap C _ ∘ₗ LinearMap.proj n)).restrict fun u hu n m h => by
    have e := cxMap_up C h (u n)
    rw [funext (hu h)] at e
    exact congrFun e.symm

lemma related [Fintype J] (h : CardWise S F)
    {M : Roll F J} {N : Roll F L} {C} (b : M.Braid N (Envoy S) C)
    {x y η} (ne : x ≠ y)
    {u : Leaf S F L d x} {v : Leaf S F L d y} (r : Related η N u v) :
    Related η M (letters C u) (letters C v) := by
  intro e he n m _ f hf flat
  have monic := h.monic ne he.1 (sub_nonneg.mpr hf.cost) (by simp [depth, pike, flat])
  exact (r e he n m f hf flat).braid hf monic (by simp) (b _ _ _ _ (h.envoy ne he.1))

end

/-! ## One column -/

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Aura REC CX Gait Horizontal Horizontal.Arch MUL
open scoped Classical

variable {R : Rates K} {A : Aura K} {d : Type} [Fintype d] {χ : Chime K d}
variable {I : Batch} {S : Finset (Place ℚ)} {ℓ : LieQuotient K}
  (bat : Battery A R ℓ S I) {r : A.Rink R χ}
  (g : r.Goalie bat.a.toShines bat.a.toAlloy I.alloySize S)
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
  {rot : Rotor K p J} {b : Bard K d J} {active : Finset ℕ}

/-- Signal at price `a` obtained from Goalie at depth `h`. -/
def signal (b : Bard K d J) (t : r.lamp.Slides I)
    {x h} {a : HD I K} (le : -badge S x h ≤ a) :=
  cxMap (b.ins.map (coefSteady (bat.a.coef I))) a (fun j =>
    ((A.dust I).X.up ∅ le).H 1 (g.fund x (label (b.mark j)) h t))

private lemma signal_eq (hb : b.Sound χ rot.U)
    {x} (hx : r.active x) {h k} (hh : 1 ≤ h) (hk : h ≤ k)
    {a} (le : -badge S x h ≤ a) (t : r.lamp.Slides I) :
    signal bat g b t ((neg_le_neg (badge_mono hk)).trans le) = signal bat g b t le := by
  unfold signal
  refine congrArg _ (funext fun j => ?_)
  rw [← Rink.two_up _ (neg_le_neg (badge_mono hk)) le, g.up_fund hx (pitch hb j) hh hk]

section

variable [PaletteAPI K] [DecidableEq J]

lemma pennant (D : DocketAPI R)
    (wide : ∀ x ∈ active, r.active x) (arch : Arc.archPin ∈ S)
    (sa : Sailing rot ℓ) (half : rot.rate = 1 / 2) (hb : b.Sound χ rot.U)
    {w} (zero : w = 0) :
    ∃ col : r.lamp.Slides I →ₗ[A.Z.R] (∀ x, Leaf S (A.dust I).X J w x),
      (∀ t, ∀ x ∈ active, ∀ y ∈ active, x ≠ y →
        Related 0.06 (bat.fleet.roll rot) (col t x) (col t y)) ∧
      (∀ t x, x ∉ active → col t x = 0) ∧
      ∀ t, ∀ x ∈ active, ∀ {h}, 1 ≤ h → ∀ {n}, h ≤ step I n →
        ∀ {a} (le : -badge S x h ≤ a) (pay : nest S w x n ≤ a),
          voiceUp pay ((col t x).val n) = signal bat g b t le := by
  subst w
  let pm (j) := label (b.mark j)
  let leaf (x) : r.lamp.Slides I →ₗ[A.Z.R] Leaf S (A.dust I).X (Fin b.wide) 0 x :=
    (LinearMap.proj x ∘ₗ lay g active pm).codRestrict _
      (fun t => lay_keeps g pm wide (pitch hb) t x)
  let C := b.ins.map (coefSteady (bat.a.coef I))
  refine ⟨LinearMap.pi fun x => letters C ∘ₗ leaf x, ?_, ?_, ?_⟩
  · intro t x hx y hy ne
    have wise : CardWise S (A.dust I).X := cardWise (bat.a.boarded I.alloySize).X_use
    have h := hb.choir
    have s := h.rotor_sound sa.sound ()
    have l := h.rotor_lesser sa.lesser ()
    have bw := bat.works.intertwine sa.sound sa.lesser s l (h.rotor_intertwine sa.sound half ())
    exact related wise bw ne (fun _ he =>
      lay_ride g D wide arch bat.taxed bat.lease bat.works s l
        (pick_pass h () (0 : Fin 1)) t hx hy ne he.1)
  · intro t x hx
    have : leaf x t = 0 := Subtype.ext (lay_off g pm hx _)
    change letters C (leaf x t) = 0
    rw [this, map_zero]
  · intro t x hx h hh n hn a le pay
    rw [← signal_eq bat g hb (wide x hx) hh hn le]
    change voiceUp pay (cxMap C _ (lay g active pm t x n)) = _
    rw [lay_active g pm hx]
    dsimp +instances only [zone] at pay ⊢
    unfold signal
    exact (cxMap_up C pay _).symm

/-! ## Reading the signal at every covered price -/

/-- A solution value on the axis carrying the yoke-inserted Goalie signal.
Read at any price covered by a depth in the cofinal sequence. -/
def Carries (b : Bard K d J) (t : r.lamp.Slides I)
    {x} (u : (A.D.baseline S).Rollup (A.dust I).X J x) : Prop :=
  ∀ {h}, 1 ≤ h → ∀ {n}, h ≤ step I n →
    ∀ {a} (le : -badge S x h ≤ a),
      (A.D.baseline S).atPrice x a u = signal bat g b t le

lemma hoist (D : DocketAPI R)
    (wide : ∀ x ∈ active, r.active x) (arch : Arc.archPin ∈ S)
    (sa : Sailing rot ℓ) (half : rot.rate = 1 / 2) (hb : b.Sound χ rot.U) :
    ∃ col : r.lamp.Slides I →ₗ[A.Z.R]
        (∀ x, (A.D.baseline S).Rollup (A.dust I).X J x),
      (∀ t, (A.D.baseline S).Lines (bat.fleet.roll rot) active 0.06 (col t)) ∧
      (∀ t x, x ∉ active → col t x = 0) ∧
      ∀ t, ∀ x ∈ active, Carries bat g b t (col t x) := by
  obtain ⟨col, lines, off, read⟩ := pennant bat g D wide arch sa half hb
    (S := (A.D.baseline S).S) (w := offset I (A.D.baseline S).v) offset_zero
  refine ⟨col, lines, off, fun t x hx _ hh n hn a le => ?_⟩
  have pay : nest S (offset I 0) x n ≤ a := by
    rw [offset_zero, zone]
    exact (neg_le_neg (badge_mono hn)).trans le
  exact (Desk.atPrice_eq (d := A.D.baseline S) (col t x) pay).trans (read t x hx hh hn le pay)

end

/-!
## Single-row independence from yoke scans

We use the puncture at infinity to detect vanishing. Testing
each coefficient scan, for a given force budget the height obstruction
gives some sufficiently large depth. We read there.
-/

variable {H : Type} [Fintype H] {y : H → Bard K d J}

lemma clear (strong : g.Strong)
    (arch : Arc.archPin ∈ S) (hy : Yoke.Sound y χ rot.U)
    {x} (hx : r.active x)
    (t : H → r.lamp.Slides I) {u : H → (A.D.baseline S).Rollup (A.dust I).X J x}
    (read : ∀ i, Carries bat g (y i) (t i) (x := x) (u i))
    (zero : ∑ i, u i = 0) [∀ n, Subsingleton (I n)] (i₀ : H) :
    A.Z.h {t i₀} {0} = 0 := by
  obtain ⟨T, _, mem, scan⟩ := hy.inspect i₀
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
  intro ε hε _
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  obtain ⟨D, hD, stop⟩ := strong hx arch
    (fun i : T => pitch (hy.sound i) (y i).first) (ensemble scan)
    (show 0 < (ε : ℝ) by positivity)
  have hh : 1 ≤ HB.const I D := by
    rw [← map_one (HB.const I)]
    exact ((HB.draw_const _).le (HB.draw_const _)).mpr (.of_forall fun _ _ => hD)
  let a := -pun (K := K) x Arc.archPin (HB.const I D)
  have le : -badge S x (HB.const I D) ≤ a :=
    neg_le_neg (pun_le (zero_le_one.trans hh) arch)
  have vanish : ∑ i, signal bat g (y i) (t i) le = 0 := by
    simp_rw [← fun i => read i hh (tall 0 D) le]
    rw [← map_sum, zero, map_zero]
  choose l hl using fun i => r.lamp.insert_surjective I (t i)
  have force : A.Z.Force ε (fun m => m • l i₀ = 0) := by
    refine stop (fun i => l i) le_rfl le le_rfl ?_ ⟨i₀, mem⟩
    simp_rw [hl, map_sum]
    exact scan_sum scan _ vanish
  apply Point.Force.h_le
  rintro _ rfl
  exact force.imp (fun m hm => by
    show _ = 0
    rw [← hl, ← A.Z.equivar_linearMap, hm, map_zero])

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
