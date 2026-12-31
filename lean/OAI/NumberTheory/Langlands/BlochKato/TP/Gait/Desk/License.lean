module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Keeper
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Berth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Lookout
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power

/-!
# A seat license suffices

Take a seat, licensed for correct fixed stamps and for carrying single-test
ties. Obtain `Tiller` by visibility.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio Scale CX REC Crown Palace
open scoped NNReal

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (r : Echo.Radar K J) (U : Zoom T.target)
  {I : Batch}

section
variable {F : Fabric U.target.R (HD I K)}

local notation "C" => d.concerto B T r

structure License (spin : F.Spin) (M : Roll F J)
    (seat : ∀ x, ((C).tune x).Temp U →ₗ[U.target.R] d.Rollup F J x) : Prop where
  dot (x z) : GoodLeaf spin (seat x z)
  stamp (x) {u} (hu : d.Nice u) (z) :
    d.atPrice x (d.leaf x (HP.const I u)) (seat x z) = 0 ↔
      d.preview B T r U x u z = 0
  carries {x y} (ne : x ≠ y) (l : Label K) (v : l.Valid) (a b) :
    (C).Tie (x := x) (y := y) U l a b → d.On M x y l (seat x a) (seat y b)

variable {d B T r U} {spin : F.Spin} {M : Roll F J}

private theorem License.tub {seat} (L : d.License B T r U spin M seat)
    (h : d.Valid) (x t) (ht : d.width x ≤ t) (z) :
    peekStamp x t t (seat x z) = 0 ↔ d.preview B T r U x (d.tub x t) z = 0 := by
  rw [peek_stamp, ← tub_address]
  exact L.stamp x (h.nice_tub ht) z

private theorem License.flush {seat} (L : d.License B T r U spin M seat)
    (h : d.Valid) (x t) (ht : d.width x ≤ t) (z) :
    peekStamp x t 0 (seat x z) = 0 ↔ d.preview B T r U x (d.flush x t) z = 0 := by
  rw [peek_stamp, ← flush_address]
  exact L.stamp x (h.nice_flush ht) z

private theorem lands {A : Finset ℕ} (ready : (C).Ready A (tests 0.06)) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ s, Postcard s →
    ∀ z, (d.moor B T r A U).tie x y s
      ((d.moor B T r A U).tag x z) ((d.moor B T r A U).tag y z) := by
  intro x hx y hy ne s hs z
  obtain ⟨l,v,eq⟩ := valid_of_postcard hs.turn
  exact ⟨l,v,eq,ready.tag_tie U hy hx ⟨ne.symm,v.allowed⟩ z⟩

private theorem License.carries_tie {seat} (L : d.License B T r U spin M seat)
    (A : Finset ℕ) {x y} (ne : x ≠ y) (s) (u w) :
    (d.moor B T r A U).tie x y s u w →
      Ride d.S M (offset I d.v) y x (turn s) (seat y w).val (seat x u).val := by
  rintro ⟨l,v,eq,tie⟩
  rw [← eq]
  exact L.carries ne.symm l v w u tie

private theorem License.vision {seat} (L : d.License B T r U spin M seat)
    (h : d.Valid) (e : D.b = d.b) (he : B.Endorsed T)
    (av : Visit.Apparent d B T r) {A : Finset ℕ} (big : 2 ≤ A.card)
    {x} (hx : x ∈ A) (fin : ((d.orchestra B T r).auditorium A).rank ≠ ⊤)
    (z) (van : ∀ t : ℝ≥0, peekStamp x t 0 (seat x ((d.moor B T r A U).tag x z)) = 0) :
    z = 0 :=
  seen he U h e av big hx fin z fun t ht ↦
    (L.flush h x _ ht _).mp (van ⟨t,(h.warm x).le.trans ht⟩)
end

variable {d B T r U}
  {W : D.Swivel dye} {R : Rates K} {p : ℕ} [Fact p.Prime]
  {rot : Rotor K p J} {ℓ : LieQuotient K}
  {sound : (W.aura (T.zoom U)).Sound R}
  {S} {f : Orb sound ℓ S}

theorem License.launch {seat}
    (L : d.License B T r U f.spin (f.fleet.roll rot) seat)
    (h : d.Valid) (e : D.b = d.b) (base : d.v = 0) (seats : d.S = S)
    (he : B.Endorsed T) (c : (d.tactus B T r).Result)
    (av : Visit.Apparent d B T r) (a : Axes D.b) :
    ((d.orchestra B T r).auditorium a.J).rank ≠ ⊤ ∧
      ∃ seat, Tiller a f rot (d.moor B T r a.J U) 0 seat := by
  subst S
  have big : 2 ≤ a.J.card := by simp [a.card]
  have ready := c.ready a.J 0.06
  have fin := c.finite (by norm_num : (0:ℝ) < 0.06) big
  refine ⟨fin, Tiller.adjust (seat := seat) ?_ (by rw [base, offset_zero])⟩
  refine ⟨L.dot, fun _ hx ↦ ready.tag_out U hx, lands ready,
    fun _ _ _ _ ne s _ ↦ L.carries_tie a.J ne s, ?_, L.vision h e he av big a.hx fin⟩
  intro x hx t ht
  have one : d.width x = 1 := by simpa [width, base, ← e] using a.wide x hx
  have ge : d.width x ≤ t := one.le.trans ht
  have pair := preview_size he U J h e base x one (t := (t : ℝ)) ht
  refine ⟨preview_surjective r h e he x U (h.nice_tub ge), pair.1, pair.2, ?_⟩
  exact Submodule.ext fun z ↦ L.tub h x t ge z

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
