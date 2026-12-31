module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Ferry
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.ReadOn
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Rosette

/-!
# Criterion to reach comparison

Given a solution module with local data sent on board,
we prove a length bound, and if attained,
it really hits the adiabatic comparison point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Crown Studio Function
open scoped NNReal ENNReal

section
open Scale CX
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {o : REC.Shift (HD I K)}

def peekStamp (x : ℕ) (d e : ℝ) :
    REC.Leaf S F J o x →ₗ[R] J → (F.slot ∅ (o (Arc.float S x d e))).H 1 :=
  LinearMap.pi fun j ↦ (F.up ∅ (o.mono (Arc.port_le_float ..))).H 1 ∘ₗ
    LinearMap.proj j ∘ₗ LinearMap.proj 6 ∘ₗ (REC.port ..).subtype

lemma peekStamp_read {x : ℕ} {u : REC.Leaf S F J o x} {w : REC.pages S F J o}
    (eq : u.val = w x) {d : ℝ} (h : REC.read x d w = 0) :
    peekStamp x d 0 u = 0 := by
  funext j
  change (F.up ∅ (o.mono (Arc.port_le_float ..))).H 1 (u.val 6 j) = _
  rw [eq]
  exact congrFun h j

lemma peekStamp_ker {x : ℕ} {X : Type} [AddCommGroup X] [Module R X] {spin : F.Spin}
    (d e : ℝ) (leaf : X →ₗ[R] REC.Leaf S F J 0 x)
    (go : X →ₗ[R] Carousel.seat S J spin x)
    (eq : ∀ z, (go z).val = (leaf z).val) :
    (stamp x d e ∘ₗ go).ker = (peekStamp x d e ∘ₗ leaf).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have val : stamp x d e (go z) = peekStamp x d e (leaf z) := by
    funext j
    rw [stamp_apply, eq]
    rfl
  exact ⟨val.symm.trans, val.trans⟩
end

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
  {A : Aura K} {h : A.Sound R} {l : LieQuotient K} {S : Finset (Place ℚ)}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

structure Tiller (a : Axes A.b) (f : Orb h l S) (v : Rotor K p J)
    (m : Mooring A.Z (Seam K) X)
    (o : REC.Shift (HD f.I K))
    (seat : ∀ x, m.cabin x →ₗ[A.Z.R] REC.Leaf S (A.salt f.I).X J o x) : Prop where
  dot (x u) : REC.GoodLeaf f.spin (seat x u)
  outside (x) : x ∉ a.J → ∀ z, m.tag x z = 0
  lands : ∀ x ∈ a.J, ∀ y ∈ a.J, x ≠ y → ∀ e, Postcard e →
    ∀ z, m.tie x y e (m.tag x z) (m.tag y z)
  carries : ∀ x ∈ a.J, ∀ y ∈ a.J, x ≠ y → ∀ e, Postcard e →
    ∀ u w, m.tie x y e u w →
      REC.Ride S (f.fleet.roll v) o y x (turn e) (seat y w).val (seat x u).val
  preview : ∀ x ∈ a.J, ∀ d, 1 ≤ d →
    Surjective (m.through x d) ∧
    A.Z.Stone (m.box x d) ∧
    A.Z.length (m.box x d) =
      ENNReal.ofReal ((Fintype.card J : ℝ) * 2 * (S.card * d.val - 1)) ∧
    (peekStamp x d d ∘ₗ seat x).ker = (m.through x d).ker
  sees (z : X) : (∀ d : ℝ≥0, peekStamp a.x d 0 (seat a.x (m.tag a.x z)) = 0) → z = 0

variable {a : Axes A.b} {f : Orb h l S} {v : Rotor K p J}
  {m : Mooring A.Z (Seam K) X}
  {o : REC.Shift (HD f.I K)}

lemma Tiller.adjust {seat : ∀ x, m.cabin x →ₗ[A.Z.R] REC.Leaf S (A.salt f.I).X J o x}
    (t : Tiller a f v m o seat) (he : o = 0) :
    ∃ seat, Tiller a f v m 0 seat := by
  subst o
  exact ⟨_, t⟩

variable {seat : ∀ x, m.cabin x →ₗ[A.Z.R] REC.Leaf S (A.salt f.I).X J 0 x}

/-- Presaturation mono via the local maps. -/
lemma Tiller.listens (t : Tiller a f v m 0 seat) :
    ∃ listen : X →ₗ[A.Z.R] f.Folio a v,
      (∀ z x, (seat x (m.tag x z)).val = (listen z).val x) ∧
      Injective ((f.gaze a v).showing ∘ₗ listen) := by
  let emit := LinearMap.pi fun x ↦
    (REC.port ..).subtype ∘ₗ seat x ∘ₗ m.tag x
  let listen : X →ₗ[A.Z.R] f.Folio a v := emit.codRestrict _ (by
    refine fun z ↦ REC.mem_volume.mpr ⟨?_, fun x ↦ (seat x _).property,
      fun x ↦ t.dot x _, ?_⟩
    · intro x hx
      change (seat x (m.tag x z)).val = _
      rw [t.outside x hx, map_zero]
      rfl
    · intro x y e hx hy ne he
      have ht := he.1.turn
      rw [← turn_turn e]
      exact t.carries y hy x hx ne.symm _ ht _ _ (t.lands y hy x hx ne.symm _ ht _))
  let send := (f.gaze a v).showing ∘ₗ listen
  have inj : Injective send := by
    apply (injective_iff_map_eq_zero send).mpr
    intro z hz
    have dark : listen z ∈ (f.gaze a v).dark := (Submodule.Quotient.mk_eq_zero _).mp hz
    apply t.sees
    intro d
    have zero : REC.view a.x d (listen z) = 0 := ((f.gaze a v).mem_dark.mp dark d).1
    exact peekStamp_read (w := (listen z).val) rfl zero
  exact ⟨listen, fun _ _ ↦ rfl, inj⟩

/-- The presaturation bound; if equal, the actual link. -/
theorem Tiller.sails (t : Tiller a f v m 0 seat)
    (st : A.Z.Stone X) (fin : A.Z.length X ≠ ⊤) :
    A.Z.length X ≤ (f.gaze a v).mass ∧
      ((f.gaze a v).mass ≤ A.Z.length X → Ferry a f v m) := by
  obtain ⟨listen, localizes, inj⟩ := t.listens
  let go (x) : m.cabin x →ₗ[A.Z.R] Carousel.seat S J f.spin x :=
    ((REC.port ..).subtype ∘ₗ seat x).codRestrict _ (fun u ↦ ⟨(seat x u).property, t.dot x u⟩)
  have clear := f.clear a v
  have upper := (A.Z.length_le_of_injective _ inj).trans_eq clear.length
  refine ⟨upper, fun ge ↦ ⟨go, listen, localizes, ⟨inj, ?_⟩,
    fun _ hx _ hy ne _ he ↦
      ⟨t.lands _ hx _ hy ne _ he, t.carries _ hx _ hy ne _ he⟩, ?_⟩⟩
  · exact clear.glass.surjective st _ inj (clear.length.le.trans ge) fin
  · intro x hx d hd
    rw [peekStamp_ker _ _ (seat x) _ (fun _ ↦ rfl)]
    exact t.preview x hx d hd

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
