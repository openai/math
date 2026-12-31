module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Front
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Sling
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackProof

/-!
# Masked interpolation by hoisting to front triangle
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open ED Pad Triangle
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M] {H r : ℝ}
variable {L : Lot P} {D : Set (Cost P)} {ι κ : Type}

lemma hoist (pack : Pack.Statement) (h : Excellent A w B E)
    {q : P} (m : L.Double A w D q)
    (T : ι → κ → Shape B ℝ) (ht : ∀ i n, (T i n).Sound E)
    (ta : ∀ I : Band, I.Pos →
      L.Tile D (B.aura E I) (nick (B.aura E I) L.y q) (fun i n => auraRead B E I (T i n)))
    (tp : L.Tile D (B.slot E (J M)) (nick (B.slot E (J M)) L.y q)
      (fun i n => slotRead B E (J M) (T i n)))
    (hH : 1 < H) (hr : 0 < r) {d : Cost P} (hd : d ∈ D)
    (x : ι → Pulse B (J M)) (hx : ∀ i, B.Gauge d r (x i)) :
    ∃ y ∈ B.slot E (J M) L.cutback,
      E.Force (1000 * A.vol w L.cutback / H)
        (fun g => B.Gauge L.cutback ((100 * H)^3 * (r / 2)) (g • y)) ∧
      ∃ v ∈ twin (B.slot E (J M)) L.d (poi L.x (portion L.p)) (poi L.y (portion q)),
        ∀ i n, x i - y - v ∈ (slotRead B E (J M) (T i n)).far D (3/4) := by
  let Q : Bazaar B ι κ := ⟨L.front B, T, L.d, fun _ => d, fun _ => D⟩
  have hv : Q.Valid A w E := {
    ex := h
    left := front_sound h m.toProper
    test := ht
    bound := fun _ => (m.passage hd).le
    reaches := fun _ => hd
    dir := fun _ => m.dir
    positive := fun hi => by
      have s := screen_aura h hi
      simp only [Q, screen_front s m.toProper]
      exact (m.square s.toDock).table m.toProper s.toDock (ta _ hi)
  }
  have s := screen_slot h (J M)
  have tb := (m.square s.toDock).table m.toProper s.toDock tp
  rw [← screen_front s m.toProper] at tb
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hr' : max (3/4) (1 - (r / M)^2) < 1 := max_lt (by norm_num) (sub_lt_self 1 (by positivity))
  obtain ⟨z, hz, fit⟩ := tb.play x (fun i => widen.reach (B.slot E (J M)) hd
    ((Budget.mem_slot h.radial.closed).mpr (hx i).mem)) hr'
  -- Pay as in Bazaar.Valid.redeem, using the sharpened radius.
  have read : Q.pack.Reads r z := by
    intro i
    refine ⟨_, le_rfl, (flat_sensor ..).ge, x i, hx i, ?_⟩
    intro n
    obtain ⟨a, ha, he⟩ := widen.exists_of_mem (hv.nonempty i) (hv.dir i)
      ((s.valid (hv.test i n)).mono _)
      ((tp.valid i n).far_anti D (le_max_right ..) (fit i n))
    exact ⟨a, ha, (hv.test i n).mem_slot.mp (by rw [← neg_sub (x i)]; exact neg_mem he)⟩
  have radius := Pack.halved E Q.pack hv.regular hv.width hH hr (hv.interp (by positivity))
    (hv.target hz) (.inl read)
  rw [show 50 * H * r = 100 * H * (r / 2) by ring] at radius
  obtain ⟨y, hy, diff, ry⟩ := sling pack h m hH (half_pos hr)
    (hv.left.slot_le_budget L.d 1 hz) radius
  refine ⟨y, hy, ry, _, diff, fun i n => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact (tp.valid i n).far_anti D (le_max_left ..) (fit i n)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
