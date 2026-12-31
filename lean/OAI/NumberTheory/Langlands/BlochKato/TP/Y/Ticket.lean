module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Bazaar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Flash

/-!
# Ticket to packing conclusions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad Shape
open Cap hiding Cost

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable {M : ℕ} {ι κ : Type}
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

lemma flat_sensor (d : Cost P) (s : ℝ) :
    (flat B ℝ).sensor d s = B.ear d := by
  exact le_antisymm (sensor_le (by simp only [cone, flat_family]; exact le_rfl))
    (sensor_le (by simp only [cone, flat_family]; exact le_rfl))

variable (Q : Bazaar B ι κ)

variable (E) in
abbrev Bazaar.ticket (i : ι) (n : κ) (s : ℝ) : Submodule E.R (Pulse B (J M)) :=
  (slotRead B E (J M) (Q.T i n)).far (Q.D i) s

namespace Bazaar.Valid

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable [RadAPI] [IsReduced R] [NeZero M]
variable {Q} (h : Q.Valid A w E)
variable {H r : ℝ} {y : Pulse B (J M)}

include h

lemma target (hy : y ∈ Q.L.slot E (J M) Q.d 1) : Q.pack.Target y where
  left := h.left.mem_slot.mp hy
  mid i := by
    have d := screen_slot h.ex (J M)
    refine (flat_sound h.ex.radial).mem_slot.mp ?_
    change y ∈ slotRead B E (J M) (flat B ℝ) (Q.m i) 1
    rw [d.flat]
    exact d.mono (h.bound i) ((d.valid h.left).le _ _ hy)

variable [Algebra K0 R] [B.Scalar] [SMulCommClass K0 E.R R]
variable [Quartic] [Package]

lemma force (pack : Pack.Statement) (hH : 1 < H) (hr : 0 < r)
    (hy : y ∈ Q.L.slot E (J M) Q.d 1)
    (buy : Q.pack.Reads r y ∨ Q.pack.Capped ((r / M)^2) y) :
    E.Force (32 * A.vol w Q.d / H) (fun m => B.Gauge Q.d (100 * H * r) (m • y)) := by
  have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  exact pack E Q.pack h.regular h.width hH hr (h.interp (by positivity)) (h.target hy) buy

lemma redeem (pack : Pack.Statement) (hH : 1 < H) (hr : 0 < r)
    (hy : y ∈ Q.L.slot E (J M) Q.d 1)
    (pay : ∀ i, ∃ x, B.Gauge (Q.m i) r x ∧
      ∀ n, x - y ∈ Q.ticket E i n (1 - (r / M)^2)) :
    E.Force (32 * A.vol w Q.d / H) (fun m => B.Gauge Q.d (100 * H * r) (m • y)) := by
  refine h.force pack hH hr hy (.inl fun i => ?_)
  obtain ⟨x, hx, hf⟩ := pay i
  refine ⟨_, le_rfl, (flat_sensor ..).ge, x, hx, fun n => ?_⟩
  have d := screen_slot h.ex (J M)
  obtain ⟨a, ha, he⟩ := widen.exists_of_mem (h.nonempty i) (h.dir i)
    ((d.valid (h.test i n)).mono _) (hf n)
  exact ⟨a, ha, (h.test i n).mem_slot.mp (by rw [← neg_sub x y]; exact neg_mem he)⟩

end Bazaar.Valid

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
