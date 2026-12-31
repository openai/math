module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mark.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Tile

/-!
# Pieces prescribed by extra seam marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open Pad Mark Triangle

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {ι κ : Type}

variable {J : Type}
variable (L : Lot P) (D : Set (Cost P))
variable (W : Cost P → Submodule E.R G) (Y : Mark (Cost P) (Submodule E.R G))
variable (T : ι → κ → J → Mark (Cost P) (Submodule E.R G))

/-- The data kernel on a ghost piece. -/
def ghost (s t : I) (i : ι) : Submodule E.R G :=
  ⨅ n, L.slot D W Y s t ⊔ ⨆ j, (T i n j).far D 1

/-- Marks testing a ghost piece with all extra depths simultaneously. -/
def spell (l : List J) (i : ι) (n : κ) : Mark (Cost P) (Submodule E.R G) :=
  braid (L.core W Y) (T i n) l

structure Phantom : Prop where
  valid (i n j) : Valid W (T i n j)
  cover (i n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m, ∀ j, (T i m j).far D δ ≤ (T i n j).far D 1
  solve (x : ι → G) (hx : ∀ i, x i ∈ widen D W) :
    ∃ y ∈ widen D W, ∀ i, x i - y ∈ L.ghost D W Y T 1 1 i
  equal (s t : I) (z : G) (hz : z ∈ widen D W) :
    (∀ i, z ∈ L.ghost D W Y T s t i) → z ∈ L.slot D W Y s t

namespace Phantom

variable {L D W Y T}
variable (h : L.Phantom D W Y T)

include h

lemma read {l : List J} {i : ι} {r : ℝ} {s t : I} (hr : (s : ℝ) + t < r)
    {z : G} (hz : ∀ n, z ∈ (L.spell W Y T l i n).far D r) :
    z ∈ L.ghost D W Y T s t i := by
  rw [ghost, Submodule.mem_iInf]
  intro n
  have hp : 0 < (l.length : ℝ) + 1 := by positivity
  let δ := (r - ((s : ℝ)+t)) / (l.length + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) hp
  have hδ' : (s : ℝ) + t + l.length * δ < r := by
    rw [← lt_sub_iff_add_lt']
    exact (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq
      (mul_div_cancel₀ _ hp.ne')
  obtain ⟨m, hm⟩ := h.cover i n δ hδ
  refine braid_bound (L.core W Y) (T i m) D l (add_nonneg (lo s) (lo t)) hδ.le hδ' ?_ ?_ (hz m)
  · exact fun _ hst => (core_far_le hst).trans le_sup_left
  · exact fun j => (hm j).trans ((le_iSup (fun k => (T i n k).far D 1) j).trans le_sup_right)

lemma tile (hx : Valid W (nick W L.x L.p)) (hy : Valid W Y)
    {l : List J} (hall : ∀ j, j ∈ l) :
    L.Tile D W Y (L.spell W Y T l) where
  valid i n := (hx.triangle hy).braid_valid (h.valid i n) l
  covers i n := (hx.triangle hy).le_braid (h.valid i n) l
  solve x hz := by
    obtain ⟨y, hyz, hf⟩ := h.solve x hz
    refine ⟨y, hyz, fun i n => ?_⟩
    suffices h' : L.ghost D W Y T 1 1 i ≤ (L.spell W Y T l i n).far D 1 from h' (hf i)
    refine iInf_le_of_le n (sup_le ?_ ?_)
    · refine le_trans ?_ (far_mono ((hx.triangle hy).le_braid (h.valid i n) l) D 1)
      exact sup_le (far_mono (hx.inl hy) D 1) (far_mono (hx.inr hy) D 1)
    · exact iSup_le fun j =>
        far_mono ((hx.triangle hy).le_braid_of_mem (h.valid i n) (hall j)) D 1
  read _ z hz fit s t hst := h.equal s t z hz (fun i => h.read hst (fit i))

end Phantom

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
