module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Table
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Square

/-!
# Pieces for triangular packing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open Pad Mark Triangle

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {ι κ : Type}

/-- Piece hypotheses. The family of pieces carries all right slot data.
The right tests in one piece may overlap; for ghost masks this will encode
seam vanishing. -/
structure Tile (L : Lot P) (D : Set (Cost P))
    (W : Cost P → Submodule E.R G) (Y : Mark (Cost P) (Submodule E.R G))
    (T : ι → κ → Mark (Cost P) (Submodule E.R G)) : Prop where
  valid (i k) : Valid W (T i k)
  covers (i k) : L.core W Y ≤ T i k
  solve (x : ι → G) (hx : ∀ i, x i ∈ widen D W) :
    ∃ y ∈ widen D W, ∀ i k, x i - y ∈ (T i k).far D 1
  read {r : ℝ} (hr : r ≤ 1) (y : G) (hy : y ∈ widen D W)
      (h : ∀ i k, y ∈ (T i k).far D r)
      (s t : I) (hst : (s : ℝ) + t < r) :
    y ∈ L.slot D W Y s t

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {L : Lot P} {D : Set (Cost P)} {Y : Mark (Cost P) (Submodule E.R G)}

theorem Square.table (hs : L.Square D W Y) (hl : L.Proper A w)
    (H : Dock A w E W c)
    {T : ι → κ → Mark (Cost P) (Submodule E.R G)} (ht : L.Tile D W Y T) :
    Table W L.d (fun _ => D) (L.left W) T where
  play x hx _ hr := by
    obtain ⟨u, hu, fit⟩ := ht.solve x hx
    obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.mp (hs.solves hl H hr hu)
    refine ⟨y, hy, fun i k => ?_⟩
    rw [← sub_add_sub_cancel (x i) (y + v) y, add_sub_cancel_left]
    exact add_mem ((ht.valid i k).far_anti D hr.le (fit i k))
      (far_mono (ht.covers i k) D _ hv)
  width K left δ hδ _ right := by
    rw [H.mass]
    apply hs.strip hl H hδ.le left
    intro s t h x hx
    have hL := (nick_valid H.mono L.x hl.pa.snd).triangle (nick_valid H.mono L.y hl.nn)
    exact ht.read (sub_le_self 1 hδ.le) x (widen.reach W hs.base (hL.le L.d 1 (left hx)))
      (fun i k => right i k hx) s t h

theorem Square.table_single (hs : L.Square D W Y) (hl : L.Proper A w)
    (H : Dock A w E W c) :
    Table W L.d (fun _ : Unit => D) (L.left W)
      (fun _ (_ : Unit) => L.core W Y) := by
  exact hs.table hl H {
    valid := fun _ _ => (nick_valid H.mono L.x hl.pa.fst).triangle hs.valid
    covers := fun _ _ => le_rfl
    solve := fun x hx => ⟨x (), hx (), fun _ _ => by rw [sub_self]; exact zero_mem _⟩
    read := fun _ _ _ h _ _ hst => core_far_le (W := W) hst (h () ()) }

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
