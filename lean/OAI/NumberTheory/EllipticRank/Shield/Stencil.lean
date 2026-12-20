module

public import OAI.NumberTheory.EllipticRank.Shield.Lane
public import OAI.NumberTheory.EllipticRank.Shield.Rank

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

/-- Common observation pattern. A staircase-clock tells which bucket
to use at each lane index, and there's a depth to use at each bucket.
Both are weakly increasing. -/
structure Stencil where
  n : ℕˢ
  bucket : Line (fixed ℕ)
  time : Line (fixed ℕ)
  bucket_mono : Monotone (fun i : ℕˢ => bucket i)
  time_mono : Monotone (fun i : ℕˢ => time i)
  bound (i : ℕˢ) : bucket i < n

namespace Stencil
variable (a : Stencil)

abbrev I := HFin a.n

@[internal] def atTime (i : a.I) : ℕˢ := a.time (hval i)

lemma at_mono {i j : a.I} (h : hval i ≤ hval j) : a.atTime i ≤ a.atTime j :=
  a.time_mono h

@[internal] def depth (i : ℕˢ) : ℕˢ := a.time (a.bucket i)

@[internal] def switch (i : a.I) : Button :=
  ★[b := a.bucket](fun k => decide (b k = i.val))

end Stencil

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

variable (a : Stencil)

@[internal] abbrev tile (i : a.I) := select t.index (a.switch i)

@[internal] def band (j : z.L) : ℕˢ := a.bucket (t.index j)

lemma selected {i : a.I} {j} :
    t.tile a i j = std true ↔ t.band a j = hval i := by
  standardize; simp

lemma depth {i : a.I} {j} (h : t.tile a i j = std true) :
    a.depth (t.index j) = a.atTime i :=
  congrArg (fun k => a.time k) ((t.selected a).mp h)

abbrev P (s : Slot) (m : Mode) (i : a.I) := t.proj s m (t.tile a i)

@[legal] lemma legal_P : Legal (t.P a) := by unfold P; legal

variable [Pages z] {s : Slot} {m : Mode} (hs : z.Live s) (hm : z.Valid m)
include hs hm

lemma P_idem (i : a.I) : (t.P a s m i).comp (t.P a s m i) = t.P a s m i :=
  t.proj_idem hs hm _

lemma P_zero {i j : a.I} (h : hval i ≠ hval j) :
    (t.P a s m i).comp (t.P a s m j) = 0 := by
  unfold P proj
  rw [← t.lane_mul hs hm, ← t.lane_zero hs hm]
  congr 1
  standardize with h; ext k l
  simp [Matrix.diagonal_apply]
  grind

lemma mem_of_P [z.G.Small a.I] {V : (t.Y s m).Sub} {x : (t.Y s m).El ⊤}
    (h : ∀ i, t.P a s m i x ∈ₕ V) : x ∈ₕ V := by
  let U := ⋀ₕ i, (t.P a s m i).preimage V
  let c (k : ℕˢ) : Swatch z.L :=
    ★[b := a.bucket, idx := t.index](fun j => decide (b (idx j) < k))
  let D k := U ⊓ (t.proj s m (c k)).preimage V
  have first : D 0 = U := by
    have e : t.proj s m (c 0) = 0 := by
      rw [show c 0 = iconst z.L (std false) by unfold c; standardize; simp]
      exact (t.covers hs hm).mask_false
    unfold D; rw [e]; ext; simp
  have last : D a.n = U ⊓ V := by
    have e : t.proj s m (c a.n) = 1 := by
      rw [show c a.n = iconst z.L (std true) by
        unfold c; have b := a.bound; standardize with b; simp [b]]
      exact (t.covers hs hm).mask_true
    unfold D; rw [e]; ext; simp
  have mono : (D 0).dim ≤ (D a.n).dim := by
    refine Legal.ascend (f := fun k => (D k).dim) (by unfold D c; legal)
      (by simpa only [Stencil.I,hcard_hFin] using z.G.small_mod a.I) ?_
    intro k hk
    obtain ⟨i,rfl⟩ : ∃ i : a.I, hval i = k := by
      standardize with hk; exact ⟨⟨k,hk⟩,rfl⟩
    have e : t.proj s m (c (hval i+1)) = t.proj s m (c (hval i)) + t.P a s m i := by
      unfold P proj; rw [← t.lane_add hs hm]
      congr 1
      unfold c; standardize; ext; simp [Matrix.diagonal_apply]; split_ifs <;> omega
    refine Obj.Sub.dim_mono ?_
    rw [Obj.Sub.le_iff]
    intro y
    simp only [D, Obj.Sub.mem_inf, Hom.mem_preimage, e, Hom.add_apply]
    exact fun ⟨g,w⟩ => ⟨g, V.add_mem w (Hom.mem_preimage.mp (Obj.Sub.meet_le _ i g))⟩
  rw [first,last] at mono
  have k := Obj.Sub.eq_of_le_of_dim_ge inf_le_left mono
  have u : U ≤ V := by rw [← k]; exact inf_le_right
  apply u; rw [Obj.Sub.mem_meet]; exact fun i => Hom.mem_preimage.mpr (h i)

lemma map_mem_of_P [z.G.Small a.I] {X : z.H.Obj}
    {f : t.Y s m ⟶ₕ X} {V : X.Sub} {x : (t.Y s m).El ⊤}
    (h : ∀ i, f (t.P a s m i x) ∈ₕ V) : f x ∈ₕ V :=
  Hom.mem_preimage.mp (t.mem_of_P a hs hm (fun i => Hom.mem_preimage.mpr (h i)))
