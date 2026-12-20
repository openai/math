module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Woven
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Sector
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Sectorwise paired grids

A pairing is a finite set of labels for a horizontal packet system,
together with choice of matched label on the vertical axis, per sector.
Write the paired grid using a **reed** as in Woven. Identity matching
recovers plain grid. For a crossing to a new vertical window, plain
grid maps into paired grid by matching of vertical packets per sector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR
attribute [local instance] Coh.blFrac

structure Pairing (Λ : Type*) (p : Nat.Primes) where
  labels : Finset Λ
  sectors : Finset (Zone p)
  g : Λ → Zone p → Λ

variable {W : Coh} [W.Zonal]
  {Λ : Type*} {p : Nat.Primes} {h : ℝ} {A : W.C.Back.Ob}

omit [W.Zonal] in
theorem Live.local_front [W.Strict] {v : W.Place} (a : Live v h A) : v.Local A.front := by
  obtain ⟨_,_,rfl⟩ := a.up
  rw [v.front_bred]
  exact v.local_red a.pos.le _

namespace Pairing

def plain (p : Nat.Primes) (s : Finset Λ) : Pairing Λ p :=
  ⟨s,{⊤},fun g _ => g⟩

def reed (P : Pairing Λ p) (X : Pane W Λ) : Reed W Λ (Λ × Zone p) where
  s := P.labels ×ˢ P.sectors
  g i := P.g i.1 i.2
  cut i := (W.bpjt i.2 X.obj).map (X.pkt i.1 0.002)

variable [BackAPI] {X V V' : Pane W Λ}
  (x : X.Sound (W.place p) h)

theorem on (P : Pairing Λ p) (X : Pane W Λ) : (P.reed X).On X.obj := by
  intro i _
  change (W.bpjt i.2 X.obj).map _ ≤ _
  exact le_trans (Arr.map_le_full _ _) (by simp)

include x

theorem grid_le (s : Finset Λ) :
    grid V X s ≤ ((plain p s).reed X).woven V δ := by
  refine Finset.sup_le fun g hg => le_trans ?_ (Finset.le_sup
    (b := (g,⊤)) (s := s ×ˢ {⊤}) (by simpa))
  change _ ≤ V.pkt g δ ⊛ (W.bpjt (⊤ : Zone p) X.obj).map _
  rw [W.bpjt_top x.live.local_front, Ob.map_id, inf_eq_left.mpr (x.le ..)]

variable [BackLocal]
  (a : V.Sound (W.place p) h) (b : V'.Sound (W.place p) h)
  {P : Pairing Λ p} (cov : P.sectors.sup id = ⊤)
  {f : W.C.Back.Arr} (hf : f :ₒ V.obj ⟶ V'.obj)
  (send : ∀ g ∈ P.labels, ∀ S ∈ P.sectors,
    f.map ((W.bpjt S V.obj).map (V.pkt g δ)) ≤ V'.pkt (P.g g S) δ)
include a cov hf send

theorem map_grid :
    (f * X.obj.id).map (grid V X P.labels) ≤ (P.reed X).woven V' δ := by
  rw [grid, Arr.map_finset_sup]
  refine Finset.sup_le fun g hg => ?_
  have l := a.live.local_front
  have r := x.live.local_front
  let cut (S : Zone p) := (W.bpjt S X.obj).map (X.pkt g 0.002)
  have sc (S) : (W.bpjt S X.obj).map (cut S) = cut S := by
    simp [cut, W.bpjt_map r]
  rw [← W.bpjt_cover (a.live.mul x.live).local_front cov
    (Cut.rmul_le_full (a.le ..) (x.le ..)), Arr.map_finset_sup]
  refine Finset.sup_le fun S hS => le_trans ?_ (Finset.le_sup
    (b := (g,S)) (s := P.labels ×ˢ P.sectors) (by simp [hg,hS]))
  rw [W.bpjt_rmul_right r S (a.le ..) (x.le ..)]
  change (f * X.obj.id).map (V.pkt g δ ⊛ cut S) ≤ V'.pkt (P.g g S) δ ⊛ cut S
  have c : cut S ≤ X.obj.full := (W.bpjt_map_le r S _).trans (x.le ..)
  nth_rw 1 [← sc S]
  rw [← W.bpjt_rmul l r S (a.le ..) c]
  apply le_trans (Arr.map_rmul_le (by
    rw [hf.src]
    exact (W.bpjt_map_le l S _).trans (a.le ..)) (by rwa [Ob.src_id]))
  exact Cut.rmul_mono (send g hg S hS) (by rw [Ob.map_id]; exact inf_le_left)

include b

/-- Transport big intersection by crossing. -/
theorem transport (m : f.Mono) {k k' U}
    (hu : U ≤ X.obj.full)
    (hk : k ≤ V.obj.full) (cross : f.map k ≤ k')
    (size : W.bmass (whole V X) = 0.9 * W.bmass (whole V' X))
    (hit : 0.0009 * len U ≤ len (k ⊛ U ⊓ grid V X P.labels)) :
    0.00081 * len U ≤ len (k' ⊛ U ⊓ (P.reed X).woven V' δ) := by
  let z := k ⊛ U ⊓ grid V X P.labels
  let z' := (f * X.obj.id).map z
  have hz : z ≤ whole V X := inf_le_left.trans (Cut.rmul_le_full hk hu)
  have hz' : z' ≤ whole V' X := by
    apply le_trans (Arr.map_le_full _ _)
    rw [Arr.tgt_mul, hf.tgt, Ob.tgt_id]
  have mass : W.bmass z' = W.bmass z :=
    W.bmass.map_mono_arr (m.rmul (Ob.mono_id _)) (by
      rw [Arr.src_mul, hf.src, Ob.src_id]
      exact hz)
  have frac : len z' = 0.9 * len z := by
    rw [(a.live.mul x.live).len_eq hz, (b.live.mul x.live).len_eq hz', mass, size]
    ring
  apply le_trans (b := len z')
  · rw [frac]
    linarith only [show 0.0009 * len U ≤ len z from hit]
  refine len_mono (le_inf ?_ ((Arr.map_mono _ inf_le_right).trans
    (map_grid x a cov hf send)))
  apply le_trans (Arr.map_mono _ inf_le_left)
  apply le_trans (Arr.map_rmul_le (by rwa [hf.src]) (by rwa [Ob.src_id]))
  rw [Ob.map_id]
  exact Cut.rmul_mono cross inf_le_left

end Pairing

end OAI.NumberTheory.BSD.RADCOM.Compare
