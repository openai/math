module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Shingle
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# External shingles

A sum of rectangles with oppositely ordered sides is a shingle.
Its length is a sum over grid grades. Comap by mono in first
factor, and specialization, are exact on such sums.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh}

structure Roof (G : Finset ℝ) (A B : W.C.Ob) (S : W.G.Back.Cut)
    (X Y : ℝ → W.G.Back.Cut) (F : W.G.Back.Cut) : Prop where
  s : W.BHost A S
  y (t) : W.BHost B (Y t)
  ladder : Ladder S X
  grid : OnGrid G X
  mono : Monotone Y
  eq : F = G.sup (fun t => X t * Y t)

namespace Roof
variable {G : Finset ℝ} {A B : W.C.Ob} {S : W.G.Back.Cut}
  {X Y : ℝ → W.G.Back.Cut} {F : W.G.Back.Cut}
  (r : Roof G A B S X Y F)

include r

theorem x (t) : W.BHost A (X t) := ⟨r.s.bundle, (r.ladder.le t).trans r.s.le⟩
theorem xa (t) : W.BHost A (after X t) := ⟨r.s.bundle, (r.ladder.after_le t).trans (r.x t).le⟩

theorem top : F ≤ S * (W.H B).full := by
  rw [r.eq]
  exact Finset.sup_le fun t _ => mul_le_mul' (r.ladder.le t) (r.y t).le

theorem shingle : Shingle G (S * (W.H B).full) (fun t => X t * (W.H B).full)
    (fun t => (W.H A).full * Y t) F := by
  rw [r.eq]
  simp_rw [← Cut.exchange (r.x _).le (r.y _).le]
  exact Shingle.build (r.ladder.map (· * _) (fun _ _ e _ => mul_le_mul' e le_rfl) rfl (by simp))
    (r.grid.map (· * _)) (fun _ _ h => mul_le_mul' le_rfl (r.mono h))

theorem lower (t) : X t * Y t ≤ F :=
  (Cut.exchange (r.x t).le (r.y t).le).symm.trans_le (r.shingle.lower t)

theorem upper (t) : F ≤ (W.H A).cross (W.H B) (after X t) (Y t) := by
  convert r.shingle.upper t using 1
  rw [Ob.cross, r.ladder.step.after_map (· * _)]

theorem length :
    len F = ∑ t ∈ G, (len (X t) - len (after X t)) * len (Y t) := by
  change (Length.charge _) F = _
  rw [r.shingle.charge]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sub_mul, Cut.exchange (r.x t).le (r.y t).le,
    r.ladder.step.after_map (· * _), Cut.exchange (r.xa t).le (r.y t).le,
    ← Cut.len_mul (r.x t).le (r.y t).le, ← Cut.len_mul (r.xa t).le (r.y t).le]
  rfl

theorem comap {f : W.G.Back.Arr} (ft : f.tgt = W.H A) (fm : f.Mono) :
    (f * (W.H B).id).comap F = G.sup (fun t => f.comap (X t) * Y t) := by
  let k Z := f.comap Z * (W.H B).full
  have meet (t) : k (X t) ⊓ f.src.full * Y t = f.comap (X t) * Y t :=
    Cut.exchange (f.comap_le_full _) (r.y t).le
  simp_rw [← meet]
  apply Shingle.eq (S := k S)
  refine ⟨r.ladder.map k (fun _ _ h _ => mul_le_mul' (f.comap_mono h) le_rfl)
    rfl (by simp [k, fm.ker]), r.grid.map k, ?_, ?_, ?_⟩
  · exact le_trans (Arr.comap_mono _ r.top)
      (Arr.comap_mul_id (by rw [ft]; exact r.s.le) _).le
  · intro t
    have Yt := (r.y t).le
    rwₒ [meet, ← Arr.map_le_iff_le_comap, Arr.map_mul_id, Arr.map_comap]
    exact (mul_le_mul' inf_le_right le_rfl).trans (r.lower t)
  · intro t
    rw [r.ladder.step.after_map k]
    have u := r.upper t
    rw [← ft] at u
    exact le_trans (Arr.comap_mono _ u)
      (Arr.comap_mul_id_cross (by rw [ft]; exact (r.xa t).le) (r.y t).le).le

variable [BackAPI] [W.Strict] [BackLocal]

theorem bar {v : W.Place} (e : v.Extended) {d} (hd : 0 ≤ d) :
    v.bar d (A * B) F = G.sup (fun t => v.bar d (A * B) (X t * Y t)) := by
  let k Z := v.bar d A Z ⊛ (v.bred d B).full
  have meet (t) : k (X t) ⊓ (v.bred d A).full ⊛ v.bar d B (Y t) =
      v.bar d (A * B) (X t * Y t) := by
    rw [e.bar_mul hd (r.x t) (r.y t)]
    exact Cut.exchange_rmul (v.bar_le ..) (v.bar_le ..)
  simp_rw [← meet]
  apply Shingle.eq (S := k S)
  have b := (r.y 0).bundle
  have a := r.s.bundle
  have s : W.BHost (A * B) (S * (W.H B).full) :=
    ⟨a.mul b, by rw [W.H_mul, Ob.full_mul]; exact mul_le_mul' r.s.le le_rfl⟩
  refine ⟨r.ladder.map k (fun _ _ h g =>
    Cut.rmul_mono (e.bar_mono hd ⟨a, g.trans r.s.le⟩ h) le_rfl)
    rfl (by simp [k, v.bar_bot hd a]), r.grid.map k, ?_, ?_, ?_⟩
  · apply (e.bar_mono hd s r.top).trans
    rw [e.bar_mul hd r.s ⟨b,le_rfl⟩, v.bar_full hd b]
  · intro t
    rw [meet]
    exact e.bar_mono hd ⟨s.bundle, r.top.trans s.le⟩ (r.lower t)
  · intro t
    rw [r.ladder.step.after_map k]
    exact le_trans (e.bar_mono hd ⟨a.mul b, by
      rw [W.H_mul, Ob.full_mul]
      exact sup_le (mul_le_mul' (r.xa t).le le_rfl) (mul_le_mul' le_rfl (r.y t).le)⟩ (r.upper t))
      (e.bar_cross hd (r.xa t) (r.y t)).le

end Roof
end OAI.NumberTheory.BSD.RADCOM.C14.Ridge
