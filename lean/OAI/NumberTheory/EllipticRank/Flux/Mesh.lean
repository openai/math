module
public import OAI.NumberTheory.EllipticRank.Flux.Band
public import OAI.NumberTheory.EllipticRank.Flux.Quiver

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Mesh

abbrev Coarse := HFin (EjN 6 + 1)
abbrev Fine := HFin (EjN 9 + 1)
abbrev Link := HFin (EjN 9)

instance : z.G.Small Link := Scale.small_hFin (by xrtrop)
instance : z.G.Small Coarse := Scale.small_hFin (by rw [hnatCast_add,hnatCast_one]; xrtrop)

instance : Nonempty Link := by
  have h : 0 < EjN 9 := by exact_mod_cast (show (0 : ℝˢ) < EjN 9 by trop)
  standardize with h; exact ⟨⟨0,h⟩⟩

theorem tiny : hcard (Coarse ×ᵢ Fine) ≤ tinyHorizon := by
  have h : (hcard (Coarse ×ᵢ Fine) : ℝˢ) = ((EjN 6 : ℝˢ)+1)*((EjN 9 : ℝˢ)+1) := by
    standardize; simp
  apply tiny_of_cloud
  trop

@[internal] def roll (m j : ℕˢ) : HFin (m+1) := ★((⟨min j m,by omega⟩ : Fin (m+1)))

theorem hval_roll {m j} (h : j ≤ m) : hval (roll m j) = j := by standardize with h; simp [h]

variable (z)

/-- Clipped at the upper boundary, for total legality. -/
def atSix (j : ℕˢ) :=
  z.G.res' (min (j : ℝˢ) (EjN 6 : ℝˢ)) (by xrtrop)

def atNine (k : ℕˢ) :=
  z.G.res' (min (k : ℝˢ) (EjN 9 : ℝˢ)) (by xrtrop)

/-- Tilt mesh (coarse index, fine index). -/
def tick (j k : ℕˢ) := (atSix z j + atNine z k / (2*tier z 9)) / (10*tier z 6)

@[legal] theorem legal_tick : Legal (tick z) := by unfold tick atSix atNine; legal

theorem atSix_bounds j : 0 ≤ atSix z j ∧ atSix z j ≤ tier z 6 := by
  unfold atSix Scale.res'; xrtrop

theorem atNine_bounds k : 0 ≤ atNine z k ∧ atNine z k ≤ tier z 9 := by
  unfold atNine Scale.res'; xrtrop

theorem atSix_step {j} (h : j < EjN 6) : atSix z (j+1) = atSix z j + 1 := by
  have g : (j:ℝˢ)+1 ≤ EjN 6 := by exact_mod_cast (show j+1 ≤ EjN 6 by standardize with h; exact h)
  unfold atSix Scale.res'
  rw [hnatCast_add,hnatCast_one]
  xrtrop

theorem atNine_step {k} (h : k < EjN 9) : atNine z (k+1) = atNine z k + 1 := by
  have g : (k:ℝˢ)+1 ≤ EjN 9 := by exact_mod_cast (show k+1 ≤ EjN 9 by standardize with h; exact h)
  unfold atNine Scale.res'
  rw [hnatCast_add,hnatCast_one]
  xrtrop

theorem tick_zero : tick z 0 0 = 0 := by
  unfold tick atSix atNine Scale.res'
  rw [hnatCast_zero]; xrtrop

theorem tick_bounds j k : 0 ≤ tick z j k ∧ tick z j k ≤ 1/5 := by
  unfold tick; xrtrop [atSix_bounds z j,atNine_bounds z k]

theorem late k : 1/10 ≤ tick z (EjN 6) k := by
  unfold tick
  rw [show atSix z (EjN 6) = tier z 6 by unfold atSix Scale.res'; rw [min_self]; rfl]
  xrtrop [atNine_bounds z k]

theorem inner j {k} (h : k < EjN 9) :
    tick z j k < tick z j (k+1) ∧ ¬feeScale.Tiny (tick z j (k+1)-tick z j k).val := by
  rw [← sub_pos]
  have e : tick z j (k+1)-tick z j k = 1/(2*tier z 9)/(10*tier z 6) := by
    rw [tick,tick,atNine_step z h]; ring
  rw [e]
  xrtrop

theorem outer {j} (h : j < EjN 6) (k l) :
    1/(20*tier z 6) ≤ tick z (j+1) l - tick z j k ∧
      tick z (j+1) l - tick z j k ≤ 1/tier z 6 := by
  unfold tick
  rw [atSix_step z h,← sub_div]
  xrtrop [atNine_bounds z k,atNine_bounds z l]

variable {z}

/-- Fine schedule of peaks from Quiver. -/
theorem schedule :
    ∃ y : ℕˢ → ℕˢ → p.V.Sector, Legal y ∧ ∀ j ≤ EjN 6, ∀ k ≤ EjN 9,
      d.Peak (tick z j k) p.base (y j k) := by
  obtain ⟨u,lu,e⟩ := d.quiver (by standardize; infer_instance) tiny
    (fun a => tick z (hval (ifst a)) (hval (isnd a))) (by legal)
    (fun _ => ⟨(tick_bounds ..).1, (tick_bounds ..).2.trans (by norm_num)⟩)
  refine ⟨fun j k => u (ipair (roll _ j) (roll _ k)),by legal,fun j hj k hk => ?_⟩
  simpa [hval_roll hj,hval_roll hk] using e (ipair (roll _ j) (roll _ k))

/-- A drop no greater than any drop along the fine chain can't be
  significantly positive (activation scale). -/
theorem quiet {x : ℕˢ → p.V.Sector} (lx : Legal x) (k : ℕˢ)
    (h : ∀ i : Link, (x k).mass - (x (k+1)).mass ≤
      (x (hval i)).mass - (x (hval i + 1)).mass) :
    (x k).mass.val ≤ₐ[activateScale.v] (x (k+1)).mass.val := by
  have b := Scale.sum_mono
    (f := fun i : Link => (x (hval i + 1)).mass - (x (hval i)).mass)
    (g := fun _ => (x (k+1)).mass - (x k).mass)
    (by legal) (by legal) (fun i => by linarith only [h i])
  rw [Legal.sum_step (f := fun j => (x j).mass) (by legal) (EjN 9),
    Scale.sum_const,Link,hcard_hFin] at b
  xrtrop

/-- In each noninitial coarse block, anchor a peak via a minimal mass drop
  step on fine schedule. -/
theorem itinerary :
    ∃ (k : ℕˢ → ℕˢ) (x : ℕˢ → p.V.Sector), Legal k ∧ Legal x ∧ k 0 = 0 ∧ x 0 = ⊤ ∧
      ∀ j ≤ EjN 6, d.Anchored (tick z j (k j)) (x j) := by
  classical
  obtain ⟨y,ly,e⟩ := schedule d
  have := Scale.Small.testable z.G Coarse
  have := Scale.Small.testable z.G Link
  obtain ⟨m,lm,opt⟩ := Legal.choose_min
    (f := fun (i : Coarse) (l : Link) =>
      (y (hval i) (hval l)).mass - (y (hval i) (hval l+1)).mass) (by legal) (by legal)
  let k j := hval (m (roll _ j))
  have lk : Legal k := by unfold k; legal
  refine ⟨fun j => if j = 0 then 0 else k j + 1,
    fun j => if j = 0 then ⊤ else y j (k j + 1),by legal,by legal,by simp,by simp,fun j hj => ?_⟩
  dsimp only
  split
  · subst j; rw [tick_zero]; exact d.anchor_zero
  · have hk : k j < EjN 9 := by
      unfold k
      generalize m _ = i
      standardize; exact i.isLt
    have g : k j + 1 ≤ EjN 9 := by generalize k j = c at *; standardize with hk; exact hk
    exact (e j hj _ g).anchor (e j hj _ hk.le)
      (inner z j hk).1 (inner z j hk).2
      (quiet (by legal) (k j) (by simpa only [hval_roll hj] using opt (roll _ j)))

end Mesh
open Mesh

/-- Band selection by robust markers and credit drop. -/
theorem band : Nonempty d.Band := by
  obtain ⟨k,x,lk,lx,i,g,a⟩ := itinerary d
  exact d.chain (fun j => tick z j (k j)) x a
    ⟨by rw [i,tick_zero],g⟩ (fun _ _ => tick_bounds ..)
    (fun _ h => outer z h ..) (late ..)
