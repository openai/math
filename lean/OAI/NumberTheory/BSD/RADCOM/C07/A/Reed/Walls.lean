module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Width
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Separation
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic

/-!
# Two-axis wall system on the plane

Base setting and alternate-wall separation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Reed
open Sheet

variable {C : Sheet} {J : Type} (R : WallRep C J)

/-- Wall image. -/
def shade (A : HMat ℕ) (v : QRow ℕ) (j : J) (t : ℝ) : C.Cut :=
  R.im ⟨v,j,t⟩ A

/-- A rectangular condition. -/
def cell (A : HMat ℕ) (j : J) (b d : ℝ) : C.Cut :=
  shade R A x j b ⊔ shade R A y j d

structure Canopy : Prop where
  laws : R.Laws dom
  /-- Alternate-wall cover when width remains positive definite. -/
  cover {A v} {j k : J} {t u : ℝ}
    (h : PD ((A - t • v.sq) - u • v.sq))
    (hv : Ray v) (ht : Thin t) (hu : Thin u) (ne : j ≠ k) :
    (R.X A).full ≤ shade R A v j t ⊔ shade R A v k u

variable {R} {A B : HMat ℕ} {v : QRow ℕ} {t u : ℝ}

namespace Canopy
variable (h : Canopy R)
include h

theorem roof (ha : PD A) (hv : Ray v) (ht : Thin t) (j : J) :
    shade R A v j t ≤ (R.X A).full :=
  h.laws.im_le closedDom ha.toWidth (ht.step hv j)

theorem roofCell (ha : PD A) (j : J) (ht : Thin t) (hu : Thin u) :
    cell R A j t u ≤ (R.X A).full :=
  sup_le (h.roof ha rayX ht j) (h.roof ha rayY hu j)

end Canopy

variable (R)
structure Rise (A B : HMat ℕ) (v : QRow ℕ) (j : J) (t : ℝ) (f : C.Arr) : Prop where
  on : f :ₒ R.X A ⟶ R.X B
  im : f.im = shade R B v j t
  map {w} (hw : Ray w) (k : J) {u} (hu : Thin u) :
    f.map (shade R A w k u) ≤ shade R B w k u

variable {R}

theorem Rise.cell {i} {f} (h : Rise R A B v i t f) {b d}
    (j : J) (hb : Thin b) (hd : Thin d) :
    f.map (cell R A j b d) ≤ cell R B j b d := by
  rw [Reed.cell, Reed.cell, Arr.map_sup]
  exact sup_le_sup (h.map rayX j hb) (h.map rayY j hd)

namespace Canopy

variable (h : Canopy R)
include h

lemma rise (ha : PD A) (hv : Ray v) (j : J) (ht : Thin t)
    (e : B - t • v.sq = A) :
    ∃ f, Rise R A B v j t f := by
  let p : Wall J := ⟨v,j,t⟩
  have hp : dom.Step p := ht.step hv j
  have eq : B = A + p.wt := by rw [← e, Wall.wt_mk, sub_add_cancel]
  rw [eq]
  exact ⟨_, h.laws.on ha.toWidth hp, (R.im_at p A).symm,
    fun hw k _ hu => h.laws.map_im_le closedDom ha.toWidth (hu.step hw k) hp⟩

/-- A collection of parallel walls at distinct sites; alternate wall fills with
their intersection. -/
private lemma parallel (hv : Ray v) (j : J) (ht : Thin t)
    (s : Finset J) (fresh : j ∉ s) (u : J → ℝ) (hu : ∀ i ∈ s, Thin (u i))
    (ha : PD A)
    (room : PD (A - ((∑ i ∈ s, u i) + t) • v.sq)) :
    ∃ z, z ≤ (R.X A).full ∧ (∀ i ∈ s, z ≤ shade R A v i (u i)) ∧
      (R.X A).full ≤ shade R A v j t ⊔ z := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨_,le_rfl,by simp,le_sup_right⟩
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, not_or] at fresh
    have ui := hu i (Finset.mem_insert_self ..)
    have us k hk := hu k (Finset.mem_insert_of_mem hk)
    let B := A - u i • v.sq
    rw [Finset.sum_insert hi, add_assoc, add_smul, ← sub_sub] at room
    have pd : PD (B - t • v.sq) := by
      rw [add_comm _ t, add_smul, ← sub_sub] at room
      have := (Thin.sum s us).add_pd hv room
      rwa [sub_add_cancel] at this
    have hb : PD B := by
      have := ht.add_pd hv pd
      rwa [sub_add_cancel] at this
    obtain ⟨z,zle,sh,fills⟩ := ih fresh.2 us hb room
    obtain ⟨f,m⟩ := h.rise hb hv i ui (B := A) rfl
    have inWall := (f.map_le_im z).trans m.im.le
    refine ⟨f.map z, inWall.trans (h.roof ha hv ui i), ?_,
      push_fill m.on fills (m.map hv j ht) le_rfl ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact inWall
      · exact (f.map_mono (sh k hk)).trans (m.map hv k (us k hk))
    · rw [m.im, sup_comm]
      exact h.cover pd hv ui ht (Ne.symm fresh.1)

lemma sep (hv : Ray v)
    (s : Finset J) (u : J → ℝ) (hu : ∀ i ∈ s, Thin (u i))
    (ha : PD A)
    (room : PD (A - (∑ i ∈ s, u i) • v.sq)) :
    Sep (R.X A) (R.X A).full s (fun i => shade R A v i (u i)) := by
  classical
  intro i hi
  rw [← Finset.sum_erase_add _ _ hi] at room
  obtain ⟨z,hz,le,fills⟩ := h.parallel hv i (hu i hi) _
    (Finset.notMem_erase _ _) u (fun j hj => hu j (Finset.mem_of_mem_erase hj)) ha room
  exact ⟨z,hz,fun j hj ne => le j (Finset.mem_erase.mpr ⟨ne.symm,hj⟩), fills⟩

end Canopy

end OAI.NumberTheory.BSD.RADCOM.Cones.Reed
