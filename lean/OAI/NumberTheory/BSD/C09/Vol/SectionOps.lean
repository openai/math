module

public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.Section

/-! # Sections: order properties and transport

Facts independent of goodness of the kernel (pair/block rules will
be developed separately since those require K behaving well at zero).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09.Arena
open HeckeWeil.AR

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}

section

variable {ι κ : Type} [Finite ι] [Finite κ] (a : Arena T ι)

theorem le_diag_iff (i j) (p : Profile G) (X) :
    X ≤ a.diag i j p ↔ ∀ F H, p.Rect F H → X ≤ a.K i F ⊔ a.K j H := by
  simp only [diag, le_iInf_iff]

theorem diag_le (i j) {p F H : Profile G} (h : p.Rect F H) :
    a.diag i j p ≤ a.K i F ⊔ a.K j H :=
  (a.le_diag_iff ..).mp le_rfl _ _ h

theorem diag_anti (i j) : Antitone (a.diag i j) := fun _ _ hp =>
  (a.le_diag_iff ..).mpr (fun _ _ h => a.diag_le _ _ (h.mono hp le_rfl le_rfl))

theorem diag_star (i j) (p : Profile G) :
    a.diag j i (star p) = a.diag i j p := by
  apply le_antisymm <;> rw [le_diag_iff] <;> intro F H h <;> rw [sup_comm]
  · exact a.diag_le _ _ h.star
  · exact a.diag_le _ _ (by simpa using h.star)

theorem diag_rev (P : PGraph G ι) (i j) :
    a.diag j i (P j i) = a.diag i j (P i j) := by rw [← P.rev, diag_star]

theorem le_sec_iff (P : PGraph G ι) (X) :
    X ≤ a.sec P ↔ ∀ i j, X ≤ a.diag i j (P i j) := by
  simp only [sec, le_iInf_iff]

theorem sec_le (P : PGraph G ι) (i j) :
    a.sec P ≤ a.diag i j (P i j) :=
  (a.le_sec_iff ..).mp le_rfl i j

theorem sec_anti {P Q : PGraph G ι} (h : ∀ i j, P i j ≤ Q i j) : a.sec Q ≤ a.sec P :=
  (a.le_sec_iff ..).mpr (fun _ _ => (a.sec_le ..).trans (a.diag_anti _ _ (h _ _)))

theorem le_slots_iff (p : ι → Profile G) (X) :
    X ≤ a.slots p ↔ ∀ i, X ≤ a.K i (p i) := by
  simp only [slots, le_iInf_iff]

theorem slots_le (p : ι → Profile G) (i) :
    a.slots p ≤ a.K i (p i) := iInf_le _ i

theorem opp_le_sec (P p) : a.opp P p ≤ a.sec P := inf_le_left

theorem opp_le_slots (P p) : a.opp P p ≤ a.slots p := inf_le_right

/-! ### Pullback along vertex relabelling -/

theorem pull_K (e : κ ≃ ι) (i) (p) :
    (a.pull e).K i p = a.K (e i) p := rfl

theorem pull_diag (e : κ ≃ ι) (i j) (p) :
    (a.pull e).diag i j p = a.diag (e i) (e j) p := rfl

theorem pull_sec (e : κ ≃ ι) (P : PGraph G ι) :
    (a.pull e).sec (P.sub e) = a.sec P := by
  apply le_antisymm
  · rw [a.le_sec_iff]
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact (a.pull e).sec_le _ i j
  · rw [(a.pull e).le_sec_iff]
    intro i j
    exact a.sec_le P _ _

theorem pull_slots (e : κ ≃ ι) (p : ι → Profile G) :
    (a.pull e).slots (p ∘ e) = a.slots p :=
  e.surjective.iInf_comp (fun i => a.K i (p i))

theorem pull_opp (e : κ ≃ ι) (P p) :
    (a.pull e).opp (P.sub e) (p ∘ e) = a.opp P p := by
  rw [opp, pull_sec, pull_slots]
  rfl

/-! ### Transport -/

section map

variable {A' : AC} [A'.Tensor] {T' : Kernel A' G}

-- Use typeclass for both explicit CompleteLatticeHom and OrderIso
variable (b : Arena T' κ) {F : Type*} [FunLike F a.X.Cut b.X.Cut]
  [CompleteLatticeHomClass F a.X.Cut b.X.Cut]

theorem map_diag (f : F) (i j : ι) (u v : κ)
    (hi : ∀ p, f (a.K i p) = b.K u p) (hj : ∀ p, f (a.K j p) = b.K v p) (p) :
    f (a.diag i j p) = b.diag u v p := by
  simp only [diag, map_iInf, map_sup, hi, hj]

end map

section

variable {A' : AC} [A'.Tensor] {T' : Kernel A' G} (b : Arena T' ι)
  {F : Type*} [FunLike F a.X.Cut b.X.Cut] [CompleteLatticeHomClass F a.X.Cut b.X.Cut]

theorem map_sec (f : F) (hf : ∀ i p, f (a.K i p) = b.K i p) (P) :
    f (a.sec P) = b.sec P := by
  simp only [sec, diag, map_iInf, map_sup, hf]

theorem map_slots (f : F) (hf : ∀ i p, f (a.K i p) = b.K i p) (p) :
    f (a.slots p) = b.slots p := by
  simp only [slots, map_iInf, hf]

theorem map_opp (f : F) (hf : ∀ i p, f (a.K i p) = b.K i p) (P p) :
    f (a.opp P p) = b.opp P p := by
  rw [opp, map_inf, a.map_sec b _ hf, a.map_slots b _ hf, opp]

end

variable {a} {b : Arena T ι}

@[simp] theorem Iso.map_K (g : a.Iso b) (i p) :
    g.e.fiber.cut (a.K i p) = b.K i p :=
  g.map_cyl i (fun x => T.K x p)

@[simp] theorem Iso.map_diag (g : a.Iso b) (i j p) :
    g.e.fiber.cut (a.diag i j p) = b.diag i j p :=
  a.map_diag b _ _ _ _ _ (g.map_K _) (g.map_K _) _

@[simp] theorem Iso.map_sec (g : a.Iso b) (P) :
    g.e.fiber.cut (a.sec P) = b.sec P :=
  a.map_sec b _ g.map_K _

@[simp] theorem Iso.map_slots (g : a.Iso b) (p) :
    g.e.fiber.cut (a.slots p) = b.slots p :=
  a.map_slots b _ g.map_K _

@[simp] theorem Iso.map_opp (g : a.Iso b) (P p) :
    g.e.fiber.cut (a.opp P p) = b.opp P p :=
  a.map_opp b _ g.map_K _ _

end

/-! ### Volumes -/

variable [ArenaAPI] {ι κ : Type} [Fintype ι] [Fintype κ] (a : Arena T ι)

theorem len_sec_of_width (P : PGraph G ι) (k : ι → ℝ)
    (hw : a.w = P.width k) :
    len (a.sec P) = T.volume P k := by
  obtain ⟨g⟩ := a.exists_iso (std T (P.width k)) hw
  rw [Kernel.volume, ← g.map_sec, ShaFiniteness.Stage.Obj.Iso.len_cut]

theorem len_sec (P : PGraph G ι) :
    len (a.sec P) = T.volume P (P.eff a.w) :=
  a.len_sec_of_width P _ (by simp)

theorem _root_.OAI.NumberTheory.BSD.Kernel.volume_reindex
    (T : Kernel A G) (P : PGraph G ι) (k : ι → ℝ) (e : κ ≃ ι) :
    T.volume (P.sub e) (k ∘ e) = T.volume P k := by
  rw [← ((std T (P.width k)).pull e).len_sec_of_width _ _ (by simp), pull_sec]
  rfl

theorem _root_.OAI.NumberTheory.BSD.Kernel.volume_anti
    (T : Kernel A G) {P Q : PGraph G ι} (h : ∀ i j, P i j ≤ Q i j)
    {k k' : ι → ℝ} (hw : P.width k = Q.width k') :
    T.volume Q k' ≤ T.volume P k := by
  rw [← (std T (P.width k)).len_sec_of_width _ _ hw]
  exact len_mono ((std T (P.width k)).sec_anti h)

end OAI.NumberTheory.BSD.C09.Arena
