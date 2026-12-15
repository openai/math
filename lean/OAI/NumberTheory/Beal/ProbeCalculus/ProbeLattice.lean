module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

def Probe.patch (P : Probe L I X) (Q : Probe L J X) : Probe L J X :=
  P.tr Q (fun _ => .id _)

variable [Costs] {P Q : Probe L I X}

namespace World

theorem has_ask_id {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.ask Q (fun _ => .id _)) x ↔ W.Has P x ∧ W.Has Q x :=
  has_ask h

theorem has_patch {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.patch Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  has_tr h

end World

namespace Probe
open World

instance : Lattice (Probe L I X) where
  sup P Q := P.ask Q (fun _ => .id _)
  inf P Q := P.patch Q
  le_sup_left _ _ _ _ h := ((has_ask_id le_rfl).mp h).1
  le_sup_right _ _ _ _ h := ((has_ask_id le_rfl).mp h).2
  sup_le _ _ _ h k _ _ hx := (has_ask_id le_rfl).mpr ⟨hx.mono h,hx.mono k⟩
  inf_le_left _ _ _ x h := (has_patch le_rfl).mpr ⟨x,h,by simp⟩
  inf_le_right _ _ _ _ h := (has_patch le_rfl).mpr ⟨0,has_zero,by simpa using h⟩
  le_inf _ _ _ h k _ _ hx := by
    obtain ⟨y,hy,hz⟩ := (has_patch le_rfl).mp hx
    simpa using (hz.mono k).add (hy.mono h)

end Probe

namespace World

@[simp] theorem has_sup : W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x :=
  has_ask_id le_rfl

theorem has_inf :
    W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  has_patch le_rfl

theorem has_sup' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.sup' hd P) x ↔ ∀ j ∈ d, W.Has (P j) x := by
  induction hd using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons j d hj hd ih => rw [Finset.sup'_cons hd, has_sup, ih]; simp

theorem has_inf' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.inf' hd P) x ↔
      ∃ y : κ → W.Val X, (∀ j ∈ d, W.Has (P j) (y j)) ∧ ∑ j ∈ d, y j = x := by
  constructor
  · induction hd using Finset.Nonempty.cons_induction generalizing x with
    | singleton =>
        rw [Finset.inf'_singleton]
        exact fun h => ⟨fun _ => x, by simpa, by simp⟩
    | cons j d hj hd ih =>
        rw [Finset.inf'_cons hd, has_inf]
        rintro ⟨y,hy,hz⟩
        obtain ⟨z,hz,hs⟩ := ih hz
        have he (k) (hk : k ∈ d) : Function.update z j y k = z k :=
          Function.update_of_ne (by rintro rfl; contradiction) _ _
        refine ⟨Function.update z j y, ?_, ?_⟩
        · intro k hk
          rcases Finset.mem_cons.mp hk with rfl|hk'
          · simpa
          · rw [he k hk']
            exact hz k hk'
        · rw [Finset.sum_cons, Function.update_self, Finset.sum_congr rfl he, hs,
            add_sub_cancel]
  · rintro ⟨y,hy,rfl⟩
    exact has_sum fun j hj => (hy j hj).mono (Finset.inf'_le _ hj)

end World

namespace Probe

open World

variable {R : Probe L I X}

theorem modular (Q : Probe L I X) (h : P ≤ R) :
    P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R := by
  refine le_antisymm (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)) ?_
  rw [le_iff]
  intro W x hx
  obtain ⟨hp,hqr⟩ := has_sup.mp hx
  obtain ⟨y,hy,hz⟩ := has_inf.mp hqr
  exact has_inf.mpr ⟨y, has_sup.mpr ⟨by simpa using hp.sub (hz.mono h), hy⟩, hz⟩

theorem ask_id (P Q : Probe L I X) : P.ask Q (fun _ => .id _) = P ⊔ Q := rfl

theorem tr_id (P Q : Probe L I X) : P.tr Q (fun _ => .id _) = P ⊓ Q := rfl

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
