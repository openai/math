module

public import OAI.NumberTheory.Langlands.Bose.Mask

/-! # Lens profile calculus -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Lens

variable {E : Type}

def nil : Lens E := ⟨[]⟩
def cons (m : Mask E) (l : Lens E) : Lens E := ⟨m :: l.masks⟩
def append (l k : Lens E) : Lens E := ⟨l.masks ++ k.masks⟩

@[elab_as_elim] theorem inductionOn {P : Lens E → Prop} (l : Lens E)
    (nil : P nil) (cons : ∀ m l, P l → P (cons m l)) : P l := by
  rcases l with ⟨L⟩
  induction L with
  | nil => exact nil
  | cons m L ih => exact cons m ⟨L⟩ ih

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r t : ℝ} {l k : Lens E} {g f h : E → ℝ}

@[simp] theorem profile_nil (g : E → ℝ) : nil.profile g = g := rfl
@[simp] theorem profile_cons (m : Mask E) (l : Lens E) (g : E → ℝ) (z : E) :
    (l.cons m).profile g z = max (m.profile z) (l.profile g z) := rfl
@[simp] theorem profile_append (l k : Lens E) (g : E → ℝ) :
    (l.append k).profile g = l.profile (k.profile g) := by
  funext z
  simp only [append, profile, List.foldr_append]

theorem le_profile (l : Lens E) (g : E → ℝ) : g ≤ l.profile g := by
  induction l using inductionOn with
  | nil => exact le_rfl
  | cons m l ih => exact fun z => le_max_of_le_right (ih z)

theorem profile_eq_of_le (l : Lens E) (gh : g ≤ h) (z : E) :
    l.profile h z = max (l.profile g z) (h z) := by
  induction l using inductionOn with
  | nil => exact (max_eq_right (gh z)).symm
  | cons m l ih => rw [profile_cons, profile_cons, ih, max_assoc]

@[simp] theorem valid_nil (r : ℝ) : Valid (nil (E := E)) r := by
  simp [nil, Valid]
@[simp] theorem valid_cons {m : Mask E} :
    Valid (cons m l) r ↔ (m.Valid ∧ m.profile 0 < r) ∧ l.Valid r := by
  simp [cons, Valid]
@[simp] theorem valid_append :
    (l.append k).Valid r ↔ l.Valid r ∧ k.Valid r := by
  simp only [append, Valid, List.mem_append, or_imp]
  exact forall_and

theorem Valid.mono (hl : l.Valid r) (hrt : r ≤ t) : l.Valid t :=
  fun _ hm => ⟨(hl _ hm).1, (hl _ hm).2.trans_le hrt⟩

theorem Valid.zero (hl : l.Valid (g 0)) : l.profile g 0 = g 0 := by
  induction l using inductionOn with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨⟨_,h⟩,h'⟩ := valid_cons.mp hl
    rw [profile_cons, ih h', max_eq_right h.le]

theorem Upgrade.zero (hl : l.Upgrade g f) : f 0 = g 0 :=
  hl.2 ▸ hl.1.zero

theorem Upgrade.le (hl : l.Upgrade g f) : g ≤ f :=
  hl.2 ▸ l.le_profile g


theorem Upgrade.mono (hl : l.Upgrade g f) (gh : g ≤ h) :
    l.Upgrade h (fun z => max (f z) (h z)) :=
  ⟨hl.1.mono (gh 0), funext fun z => by rw [l.profile_eq_of_le gh, hl.2]⟩

theorem Upgrade.trans (hk : k.Upgrade g f) (hl : l.Upgrade f h) :
    (l.append k).Upgrade g h := by
  exact ⟨valid_append.mpr ⟨hk.zero ▸ hl.1, hk.1⟩, by rw [profile_append, hk.2, hl.2]⟩

theorem upgrade_get (h : ∃ l : Lens E, l.Upgrade g f) : (get g f).Upgrade g f := by
  rw [get, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.Bose.Lens
