import OAI.Geometry.Manifold.TorusGluing

/-!
Words of slot inputs carry turns compatible with reindexing and substitution.
-/

/-!
## Decorated words

List-level algebra of substitutions acted on by `TorusMatrix`.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open Manifold.TorusGluing

def rev (t : TorusMatrix) : Bool := decide (t.det = -1)

@[simp] lemma rev_one : rev 1 = false := by decide

lemma rev_mul (t u : TorusMatrix) : rev (t*u) = (rev t ^^ rev u) := by
  have s (a : TorusMatrix) : a.det = 1 ∨ a.det = -1 := by
    have : (a.det-1)*(a.det+1) = 0 := by
      have := show a.det * a.det = 1 from a.det_sq
      linear_combination this
    rcases mul_eq_zero.mp this with h|h <;> omega
  have d : (t*u).det = t.det * u.det := by simp [TorusMatrix.det]; ring
  unfold rev
  rw [d]
  rcases s t with h|h <;> rcases s u with k|k <;> rw [h,k] <;> decide

abbrev Word (I : Type) := List (I × TorusMatrix)

variable {I J K : Type}

def twist (t : TorusMatrix) (w : Word I) : Word I :=
  (if rev t then w.reverse else w).map fun p => (p.1, t*p.2)

@[simp] theorem twist_nil (t : TorusMatrix) : twist (I := I) t [] = [] := by
  simp [twist]

@[simp] theorem twist_one (w : Word I) : twist 1 w = w := by
  simp [twist]

@[simp] theorem twist_singleton (t : TorusMatrix) (p : I × TorusMatrix) :
    twist t [p] = [(p.1, t*p.2)] := by
  simp [twist]

theorem twist_append (t : TorusMatrix) (w z : Word I) :
    twist t (w ++ z) =
      if rev t then twist t z ++ twist t w else twist t w ++ twist t z := by
  cases e : rev t <;> simp [twist, e]

theorem twist_mul (t u : TorusMatrix) (w : Word I) :
    twist (t*u) w = twist t (twist u w) := by
  cases e : rev t <;> cases f : rev u <;>
    simp [twist, rev_mul, e, f, List.map_reverse, Function.comp_def, TorusMatrix.assoc]

theorem mem_twist (t : TorusMatrix) (w : Word I) (i : I) (u : TorusMatrix) :
    (i, u) ∈ twist t w ↔ ∃ v, (i, v) ∈ w ∧ t*v = u := by
  cases e : rev t <;> simp [twist, e]

/-- Substitute in decorated word. -/
def relabel (w : Word I) (f : I → Word J) : Word J :=
  w.flatMap fun p => twist p.2 (f p.1)

@[simp] theorem relabel_nil (f : I → Word J) : relabel [] f = [] := rfl

@[simp] theorem relabel_append (w z : Word I) (f : I → Word J) :
    relabel (w ++ z) f = relabel w f ++ relabel z f := by simp [relabel]

@[simp] theorem relabel_cons (p : I × TorusMatrix) (w : Word I) (f : I → Word J) :
    relabel (p :: w) f = twist p.2 (f p.1) ++ relabel w f := rfl

theorem mem_relabel (w : Word I) (f : I → Word J) (j : J) (u : TorusMatrix) :
    (j, u) ∈ relabel w f ↔ ∃ i t, (i, t) ∈ w ∧ ∃ v, (j, v) ∈ f i ∧ t*v = u := by
  simp [relabel, mem_twist]

theorem relabel_twist (w : Word I) (t : TorusMatrix) (f : I → Word J) :
    relabel (twist t w) f = twist t (relabel w f) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [relabel_cons]
    rw [show p :: w = [p] ++ w from rfl, twist_append, twist_append]
    cases e : rev t <;> simp [ih, twist_mul]

theorem relabel_assoc (w : Word I) (f : I → Word J) (g : J → Word K) :
    relabel (relabel w f) g = relabel w (fun i => relabel (f i) g) := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [relabel_cons,relabel_append,relabel_twist,ih,relabel_cons]

theorem relabel_congr {w : Word I} {f g : I → Word J}
    (h : ∀ i t, (i, t) ∈ w → f i = g i) :
    relabel w f = relabel w g := by
  apply List.flatMap_congr
  rintro ⟨i, t⟩ e
  dsimp only
  rw [h i t e]

theorem relabel_map (w : Word I) (f : I → J) :
    relabel w (fun i => [(f i, 1)]) = w.map (fun p => (f p.1, p.2)) := by
  induction w with
  | nil => rfl
  | cons p w ih => simp only [relabel_cons,twist_singleton,TorusMatrix.right_one,ih]; rfl

theorem relabel_id {w : Word I} {f : I → Word I}
    (h : ∀ i t, (i, t) ∈ w → f i = [(i, 1)]) : relabel w f = w := by
  rw [relabel_congr (g := fun i => [(i, 1)]) h, relabel_map w (fun i => i)]
  simp

abbrev LinearWord (w : Word I) : Prop := (w.map Prod.fst).Nodup

lemma linear_twist (t : TorusMatrix) (w : Word I) :
    LinearWord (twist t w) ↔ LinearWord w := by
  cases e : rev t <;>
    simp [LinearWord, twist, e, List.map_reverse, Function.comp_def]

lemma linear_append (w z : Word I) (hw : LinearWord w) (hz : LinearWord z)
    (d : ∀ i t u, (i, t) ∈ w → (i, u) ∉ z) : LinearWord (w ++ z) := by
  rw [LinearWord, List.map_append, List.nodup_append]
  refine ⟨hw, hz, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨⟨i, t⟩, hi, rfl⟩ _ ⟨⟨_, u⟩, hj, rfl⟩ rfl
  exact d i t u hi hj

lemma linear_relabel (w : Word I) (f : I → Word J) (hw : LinearWord w)
    (hf : ∀ i, LinearWord (f i))
    (sep : ∀ i i' j t u, (j, t) ∈ f i → (j, u) ∈ f i' → i = i') :
    LinearWord (relabel w f) := by
  induction w with
  | nil => simp [LinearWord]
  | cons p w ih =>
    obtain ⟨i, t⟩ := p
    obtain ⟨d, d'⟩ := List.nodup_cons.mp (show (i :: w.map Prod.fst).Nodup from hw)

    rw [relabel_cons]
    apply linear_append _ _ ((linear_twist _ _).mpr (hf i)) (ih d')
    intro j u v h k
    obtain ⟨_, h, _⟩ := (mem_twist ..).mp h
    obtain ⟨_, _, h', _, k, _⟩ := (mem_relabel ..).mp k
    obtain rfl := sep _ _ _ _ _ h k
    exact d (List.mem_map.mpr ⟨_, h', rfl⟩)

end SlotAction

end

end OAI.Geometry.ExoticSphere
