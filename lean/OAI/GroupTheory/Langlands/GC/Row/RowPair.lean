module

public import OAI.GroupTheory.Langlands.GC.Row
public import OAI.GroupTheory.Langlands.GC.Pair

/-!
# Alexander–Whitney cup for rows
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC.Row

variable {X Y : Type} {i j k : ℕ}

def front : ∀ {i j k}, i+j=k → Row X (k+1) → Row X (i+1)
  | 0,_,_,_,t => (t.1,())
  | i+1,j,k+1,h,t => (t.1,front (i := i) (j := j) (k := k) (by omega) t.2)
  | _+1,_,0,h,_ => by omega

def back : ∀ {i j k}, i+j=k → Row X (k+1) → Row X (j+1)
  | 0,j,k,h,t => (show k = j by omega) ▸ t
  | i+1,j,k+1,h,t => back (i := i) (j := j) (k := k) (by omega) t.2
  | _+1,_,0,h,_ => by omega

theorem map_front (h : i+j=k) (u : X → Y) (t) :
    map u (front h t) = front h (map u t) := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    obtain rfl : k = i+j+1 := by omega
    exact Prod.ext rfl (ih (show i+j=i+j by rfl) t.2)

theorem map_back (h : i+j=k) (u : X → Y) (t) :
    map u (back h t) = back h (map u t) := by
  induction i generalizing k with
  | zero =>
    obtain rfl : k = j := by omega
    rfl
  | succ i ih =>
    obtain rfl : k = i+j+1 := by omega
    exact ih (show i+j=i+j by rfl) t.2

theorem continuous_front [TopologicalSpace X] (h : i+j=k) :
    Continuous (front (X := X) h) := by
  induction i generalizing k with
  | zero =>
    exact (continuous_fst : Continuous (fun t : Row X (k+1) ↦ t.1)).prodMk
      (continuous_const (y := ()))
  | succ i ih =>
    obtain rfl : k = i+j+1 := by omega
    exact (continuous_fst : Continuous (fun t : Row X (i+j+2) ↦ t.1)).prodMk
      ((ih (show i+j=i+j by rfl)).comp continuous_snd)

theorem continuous_back [TopologicalSpace X] (h : i+j=k) :
    Continuous (back (X := X) h) := by
  induction i generalizing k with
  | zero =>
    obtain rfl : k = j := by omega
    exact continuous_id
  | succ i ih =>
    obtain rfl : k = i+j+1 := by omega
    exact (ih (show i+j=i+j by rfl)).comp continuous_snd

variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  (b : M →+ N →+ P)

/-- Alexander–Whitney cup. -/
def cup (h : i+j=k) (f : Row X (i+1) → M) (g : Row X (j+1) → N)
    (t : Row X (k+1)) : P := b (f (front h t)) (g (back h t))

theorem cup_zero (f : Row X 1 → M) (g : Row X (j+1) → N) (t) :
    cup b (Nat.zero_add j) f g t = b (f (t.1,())) (g t) := rfl

theorem cup_succ (h : i+j=k) (f : Row X (i+2) → M)
    (g : Row X (j+1) → N) (x xs) :
    cup b (show (i+1)+j=k+1 by omega) f g (x,xs) =
      cup b h (fun z ↦ f (x,z)) g xs := rfl

private theorem first_aux (h : i+j=k) (f : Row X (i+1) → M)
    (g : Row X (j+1) → N) (x xs) :
    cup b (show (i+1)+j=k+1 by omega) (cob f) g (x,xs) =
      cup b h f g xs - cup b h (cob (fun z ↦ f (x,z))) g xs := by
  rw [cup_succ _ h]
  unfold cup
  dsimp only
  rw [cob_succ, map_sub, AddMonoidHom.sub_apply]

theorem leibniz (h : i+j=k) (f : Row X (i+1) → M) (g : Row X (j+1) → N)
    (t) :
    cob (cup b h f g) t =
      cup b (show (i+1)+j=k+1 by omega) (cob f) g t +
        sign i (cup b (show i+(j+1)=k+1 by omega) f (cob g) t) := by
  induction i generalizing k with
  | zero =>
    obtain rfl : k = j := by omega
    obtain ⟨x,xs⟩ := t
    rw [cob_succ, first_aux _ h, sign_zero]

    change cup b h f g xs - cob (fun z ↦ b (f (x,())) (g (x,z))) xs =
      cup b h f g xs - b (f (x,())) (g xs) + b (f (x,())) (cob g (x,xs))
    rw [cob_val (b (f (x,()))) (fun z ↦ g (x,z)), cob_succ, map_sub,
      ← add_sub_assoc, sub_add_cancel]
  | succ i ih =>
    obtain rfl : k = i+j+1 := by omega
    obtain ⟨x,xs⟩ := t
    rw [cob_succ, first_aux _ h, sign_succ,
      cup_succ _ (show i+(j+1)=i+j+1 by omega) f (cob g)]
    change cup b h f g xs - cob (cup b (show i+j=i+j by rfl) (fun z ↦ f (x,z)) g) xs = _
    rw [ih (show i+j=i+j by rfl), sub_add_eq_sub_sub, ← sub_eq_add_neg]

end OAI.GroupTheory.Langlands.GC.Row
