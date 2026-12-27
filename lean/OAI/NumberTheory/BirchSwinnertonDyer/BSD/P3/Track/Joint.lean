module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Blend
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-!
# Multiplying commuting idempotents

The result absorbs each factor, lies in the generated submonoid
and preserves multiplicative relations. We multiply over an
arbitrary set of axis names, with all but finitely many factors
equal to 1.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

variable {A B C : Type*} [Monoid A] [Monoid B] [Monoid C]
variable {ι : Type*}

structure Gang (f : ι → A) : Prop where
  idem i : IsIdempotentElem (f i)
  commute i j : Commute (f i) (f j)
  fin : {i | f i ≠ 1}.Finite

namespace Gang

variable {f : ι → A} (p : Gang f)
include p

def total : A := ((p.fin.toFinset.toList).map f).prod

theorem closed (P : A → Prop) (one : P 1) (mul : ∀ ⦃x y⦄, P x → P y → P (x*y))
    (h : ∀ i, P (f i)) : P p.total := by
  unfold total
  induction p.fin.toFinset.toList with
  | nil => exact one
  | cons i l ih => exact mul (h i) ih

omit p in
private theorem reduce {a} (h : ∀ i, f i * a = a) (l : List ι) :
    (l.map f).prod * a = a := by
  induction l with
  | nil => exact one_mul _
  | cons i l ih => rw [List.map_cons,List.prod_cons,mul_assoc, ih,h]

private theorem absorbs' (l : List ι) (i : ι) (h : i ∈ l) :
    f i * (l.map f).prod = (l.map f).prod := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp h with rfl|h
    · rw [← mul_assoc,(p.idem i).eq]
    rw [(p.commute i j).left_comm,ih h]

theorem absorbs (i) : f i * p.total = p.total := by
  by_cases h : f i = 1
  · rw [h, one_mul]
  exact p.absorbs' _ _ (by simpa)

theorem commute_total (i) : Commute p.total (f i) :=
  p.closed (Commute · (f i)) (Commute.one_left _) (fun _ _ => Commute.mul_left)
    (fun j => p.commute j i)

theorem total_idem : IsIdempotentElem p.total :=
  reduce p.absorbs _

theorem total_on (l : List ι) (h : ∀ i, f i ≠ 1 → i ∈ l) :
    p.total = (l.map f).prod := by
  have e : p.total * (l.map f).prod = (l.map f).prod := by
    refine reduce (fun i => ?_) _
    by_cases a : f i = 1
    · rw [a,one_mul]
    exact p.absorbs' l i (h i a)
  rw [← e]
  clear h e
  induction l with
  | nil => exact (mul_one _).symm
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,(p.commute_total i).eq,p.absorbs]
    exact ih

variable {g : ι → B} {h : ι → C}

theorem closed₃ (q : Gang g) (r : Gang h)
    (P : A → B → C → Prop) (one : P 1 1 1)
    (mul : ∀ ⦃a b c a' b' c'⦄, P a b c → P a' b' c' → P (a*a') (b*b') (c*c'))
    (step : ∀ i, P (f i) (g i) (h i)) :
    P p.total q.total r.total := by
  let l := (p.fin.union (q.fin.union r.fin)).toFinset.toList
  rw [p.total_on l (fun i e => by simp [l,e]), q.total_on l (fun i e => by simp [l,e]),
    r.total_on l (fun i e => by simp [l,e])]
  induction l with
  | nil => exact one
  | cons i l ih => exact mul (step i) ih

theorem closed₂ (q : Gang g)
    (P : A → B → Prop) (one : P 1 1)
    (mul : ∀ ⦃a b a' b'⦄, P a b → P a' b' → P (a*a') (b*b'))
    (step : ∀ i, P (f i) (g i)) :
    P p.total q.total :=
  p.closed₃ q q (fun x y _ => P x y) one (fun _ _ _ _ _ _ h => mul h) step

open _root_.CategoryTheory CategoryTheory Limits

variable {D : Type*} [Category* D] [Abelian D] {X : D}

theorem le_image (σ : A →* End X) (Y : Subobject X) :
    Y ≤ imageSubobject (End.coeHom (σ p.total)) ↔
      ∀ i, Y ≤ imageSubobject (End.coeHom (σ (f i))) := by
  have id (a) (ha : IsIdempotentElem a) :
      End.coeHom (σ a) ≫ End.coeHom (σ a) = _ := (ha.map σ).eq
  constructor
  · intro h i
    apply h.trans
    refine (Subobject.image_le_image_idem_iff _ (id _ (p.idem i))).mpr ?_
    exact (map_mul σ _ _).symm.trans (congrArg σ (p.absorbs i))
  · intro h
    rw [← Subobject.image_arrow Y,Subobject.image_le_image_idem_iff _ (id _ p.total_idem)]
    refine p.closed (fun a => Y.arrow ≫ End.coeHom (σ a) = Y.arrow) (by rw [map_one]; exact Category.comp_id _) ?_ (fun i => ?_)
    · intro a b e d
      rw [map_mul]
      change _ ≫ End.coeHom (σ b) ≫ End.coeHom (σ a) = _
      rw [← Category.assoc,d,e]
    · rw [← Subobject.image_le_image_idem_iff _ (id _ (p.idem i)),Subobject.image_arrow]
      exact h i

end Gang
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
