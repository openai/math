module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic

/-! ### Some consequences of exactness for multiple increases -/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable {a b c : Pole V}

/-- Finite set of places where two poles differ. -/
def changes (a b : Pole V) := (a-b).support

@[simp] theorem mem_changes {v} : v ∈ changes a b ↔ a v ≠ b v := by
  simp [changes, sub_eq_zero]

theorem bump_induction {P : Pole V → Prop} (refl : P a)
    (step : ∀ {v c b}, a ≤ c → Bump v c b → P c → P b)
    (hab : a ≤ b) : P b := by
  classical
  suffices ∀ (s : Finset V), changes a b ⊆ s → P b from this _ (by exact le_rfl)
  intro s
  induction s using Finset.induction_on generalizing b with
  | empty =>
    intro hs
    have : a = b := by
      ext v; by_contra! h
      exact Finset.notMem_empty v (hs (mem_changes.mpr h))
    exact this ▸ refl
  | insert v s _ ih =>
    intro hs
    have h : a ≤ b.update v (a v) := le_update hab le_rfl
    refine step h (Bump.of_update (hab v)) (ih h ?_)
    intro w hw
    rw [mem_changes] at hw
    by_cases e : w = v
    · rw [e, update_self_apply] at hw
      exact False.elim (hw rfl)
    rw [update_of_ne _ _ e] at hw
    exact (Finset.mem_insert.mp (hs (mem_changes.mpr hw))).resolve_left e

variable (X : Wide V C)

theorem mono_inc (ha : X.High a) (h : a ≤ b) : Mono (X.inc ha h) := by
  refine bump_induction (P := fun b ↦ ∀ h : a ≤ b, Mono (X.inc ha h)) ?_ ?_ h h
  · intro h
    rw [X.inc_refl]; infer_instance
  · intro v c b ac cb ih _
    rw [← X.inc_inc ha ac cb.le]
    let := ih ac
    let := (X.exact.bump (ha.mono ac) cb).mono
    infer_instance

/-- A section from a lower anchor satisfies the short-read constraint
in a higher one iff it does in the lower one. -/
theorem inc_constraint (ha : X.High a) (ab : a ≤ b) {Z} (x : Z ⟶ X.E a) (v : V) (l : ℝ) :
    (x ≫ X.inc ha ab) ≫ X.read v l (ha.mono ab) le_rfl = 0 ↔
    x ≫ X.read v l ha le_rfl = 0 := by
  rw [Category.assoc,X.inc_read,
    ← X.read_tr v ha le_rfl (neg_le_neg (ab v)) (le_refl l), ← Category.assoc]
  let := (X.band v).mono_tr (neg_le_neg (ab v)) l
  exact ⟨Limits.zero_of_comp_mono _, fun h ↦ by rw [h, Limits.zero_comp]⟩

theorem inc_kernel (ha : X.High a) (ab : a ≤ b) {Z} (x : Z ⟶ X.E b)
    (h : ∀ v, x ≫ X.read v (-a v) (ha.mono ab) le_rfl = 0) :
    ∃ y, y ≫ X.inc ha ab = x := by
  let P (b) := ∀ (ab : a ≤ b) (x : Z ⟶ X.E b),
      (∀ v, x ≫ X.read v (-a v) (ha.mono ab) le_rfl = 0) → ∃ y, y ≫ X.inc ha ab = x
  refine bump_induction (P:=P) (fun _ x _ ↦ ⟨x,by simp⟩) ?_ ab ab x h
  intro v c b ac cb ih ab x h
  have hx : x ≫ X.read v (-c v) (ha.mono ab) le_rfl = 0 := by
    rw [← X.read_tr v (ha.mono ab) le_rfl le_rfl (neg_le_neg (ac v)), ← Category.assoc, h]
    simp
  obtain ⟨y,hy⟩ := (X.exact.bump (ha.mono ac) cb).kernel x hx
  subst x
  obtain ⟨z,rfl⟩ := ih ac y (fun v' ↦ (X.inc_constraint _ cb.le ..).mp (h v'))
  exact ⟨z, by simp⟩

/-- Joint detection by a mixed low anchor, derived from detection
by a single long band. -/
theorem detect [Nonempty V] (ha : X.Low a) (hb : X.High b)
    {Z} (x : Z ⟶ X.E b)
    (h : ∀ v, x ≫ X.read v (-a v) hb le_rfl = 0) : x = 0 := by
  let v : V := Classical.arbitrary _
  obtain ⟨c,hc,ac⟩ := X.raise a v
  let bc : b ≤ b ⊔ c := le_sup_left
  have hh : ∀ w, (x ≫ X.inc hb bc) ≫ X.read w (-c w) (hb.mono bc) le_rfl = 0 := by
    intro w
    rw [inc_constraint, ← X.read_tr w hb le_rfl le_rfl (neg_le_neg (ac.le w)),
      ← Category.assoc, h]
    simp
  obtain ⟨y,hy⟩ := X.inc_kernel hc le_sup_right _ hh
  have : y ≫ X.read v (-a v) hc le_rfl = 0 := by
    rw [← X.inc_constraint (b:=b ⊔ c) _ le_sup_right, hy, X.inc_constraint]
    exact h v
  let hdec := X.exact.detect ha hc ac
  rw [Limits.zero_of_comp_mono _ this, Limits.zero_comp] at hy
  let := X.mono_inc hb bc
  exact Limits.zero_of_comp_mono _ hy.symm

theorem epi_read (v : V) {k l} (ha : X.High a) (h : k = -a v)
    (h' : X.High (a.update v (-l))) :
    Epi (X.read v l ha h.le) := by
  subst k
  rcases le_total l (-a v) with hl|hl
  · exact ((X.localData v).empty hl).epi _
  have b := Bump.of_update (a:=a) (v:=v) (neg_le.mpr hl)
  have e := (X.exact.bump h' b).epi
  rw [update_self_apply, neg_neg] at e
  exact e

namespace Data

variable (D : Data V C)

/-- Choose high anchor with prescribed pole. -/
theorem at_pole [Nontrivial V] (v : V) (a : Pole V) (x : ℝ) :
    ∃ b, D.High b ∧ a.update v x ≤ b ∧ b v = x :=
  let ⟨_,h,h',e⟩ := D.raise_away (a.update v x) v
  ⟨_,h,h',e.trans (update_self_apply ..)⟩

end Data

/-- An anchor with pole equal to minus the specified depth at
one place. -/
def anchor (a : Pole V) (v : V) (k : ℝ) : Pole V := a.update v (-k)

namespace anchor

variable {v w : V} {k l : ℝ}

@[simp] theorem same (a : Pole V) (v) (k) : anchor a v k v = -k :=
  update_self_apply ..

theorem away (h : w ≠ v) : anchor a v k w = a w := update_of_ne _ _ h

@[simp] theorem self (a : Pole V) (v) : anchor a v (-a v) = a := by
  simp [anchor,Finsupp.update_self]

theorem depth (a : Pole V) (v) (k) : k = -anchor a v k v := by simp

@[simp] theorem twice (a : Pole V) (v) (k l) :
    anchor (anchor a v k) v l = anchor a v l := by
  ext w; by_cases e : w = v
  · simp [e]
  · simp [away e]

theorem le (ab : a ≤ b) (h : k ≤ -a v) : a ≤ anchor b v k :=
  le_update ab (le_neg.mpr h)

@[gcongr] theorem mono (ab : a ≤ b) (h : k ≤ l) : anchor a v l ≤ anchor b v k :=
  update_le_update ab v (neg_le_neg h)

theorem anti (h : k ≤ l) : anchor a v l ≤ anchor a v k := mono le_rfl h

theorem bump (a : Pole V) (v) (h : k ≤ l) : Bump v (anchor a v l) (anchor a v k) :=
  Bump.updates _ _ (neg_le_neg h)

end anchor

theorem Fee.anchor_pay {f : Fee V} (h : f.pay a ≤ b)
    {v} {k k'} (hk : k' ≤ (f v).edge k) :
    f.pay (anchor a v k) ≤ anchor b v k' := by
  intro w
  rw [Fee.pay_apply]
  by_cases e : w = v
  · simpa [e] using (le_neg.mpr (show k' ≤ -(f v (-k)) from hk))
  · rw [anchor.away e, anchor.away e]
    exact h w

theorem Data.anchor_high (D : Data V C) [Nontrivial V]
    (a : Pole V) (v : V) (k : ℝ) :
    ∃ b ≥ a, D.High (anchor b v k) := by
  obtain ⟨b,h,_,e⟩ := D.at_pole v a (-k)
  exact ⟨a ⊔ b, le_sup_left, h.mono (anchor.le le_sup_right (by simp [e]))⟩

theorem anchor_epi {v : V} {k l} (hk : X.High (anchor a v k)) (hl : X.High (anchor a v l)) :
    Epi (X.read v l hk (anchor.depth a v k).le) :=
  X.epi_read v hk (anchor.depth ..) (show X.High (anchor (anchor a v k) v l) from by simpa)

theorem exists_epi_read [Nontrivial V] (v : V) (k l : ℝ) :
    ∃ (a : Pole V) (ha : X.High a) (hk : k = -a v), Epi (X.read v l ha hk.le) :=
  let ⟨_,_,h⟩ := X.anchor_high 0 v (k ⊔ l)
  ⟨_,h.mono (anchor.anti le_sup_left),anchor.depth ..,
    X.anchor_epi _ (h.mono (anchor.anti le_sup_right))⟩

theorem ses_read {v : V} {k l} (ha : X.High a) (h : Bump v a b)
    (hk : k = -b v) (hl : l = -a v) :
    SES (X.inc ha h.le) (X.read v l (ha.mono h.le) hk.le) := by
  subst k l
  exact X.exact.bump ha h

theorem anchor_ses {v : V} {k l} (h : k ≤ l) (hl : X.High (anchor a v l)) :
    SES (X.inc hl (anchor.anti h))
      (X.read v l (hl.mono (anchor.anti h)) (anchor.depth a v k).le) :=
  X.ses_read hl (anchor.bump _ _ h) (anchor.depth ..) (anchor.depth ..)

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
