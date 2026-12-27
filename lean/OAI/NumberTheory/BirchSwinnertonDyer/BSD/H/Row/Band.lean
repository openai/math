module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Limited

/-!
# Linear models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Mat
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

/-- A model. Values are matrices into a shared column, mod noise:
`limited ◆ blur`. Shapes chosen canonical, so the set of models is small. -/
structure Case (m : Hub J K) where
  n : J → ℕ
  s : J → ℕ
  seed : Plane m (grid n)
  free : ∃ F : Col m (grid n), Plane.span F 1 = seed
  blur : Mat (grid s) (grid n) K

/-- A group in each model. -/
def Band (m : Hub J K) (A : Shape J) :=
  (c : Case m) → AddSubgroup (Mat A (grid c.n) K)

instance : CompleteLattice (Band m A) := by unfold Band; infer_instance

namespace Band

variable (x y : Band m A) (c : Case m) (u : Mat A (grid c.n) K)

theorem le_iff : x ≤ y ↔ ∀ c, x c ≤ y c := Iff.rfl

@[ext] theorem ext (h : ∀ c u, u ∈ x c ↔ u ∈ y c) : x = y :=
  funext fun c => SetLike.ext (h c)

@[simp] theorem mem_inf : u ∈ (x ⊓ y) c ↔ u ∈ x c ∧ u ∈ y c := Iff.rfl

theorem mem_sup : u ∈ (x ⊔ y) c ↔ ∃ v ∈ x c, ∃ w ∈ y c, v+w = u :=
  AddSubgroup.mem_sup


def leftMul (a : Mat B A K) : Mat A D K →+ Mat B D K :=
  ⟨⟨(a ◆ ·),mm_zero a D⟩,mm_add a⟩

def push (a : Mat B A K) (x : Band m A) : Band m B :=
  fun c => (x c).map (leftMul a)

def pull (a : Mat B A K) (z : Band m B) : Band m A :=
  fun c => (z c).comap (leftMul a)

variable (a b : Mat B A K) (z w : Band m B)

theorem mem_push (v) : v ∈ push a x c ↔ ∃ t ∈ x c, a ◆ t = v := Iff.rfl
@[simp] theorem mem_pull : u ∈ pull a z c ↔ a ◆ u ∈ z c := Iff.rfl

variable {x y c u} in
theorem push_mem (hu : u ∈ x c) : a ◆ u ∈ push a x c := ⟨u,hu,rfl⟩

theorem push_le : push a x ≤ z ↔ x ≤ pull a z := by
  constructor
  · exact fun h c u hu => h c (push_mem a hu)
  · rintro h c u ⟨t,ht,rfl⟩
    exact h c ht

theorem adj : GaloisConnection (push (m:=m) a) (pull a) :=
  fun _ _ => push_le ..

theorem push_mono : Monotone (push (m:=m) a) := (adj a).monotone_l
theorem pull_mono : Monotone (pull (m:=m) a) := (adj a).monotone_u

@[simp] theorem push_sup : push a (x ⊔ y) = push a x ⊔ push a y := (adj a).l_sup
@[simp] theorem pull_inf : pull a (z ⊓ w) = pull a z ⊓ pull a w := (adj a).u_inf


@[simp] theorem pull_one : pull 1 x = x := by ext; simp

@[simp] theorem pull_pull (b : Mat C B K) (z : Band m C) :
    pull a (pull b z) = pull (b ◆ a) z := by ext; simp

@[simp] theorem push_one : push 1 x = x :=
  eq_of_forall_ge_iff fun _ => by rw [push_le,pull_one]

@[simp] theorem push_push (b : Mat C B K) :
    push b (push a x) = push (b ◆ a) x :=
  eq_of_forall_ge_iff fun _ => by rw [push_le,push_le,pull_pull,push_le]

@[simp] theorem push_bot : push (m:=m) a ⊥ = ⊥ := (adj a).l_bot

@[simp] theorem pull_neg : pull (-a) z = pull a z := by ext; simp

@[simp] theorem push_neg : push (-a) x = push a x :=
  eq_of_forall_ge_iff fun _ => by rw [push_le,pull_neg,push_le]

@[simp] theorem push_zero : push (0 : Mat B A K) x = ⊥ := by
  rw [eq_bot_iff,push_le]
  intro c u hu
  rw [mem_pull,zero_mm]
  exact AddSubgroup.zero_mem _

theorem push_add : push (a+b) x ≤ push a x ⊔ push b x := by
  rw [push_le]
  intro c u hu
  rw [mem_pull,mem_sup,add_mm]
  exact ⟨_,push_mem a hu,_,push_mem b hu,rfl⟩

/-- Direct sum. -/
def blockSum (x : Band m A) (z : Band m B) : Band m (A+B) :=
  push (inl A B K) x ⊔ push (inr A B K) z


@[simp] theorem mem_blockSum (v) : v ∈ blockSum x z c ↔
    fst A B K ◆ v ∈ x c ∧ snd A B K ◆ v ∈ z c := by
  rw [blockSum,mem_sup]
  simp only [mem_push]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
    simp [hu,hw]
  · exact fun h => ⟨_,⟨_,h.1,rfl⟩,_,⟨_,h.2,rfl⟩,by
      rw [← mm_assoc,← mm_assoc,← add_mm,sum_proj,one_mm]⟩

theorem blockSum_eq : blockSum x z =
    pull (fst A B K) x ⊓ pull (snd A B K) z := by ext; simp

@[simp] theorem fst_blockSum : push (fst A B K) (blockSum x z) = x := by
  simp [blockSum]

@[simp] theorem snd_blockSum : push (snd A B K) (blockSum x z) = z := by
  simp [blockSum]

@[simp] theorem inl_blockSum : pull (inl A B K) (blockSum x z) = x := by ext; simp
@[simp] theorem inr_blockSum : pull (inr A B K) (blockSum x z) = z := by ext; simp

theorem le_blockSum (w : Band m (A+B)) :
    w ≤ blockSum x z ↔ push (fst A B K) w ≤ x ∧ push (snd A B K) w ≤ z := by
  rw [blockSum_eq,le_inf_iff,push_le,push_le]

theorem blockSum_le (w : Band m (A+B)) :
    blockSum x z ≤ w ↔ x ≤ pull (inl A B K) w ∧ z ≤ pull (inr A B K) w := by
  rw [blockSum,sup_le_iff,push_le,push_le]


@[simp] theorem push_bidi (a : Mat C A K) (b : Mat D B K) :
    push (bidi a b) (blockSum x z) = blockSum (push a x) (push b z) := by
  simp [blockSum]

@[simp] theorem pull_bidi (a : Mat A C K) (b : Mat B D K) :
    pull (bidi a b) (blockSum x z) = blockSum (pull a x) (pull b z) := by
  simp [blockSum_eq]

@[simp] theorem push_cols (a : Mat C A K) (b : Mat C B K) :
    push (cols a b) (blockSum x z) = push a x ⊔ push b z := by simp [blockSum]

@[simp] theorem pull_rows (a : Mat A C K) (b : Mat B C K) :
    pull (rows a b) (blockSum x z) = pull a x ⊓ pull b z := by simp [blockSum_eq]

theorem blockSum_sup :
    blockSum (x ⊔ y) (z ⊔ w) = blockSum x z ⊔ blockSum y w := by
  simp only [blockSum,push_sup]; ac_rfl

theorem blockSum_inf :
    blockSum (x ⊓ y) (z ⊓ w) = blockSum x z ⊓ blockSum y w := by
  simp only [blockSum_eq,pull_inf]; ac_rfl

theorem push_pull_le : push a (pull a z) ≤ z := (adj a).l_u_le _
theorem le_pull_push : x ≤ pull a (push a x) := (adj a).le_u_l _

theorem push_pull {b : Mat A B K} (h : a ◆ b = 1) :
    push a (pull a z) = z := by
  apply le_antisymm (push_pull_le _ _)
  intro c u hu
  have e : a ◆ b ◆ u = u := by rw [← mm_assoc,h,one_mm]
  exact (mem_push ..).mpr ⟨_,(mem_pull ..).mpr (by rwa [e]),e⟩


theorem pull_push {b : Mat A B K} (h : b ◆ a = 1) :
    pull a (push a x) = x := by
  refine le_antisymm ?_ (le_pull_push _ _)
  have := push_mono b (push_pull_le a (push a x))
  simpa [h] using this

theorem cross_inl (x : Band m (A+C)) :
    push a (pull (inl A C K) x) = pull (inl B C K) (push (bidi a 1) x) := by
  ext c u
  rw [mem_push,mem_pull,mem_push]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,(mem_pull ..).mp ht,by simp⟩
  · rintro ⟨t,ht,e⟩
    have hs := congrArg (snd B C K ◆ ·) e
    have hf := congrArg (fst B C K ◆ ·) e
    simp at hs hf
    refine ⟨_,?_,hf⟩
    rw [mem_pull,show inl A C K ◆ fst A C K ◆ t = t by apply ext_rows <;> simp [hs]]
    exact ht

theorem cross_fst (w : Band m (B+C)) :
    pull a (push (fst B C K) w) = push (fst A C K) (pull (bidi a 1) w) := by
  ext c u
  rw [mem_pull,mem_push,mem_push]
  constructor
  · rintro ⟨t,ht,e⟩
    refine ⟨rows u (snd B C K ◆ t),?_,by simp⟩
    rw [mem_pull, bidi_rows, one_mm, ← e,← rows_mm,rows_fst_snd,one_mm]
    exact ht
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,(mem_pull ..).mp ht,by simp⟩


end Band
open Band

namespace Inverts
variable {a : Mat B A K} {b} (h : Inverts a b)
include h

theorem push_ab (z : Band m B) : push a (push b z) = z := by rw [push_push,h.ab,push_one]
theorem push_ba (x : Band m A) : push b (push a x) = x := h.symm.push_ab _

theorem pull_eq (z : Band m B) : pull a z = push b z :=
  calc
    _ = push b (push a (pull a z)) := (h.push_ba _).symm
    _ = _ := by rw [push_pull _ _ h.ab]

end Inverts

namespace Plane

/-- Interpretation of a plane in the linear models. -/
def sheet (p : Plane m A) : Band m A := fun c =>
  { carrier := {u | ∃ (a : Mat A (grid c.s) K), m.Limited a ∧ act (u-a ◆ c.blur) c.seed ≤ p}
    zero_mem' := ⟨0,m.limited_zero ..,by simp⟩
    add_mem' := by
      rintro u v ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
      refine ⟨a+b,ha.add hb,?_⟩
      rw [add_mm,add_sub_add_comm]
      exact (act_add _ _ _).trans (sup_le hu hv)
    neg_mem' := by
      rintro u ⟨a,ha,hu⟩
      exact ⟨-a,ha.neg,by rw [neg_mm, ← neg_sub',act_neg]; exact hu⟩ }

variable (p q : Plane m A) (r : Plane m B)

theorem sheet_mono : Monotone (sheet : Plane m A → _) := by
  rintro p q h c u ⟨a,ha,hu⟩
  exact ⟨a,ha,hu.trans h⟩


variable {a : Mat B A K}

theorem run (ha : m.Limited a) : push a (sheet p) ≤ sheet (act a p) := by
  rw [push_le]
  rintro c u ⟨l,hl,h⟩
  rw [mem_pull]
  exact ⟨_,ha.mm hl,by rw [mm_assoc,← mm_sub,← act_act]; exact act_mono _ h⟩

theorem push_sheet (ha : m.Limited a) {b : Mat A B K} (hb : m.Limited b) (e : a ◆ b = 1) :
    push a (sheet p) = sheet (act a p) := by
  apply le_antisymm (run p ha)
  induction p with
  | _ G x =>
  rintro c u ⟨l,hl,h⟩
  obtain ⟨F,hF⟩ := c.free
  rw [← hF,act_span,act_span,mm_one] at h
  obtain ⟨f,hf,ef⟩ := span_le.mp h
  rw [mem_push]
  refine ⟨x ◆ f + (b ◆ l) ◆ c.blur, ⟨_,hb.mm hl,?_⟩,?_⟩
  · rw [add_sub_cancel_right,← hF,act_span,mm_one]
    exact le_of hf rfl
  · rw [mm_add, ← mm_assoc,ef, mm_assoc b,← mm_assoc a b,e,one_mm,sub_add_cancel]

theorem sheet_sum : sheet (p.sum r) = blockSum (sheet p) (sheet r) := by
  apply le_antisymm
  · rw [le_blockSum]
    exact ⟨by simpa using run (p.sum r) (m.limited_fst ..),
      by simpa using run (p.sum r) (m.limited_snd ..)⟩

  · exact sup_le ((run p (m.limited_inl ..)).trans (sheet_mono le_sup_left))
      ((run r (m.limited_inr ..)).trans (sheet_mono le_sup_right))

theorem sheet_sup : sheet (p ⊔ q) = sheet p ⊔ sheet q := by
  have := push_sheet (p.sum q) ((m.limited_one A).cols (m.limited_one A)) (m.limited_inl A A) (cols_inl ..)
  rw [sheet_sum,push_cols] at this
  simpa [sum] using this.symm

theorem grid_span (p : Plane m B) :
    ∃ n, ∃ F : Col m (grid n), ∃ x, p = span F x := by
  induction p
  rename_i C G x
  let e := C.gridIx
  refine ⟨_,_,x ◆ (e.mat K).tr, perm_col e (G.free_reix e) ?_⟩
  simp

/- If in every model elements on i in the first plane go
along f to elements of the second, then f lifts. -/
theorem lift {i : Mat A C K} {j : Mat C A K} {f : Mat B C K}
    (hj : m.Limited j) (e : j ◆ i = 1) (hi : m.Limited i) (hf : m.Limited f)
    (h : pull i (sheet p) ≤ pull f (sheet r)) :
    ∃ g : Mat B A K, m.Limited g ∧ g ◆ i = f ∧ act g p ≤ r := by
  obtain ⟨n,F,x,rfl⟩ := grid_span p
  let t := m.frame_mat A.gridIx
  let l := (A.gridIx.mat K) ◆ (i ◆ j - 1)
  let c : Case m := ⟨n,A.card,span F 1,⟨F,rfl⟩,l ◆ x⟩

  have hc : j ◆ x ∈ pull i (sheet (span F x)) c := by
    rw [mem_pull]
    refine ⟨_,t.hb.limited,?_⟩
    change act (i ◆ j ◆ x - _ ◆ l ◆ x) (span F 1) ≤ span F x
    unfold l
    rw [mm_assoc,t.ba_assoc,sub_mm,one_mm,mm_assoc,sub_sub_cancel,act_span,mm_one]
  have hg := h c hc
  rw [mem_pull] at hg
  obtain ⟨a,ha,hg⟩ := hg
  change act (f ◆ j ◆ x - a ◆ l ◆ x) (span F 1) ≤ _ at hg
  rw [act_span,mm_one] at hg
  have hl : m.Limited l := t.ha.limited.mm ((hi.mm hj).sub (m.limited_one A))
  refine ⟨_,(hf.mm hj).sub (ha.mm hl),?_,?_⟩
  · have hi : l ◆ i = 0 := by simp [l,e]
    simp [hi,e]
  · rw [act_span,sub_mm,mm_assoc,mm_assoc]; exact hg

theorem le_pull (ha : m.Limited a) :
    sheet p ≤ pull a (sheet r) ↔ act a p ≤ r := by
  refine ⟨fun h => ?_,fun h => (push_le ..).mp ((run _ ha).trans (sheet_mono h))⟩
  obtain ⟨g,_,e,hg⟩ := lift p r (m.limited_one A) (one_mm _) (m.limited_one A) ha (by simpa)
  rwa [← e,mm_one]

theorem sheet_le : sheet p ≤ sheet q ↔ p ≤ q := by
  simpa using le_pull p q (m.limited_one A)

end Plane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
