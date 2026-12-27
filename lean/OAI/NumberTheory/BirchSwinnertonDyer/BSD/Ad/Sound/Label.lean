module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Reed

/-!
# Labelled tapes

Injections, projections and stacks along a tag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open scoped Classical
variable {e : Env} {A P Q R : Slot}
variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Read one label. -/
def take (i : ι) : Op P (tag ι * P) :=
  build fun _ => {
    toFun := fun v j => v (i,j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Single label. -/
def plant (i : ι) : Op (tag ι * P) P :=
  build fun _ => {
    toFun := fun v a => if a.1 = i then v a.2 else 0
    map_add' := fun _ _ => funext fun _ => by simp; split <;> simp
    map_smul' := fun _ _ => funext fun _ => by simp }

@[simp] theorem play_take (i : ι) (v : Vec (tag ι * P) n) (j) :
    play (take i) n v j = v (i,j) := by
  rw [take,play_build]; rfl

@[simp] theorem play_plant [DecidableEq ι] (i : ι) (v : Vec P n) (a) :
    play (plant i) n v a = if a.1 = i then v a.2 else 0 := by
  simp [plant]

@[simp] theorem take_plant [DecidableEq ι] (i j : ι) :
    take i ◆ plant (P:=P) j = if i=j then 1 else 0 := by
  apply play_ext'
  intro n v
  funext a
  split <;> simp [*]


/-- Output labels. -/
def stack (f : ι → Op P Q) : Op (tag ι * P) Q :=
  ∑ i, plant i ◆ f i

@[simp] theorem play_stack (f : ι → Op P Q) (v : Vec Q n) (a) :
    play (stack f) n v a = play (f a.1) n v a.2 := by
  simp [stack,Finset.sum_apply]

@[simp] theorem take_stack (f : ι → Op P Q) (i) :
    take i ◆ stack f = f i := by
  apply play_ext'
  intro n v
  funext a; simp

theorem stack_mm (f : ι → Op P Q) (g : Op Q R) :
    stack f ◆ g = stack (fun i => f i ◆ g) := by
  apply play_ext'
  intro n v
  funext a; simp

theorem stack_take (f : Op (tag ι * P) Q) :
    stack (fun i => take i ◆ f) = f := by
  apply play_ext'
  intro n v
  funext a; simp

/-- Input labels. -/
def panel (f : ι → Op Q P) : Op Q (tag ι * P) :=
  ∑ i, f i ◆ take i

theorem play_panel (f : ι → Op Q P) (v : Vec (tag ι * P) n) :
    play (panel f) n v = ∑ i, play (f i) n (play (take i) n v) := by
  simp [panel]

theorem panel_plant (f : Op Q (tag ι * P)) :
    panel (fun i => f ◆ plant i) = f := by
  apply play_ext'
  intro n v
  rw [play_panel]
  simp only [play_mm, ← map_sum]
  congr
  funext a; simp [Finset.sum_apply]


@[simp] theorem panel_mm_plant (f : ι → Op Q P) (i) :
    panel f ◆ plant i = f i := by
  apply play_ext'
  intro n v
  rw [play_mm,play_panel]
  simp_rw [← play_mm (plant _),take_plant]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

theorem mm_panel (f : ι → Op Q P) (g : Op R Q) :
    g ◆ panel f = panel (fun i => g ◆ f i) := by
  apply play_ext'
  intro n v
  simp [play_panel]

/-- Both. -/
def blocks (f : ι → Op Q P) : Op (tag ι * Q) (tag ι * P) :=
  stack fun i => f i ◆ take i

@[simp] theorem play_blocks (f : ι → Op Q P) (v : Vec (tag ι * P) n) (a) :
    play (blocks f) n v a = play (f a.1) n (play (take a.1) n v) a.2 := by simp [blocks]

@[simp] theorem take_blocks (f : ι → Op Q P) (i) :
    take i ◆ blocks f = f i ◆ take i := take_stack ..

@[simp] theorem blocks_plant (f : ι → Op Q P) (i) :
    blocks f ◆ plant i = plant i ◆ f i := by
  apply play_ext'
  intro n v
  funext a
  simp only [play_mm,play_blocks]
  rw [← play_mm (plant i), take_plant, play_plant]
  split <;> simp [*]


theorem plant_take :
    ∑ i : ι, plant i ◆ take (P:=P) i = 1 := by
  simpa only [stack,mm_one] using stack_take (1 : Op (tag ι * P) (tag ι * P))

theorem take_entry (i : ι) (f : Op (tag ι * P) Q) (j a) :
    (take i ◆ f) n j a = f n (i,j) a := by
  simpa only [play_key] using show play (take i ◆ f) n (key a) j =
    play f n (key a) (i,j) from by simp

theorem key_plant (i : ι) (j : P n) :
    play (plant i) n (key j) = key (ι:=(tag ι * P).atIdx n) (i,j) := by
  funext a; rcases a with ⟨x,y⟩
  have h : ((x,y) : (tag ι * P).atIdx n) = (i,j) ↔ x=i ∧ y=j := Prod.ext_iff
  simp [key,Pi.single_apply,h,ite_and]

theorem plant_entry (i : ι) (f : Op Q (tag ι * P)) (a j) :
    (f ◆ plant i) n a j = f n a (i,j) := by
  have k := play_mm (plant i) f (n:=n) (key j)
  rw [key_plant] at k
  simpa only [play_key] using congrFun k a

theorem stack_entry (f : ι → Op P Q) (i : ι) (a b) :
    stack f n (i,a) b = f i n a b := by
  simpa only [take_stack] using (take_entry i (stack f) a b).symm

theorem panel_entry (f : ι → Op Q P) (i : ι) (a b) :
    panel f n a (i,b) = f i n a b := by
  simpa only [panel_mm_plant] using (plant_entry i (panel f) a b).symm


theorem norm_take (i : ι) (v : Vec (tag ι * P) n) :
    ‖play (take i) n v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
    rw [play_take]; exact norm_le_pi_norm _ _

theorem norm_stack (f : ι → Op P Q) (i : ι) (v : Vec Q n) :
    ‖play (f i) n v‖ ≤ ‖play (stack f) n v‖ := by
  simpa only [← play_mm,take_stack] using norm_take i (play (stack f) n v)

variable [Nonempty ι] [Live P] [Span e P] {s : ℝ}

theorem cost_take (i : ι) : e.Cost (take (P:=P) i) 0 :=
  cost_free (Eventually.of_forall fun _ => norm_take i)

theorem cost_plant (i : ι) : e.Cost (plant (P:=P) i) 0 :=
  cost_free (Eventually.of_forall fun _ v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => by
      rw [play_plant]
      split
      · exact norm_le_pi_norm _ _
      · simp)

theorem cost_stack {f : ι → Op P Q} (h : ∀ i, e.Cost (f i) s) :
    e.Cost (stack f) s :=
  .sumAll (fun i => by simpa using (cost_plant i).mm (h i))

theorem cost_panel {f : ι → Op Q P} (h : ∀ i, e.Cost (f i) s) :
    e.Cost (panel f) s :=
  .sumAll (fun i => by simpa using (h i).mm (cost_take i))


theorem tame_stack {f : ι → Op P Q} (h : ∀ i, e.Tame (f i)) :
    e.Tame (stack f) :=
  .sumAll fun i => (cost_plant i).tame.mm (h i)

theorem tame_panel {f : ι → Op Q P} (h : ∀ i, e.Tame (f i)) :
    e.Tame (panel f) :=
  .sumAll fun i => (h i).mm (cost_take i).tame

variable [Live Q] [Span e Q]

theorem cost_blocks {f : ι → Op Q P} (h : ∀ i, e.Cost (f i) s) :
    e.Cost (blocks f) s :=
  cost_stack fun i => by simpa using (h i).mm (cost_take i)

theorem tame_blocks {f : ι → Op Q P} (h : ∀ i, e.Tame (f i)) :
    e.Tame (blocks f) :=
  tame_stack fun i => (h i).mm (cost_take i).tame

variable [Live A] {X : Cell e A Q} {x : Cloud e A}

theorem send_stack {f : ι → Op P Q} :
    Send X (stack f) (batch _ x) ↔ ∀ i, Send X (f i) (batch _ x) :=
  ⟨fun h i => by simpa using h.mixFree (cost_take i),
    fun h => Send.sum (fun i => (h i).mixFree (cost_plant i)) _⟩

theorem send_panel {f : ι → Op Q P} :
    Send (batch _ x) (panel f) X ↔ ∀ i, Send (batch _ x) (f i) X :=
  ⟨fun h i => by simpa using (Send.batchFree (cost_plant i) x).mm h,
    fun h => Send.sum (fun i => (Send.batchFree (cost_take i) x).mm (h i)) _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
