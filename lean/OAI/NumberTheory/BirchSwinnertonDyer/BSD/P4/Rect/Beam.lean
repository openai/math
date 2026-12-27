module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Roofs

/-!
# Assembling readings

Given compatible readings into the individual steps, the thick regime
tells us how to assemble rectangle readings. They project to the original
ones also in the generous (thin) regime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars

universe v u
variable {p : Cfg} {C : Type u} [Category.{v} C] {X : Sight p C}

/-- Step readings on all faces over `a`, e.g. by projecting a formal object. -/
structure Beam (X : Sight p C) (a : Finset ℝ) (Z : C) where
  atStep (s : p.Plays) (hs : a ⊆ s.val.face) (I : Slab) : Z ⟶ X.step s I
  turn {s t : p.Plays} {I J} (k : Pass s t I J) (hs) :
    atStep s hs I ≫ X.turn k = atStep t (hs.trans k.le.1) J
  thick {s t : p.Plays} (st : s ≤ t) {A B} (ab : A ≤ B)
    (f : Thick p.height s A) (g : Thick p.height t B) (hs) :
    atStep s hs _ ≫ X.showCell f ≫ X.act ab =
      atStep t (hs.trans st.1) _ ≫ X.showCell g

attribute [reassoc] Beam.turn Beam.thick

namespace Beam

variable (h : SightLaw X) {a : Finset ℝ} {Z} (b : Beam X a Z)
variable {A B : Plate}

include h in
theorem eq_thick {s t : p.Plays} (st : s ≤ t)
    (f : Thick p.height s A) (g : Thick p.height t A) (hs) :
    b.atStep s hs _ ≫ X.showCell f =
      b.atStep t (hs.trans st.1) _ ≫ X.showCell g := by
  simpa [h.act_id] using b.thick st le_rfl f g hs

include h

theorem compare {s t : p.Plays} (ab : A ≤ B) (i : A.Small 1) (j : B.Small 1)
    (f : Thick p.height s A) (g : Thick p.height t B) (hs ht) :
    (b.atStep s hs _ ≫ X.showCell f) ≫ X.act ab =
      b.atStep t ht _ ≫ X.showCell g := by
  by_cases live : B.Live
  · obtain ⟨u,v,w,fu,fv,fw,su,tv,wu,wv⟩ := Thick.bridge f g ab live i j
    have hw : a ⊆ w.val.face := by rw [fw.face, ← f.face]; exact hs
    rw [b.eq_thick h su f fu hs, ← b.eq_thick h wu fw fu hw,
      Category.assoc, b.thick wv ab fw fv hw, b.eq_thick h tv g fv ht]
  exact (h.cell_empty _ live).eq_of_tgt _ _

theorem exists_fill (A : Plate) (ha : a ⊆ A.face) :
    ∃ x : Z ⟶ X.cell A, ∀ {B} (ab : A ≤ B) (_ : B.Small 1)
      (t : p.Plays) (g : Thick p.height t B) (ht),
      x ≫ X.act ab = b.atStep t ht _ ≫ X.showCell g := by
  choose s f using fun (B : Plate) (i : B.Small 1) ↦ i.exists_thick p
  have hs (B : Plate) (ab : A ≤ B) (i : B.Small 1) :
      a ⊆ (s B i).val.face := by
    rw [(f B i).face]; exact ha.trans ab.1
  obtain ⟨x,hx⟩ := h.assemble (.small A one_pos) (fun _ ↦ True) trivial
    (fun i le e ↦ i.mono le e)
    (fun B ab _ i ↦ b.atStep (s B i) (hs B ab i) _ ≫ X.showCell (f B i))
    (fun _ _ i le _ j ↦ b.compare h le i j _ _ _ _)
  refine ⟨x, ?_⟩
  intro B ab i t g ht
  rw [hx B ab trivial i]
  simpa [h.act_id] using b.compare h le_rfl i i (f B i) g (hs B ab i) ht

/-- Assembled rectangle reading. -/
def fill (A : Plate) (ha : a ⊆ A.face) : Z ⟶ X.cell A :=
  (b.exists_fill h A ha).choose

@[reassoc]
theorem fill_act_small (ab : A ≤ B) (i : B.Small 1)
    (t : p.Plays) (g : Thick p.height t B) (ha ht) :
    b.fill h A ha ≫ X.act ab = b.atStep t ht _ ≫ X.showCell g :=
  (b.exists_fill h A ha).choose_spec ab i t g ht

@[reassoc]
theorem fill_act (ab : A ≤ B) (ha) : b.fill h A ha ≫ X.act ab =
    b.fill h B (ha.trans ab.1) := by
  apply h.joint (.small _ one_pos)
  intro D bd _ _ i
  obtain ⟨t,g⟩ := i.exists_thick p
  have ht : a ⊆ t.val.face := by rw [g.face]; exact ha.trans (ab.trans bd).1
  rw [Category.assoc, h.act_act, b.fill_act_small h _ i t g _ ht,
    b.fill_act_small h _ i t g _ ht]

@[reassoc]
theorem atStep_showCell {s : p.Plays} (f : Thick p.height s A) (hs) :
    b.atStep s hs _ ≫ X.showCell f = b.fill h A (hs.trans f.face.le) := by
  apply h.joint (.small _ one_pos)
  intro D ad ed _ i
  have fd := f.mono ad ed
  rw [Category.assoc, b.thick le_rfl ad f fd, b.fill_act_small h ad i s fd _ hs]

end Beam

theorem Gen.common {s : Scene} {A B} (a : Gen s A) (b : Gen s B)
    (i : A.slab s.root ≤ B.slab s.root) :
    ∃ D : Plate, Gen s D ∧ D ≤ A ∧ D ≤ B ∧ (∀ j, D.slab j = A.slab j ⊓ B.slab j) := by
  let D := { A with slab := fun j ↦ A.slab j ⊓ B.slab j }
  have e : D.slab s.root = A.slab s.root := inf_eq_left.mpr i
  refine ⟨D, ⟨a.face, e.symm ▸ a.thin, ?_⟩, ⟨le_rfl,fun _ _ ↦ inf_le_left⟩, ?_, fun _ ↦ rfl⟩
  · intro j hj; rw [e]
    exact (a.generous j hj).mono le_rfl inf_le_left
  · exact ⟨a.face.ge.trans b.face.le, fun _ _ ↦ inf_le_right⟩

/-- Also test steps on small subslabs. -/
theorem SightLaw.step_joint_small (h : SightLaw X) (s : p.Plays) {I : Slab}
    {Z} {x y : Z ⟶ X.step s I} {d : ℝ} (pos : 0 < d)
    (eq : ∀ J (j : I ≤ J), J.hi - J.lo ≤ d → x ≫ X.proj s j = y ≫ X.proj s j) :
    x = y := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((I.hi - I.lo) / d)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing I with
  | zero =>
    exact (h.step_empty s I (by push_cast at hn; linarith)).eq_of_tgt _ _
  | succ n ih =>
    let c := I.lo+d
    refine (h.step_split s I c).joint (eq _ _ ?_) (ih ?_ ?_)
    · exact sub_le_iff_le_add'.mpr (min_le_right ..)
    · intro J j; rw [Category.assoc, Category.assoc, h.proj_proj]; apply eq
    · rw [Slab.right_lo, Slab.right_hi]
      push_cast at hn
      dsimp [c]; linarith [le_max_right I.lo (I.lo+d)]

namespace Beam

variable (h : SightLaw X) {a : Finset ℝ} {Z} (b : Beam X a Z)
variable {s : p.Plays} {A B : Plate}

private theorem skim_proj {D : Plate} (d : Gen s D) (r : Gen s A) (da : D ≤ A)
    (hd) :
    (b.fill h D hd ≫ X.skim d) ≫ X.proj s (da.2 _ (d.face ▸ s.val.root_mem)) =
    b.fill h A (hd.trans da.1) ≫ X.skim r := by
  rw [← b.fill_act h da hd, Category.assoc, Category.assoc]
  exact congrArg _ (h.skim_turn le_rfl da d r)

private theorem skim_congr (r : Gen s A) (q : Gen s B) (i) (ha hb) :
    (b.fill h A ha ≫ X.skim r) ≫ X.proj s i =
    b.fill h B hb ≫ X.skim q := by
  obtain ⟨D,d,da,db,_⟩ := r.common q i
  have hd : a ⊆ D.face := ha.trans (r.face.ge.trans d.face.le)
  rw [← b.skim_proj h d r da hd, Category.assoc, h.proj_proj]
  exact b.skim_proj h d q db hd

@[reassoc]
theorem fill_skim (r : Gen s A) (ha) :
    b.fill h A ha ≫ X.skim r = b.atStep s (ha.trans r.face.ge) _ := by
  obtain ⟨δ,pos,cov⟩ := gentle s
  apply h.step_joint_small s pos
  intro J j sm
  obtain ⟨B,t,q,rfl,f,e⟩ := cov J sm (r.thin.mono j.1)
  have hb : a ⊆ B.face := ha.trans (r.face.ge.trans q.face.le)
  have ht : a ⊆ t.val.face := hb.trans f.face.ge
  rw [b.skim_congr h r q j ha hb, ← b.atStep_showCell h f ht,
    Category.assoc, h.showCell_skim e f q, b.turn]
  exact (b.turn (.self _ j) _).symm

end Beam

universe v' u'

namespace Beam
variable {D : Type u'} [Category.{v'} D] {Y : Sight p D} {F : C ⥤ D}
variable (h : SightLaw X) (k : SightLaw Y) {a a' : Finset ℝ} {Z Z'}
  (b : Beam X a Z) (c : Beam Y a' Z')

@[reassoc]
theorem naturality (α : X.post F ⟶ Y) (z : F.obj Z ⟶ Z') (A : Plate) (ha ha')
    (nat : ∀ (s : p.Plays) hs hs' (I), s.val.face = A.face →
      F.map (b.atStep s hs I) ≫ α.app (.step s I) = z ≫ c.atStep s hs' I) :
    F.map (b.fill h A ha) ≫ α.app (.cell A) = z ≫ c.fill k A ha' := by
  apply k.joint (.small _ one_pos)
  intro B ab e _ i
  obtain ⟨t,f⟩ := i.exists_thick p
  rw [Category.assoc, Category.assoc, ← α.nat_act,
    c.fill_act_small k ab i t f ha' (ha'.trans (e.le.trans f.face.ge))]
  have st := f.face.trans e.symm
  rw [View.post_act, ← Functor.map_comp_assoc,
    b.fill_act_small h ab i t f ha (ha.trans st.ge),
    Functor.map_comp_assoc, ← View.post_showCell, α.nat_showCell,
    ← Category.assoc, nat t _ (ha'.trans st.ge) _ st, Category.assoc]

@[reassoc]
theorem pre_fill {a' : Finset ℝ} {Z''} (c : Beam X a' Z'') (z : Z ⟶ Z'') (A : Plate) (ha ha')
    (nat : ∀ (s : p.Plays) hs hs' (I), s.val.face = A.face →
      z ≫ c.atStep s hs' I = b.atStep s hs I) :
    z ≫ c.fill h A ha' = b.fill h A ha := by
  refine Eq.trans (b.naturality (F := 𝟭 C) h h c (𝟙 X) z A ha ha'
    (fun s hs hs' I e ↦ ?_)).symm ?_
  · exact (Category.comp_id _).trans (nat s hs hs' I e).symm
  · exact Category.comp_id _

end Beam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
