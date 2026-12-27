module
public import Mathlib.CategoryTheory.EpiMono

/-!
# Comparing arrows given through zigzags

We use a zigzag
```
X ➞ Gate ⬅ Mid ➞ Lock ⬅ Y
```
to specify a condition on an arrow X ⟶ Y (when the backwards arrows
are monic, there is at most one). The condition is preserved by
functors; for naturality, give a square between zigzags.
No chain-complex representatives are needed: the application
will use sections (and their boundary maps for some comparisons).


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4



open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- Four-arrow zigzag. -/
structure Zig (X Y : C) where
  Gate : C
  Mid : C
  Lock : C
  enter : X ⟶ Gate
  gate : Mid ⟶ Gate
  lock : Mid ⟶ Lock
  check : Y ⟶ Lock


namespace Zig

variable {W X Y Z : C}

/-- Arrow through a zigzag. -/
def Through (a : Zig X Y) (f : X ⟶ Y) : Prop :=
  ∃ t : X ⟶ a.Mid, t ≫ a.gate = a.enter ∧ t ≫ a.lock = f ≫ a.check

/-- Square of zigzags. -/
def Sq (a : Zig X Y) (b : Zig W Z) (p : X ⟶ W) (q : Y ⟶ Z) : Prop :=
  ∃ (e : a.Gate ⟶ b.Gate) (s : a.Mid ⟶ b.Mid) (g : a.Lock ⟶ b.Lock),
    a.enter ≫ e = p ≫ b.enter ∧ a.gate ≫ e = s ≫ b.gate ∧
    a.lock ≫ g = s ≫ b.lock ∧ a.check ≫ g = q ≫ b.check


section
variable (a : Zig X Y)

lemma through_iff [IsIso a.gate] (f : X ⟶ Y) : a.Through f ↔
    f ≫ a.check = a.enter ≫ inv a.gate ≫ a.lock := by
  constructor
  · rintro ⟨t, te, tl⟩
    rw [← tl, ← te, Category.assoc, IsIso.hom_inv_id_assoc]
  · intro h
    exact ⟨a.enter ≫ inv a.gate, by simp, by rw [h,Category.assoc]⟩

/-- To get an arrow through the zigzag, it's enough to split the
problem at the mid-point. Invert the gate; cross the lock at all
inputs. -/
lemma exists_through (openGate : IsIso a.gate)
    (last : ∃ h, h ≫ a.check = a.lock) : ∃ f, a.Through f := by
  obtain ⟨t, ht⟩ := last
  refine ⟨a.enter ≫ inv a.gate ≫ t, (a.through_iff _).mpr ?_⟩
  rw [Category.assoc,Category.assoc,ht]


def map (F : C ⥤ D) : Zig (F.obj X) (F.obj Y) where
  Gate := F.obj a.Gate
  Mid := F.obj a.Mid
  Lock := F.obj a.Lock
  enter := F.map a.enter
  gate := F.map a.gate
  lock := F.map a.lock
  check := F.map a.check

lemma sq_id : Sq a a (𝟙 X) (𝟙 Y) :=
  ⟨𝟙 _,𝟙 _,𝟙 _,by simp⟩
end

variable {a : Zig X Y} {b : Zig W Z}
variable {p : X ⟶ W} {q : Y ⟶ Z} {f : X ⟶ Y} {g : W ⟶ Z}

lemma Through.map (h : a.Through f) (F : C ⥤ D) :
    (a.map F).Through (F.map f) := by
  obtain ⟨t, te, tl⟩ := h
  exact ⟨F.map t,
    (F.map_comp ..).symm.trans (congrArg F.map te),
    (F.map_comp ..).symm.trans ((congrArg F.map tl).trans (F.map_comp ..))⟩

namespace Sq

lemma map (h : a.Sq b p q) (F : C ⥤ D) :
    (a.map F).Sq (b.map F) (F.map p) (F.map q) := by
  obtain ⟨e,s,t,h1,h2,h3,h4⟩ := h
  refine ⟨F.map e, F.map s, F.map t, ?_⟩
  simp only [Zig.map, ← F.map_comp, h1, h2, h3, h4, and_self]

lemma comp {W' Z'} {c : Zig W' Z'} {p' q'}
    (h : a.Sq b p q) (h' : b.Sq c p' q') :
    a.Sq c (p ≫ p') (q ≫ q') := by
  obtain ⟨e,s,t,h1,h2,h3,h4⟩ := h
  obtain ⟨e',s',t',k1,k2,k3,k4⟩ := h'
  refine ⟨e ≫ e',s ≫ s',t ≫ t',?_,?_,?_,?_⟩
  · rw [← Category.assoc,h1,Category.assoc,k1,Category.assoc]
  · rw [← Category.assoc,h2,Category.assoc,k2,Category.assoc]
  · rw [← Category.assoc,h3,Category.assoc,k3,Category.assoc]
  · rw [← Category.assoc,h4,Category.assoc,k4,Category.assoc]


private lemma at_input (h : a.Sq b p q) (hf : a.Through f) :
    ∃ t, t ≫ b.gate = p ≫ b.enter ∧ t ≫ b.lock = f ≫ q ≫ b.check := by
  obtain ⟨e,s,w,h1,h2,h3,h4⟩ := h
  obtain ⟨t,te,tl⟩ := hf
  exact ⟨t ≫ s,
    by rw [Category.assoc,← h2,← Category.assoc,te,h1],
    by rw [Category.assoc,← h3,← Category.assoc,tl,Category.assoc,h4]⟩

/-- Intertwining after the last check. -/
lemma checked (h : a.Sq b p q) (hf : a.Through f) (hg : b.Through g)
    (gate : Mono b.gate) :
    f ≫ q ≫ b.check = p ≫ g ≫ b.check := by
  obtain ⟨t, te, tl⟩ := h.at_input hf
  obtain ⟨s, se, sl⟩ := hg
  have e : t = p ≫ s := by rw [← cancel_mono b.gate,te,Category.assoc,se]
  rw [← tl, e, Category.assoc,sl]

lemma checked_via {V} {r : Z ⟶ V} (h : a.Sq b p q) (hf : a.Through f) (hg : b.Through g)
    (gate : Mono b.gate) (fact : ∃ u, b.check ≫ u = r) :
    f ≫ q ≫ r = p ≫ g ≫ r := by
  obtain ⟨u,rfl⟩ := fact
  simpa using congrArg (· ≫ u) (h.checked hf hg gate)

/-- Naturality. -/
lemma comm (h : a.Sq b p q) (hf : a.Through f) (hg : b.Through g)
    (gate : Mono b.gate) (check : Mono b.check) :
    f ≫ q = p ≫ g := by
  rw [← cancel_mono b.check, Category.assoc, Category.assoc, h.checked hf hg gate]

/-- Relating formulas across quotients (e.g. bands). -/
lemma descend (h : a.Sq b p q) (hf : a.Through f) (e : f ≫ q = p ≫ g)
    (epi : Epi p) (gate : IsIso b.gate) :
    b.Through g := by
  obtain ⟨t, te, tl⟩ := h.at_input hf
  rw [b.through_iff, ← cancel_epi p, ← Category.assoc, ← e, Category.assoc, ← tl,
    ← Category.assoc, ← te, Category.assoc, IsIso.hom_inv_id_assoc]

end Sq

lemma Through.unique {f' : X ⟶ Y} (h : a.Through f) (h' : a.Through f')
    (gate : Mono a.gate) (check : Mono a.check) :
    f = f' := by simpa using a.sq_id.comm h h' gate check

end Zig

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
