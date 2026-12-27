module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Meter.Burst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed

/-!
# Working with still estimates

Base tools for the long hop proof. In particular a fixed-root,
subcritical insertion family affords fast sections from its stars
back to its singleton.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

open Stars Real SharedCat CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]

namespace Meter

variable {I : Type} {m : Meter C}
variable {Y Z : I → C} {d : I → ℝ} {f : ∀ i, Y i ⟶ Z i}

/-- Finite case split for estimates. -/
lemma Good.finite [m.Lawful] {T : Type} (s : Finset T) (g : I → T) (hs : ∀ i, g i ∈ s)
    (h : ∀ t ∈ s, ∀ {J : Type} (p : J → I), (∀ j, g (p j) = t) →
      m.Good (fun j => d (p j)) (fun j => f (p j))) :
    m.Good d f := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    exact (Good.zero d (m := m) (X := Y) (Y := Z)).congr
      (fun i => (Finset.notMem_empty _ (hs i)).elim)
  | insert t s _ ih =>
    apply Good.cases (fun i => g i = t) (h t (Finset.mem_insert_self ..) _ Subtype.property)
    exact ih (fun i => g i)
      (fun i => (Finset.mem_insert.mp (hs i)).resolve_left i.2)
      (fun t ht _ p => h t (Finset.mem_insert_of_mem ht) (Subtype.val ∘ p))

namespace Drive

variable [FDel C] (D : m.Drive)

/-- For the fixed-root estimates we'll ask for each good estimate
to hold at Quick delay zero. -/
abbrev rapid : Meter C where
  Good d := D.Quick d 0
  Thin := m.Thin

lemma relax (h : D.rapid.Split d f) : m.Split d f :=
  let ⟨g, q, e⟩ := h
  ⟨g,D.good q,e⟩

lemma split_cases (p : I → Prop)
    (h : D.rapid.Split (fun i : Subtype p => d i) (fun i => f i))
    (k : D.rapid.Split (fun i : {i // ¬p i} => d i) (fun i => f i)) :
    D.rapid.Split d f := by
  classical
  obtain ⟨l,hl,el⟩ := h
  obtain ⟨r,hr,er⟩ := k
  refine ⟨fun i => if h : p i then l ⟨i,h⟩ else r ⟨i,h⟩, D.cases p
    (hl.congr fun i => by rw [_root_.dite_eq_left i.2])
    (hr.congr fun i => by rw [_root_.dite_eq_right i.2]),fun i => ?_⟩
  dsimp only
  split
  next h => exact el ⟨i,h⟩
  next h => exact er ⟨i,h⟩

lemma split_fin {T : Type} (s : Finset T) (g : I → T) (hs : ∀ i, g i ∈ s)
    (h : ∀ (t : T) {J : Type} (p : J → I), (∀ j, g (p j) = t) →
      D.rapid.Split (fun j => d (p j)) (fun j => f (p j))) :
    D.rapid.Split d f := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have q i := Finset.notMem_empty _ (hs i)
    exact ⟨fun _ => 0,D.empty q,fun i => (q i).elim⟩
  | insert t s _ ih =>
    apply D.split_cases (fun i => g i = t) (h t _ Subtype.property)
    exact ih (fun i => g i)
      (fun i => (Finset.mem_insert.mp (hs i)).resolve_left i.2)
      (fun t _ p => h t (Subtype.val ∘ p))

end Drive

end Meter

namespace Court

variable {ι : Type}

/-- Short-system assumptions for hops, on a finite court. -/
structure Ready [FDel C] {m : Meter C} (K : Court ι) (D : m.Drive)
    (X : K.Star ⥤ C) (n : ℕ) : Prop where
  timed : Timed X
  subdivision : Subdivision X
  still : Still D.rapid X K.b n

variable {K : Court ι} [FDel C] {m : Meter C} {D : m.Drive} {X : K.Star ⥤ C} {n : ℕ}

lemma Ready.slow (r : K.Ready D X n) : Still m X K.b n where
  stay hd _ _ _ hA hB root f := D.good (r.still.stay hd hA hB root f)
  split hd _ _ _ hA hB w f := D.relax (r.still.split hd hA hB w f)
  join hd _ k :=
    let ⟨l,z,hl,hz,e⟩ := r.still.join hd k
    ⟨l,z,D.good hl,D.good hz,e⟩
  remove hd _ _ e he :=
    let ⟨R,h,q⟩ := r.still.remove hd e he
    ⟨R,fun _ _ _ a => D.good (h _ _ _ a),q⟩
  activate hd _ _ e he _ _ f := D.relax (r.still.activate hd e he f)

/-! ### Singletons -/

abbrev Vert (K : Court ι) := ↥K.V

lemma mono (w : Unit → Window) : K.base.palette.good w :=
  ⟨w (), rfl⟩

lemma singleton_no_leaf {v : K.Vert} {i : ι} (h : (Aster.single (G := Unit) v.val).Leaf i) :
    False := h.2 (Finset.mem_singleton.mp h.1)

def single (v : K.Vert) : K.Star :=
  ⟨Aster.single v,
   ⟨fun _ hi => Finset.mem_singleton.mp hi ▸ v.2, fun _ => mono _⟩,
   fun _ hi => (singleton_no_leaf (v := v) hi).elim⟩

lemma single_le {v : K.Vert} {A : K.Star} (h : v.val ∈ A.val.face) :
    single v ≤ A :=
  ⟨Finset.singleton_subset_iff.mpr h, fun _ x =>
    ⟨fun _ hi => x.1 _ (Finset.singleton_subset_iff.mpr h hi),
      fun _ hi => (singleton_no_leaf (v := v) hi).elim⟩⟩

lemma single_ctrl (v : K.Vert) (c d) : Aster.Ctrl c d (single v).val :=
  fun _ hi => (singleton_no_leaf (v := v) hi).elim

variable [LinearOrder ι]

def leaves (A : K.Star) : Finset ι := A.val.face.erase A.val.root

lemma mem_leaves {i : ι} {A : K.Star} : i ∈ leaves A ↔ A.val.Leaf i :=
  Finset.mem_erase.trans and_comm

lemma planted {A : K.Star} {v : K.Vert} {s : Finset ι} (hs : s ⊆ leaves A) {i}
    (h : ((single v).val.put A.val.wind s).Leaf i) :
    A.val.Leaf i ∧ ((single v).val.put A.val.wind s).wind i = A.val.wind i := by
  have hi := ((Aster.mem_put ..).mp h.1).resolve_left fun m => h.2 (Finset.mem_singleton.mp m)
  rw [Aster.put_wind,_root_.ite_eq_left hi]
  exact ⟨mem_leaves.mp (hs hi), rfl⟩

/-- Restriction of a star to any subset of the leaves, organised as
an insertion cube based at the root. The top corner agrees with the
original star on windows at leaves (not necessarily elsewhere). -/
def sow (A : K.Star) (v : K.Vert) (hv : A.val.root = v)
    {J : Finset ι} (hJ : leaves A = J) :
    Insertion K.short J where
  base := (single v).val
  w := A.val.wind
  disjoint := by
    rw [← hJ]
    exact Finset.disjoint_singleton_left.mpr fun m => (mem_leaves.mp m).2 hv.symm
  good s hs := by
    have l : s ⊆ leaves A := hJ.symm ▸ hs
    refine ⟨⟨fun i hi => ?_, fun _ => mono _⟩, fun i hi => ?_⟩
    · rcases (Aster.mem_put ..).mp hi with m|m
      · exact (single v).property.1.1 m
      exact A.property.1.1 (mem_leaves.mp (l m)).1
    rw [(planted l hi).2]
    exact A.property.2 _ (planted l hi).1

lemma sown_le {A : K.Star} {v : K.Vert} {J}
    (hv : A.val.root = v) (hJ : leaves A = J) :
    let S := (sow A v hv hJ).stars.obj ⟨J,le_rfl⟩
    A ≤ S ∧ S ≤ A := by
  intro S
  have face : S.val.face = A.val.face := by
    change ((single v).val.put A.val.wind J).face = _
    rw [Aster.put_face,← hJ]
    change {v.val} ∪ A.val.face.erase _ = _
    rw [← hv, Finset.singleton_union, Finset.insert_erase A.val.root_mem]
  constructor
  · refine Aster.le_root face.ge hv ?_
    intro i hi
    change ((single v).val.put A.val.wind J).wind i ≤ _
    rw [Aster.put_wind,← hJ,_root_.ite_eq_left (mem_leaves.mpr hi)]
  · refine Aster.le_root face.le hv.symm (fun i hi => ?_)
    exact (planted hJ.ge hi).2.ge

omit [LinearOrder ι] in
def Light (A : K.Star) : Prop :=
  ∀ i, A.val.Leaf i → (A.val.wind i ()).mass ≤ K.b i/2

lemma Plan.sown (p : K.Plan) {d c} (hd : 0 ≤ d) (hc : p.c ≤ c)
    {A : K.Star} (hA : Aster.Ctrl c d A.val) (h : Light A)
    {v : K.Vert} {J} (hv : A.val.root = v) (hJ : leaves A = J) :
    Deficit K.b c d (sow A v hv hJ) where
  ctrl s := by
    intro i hi g
    have hs : s.val ⊆ leaves A := s.property.trans hJ.ge
    change Window.Ctrl _ _ (((single v).val.put A.val.wind s.val).wind i g)
    rw [(planted hs hi).2]
    exact hA i (planted hs hi).1 g
  const _ _ _ := rfl
  mass i hi := by
    have l : A.val.Leaf i := mem_leaves.mp (hJ.ge hi)
    exact p.deficit_range (A.property.1.1 l.1) hd hc (h _ l)

variable {I : Type}

/-- The fast section we will need on the subcritical side. -/
lemma Ready.fat (r : K.Ready D X n) (p : K.Plan) {d : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) {c} (hc : p.c ≤ c) {A : I → K.Star}
    (hA : ∀ i, Aster.Ctrl c (d i) (A i).val) (h : ∀ i, Light (A i))
    {v : K.Vert} (hv : ∀ i, (A i).val.root = v)
    (f : ∀ i, single v ⟶ A i) :
    D.rapid.Split d (fun i => X.map (f i)) := by
  apply D.split_fin K.V.powerset (fun i => leaves (A i)) (fun i =>
    Finset.mem_powerset.mpr (fun _ hl => (A i).property.1.1 (mem_leaves.mp hl).1))
  intro J W x hx
  let e w := sow (A (x w)) v (hv _) (hx w)
  let t : Subsets J := ⟨J,le_rfl⟩
  let k : (⟨∅,Finset.empty_subset J⟩ : Subsets J) ⟶ t := homOfLE (Finset.empty_subset _)
  let F (w : W) : single v ⟶ (e w).stars.obj t := (e w).stars.map k
  have he w := p.sown (hd _) hc (hA _) (h _) (hv _) (hx w)
  have fq : D.rapid.Split (fun w => d (x w)) (fun w => X.map (F w)) :=
    r.still.activate (fun w => hd (x w)) e he k
  obtain ⟨g,qg,hg⟩ := fq
  let R (w : W) : A (x w) ⟶ (e w).stars.obj t :=
    homOfLE (sown_le (hv _) (hx w)).1
  refine ⟨_, D.comp_left (r.still.stay (fun w => hd (x w)) (fun _ => hA _)
    (fun w => (he w).ctrl t) (fun _ => hv _) R) qg, fun w => ?_⟩
  let S : (e w).stars.obj t ⟶ A (x w) := homOfLE (sown_le (hv _) (hx w)).2
  change (X.map (R w) ≫ g w) ≫ X.map (F w ≫ S) = _
  have eqn : g w ≫ X.map (F w) = 𝟙 _ := hg w
  rw [X.map_comp,Category.assoc,← Category.assoc (g w),eqn,Category.id_comp,← X.map_comp]
  exact X.map_id _

end Court
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope
