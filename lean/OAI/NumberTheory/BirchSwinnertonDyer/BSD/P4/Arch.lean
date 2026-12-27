module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Finite

/-! # The archive after inverting cutoff transitions: arrows

Static analytic realizations of Shore morphisms on the Laurent spaces
and Y quotients. Arrows on Y are defined even for morphisms respecting
no finite band allowances; the functoriality rule uses allowances on
just the postcomposed morphism.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Depth P2 P3.Vol Log Wide Shore

variable {R : Realization} {X Y Z : Shore R} {q r r' : ℝ}
    {f f' : X ⟶ Y} {g : Y ⟶ Z}
    {m : X.sea q ⟶ Y.sea r}

local notation "Places" => Place ℚ

variable {s t : Finset Places} {a b c : Pole Places}

namespace Shore.Hom

/-- The morphism is free to act on Y: it respects the pole
allowances at the finite places outside s. -/
@[expose]
def Free (f : X ⟶ Y) (s : Finset Places) (a b : Pole Places) : Prop :=
  ∀ p : Nat.Primes, Place.finite p ∉ s →
    f.Allows p (-a (.finite p)) (-b (.finite p))

lemma Rep.free_iff (h : f.Rep m) : f.Free s a b ↔ m.AllowsOff s a b := by
  constructor
  · intro k v i l
    cases v with
    | infinite => exact (l rfl).elim
    | finite p => exact (k p i).atRep h
  · intro k p i
    exact h.allows.mpr (k i (finite_ne_arch _))

namespace Free

lemma atRep (h : f.Free s a b) (e : f.Rep m) : m.AllowsOff s a b :=
  e.free_iff.mp h

lemma enlarge (h : f.Free s a b) (e : s ⊆ t) : f.Free t a b :=
  fun _ i => h _ (mt (@e _) i)

lemma id : Free (𝟙 X) s a a := fun _ _ => .id le_rfl

lemma comp (h : f.Free s a b) (k : g.Free s b c) : (f ≫ g).Free s a c :=
  fun _ i => (h _ i).comp (k _ i)

lemma zero : Free (0 : X ⟶ Y) s a b := fun _ _ => .zero

lemma add (h : f.Free s a b) (k : f'.Free s a b) : (f+f').Free s a b :=
  fun _ i => (h _ i).add (k _ i)

lemma neg (h : f.Free s a b) : (-f).Free s a b := fun _ i => (h _ i).neg

lemma sub (h : f.Free s a b) (k : f'.Free s a b) : (f-f').Free s a b :=
  fun _ i => (h _ i).sub (k _ i)

lemma sum {I : Type*} {t : Finset I} {f : I → (X ⟶ Y)} (h : ∀ i ∈ t, (f i).Free s a b) :
    (∑ i ∈ t, f i).Free s a b :=
  fun _ i => .sum (fun j e => h j e _ i)

end Free

lemma free_zero_iff :
    f.Free s 0 0 ↔ f.In {p | Place.finite p ∈ s} := by
  simp [Free,In]

lemma reaches_nonneg (f : X ⟶ Y) (q) : ∃ r : ℝ, 0 ≤ r ∧ f.Reaches q r := by
  obtain ⟨r,h⟩ := f.reaches q
  exact ⟨max 0 r,le_max_left ..,h.post (le_max_right ..)⟩

end Shore.Hom

namespace OpenPort

lemma rise_off (X : Shore R) (h : q ≤ r) :
    (X.rise h).AllowsOff s a a :=
  Hom.Free.id.atRep (Hom.Rep.rise X h)

/-! ## Laurent -/

section
variable (v : Places)

@[simp]
lemma riseL_refl (X : Shore R) (q) : riseL X v (le_refl q) = 𝟙 _ := by simp [riseL]

@[reassoc]
lemma riseL_comp (X : Shore R) (h : q ≤ r) (k : r ≤ r') :
    riseL X v h ≫ riseL X v k = riseL X v (h.trans k) := by
  rw [riseL,riseL,← litLMap_comp,rise_rise]

lemma Good.riseL_iso (g : Good X) (hq : 0 ≤ q) (h : q ≤ r) :
    IsIso (riseL X v h) := by
  have := g.isoL q hq v
  have : IsIso (riseL X v hq ≫ riseL X v h) := by rw [riseL_comp]; exact g.isoL _ _ _
  exact IsIso.of_isIso_comp_left (riseL X v hq) _

private theorem archLMap_exists (f : X ⟶ Y) :
    ∃ A : archL X v ⟶ archL Y v,
      (Good Y → ∀ (r) (hr : 0 ≤ r) (m : X.sea 0 ⟶ Y.sea r), f.Rep m →
        A ≫ riseL Y v hr = litLMap v m) ∧
      (¬Good Y → A = 0) := by
  by_cases e : Good Y
  swap
  · exact ⟨0,fun w => (e w).elim,fun _ => rfl⟩
  obtain ⟨q,hq,a,ha⟩ := f.reaches_nonneg 0
  have := e.isoL q hq v
  refine ⟨litLMap v a ≫ inv (riseL Y v hq), ?_, fun h => (h e).elim⟩
  intro _ r hr m hm
  have k := le_max_right q r
  have i := le_max_left q r
  have := e.riseL_iso v hr k
  rw [← cancel_mono (riseL Y v k),Category.assoc,riseL_comp,
    ← riseL_comp v Y hq i,Category.assoc,IsIso.inv_hom_id_assoc]
  rw [riseL,riseL,← litLMap_comp,← litLMap_comp,(ha.post i).unique (hm.post k)]

/-- Static analytic realization on L (uses goodness of target;
taken zero otherwise). -/
def archLMap (f : X ⟶ Y) : archL X v ⟶ archL Y v :=
  (archLMap_exists v f).choose

lemma archL_bad (h : ¬Good Y) (f : X ⟶ Y) : archLMap v f = 0 :=
  (archLMap_exists v f).choose_spec.2 h

@[reassoc]
lemma archL_rule' (y : Good Y) (hr : 0 ≤ r) {m : X.sea 0 ⟶ Y.sea r} (h : f.Rep m) :
    archLMap v f ≫ riseL Y v hr = litLMap v m :=
  (archLMap_exists v f).choose_spec.1 y r hr m h

@[reassoc]
lemma archL_rule (y : Good Y) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : f.Rep m) :
    archLMap v f ≫ riseL Y v hr = riseL X v hq ≫ litLMap v m := by
  rw [archL_rule' v y hr (h.pre hq),litLMap_comp]

lemma archL_eq (y : Good Y) {m : X.sea 0 ⟶ Y.sea 0} (h : f.Rep m) :
    archLMap v f = litLMap v m := by
  simpa using archL_rule' v y le_rfl h

lemma archLMap_id (x : Good X) : archLMap v (𝟙 X) = 𝟙 _ :=
  (archL_eq v x (Hom.Rep.id ..)).trans (litLMap_id ..)

@[reassoc]
lemma archLMap_comp (y : Good Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    archLMap v (f ≫ g) = archLMap v f ≫ archLMap v g := by
  by_cases z : Good Z
  swap
  · simp [archL_bad _ z]
  obtain ⟨q,hq,m,h⟩ := f.reaches_nonneg 0
  obtain ⟨r,hr,n,k⟩ := g.reaches_nonneg q
  have := z.isoL r hr v
  rw [← cancel_mono (riseL Z v hr),Category.assoc,
    archL_rule' v z hr (h.comp k),litLMap_comp,
    archL_rule v z hq hr k,archL_rule'_assoc v y hq h]

lemma archLMap_add (f g : X ⟶ Y) :
    archLMap v (f+g) = archLMap v f + archLMap v g := by
  by_cases y : Good Y
  swap
  · simp [archL_bad _ y]
  obtain ⟨q,hq,i⟩ := f.reaches_nonneg 0
  obtain ⟨r,_,j⟩ := g.reaches_nonneg 0
  have a := (i.post (le_max_left q r)).spec
  have b := (j.post (le_max_right q r)).spec
  have e := hq.trans (le_max_left q r)
  have := y.isoL _ e v
  rw [← cancel_mono (riseL Y v e),Preadditive.add_comp,
    archL_rule' v y e (a.add b),archL_rule' v y e a,archL_rule' v y e b,
    litLMap_add]

@[expose] def archLAdd : (X ⟶ Y) →+ (archL X v ⟶ archL Y v) :=
  AddMonoidHom.mk' _ (archLMap_add v)

@[simp] lemma archLMap_zero : archLMap v (0 : X ⟶ Y) = 0 := map_zero (archLAdd v ..)

@[simp] lemma archLMap_neg (f : X ⟶ Y) : archLMap v (-f) = -archLMap v f :=
  map_neg (archLAdd ..) _

lemma archLMap_sub (f g : X ⟶ Y) : archLMap v (f-g) = archLMap v f - archLMap v g :=
  map_sub (archLAdd ..) ..

lemma archLMap_sum {I : Type*} (t : Finset I) (f : I → (X ⟶ Y)) :
    archLMap v (∑ i ∈ t, f i) = ∑ i ∈ t, archLMap v (f i) :=
  map_sum (archLAdd ..) ..

end

/-! ### Comparison with Betti -/

abbrev archBetti (X : Shore R) := (lit R.W).obj X.B

abbrev archBettiMap (f : X ⟶ Y) : archBetti X ⟶ archBetti Y :=
  (lit R.W).map f.betti

abbrev litBeta (X : Shore R) (q) :
    litL (X.sea q) arch ⟶ archBetti X :=
  (lit R.W).map (X.beta q)

abbrev archBeta (X : Shore R) := litBeta X 0

@[reassoc]
lemma litBeta_natural (h : f.Rep m) :
    litBeta X q ≫ archBettiMap f =
      litLMap arch m ≫ litBeta Y r := by
  unfold litBeta litLMap archBettiMap
  rw [← Functor.map_comp,← Functor.map_comp,h.beta]

@[reassoc]
lemma riseL_beta (X : Shore R) (h : q ≤ r) :
    riseL X arch h ≫ litBeta X r = litBeta X q := by
  unfold riseL litLMap litBeta
  rw [← Functor.map_comp,rise_beta]

@[reassoc]
lemma archBeta_natural (y : Good Y) (f : X ⟶ Y) :
    archBeta X ≫ archBettiMap f =
      archLMap arch f ≫ archBeta Y := by
  obtain ⟨r,hr,m,h⟩ := f.reaches_nonneg 0
  rw [archBeta,archBeta,litBeta_natural h,← riseL_beta Y hr,archL_rule'_assoc _ y _ h]

/-! ## Y -/

abbrev archProj (X : Shore R) (s : Finset Places) (a) (hs : arch ∈ s) (v : s) :
    archL X v ⟶ archY X s a hs :=
  litProj (X.sea 0) s a hs v

abbrev archSec (X : Shore R) (s : Finset Places) (a) (hs : arch ∈ s) (v : s) :
    archY X s a hs ⟶ archL X v :=
  litSec (X.sea 0) s a hs v

variable (s a b) (hs : arch ∈ s)

@[reassoc]
lemma rise_proj (X : Shore R) (h : q ≤ r) (v : s) :
    litProj (X.sea q) s a hs v ≫ riseY X s a hs h =
    riseL X v h ≫ litProj (X.sea r) s a hs v :=
  litProj_map hs (rise_off X h) v

@[simp]
lemma riseY_refl (X : Shore R) (q) : riseY X s a hs (le_refl q) = 𝟙 _ := by simp [riseY]

@[reassoc]
lemma riseY_comp (X : Shore R) (h : q ≤ r) (k : r ≤ r') :
    riseY X s a hs h ≫ riseY X s a hs k = riseY X s a hs (h.trans k) := by
  unfold riseY
  rw [litYMap_comp hs (rise_off X k),rise_rise]

lemma Good.riseY_iso (g : Good X) (hq : 0 ≤ q) (h : q ≤ r) :
    IsIso (riseY X s a hs h) := by
  have := g.isoY q hq s hs a
  have : IsIso (riseY X s a hs hq ≫ riseY X s a hs h) := by
    rw [riseY_comp]; exact g.isoY ..
  exact IsIso.of_isIso_comp_left (riseY X s a hs hq) _

/-- Static analytic realization on Y (does not need allowance,
but functoriality does). -/
def archYMap (f : X ⟶ Y) : archY X s a hs ⟶ archY Y s b hs :=
  ∑ v : s, archSec X s a hs v ≫ archLMap v f ≫ archProj Y s b hs v

lemma archY_sum (f : X ⟶ Y) :
    archYMap s a b hs f =
    ∑ v : s, archSec X s a hs v ≫ archLMap v f ≫ archProj Y s b hs v :=
  by unfold archYMap; rfl

lemma archY_bad (h : ¬Good Y) (f : X ⟶ Y) : archYMap s a b hs f = 0 := by
  simp [archY_sum,archL_bad _ h]

lemma archYMap_add (f g : X ⟶ Y) :
    archYMap s a b hs (f+g) = archYMap s a b hs f + archYMap s a b hs g := by
  simp only [archY_sum,archLMap_add,Preadditive.add_comp,Preadditive.comp_add,
    Finset.sum_add_distrib]

@[expose] def archYAdd : (X ⟶ Y) →+ (archY X s a hs ⟶ archY Y s b hs) :=
  AddMonoidHom.mk' _ (archYMap_add s a b hs)

@[simp] lemma archYMap_zero : archYMap s a b hs (0 : X ⟶ Y) = 0 := map_zero (archYAdd s a b hs ..)

@[simp] lemma archYMap_neg (f : X ⟶ Y) : archYMap s a b hs (-f) = -archYMap s a b hs f :=
  map_neg (archYAdd ..) _

lemma archYMap_sub (f g : X ⟶ Y) : archYMap s a b hs (f-g) = archYMap s a b hs f - archYMap s a b hs g :=
  map_sub (archYAdd ..) ..

lemma archYMap_sum {I : Type*} (t : Finset I) (f : I → (X ⟶ Y)) :
    archYMap s a b hs (∑ i ∈ t, f i) = ∑ i ∈ t, archYMap s a b hs (f i) :=
  map_sum (archYAdd ..) ..

@[reassoc]
lemma archY_rule' (y : Good Y) (hr : 0 ≤ r) {m : X.sea 0 ⟶ Y.sea r} (h : f.Rep m) :
    archYMap s a b hs f ≫ riseY Y s b hs hr = litYMap s a b hs m := by
  rw [archY_sum,Preadditive.sum_comp,litY_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Category.assoc,Category.assoc,archProj,rise_proj,archL_rule'_assoc _ y hr h]

lemma archY_eq (y : Good Y) {m : X.sea 0 ⟶ Y.sea 0} (h : f.Rep m) :
    archYMap s a b hs f = litYMap s a b hs m := by
  simpa using archY_rule' s a b hs y le_rfl h

lemma archYMap_id (x : Good X) : archYMap s a a hs (𝟙 X) = 𝟙 _ :=
  (archY_eq s a a hs x (Hom.Rep.id ..)).trans (litYMap_id ..)

variable {s a b}

@[reassoc]
lemma archY_rule (y : Good Y) (hf : f.Free s a b) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : f.Rep m) :
    archYMap s a b hs f ≫ riseY Y s b hs hr =
    riseY X s a hs hq ≫ litYMap s a b hs m := by
  rw [archY_rule' s a b hs y hr (h.pre hq),riseY,litYMap_comp hs (hf.atRep h)]

@[reassoc]
lemma archProj_map (hf : f.Free s a b) (v : s) :
    archProj X s a hs v ≫ archYMap s a b hs f =
    archLMap v f ≫ archProj Y s b hs v := by
  by_cases y : Good Y
  swap
  · rw [archY_bad _ _ _ _ y,archL_bad _ y]; simp
  obtain ⟨r,hr,m,h⟩ := f.reaches_nonneg 0
  have := y.isoY r hr s hs b
  unfold archProj
  rw [← cancel_mono (riseY Y s b hs hr),Category.assoc,Category.assoc,
    archY_rule' s a b hs y hr h,litProj_map hs (hf.atRep h),rise_proj,
    archL_rule'_assoc _ y hr h]

@[reassoc]
lemma archYMap_comp (y : Good Y) (hg : g.Free s b c) (a) (f : X ⟶ Y) :
    archYMap s a c hs (f ≫ g) =
    archYMap s a b hs f ≫ archYMap s b c hs g := by
  rw [archY_sum,archY_sum s a b hs,Preadditive.sum_comp]
  simp_rw [archLMap_comp _ y,Category.assoc,archProj_map hs hg]

end OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
