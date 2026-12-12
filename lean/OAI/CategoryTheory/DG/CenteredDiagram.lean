import OAI.CategoryTheory.DG.FixedSlots
import OAI.CategoryTheory.DG.PathRepresentations

/-!
Unit and splitting data on centered strings encode the doubled algebra diagram and its modules.
-/

namespace OAI.CategoryTheory.DG.CenteredDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Functor
open RepLift RepLift.CenteredString

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {m : Bool} {V W : Type}
  {A : CenteredString false V ⥤ D} {M : CenteredString m V ⥤ D}
  {A' : CenteredString false W ⥤ D} {M' : CenteredString m W ⥤ D}

/-- The value at a plain vertex is the tensor unit. -/
structure UnitData (A : CenteredString false V ⥤ D) where
  unit (v) : A.obj (start v) ⟶ 𝟙_ D
  iso_unit (v) : IsIso (unit v)

instance (P : UnitData A) (v) : IsIso (P.unit v) := P.iso_unit v

structure SplitData (A : CenteredString false V ⥤ D) (M : CenteredString m V ⥤ D) where
  split {x l r} (p : Split x l r) : M.obj x ⟶ A.obj l ⊗ M.obj r
  nat {x l r x' l' r'} {p : Split x l r} {p' : Split x' l' r'} {i f g}
    (e : p.Fits p' i f g) :
      M.map i ≫ split p' = split p ≫ (A.map f ⊗ₘ M.map g)

attribute [reassoc] SplitData.nat

namespace SplitData

def left (R : SplitData A M) (T : SplitData A A)
    {x ab a b d} (p : Split x ab d) (q : Split ab a b) :
    M.obj x ⟶ A.obj a ⊗ (A.obj b ⊗ M.obj d) :=
  R.split p ≫ T.split q ▷ M.obj d ≫ (α_ _ _ _).hom

def right (R : SplitData A M)
    {x a b d bd} (r : Split x a bd) (s : Split bd b d) :
    M.obj x ⟶ A.obj a ⊗ (A.obj b ⊗ M.obj d) :=
  R.split r ≫ A.obj a ◁ R.split s

def Assoc (R : SplitData A M) (T : SplitData A A) : Prop :=
  ∀ ⦃x ab a b d bd⦄ (p : Split x ab d) (q : Split ab a b)
    (r : Split x a bd) (s : Split bd b d),
    R.left T p q = R.right r s

def Start (R : SplitData A M) (P : UnitData A) : Prop :=
  ∀ ⦃x v⦄ (p : Split x (start v) x),
    R.split p ≫ P.unit v ▷ M.obj x = (λ_ _).inv

def Finish (T : SplitData A A) (P : UnitData A) : Prop :=
  ∀ ⦃x v⦄ (p : Split x x (start v)),
    T.split p ≫ A.obj x ◁ P.unit v = (ρ_ _).inv

end SplitData

structure AlgebraData (A : CenteredString false V ⥤ D) where
  unitData : UnitData A
  splitData : SplitData A A
  start : splitData.Start unitData
  finish : splitData.Finish unitData
  assoc : splitData.Assoc splitData

/-- Module data. -/
structure ModuleData (F : AlgebraData A) (M : CenteredString m V ⥤ D) where
  splitData : SplitData A M
  start : splitData.Start F.unitData
  assoc : splitData.Assoc F.splitData

def AlgebraData.algebraDiagram (F : AlgebraData A) : AlgebraDiagram V D where
  obj x := A.obj (plain false x)
  map f := A.map (Path.plainHom f)
  split p := F.splitData.split (.of_vertexString _ _ p)
  unit := F.unitData.unit
  law := {
    map_id _ := A.map_id _
    map_comp f g := A.map_comp (Path.plainHom f) (Path.plainHom g)
    nat e := F.splitData.nat (.of_vertexString e)
    coassoc p q r s := F.assoc (.of_vertexString _ _ p) (.of_vertexString _ _ q)
      (.of_vertexString _ _ r) (.of_vertexString _ _ s)
    start x := F.start (.of_vertexString _ _ (.start x))
    finish x := F.finish (.of_vertexString _ _ (.finish x))
    normal := F.unitData.iso_unit
  }

variable {j : V → W}
  {a : A ⟶ relabel false j ⋙ A'} {n : M ⟶ relabel m j ⋙ M'}
  {F : AlgebraData A} {F' : AlgebraData A'}

def ModuleData.moduleDiagram (S : ModuleData F M) : ModuleDiagram F.algebraDiagram m where
  obj x := M.obj (plain m x)
  map f := M.map (Path.plainHom f)
  split p := S.splitData.split (.of_vertexString _ _ p)
  law := {
    map_id _ := M.map_id _
    map_comp f g := M.map_comp (Path.plainHom f) (Path.plainHom g)
    nat e := S.splitData.nat (.of_vertexString e)
    coassoc p q r s := S.assoc (.of_vertexString _ _ p) (.of_vertexString _ _ q)
      (.of_vertexString _ _ r) (.of_vertexString _ _ s)
    start x := S.start (.of_vertexString _ _ (.start x))
  }

def UnitData.Preserves (P : UnitData A) (P' : UnitData A') (a : A ⟶ relabel false j ⋙ A') : Prop :=
  ∀ v, a.app (start v) ≫ P'.unit (j v) = P.unit v

def SplitData.Preserves (R : SplitData A M) (R' : SplitData A' M')
    (a : A ⟶ relabel false j ⋙ A') (n : M ⟶ relabel m j ⋙ M') : Prop :=
  ∀ ⦃x l r⦄ (p : Split x l r),
    n.app x ≫ R'.split (p.relabel j) = R.split p ≫ (a.app l ⊗ₘ n.app r)

structure AlgebraData.Preserves (F : AlgebraData A) (F' : AlgebraData A')
    (a : A ⟶ relabel false j ⋙ A') :
    Prop where
  unit : F.unitData.Preserves F'.unitData a
  split : F.splitData.Preserves F'.splitData a a

def AlgebraData.Preserves.algebraDiagram (h : F.Preserves F' a) :
    AlgebraDiagram.Map j F.algebraDiagram F'.algebraDiagram where
  app x := a.app (plain false x)
  maps := ⟨fun f => a.naturality (Path.plainHom f),
    fun p => h.split (.of_vertexString _ _ p), h.unit⟩

def ModuleData.map {S : ModuleData F M} {S' : ModuleData F' M'}
    (h : F.Preserves F' a) (k : S.splitData.Preserves S'.splitData a n) :
    ModuleDiagram.Map h.algebraDiagram S.moduleDiagram S'.moduleDiagram where
  app x := n.app (plain m x)
  maps := ⟨fun f => n.naturality (Path.plainHom f),
    fun p => k (.of_vertexString _ _ p)⟩

namespace SplitData

@[reassoc]
theorem nat_left (R : SplitData A M)
    {x l r x' l'} {p : Split x l r} {p' : Split x' l' r} {i f}
    (e : p.Fits p' i f (𝟙 _)) :
    M.map i ≫ R.split p' = R.split p ≫ A.map f ▷ M.obj r := by
  rw [R.nat e, M.map_id]
  simp

theorem left_nat (R : SplitData A M) (T : SplitData A A)
    {x ab a b d x' ab' a'}
    {p : Split x ab d} {q : Split ab a b} {p' : Split x' ab' d} {q' : Split ab' a' b}
    {i f g}
    (u : p.Fits p' i f (𝟙 _)) (v : q.Fits q' f g (𝟙 _)) :
    M.map i ≫ R.left T p' q' =
      R.left T p q ≫ A.map g ▷ (A.obj b ⊗ M.obj d) := by
  unfold left
  rw [R.nat_left_assoc u, ← comp_whiskerRight_assoc, T.nat_left v, comp_whiskerRight_assoc]
  simp

theorem right_nat (R : SplitData A M)
    {x a b d bd x' a'}
    {r : Split x a bd} {r' : Split x' a' bd} {i g}
    (s : Split bd b d) (u : r.Fits r' i g (𝟙 _)) :
    M.map i ≫ R.right r' s =
      R.right r s ≫ A.map g ▷ (A.obj b ⊗ M.obj d) := by
  unfold right
  rw [R.nat_left_assoc u, assoc, whisker_exchange]

theorem start_assoc (R : SplitData A M) (T : SplitData A A)
    {P : UnitData A} (sr : R.Start P) (st : T.Start P)
    {x ab v b d bd} (p : Split x ab d) (q : Split ab (start v) b)
    (r : Split x (start v) bd) (s : Split bd b d) :
    R.left T p q = R.right r s := by
  obtain rfl := q.eq_remainder_of_base (start_base _)
  obtain rfl := r.eq_remainder_of_base (start_base _)
  unfold left right
  apply (cancel_mono (P.unit v ▷ (A.obj ab ⊗ M.obj d))).mp
  rw [assoc, assoc, assoc, whisker_exchange, ← assoc (R.split r), sr r]
  rw [← associator_naturality_left, ← comp_whiskerRight_assoc, st q]
  simp

variable {B : Type*} [Category* B] (π : D ⥤ B)

/-- To prove the associativity law, it suffices to check it under projection. Induct on the
first of three factors, using cartesian cancellation at c, cocartesian cancellation at e. -/
theorem assoc_lift (R : SplitData A M) (T : SplitData A A)
    {P : UnitData A} (sr : R.Start P) (st : T.Start P)
    (co : (recursion m V).PushCocartesian π M)
    (cart : ∀ {l : CenteredString false V} (h : CanPull l) (N : D),
        Cartesian π (A.map (pullStep h) ▷ N))
    (over : ∀ ⦃x ab a b d bd⦄ (p : Split x ab d) (q : Split ab a b)
      (r : Split x a bd) (s : Split bd b d),
      π.map (R.left T p q) = π.map (R.right r s)) : R.Assoc T := by
  intro x ab a b d bd p q r s
  induction a using (recursion false V).ind generalizing x ab with
  | base h =>
    obtain ⟨v, rfl⟩ := start_eq h
    exact start_assoc _ _ sr st p q r s
  | c h ih =>
    apply (cart h (A.obj b ⊗ M.obj d)).ext (over p q r s)
    rw [← left_nat _ _ (p.fits_c (q.C h)) (q.fits_c h), ← right_nat _ _ (r.fits_c h)]
    exact congrArg _ (ih _ _ _)
  | e h ih =>
    apply (co (r.E h)).ext (over p q r s)
    erw [left_nat _ _ (p.fits_e (q.E h)) (q.fits_e h), right_nat _ _ (r.fits_e h),
      ih _ _ (r.src h)]

private theorem finish_nat (T : SplitData A A) (P : UnitData A)
    {x v x'} {p : Split x x (start v)} {p' : Split x' x' (start v)} {f}
    (u : p.Fits p' f f (𝟙 _)) :
    A.map f ≫ T.split p' ≫ A.obj x' ◁ P.unit v =
      (T.split p ≫ A.obj x ◁ P.unit v) ≫ A.map f ▷ (𝟙_ D) := by
  rw [T.nat_left_assoc u, assoc, whisker_exchange]

private theorem start_finish (T : SplitData A A) {P : UnitData A} (st : T.Start P)
    {w v} (p : Split (start w) (start w) (start v)) :
    T.split p ≫ A.obj (start w) ◁ P.unit v = (ρ_ _).inv := by
  have h := p.eq_remainder_of_base (start_base w)
  obtain rfl : w = v := by
    exact (eqToHom h).preservesColor ⟨0, Nat.succ_pos _⟩
  apply (cancel_mono (P.unit w ▷ (𝟙_ D))).mp
  rw [assoc, whisker_exchange, ← assoc, st p]
  rw [← leftUnitor_inv_naturality, ← rightUnitor_inv_naturality, unitors_inv_equal]

theorem finish_lift (T : SplitData A A) {P : UnitData A} (st : T.Start P)
    (co : (recursion false V).PushCocartesian π A)
    (cart : ∀ {l : CenteredString false V} (h : CanPull l) (N : D),
        Cartesian π (A.map (pullStep h) ▷ N))
    (over : ∀ ⦃x v⦄ (p : Split x x (start v)),
      π.map (T.split p ≫ A.obj x ◁ P.unit v) = π.map (ρ_ _).inv) : T.Finish P := by
  intro x v p
  induction x using (recursion false V).ind with
  | base h =>
    obtain ⟨w, rfl⟩ := start_eq h
    exact start_finish T st p
  | c h ih =>
    apply (cart h (𝟙_ D)).ext (over p)
    erw [← finish_nat _ _ (p.fits_c h), ih]
    exact rightUnitor_inv_naturality _
  | e h ih =>
    apply (co h).ext (over p)
    erw [finish_nat _ _ (p.fits_e h), ih]
    exact (rightUnitor_inv_naturality _).symm

variable {P : UnitData A} {P' : UnitData A'}
    {R : SplitData A M} {R' : SplitData A' M'}

private theorem start_preserves (sr : R.Start P) (sr' : R'.Start P')
    (k : P.Preserves P' a) (n : M ⟶ relabel m j ⋙ M')
    {x v} (p : Split x (start v) x) :
    n.app x ≫ R'.split (p.relabel j) = R.split p ≫ (a.app (start v) ⊗ₘ n.app x) := by
  apply (cancel_mono (P'.unit (j v) ▷ (relabel m j ⋙ M').obj x)).mp
  erw [assoc, sr' (v := j v) (p.relabel j), assoc, tensorHom_def, assoc, whisker_exchange,
    ← comp_whiskerRight_assoc, k, ← assoc, sr]
  exact leftUnitor_inv_naturality _

private theorem preserves_nat_l (R' : SplitData A' M') (n : M ⟶ relabel m j ⋙ M')
    {x l r x' l'} {p : Split x l r} {p' : Split x' l' r} {i f}
    (u : p.Fits p' i f (𝟙 _)) :
    M.map i ≫ n.app x' ≫ R'.split (p'.relabel j) =
      (n.app x ≫ R'.split (p.relabel j)) ≫
        A'.map ((relabel false j).map f) ▷ (relabel m j ⋙ M').obj r := by
  erw [n.naturality_assoc, R'.nat_left (u.relabel j), assoc]
  rfl

private theorem preserves_nat_r (R : SplitData A M)
    (a : A ⟶ relabel false j ⋙ A') (n : M ⟶ relabel m j ⋙ M')
    {x l r x' l'} {p : Split x l r} {p' : Split x' l' r} {i f}
    (u : p.Fits p' i f (𝟙 _)) :
    M.map i ≫ R.split p' ≫ (a.app l' ⊗ₘ n.app r) =
      (R.split p ≫ (a.app l ⊗ₘ n.app r)) ≫
        A'.map ((relabel false j).map f) ▷ (relabel m j ⋙ M').obj r := by
  change _ = _ ≫ (relabel false j ⋙ A').map f ▷ _
  rw [R.nat_left_assoc u, assoc]
  simp only [tensorHom_def, assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, a.naturality,
    comp_whiskerRight_assoc]

theorem preserves_lift (sr : R.Start P) (sr' : R'.Start P') (k : P.Preserves P' a)
    (co : (recursion m V).PushCocartesian π M)
    (cart : ∀ {l : CenteredString false W} (h : CanPull l) (N : D),
        Cartesian π (A'.map (pullStep h) ▷ N))
    (over : ∀ ⦃x l r⦄ (p : Split x l r),
        π.map (n.app x ≫ R'.split (p.relabel j)) =
          π.map (R.split p ≫ (a.app l ⊗ₘ n.app r))) :
    R.Preserves R' a n := by
  intro x l r p
  induction l using (recursion false V).ind generalizing x with
  | base h =>
    obtain ⟨v, rfl⟩ := start_eq h
    obtain rfl := p.eq_remainder_of_base h
    exact start_preserves sr sr' k n p
  | @c l h ih =>
    have hc :
        Cartesian π (A'.map ((relabel false j).map (pullStep h)) ▷ (relabel m j ⋙ M').obj r) :=
      cart (l := (relabel false j).obj l) h _
    apply hc.ext (over p)
    erw [← preserves_nat_l _ _ (p.fits_c h), ← preserves_nat_r _ _ _ (p.fits_c h), ih (p.tail h)]
    rfl
  | e h ih =>
    apply (co (p.E h)).ext (over p)
    erw [preserves_nat_l _ _ (p.fits_e h), preserves_nat_r _ _ _ (p.fits_e h), ih (p.src h)]
    rfl

end SplitData

namespace SplitExtension

def tensorDiagram (A : CenteredString false V ⥤ D) (M : CenteredString m V ⥤ D) :
    MarkedSplit m V ⥤ D where
  obj x := A.obj x.l ⊗ M.obj x.r
  map f := A.map f.l ⊗ₘ M.map f.r
  map_id x := by
    change A.map (𝟙 _) ⊗ₘ M.map (𝟙 _) = _
    simp
  map_comp f g := by
    change A.map (_ ≫ _) ⊗ₘ M.map (_ ≫ _) = _
    rw [tensorHom_comp_tensorHom, A.map_comp, M.map_comp]

def insertUnit (P : UnitData A) (v) (N : D) : N ⟶ A.obj (start v) ⊗ N :=
  (λ_ _).inv ≫ inv (P.unit v) ▷ N

@[reassoc]
theorem insertUnit_start (P : UnitData A) (v) (N : D) :
    insertUnit P v N ≫ P.unit v ▷ N = (λ_ _).inv := by
  unfold insertUnit
  rw [assoc, ← comp_whiskerRight]
  simp

theorem insertUnit_nat (P : UnitData A) (v) {N N' : D} (f : N ⟶ N') :
    f ≫ insertUnit P v N' = insertUnit P v N ≫ (𝟙 _ ⊗ₘ f) := by
  unfold insertUnit
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange, assoc]
  simp

variable {x : CenteredString false V}

def baseUnit (P : UnitData A) (h : (recursion false V).Base x) : A.obj x ⟶ 𝟙_ D :=
  A.map (eqToHom (start_eq h).choose_spec) ≫ P.unit _

theorem start_inj {u v : V} (h : start u = start v) : u = v :=
  (eqToHom h).preservesColor ⟨0, Nat.succ_pos _⟩

theorem baseUnit_start (P : UnitData A) (v) :
    baseUnit P (start_base v) = P.unit v := by
  unfold baseUnit
  generalize_proofs a e
  have s := start_inj e
  generalize a.choose = w at e s ⊢
  subst w
  simp

instance (P : UnitData A) (h : (recursion false V).Base x) : IsIso (baseUnit P h) := by
  obtain ⟨v, rfl⟩ := start_eq h
  rw [baseUnit_start]
  infer_instance

def baseSplit (P : UnitData A) (M : CenteredString m V ⥤ D) {y : MarkedSplit m V}
    (h : (MarkedSplit.recursion m V).Base y) :
    M.obj y.x ⟶ A.obj y.l ⊗ M.obj y.r :=
  M.map (eqToHom (y.p.eq_remainder_of_base h)) ≫ (λ_ _).inv ≫ inv (baseUnit P h) ▷ _

theorem baseSplit_eq (P : UnitData A) (M : CenteredString m V ⥤ D) {v r} (p : Split r (start v) r) :
    baseSplit P M (y := ⟨_, _, _, p⟩) (start_base v) = insertUnit P v (M.obj r) := by
  change M.map (𝟙 _) ≫ (λ_ _).inv ≫ inv (baseUnit P (start_base v)) ▷ M.obj r = _
  simp [baseUnit_start, insertUnit]

theorem baseSplit_nat (P : UnitData A) (M : CenteredString m V ⥤ D) {y z : MarkedSplit m V}
    (h : (MarkedSplit.recursion m V).Base y) (k : (MarkedSplit.recursion m V).Base z) (f : y ⟶ z) :
    M.map f.x ≫ baseSplit P M k = baseSplit P M h ≫ (A.map f.l ⊗ₘ M.map f.r) := by
  obtain ⟨i, l, r, p⟩ := y
  obtain ⟨i', l', r', q⟩ := z
  obtain ⟨v, rfl⟩ := start_eq (x := l) h
  obtain ⟨e, ef⟩ := base_discrete (x := start v) (y := l') h k f.l
  subst l'
  obtain rfl := p.eq_remainder_of_base h
  obtain rfl := q.eq_remainder_of_base k
  erw [baseSplit_eq, baseSplit_eq, f.fits.base, ef, eqToHom_refl, A.map_id]
  exact insertUnit_nat ..

variable {B : Type*} [Category* B] (π : D ⥤ B)

theorem lift (P : UnitData A)
    (peel : ∀ {x l r}, Split x l r →
      (π.obj (M.obj x) ⟶ π.obj (A.obj l ⊗ M.obj r)))
    (nat : ∀ ⦃x l r x' l' r'⦄ ⦃p : Split x l r⦄ ⦃p' : Split x' l' r'⦄ ⦃i f g⦄,
      p.Fits p' i f g →
      π.map (M.map i) ≫ peel p' = peel p ≫ π.map (A.map f ⊗ₘ M.map g))
    (beginning : ∀ ⦃x v⦄ (p : Split x (start v) x), π.map (insertUnit P v (M.obj x)) = peel p)
    (co : (recursion m V).PushCocartesian π M)
    (cart : ∀ {l : CenteredString false V} (h : CanPull l) (N : D),
        Cartesian π (A.map (pullStep h) ▷ N)) :
    ∃ R : SplitData A M, (∀ ⦃x l r⦄ (p : Split x l r), π.map (R.split p) = peel p) ∧ R.Start P := by
  have h : (MarkedSplit.recursion m V).PushCocartesian π (MarkedSplit.all ⋙ M) :=
    fun {y} h => co (y.p.E h)
  have k : (MarkedSplit.recursion m V).PullCartesian π (tensorDiagram A M) := by
    intro y h
    change Cartesian π (A.map (pullStep h) ⊗ₘ M.map (𝟙 y.r))
    simpa using cart h (M.obj y.r)
  have bv {y : MarkedSplit m V} (h : (MarkedSplit.recursion m V).Base y) :
      π.map (baseSplit P M h) = peel y.p := by
    obtain ⟨i, l, r, p⟩ := y
    obtain ⟨v, rfl⟩ := start_eq (x := l) h
    obtain rfl := p.eq_remainder_of_base h
    erw [baseSplit_eq]
    exact beginning p
  obtain ⟨n, over, base⟩ := Recursion.exists_hom (MarkedSplit.rules m V) h k (fun y => peel y.p)
    (fun f => nat f.fits) (baseSplit P M) bv (baseSplit_nat P M)
  refine ⟨⟨fun p => n.app ⟨_, _, _, p⟩, ?_⟩, fun {_ _ _} p => over ⟨_, _, _, p⟩, ?_⟩
  · intro x l r x' l' r' p p' i f g e
    exact n.naturality (show (⟨_, _, _, p⟩ : MarkedSplit m V) ⟶ ⟨_, _, _, p'⟩ from ⟨_, _, _, e⟩)
  intro x v p
  change n.app ⟨_, _, _, p⟩ ≫ P.unit v ▷ M.obj x = _
  erw [base (x := ⟨_, _, _, p⟩) (start_base v), baseSplit_eq, insertUnit_start]
  rfl

end SplitExtension

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Functor
open RepLift RepLift.CenteredString

variable {V W : Type}

structure Indexing (V : Type) (J : Type*) [Category* J] [HasProjections J] where
  row : CenteredString false V ⥤ J
  active {x y} (i : x ⟶ y) : Active (row.map i)
  blank (v) : IsEmpty (Slot (row.obj (start v)))
  fst {x l r} (p : Split x l r) : row.obj x ⟶ row.obj l
  snd {x l r} (p : Split x l r) : row.obj x ⟶ row.obj r
  cuts {x l r} (p : Split x l r) : Cuts (fst p) (snd p)
  nat {x l r x' l' r'} {p : Split x l r} {q : Split x' l' r'} {i f g}
    (e : p.Fits q i f g) :
      row.map i ≫ fst q = fst p ≫ row.map f ∧
      row.map i ≫ snd q = snd p ≫ row.map g
  start_snd {x v} (p : Split x (start v) x) : snd p = 𝟙 _
  finish_fst {x v} (p : Split x x (start v)) : fst p = 𝟙 _
  assoc {x ab a b d bd} (p : Split x ab d) (q : Split ab a b)
    (r : Split x a bd) (s : Split bd b d) :
      fst p ≫ fst q = fst r ∧
      fst p ≫ snd q = snd r ≫ fst s ∧
      snd r ≫ snd s = snd p

namespace Indexing

variable {J K : Type*} [Category* J] [HasProjections J] [Category* K] [HasProjections K]
  {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  (S : Indexing V J) (X : SplitDiagram J D)

theorem splitDiagram_eq {x y : J} {f g : x ⟶ y} {a : Active f} {b : Active g}
    (h : f = g) : X.map a = X.map b := by
  cases h
  rfl

private theorem splitDiagram_right
    {x e : J} {p : x ⟶ x} {q : x ⟶ e}
    (c : Cuts p q) (eq : p = 𝟙 x) (he : IsEmpty (Slot e)) :
    X.split c ≫ X.obj x ◁ (X.unit he).hom = (ρ_ _).inv := by
  rw [X.flip c.flip, Category.assoc, ← BraidedCategory.braiding_naturality_left,
    X.cons_assoc c.flip eq he, leftUnitor_inv_braiding]

def act : CenteredString false V ⥤ D where
  obj x := X.obj (S.row.obj x)
  map i := X.map (S.active i)
  map_id x := (splitDiagram_eq X (S.row.map_id x)).trans (X.map_id _)
  map_comp i j := (splitDiagram_eq X (S.row.map_comp i j)).trans (X.map_comp _ _)

def algebraData : AlgebraData (S.act X) where
  unitData := {
    unit v := (X.unit (S.blank v)).hom
    iso_unit _ := inferInstance
  }
  splitData := {
    split p := X.split (S.cuts p)
    nat e := X.natural _ _ _ _ _ (S.nat e).1 (S.nat e).2
  }
  start := fun {_ _} p => X.cons _ (S.start_snd p) _
  finish := fun {_ _} p => splitDiagram_right X _ (S.finish_fst p) _
  assoc := by
    intro x ab a b d bd p q r s
    obtain ⟨h, k, l⟩ := S.assoc p q r s
    exact X.coassoc (S.cuts q) (S.cuts s) (S.cuts p) (S.cuts r) h k l

def algebraDiagram : AlgebraDiagram.Indexing V J where
  obj x := S.row.obj (plain false x)
  map f := S.row.map (Path.plainHom f)
  active f := S.active (Path.plainHom f)
  map_id _ := S.row.map_id _
  map_comp f g := S.row.map_comp (Path.plainHom f) (Path.plainHom g)
  blank := S.blank
  fst p := S.fst (.of_vertexString _ _ p)
  snd p := S.snd (.of_vertexString _ _ p)
  cuts p := S.cuts (.of_vertexString _ _ p)
  nat e := S.nat (.of_vertexString e)
  coassoc p q r s := S.assoc (.of_vertexString _ _ p) (.of_vertexString _ _ q)
    (.of_vertexString _ _ r) (.of_vertexString _ _ s)
  start x := S.start_snd (.of_vertexString _ _ (.start x))
  finish x := S.finish_fst (.of_vertexString _ _ (.finish x))

def into {F : J ⥤ K} (h : PreservesCuts F) : Indexing V K where
  row := S.row ⋙ F
  active i := h.active (S.active i)
  blank v := h.blank _ (S.blank v)
  fst p := F.map (S.fst p)
  snd p := F.map (S.snd p)
  cuts p := h.cuts (S.cuts p)
  nat e := by
    simpa only [F.map_comp] using! And.intro (congrArg F.map (S.nat e).1)
      (congrArg F.map (S.nat e).2)
  start_snd _ := by rw [S.start_snd, F.map_id]; rfl
  finish_fst _ := by rw [S.finish_fst, F.map_id]; rfl
  assoc p q r s := by
    simpa only [F.map_comp] using! And.intro (congrArg F.map (S.assoc p q r s).1)
      (And.intro (congrArg F.map (S.assoc p q r s).2.1)
        (congrArg F.map (S.assoc p q r s).2.2))

def restrictFixed {R : J ⥤ J} (h : PreservesSlots R)
    (obj : ∀ x, R.obj (S.row.obj x) = S.row.obj x)
    (map : ∀ {x y} (f : x ⟶ y),
      eqToHom (obj x) ≫ S.row.map f = R.map (S.row.map f) ≫ eqToHom (obj y))
    (fst : ∀ {x l r} (p : Split x l r),
      eqToHom (obj x) ≫ S.fst p = R.map (S.fst p) ≫ eqToHom (obj l))
    (snd : ∀ {x l r} (p : Split x l r),
      eqToHom (obj x) ≫ S.snd p = R.map (S.snd p) ≫ eqToHom (obj r)) :
    Indexing V (FixedSubcategory h) where
  row := {
    obj x := ⟨S.row.obj x, obj x⟩
    map f := ⟨S.row.map f, map f⟩
    map_id x := FixedSubcategory.Hom.ext (S.row.map_id x)
    map_comp f g := FixedSubcategory.Hom.ext (S.row.map_comp f g)
  }
  active i := (FixedSubcategory.active _).mpr (S.active i)
  blank v := ⟨Quot.ind (S.blank v).false⟩
  fst p := ⟨_, fst p⟩
  snd p := ⟨_, snd p⟩
  cuts p := FixedSubcategory.cuts_iff_underlying.mpr (S.cuts p)
  nat e := ⟨FixedSubcategory.Hom.ext (S.nat e).1, FixedSubcategory.Hom.ext (S.nat e).2⟩
  start_snd p := FixedSubcategory.Hom.ext (S.start_snd p)
  finish_fst p := FixedSubcategory.Hom.ext (S.finish_fst p)
  assoc p q r s := by
    obtain ⟨u, v, w⟩ := S.assoc p q r s
    exact ⟨FixedSubcategory.Hom.ext u, FixedSubcategory.Hom.ext v, FixedSubcategory.Hom.ext w⟩

end Indexing

def SplitData.Segal {m} {D : Type*} [Category* D] [MonoidalCategory D] [Relative D]
    {A : CenteredString false V ⥤ D} {M : CenteredString m V ⥤ D} (R : SplitData A M) : Prop :=
  ∀ ⦃x l r⦄ (p : Split x l r), WeakEq (R.split p)

def CofibrationOnCenters {m} (M : CenteredString m V ⥤ DG.DGCat) : Prop :=
  ∀ ⦃x⦄ (h : CanPush x), cof DG.DGCat (M.map (pushStep h))

structure SplitData.SegalWithCenterCofibrations {m} {A : CenteredString false V ⥤ DG.DGCat}
    {M : CenteredString m V ⥤ DG.DGCat}
    (R : SplitData A M) : Prop where
  segal : R.Segal
  cofibrationOnCenters : CofibrationOnCenters M

theorem retract {x y : VertexString V} (f : x ⟶ y) (s : Function.Surjective f) :
    ∃ g, f ≫ g = 𝟙 x := by
  choose k e using s
  refine ⟨⟨k, ?_, ?_⟩, VertexString.hom_ext e⟩
  · refine StrictMono.monotone ?_
    intro i j hij
    by_contra! h
    have := f.mono h
    rw [e, e] at this
    exact hij.not_ge this
  · intro i
    rw [← f.preservesColor, e]

theorem retract_e {m} {x : CenteredString m V} (h : CanPush x)
    (s : (src h).size ≠ 0 := h.2) :
    ∃ g, Palindrome.map s h.2 (pushStep h) ≫ g = 𝟙 _ := by
  apply retract
  intro i
  induction i using Palindrome.halves s with
  | neg i => exact ⟨_, Palindrome.map_neg s h.2 (pushStep h) i⟩
  | pos i => exact ⟨_, Palindrome.map_pos s h.2 (pushStep h) i⟩

namespace DoubledAlgebra

open VertexString (GapEmbedding)

def palindrome (V : Type) : CenteredString false V ⥤ VertexString V where
  obj x := x.palindrome (algebra_size_ne_zero x)
  map f := Palindrome.map (algebra_size_ne_zero _) (algebra_size_ne_zero _) f
  map_id x := Palindrome.map_id (algebra_size_ne_zero x)
  map_comp f g := Palindrome.map_comp _ _ _ f g

def indexing (V : Type) : Indexing V (OrderedContext (PathColor V)) where
  row := DoubledAlgebra.palindrome V ⋙ PathColor.edgeContext V
  active i := PathColor.active_edgeContext _ (Palindrome.map_ends _ _ i rfl).1 (Palindrome.map_ends _ _ i rfl).2
  blank _ := ⟨fun i => Fin.elim0 i⟩
  fst p := p.inner.project
  snd p := p.outer.project
  cuts p := GapEmbedding.project_cuts _ _ p.split
  nat e := ⟨GapEmbedding.project_nat _ _ _ _ e.inner,
    GapEmbedding.project_nat _ _ _ _ e.outer.fits⟩
  start_snd p := congrArg GapEmbedding.project p.outer_start
  finish_fst p := congrArg GapEmbedding.project p.inner_finish
  assoc p q r s := by
    simp only [GapEmbedding.project_comp]
    exact ⟨congrArg GapEmbedding.project (p.assoc_inner q r s),
      congrArg GapEmbedding.project (p.assoc_mid q r s),
      congrArg GapEmbedding.project (p.assoc_outer q r s)⟩

def base (X : PathColor.Diagram V) : CenteredString false V ⥤ DGCat :=
  (indexing V).act X

def algebraData (X : PathColor.Diagram V) : AlgebraData (base X) :=
  (indexing V).algebraData X

variable {X : PathColor.Diagram V} {Y : PathColor.Diagram W} {j : V → W}

theorem segalWithCenterCofibrations (h : X.SegalCof) :
    (algebraData X).splitData.SegalWithCenterCofibrations := by
  refine ⟨fun _ _ _ p => h.segal ((indexing V).cuts p), ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ := retract_e hx
  apply h.preservesSectionsCof ((indexing V).active (pushStep hx)) ((PathColor.edgeContext V).map g)
  exact ((PathColor.edgeContext V).map_comp _ _).symm.trans
    ((congrArg (PathColor.edgeContext V).map hg).trans ((PathColor.edgeContext V).map_id _))

def move (u : PathColor.DiagramMap j X Y) : base X ⟶ CenteredString.relabel false j ⋙ base Y where
  app x := u.app ((indexing V).row.obj x)
  naturality _ _ f := u.nat (PathColor.change_edgeContext j ((DoubledAlgebra.palindrome V).map f))
    ((indexing V).active f) ((indexing W).active ((CenteredString.relabel false j).map f))

theorem preserves (u : PathColor.DiagramMap j X Y) :
    (algebraData X).Preserves (algebraData Y) (move u) where
  unit v := u.unit ((indexing V).blank v)
  split := fun {_ _ _} p => u.split (p.inner.project_change j) (p.outer.project_change j)
    ((indexing V).cuts p) ((indexing W).cuts (p.relabel j))

end DoubledAlgebra

/-! ## Single-edge shape -/

namespace Edge

variable (m : Bool) (a : PathColor.SingleEdge V)

abbrev edgeObj : CenteredString m V := plain m a.vertexString

abbrev centerObj (q : V) : CenteredString m V := path m true (.one q)

abbrev vertexObj (q : V) : CenteredString m V := plain m (.one q)

abbrev contract : edgeObj m a ⟶ centerObj m a.tgt :=
  ⟨fun _ => ⟨1, by exact Nat.lt_succ_self _⟩, monotone_const,
    fun _ => rfl, fun _ => rfl, fun h => Bool.noConfusion (show true = false from h),
    fun _ _ _ => rfl⟩

theorem edgeObj_c : CanPull (edgeObj m a) :=
  ⟨rfl, fun h => False.elim (Nat.noConfusion (Nat.succ.inj h))⟩

def tailIso : tail (edgeObj_c m a) ≅ centerObj m a.tgt where
  hom := ⟨id, monotone_id, fun i => by
    change Fin 1 at i; rw [Subsingleton.elim i 0]; rfl,
    id, fun _ _ => id, fun _ _ => id⟩
  inv := ⟨id, monotone_id, fun i => by
    change Fin 1 at i; rw [Subsingleton.elim i 0]; rfl,
    id, fun _ _ => id, fun _ _ => id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem contract_eq : contract m a = pullStep (edgeObj_c m a) ≫ (tailIso m a).hom := by
  apply hom_ext
  intro i
  change Fin 1 at i
  rw [Subsingleton.elim i 0]
  rfl

theorem centerObj_e (q : V) : CanPush (centerObj m q) := ⟨rfl, Nat.succ_ne_zero _⟩

abbrev insertCenter (q : V) : vertexObj m q ⟶ centerObj m q :=
  pushStep (centerObj_e m q)

theorem contract_palindrome :
    Palindrome.map (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (contract m a) = a.pair.hom := by
  apply VertexString.hom_ext
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

theorem insertCenter_palindrome (q : V) :
    Palindrome.map (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (insertCenter m q) =
      (PathColor.SingleEdge.unit q).hom :=
  VertexString.hom_ext fun _ => @Subsingleton.elim (Fin 1) _ _ _

/-- Splitting off the final chamber edge. -/
theorem edgeObj_finish : Split (edgeObj m a) (edgeObj false a) (vertexObj m a.tgt) :=
  Split.of_vertexString _ _ (.finish a.vertexString)

theorem centerObj_finish (q : V) : Split (centerObj m q) (centerObj false q) (vertexObj m q) :=
  Split.of_vertexString _ _ (.finish (.one q))

theorem vertexObj_start (q : V) : Split (vertexObj m q) (vertexObj false q) (vertexObj m q) :=
  Split.of_vertexString _ _ (.start (.one q))

theorem contract_fits : (edgeObj_finish m a).Fits (centerObj_finish m a.tgt)
    (contract m a) (contract false a) (𝟙 _) :=
  ⟨fun _ => rfl, fun i => by
    change Fin 1 at i
    rw [Subsingleton.elim i 0]; rfl⟩

theorem insertCenter_fits (q : V) : (vertexObj_start m q).Fits (centerObj_finish m q)
    (insertCenter m q) (insertCenter false q) (𝟙 _) :=
  (centerObj_finish m q).fits_e (centerObj_e false q)

theorem contract_stack :
    (DoubledAlgebra.indexing V).row.map (contract false a) = a.pointedCospan.arrow :=
  congrArg (PathColor.edgeContext V).map (contract_palindrome false a)

theorem doubledAlgebra_stack (X : PathColor.Diagram V) :
    (DoubledAlgebra.base X).map (contract false a) = (a.pointedTarget X).arrow :=
  Indexing.splitDiagram_eq X (a := (DoubledAlgebra.indexing V).active (contract false a))
    (b := a.pointedCospan.active) (contract_stack a)

theorem insertCenter_seed :
    (DoubledAlgebra.indexing V).row.map (insertCenter false a.tgt) = a.pointedCospan.pointMap :=
  congrArg (PathColor.edgeContext V).map (insertCenter_palindrome false a.tgt)

theorem doubledAlgebra_seed (X : PathColor.Diagram V) :
    (DoubledAlgebra.base X).map (insertCenter false a.tgt) =
      X.map a.pointedCospan.pointMap_active :=
  Indexing.splitDiagram_eq X (a := (DoubledAlgebra.indexing V).active (insertCenter false a.tgt))
    (b := a.pointedCospan.pointMap_active) (insertCenter_seed a)

end Edge

end

end OAI.CategoryTheory.DG.CenteredDiagram
