module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across

/-!
# Extending operators across chart sheaves

`Across.lift_high` lifts operators between high sections to operations on matching
charts. For this, we ask that matching is preserved by simultaneous bump along
each path separately. No bumps in different directions required. Conversely
`Across.app_ext_high` gives uniqueness from the same tests on sections.

`DensePath` is the form of localization we need, with a colimit formulation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open BSD SharedCat P2

namespace BSD.P4.Across

variable {I : Type*} [Finite I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C D : Type*} [Category* C] [Category* D] [HasLimitsOfShape (Chart I) C]

variable (A : RayData I W T)

theorem up (x : T) (c : Chart I) (w : Cut W) : x ≤ x + A.bump c w :=
  le_add_of_nonneg_right (map_nonneg (A.bump c) w.2)

/-- The localization test. First part: invertibility at a chart. -/
def OpenPath (X : Sh I T C) : Prop :=
  ∀ x c w, IsIso ((X.map (homOfLE (up A x c w))).app c)

variable {A} {X : Sh I T C}

def face (X : Sh I T C) {x y : T} {c d : Chart I} (i : x ≤ y) (e : c ≤ d) :
    (X.obj x).obj c ⟶ (X.obj y).obj d :=
  (X.map (homOfLE i)).app c ≫ (X.obj y).map (homOfLE e)

namespace OpenPath

variable (hX : OpenPath A X)

def send (x : T) (c : Chart I) (w : Cut W) :
    (P2.Γ X).obj (x + A.bump c w) ⟶ (X.obj x).obj c :=
  have := hX x c w
  limit.π (X.obj _) c ≫ inv ((X.map (homOfLE (up A x c w))).app c)

@[reassoc] theorem to_up (x c w) :
    hX.send x c w ≫ (X.map (homOfLE (up A x c w))).app c = limit.π (X.obj _) c := by
  have := hX x c w
  unfold send; simp

set_option backward.isDefEq.respectTransparency false

@[reassoc] theorem naturality {x x' : T} {c d : Chart I} {u v : Cut W}
    (i : x ≤ x') (e : c ≤ d) (j : x + A.bump c u ≤ x' + A.bump d v) :
    (P2.Γ X).map (homOfLE j) ≫ hX.send x' d v = hX.send x c u ≫ face X i e := by
  have := hX x' d v
  rw [← cancel_mono ((X.map (homOfLE (up A x' d v))).app d), Category.assoc,
    to_up, show (P2.Γ X).map (homOfLE j) = (sections _ _).map (X.map (homOfLE j)) from rfl,
    sec_π]
  rw [← limit.w (X.obj _) (homOfLE e), Category.assoc, NatTrans.naturality]
  unfold face
  rw [Category.assoc, Category.assoc, NatTrans.naturality]
  have h :
      (X.map (homOfLE i)).app c ≫ (X.map (homOfLE (up A x' d v))).app c =
      (X.map (homOfLE (up A x c u))).app c ≫ (X.map (homOfLE j)).app c := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rfl
  rw [← Category.assoc ((X.map (homOfLE i)).app c), h, Category.assoc, to_up_assoc]

@[reassoc] theorem tail {x : T} {c : Chart I} {u v : Cut W}
    (j : x + A.bump c u ≤ x + A.bump c v) :
    (P2.Γ X).map (homOfLE j) ≫ hX.send x c v = hX.send x c u := by
  rw [hX.naturality le_rfl le_rfl j]
  simp [face]

@[reassoc] theorem up_to (x c w) :
    (P2.Γ X).map (homOfLE (up A x c w)) ≫ hX.send x c w = limit.π (X.obj x) c := by
  have := hX x c w
  rw [← cancel_mono ((X.map (homOfLE (up A x c w))).app c), Category.assoc, to_up]
  exact sec_π (X.map _) c

def cocone (x : T) (c : Chart I) : Cocone (A.path x c ⋙ P2.Γ X) where
  pt := (X.obj x).obj c
  ι :=
    { app := fun w => hX.send x c w
      naturality := by
        intro u v f
        exact (hX.tail ((A.path x c).map f).le).trans (Category.comp_id _).symm }

end OpenPath

structure DensePath (A : RayData I W T) (X : Sh I T C) : Prop where
  op : OpenPath A X
  colim (x : T) (c : Chart I) : Nonempty (IsColimit (op.cocone x c))

set_option backward.isDefEq.respectTransparency false

section
variable {J : Type*} [Preorder J] [IsDirectedOrder J]
  {Z : J ⥤ D} {K : Cocone Z} {d : D}

/-- Eventual joint epic. -/
private theorem high_ext (k : IsColimit K) {f g : K.pt ⟶ d}
    (h : ∀ᶠ i in atTop, K.ι.app i ≫ f = K.ι.app i ≫ g) : f = g :=
  k.hom_ext fun i => by
    let : Nonempty J := ⟨i⟩
    obtain ⟨j, hj, le⟩ := (h.and (eventually_ge_atTop i)).exists
    rw [← K.w (homOfLE le), Category.assoc, Category.assoc, hj]

private theorem high_desc (k : IsColimit K) {p : J → Prop}
    (hp : ∀ᶠ i in atTop, p i) (a : ∀ i, p i → (Z.obj i ⟶ d))
    (nat : ∀ {i j} (u : i ≤ j) hi hj, Z.map (homOfLE u) ≫ a j hj = a i hi) :
    ∃ f : K.pt ⟶ d, ∀ i hi, K.ι.app i ≫ f = a i hi := by
  choose w pw le using fun i =>
    (have : Nonempty J := ⟨i⟩
     (hp.and (eventually_ge_atTop i)).exists)
  let aa (i) := Z.map (homOfLE (le i)) ≫ a (w i) (pw i)
  let kk : Cocone Z := {
    pt := d
    ι := {
      app := aa
      naturality := by
        intro i j f
        change Z.map f ≫ aa j = aa i ≫ 𝟙 _
        obtain ⟨l, il, jl⟩ := exists_ge_ge (w i) (w j)
        rw [Category.comp_id]
        unfold aa
        rw [← nat (jl.trans (le l)) _ (pw l), ← nat (il.trans (le l)) _ (pw l)]
        simp only [← Functor.map_comp_assoc]; rfl } }
  exact ⟨k.desc kk, fun i hi => (k.fac kk i).trans (nat (le i) hi (pw i))⟩

end

variable [IsOrderedAddMonoid W]
open scoped BSD.SharedCat.Cut

local instance : IsDirectedOrder (Cut W) where
  directed u v := ⟨u + v, le_self_add, le_add_self⟩

variable (F : C ⥤ D)
  [PreservesColimitsOfShape (Cut W) F]

namespace DensePath

theorem ext (hX : DensePath A X) {x : T} {c : Chart I} {d : D}
    {f g : F.obj ((X.obj x).obj c) ⟶ d}
    (h : ∀ᶠ w in atTop,
      F.map (hX.op.send x c w) ≫ f = F.map (hX.op.send x c w) ≫ g) : f = g :=
  high_ext (isColimitOfPreserves F (hX.colim x c).some) h

theorem desc (hX : DensePath A X) (x : T) (c : Chart I) {d : D} {p : Cut W → Prop}
    (hp : ∀ᶠ i in atTop, p i)
    (a : ∀ w : Cut W, p w → (F.obj ((P2.Γ X).obj (x + A.bump c w)) ⟶ d))
    (nat : ∀ {u v} (uv : u ≤ v) hu hv,
      F.map ((P2.Γ X).map ((A.path x c).map (homOfLE uv))) ≫ a v hv = a u hu) :
    ∃ f : F.obj ((X.obj x).obj c) ⟶ d, ∀ w hw,
      F.map (hX.op.send x c w) ≫ f = a w hw :=
  high_desc (isColimitOfPreserves F (hX.colim x c).some) hp a nat

end DensePath

variable {F} {C' : Type*} [Category* C'] [HasLimitsOfShape (Chart I) C']
  {F' : C' ⥤ D} [PreservesLimitsOfShape (Chart I) F'] {Y : Sh I T C'}

/-- Extend operations on a relation holding eventually along every common path
from a matched pair. The induced operation on sections agrees with the given one
where both are defined. -/
theorem lift_high (hX : DensePath A X) (hY : OpenPath A Y)
    {r s : T → T → Prop}
    (hs : ∀ x y, r x y → ∀ c, ∀ᶠ w : Cut W in atTop, s (x + A.bump c w) (y + A.bump c w))
    (a : Across F F' (P2.Γ X) (P2.Γ Y) s) :
    ∃ f : Across (charts I F) (charts I F') X Y r,
      ∀ x y h h', f.Γ.app x y h = a.app x y h' := by
  have ex (x y : T) (h : r x y) (c : Chart I) :
      ∃ b : F.obj ((X.obj x).obj c) ⟶ F'.obj ((Y.obj y).obj c),
        ∀ w : Cut W, ∀ hw,
          F.map (hX.op.send x c w) ≫ b =
          a.app (x + A.bump c w) (y + A.bump c w) hw ≫ F'.map (hY.send y c w) := by
    refine hX.desc F x c (hs x y h c) _ ?_
    intro u v uv hu hv
    let e (x : T) : x + A.bump c u ≤ x + A.bump c v :=
      ((A.path x c).map (homOfLE uv)).le
    change F.map ((P2.Γ X).map (homOfLE (e x))) ≫ _ = _
    rw [a.naturality_assoc (e x) (e y) hu hv, ← F'.map_comp, hY.tail]
  choose b hb using ex
  have nat {x y x' y'} (i : x ≤ x') (j : y ≤ y') (h h') {c d : Chart I} (e : c ≤ d) :
      F.map (face X i e) ≫ b x' y' h' d = b x y h c ≫ F'.map (face Y j e) := by
    apply hX.ext F
    filter_upwards [hs x y h c, hs x' y' h' d] with w hw hw'
    have i' : x + A.bump c w ≤ x' + A.bump d w := add_le_add i (A.bump_mono e w.2)
    have j' : y + A.bump c w ≤ y' + A.bump d w := add_le_add j (A.bump_mono e w.2)
    rw [← F.map_comp_assoc, ← hX.op.naturality i e i', F.map_comp_assoc,
      hb x' y' h' d w hw', a.naturality_assoc i' j' hw hw', ← F'.map_comp,
      hY.naturality j e j', F'.map_comp,
      ← Category.assoc (F.map (hX.op.send ..)) (b ..), hb x y h c w hw, Category.assoc]
  let f : Across (charts I F) (charts I F') X Y r := {
    app x y h := {
      app := b x y h
      naturality _ _ e := by
        simpa [face] using! nat le_rfl le_rfl h h e.le }
    naturality i j h h' := by
      ext c
      simpa [face] using! nat i j h h' (le_refl c) }
  refine ⟨f, fun x y h h' => map_sec_hom_ext F' fun c => ?_⟩
  rw [Γ_π]
  change _ ≫ b x y h c = _
  obtain ⟨w,hw⟩ := (hs x y h c).exists
  rw [← hX.op.up_to x c w, F.map_comp_assoc, hb x y h c w hw,
    a.naturality_assoc _ (up A y c w) h' hw, ← F'.map_comp, hY.up_to]

section

abbrev Arrow (F : C ⥤ D) (F' : C' ⥤ D) (X : Sh I T C) (x : T) (Y : Sh I T C') (y : T) :=
  (charts I F).obj (X.obj x) ⟶ (charts I F').obj (Y.obj y)

abbrev sec {x y} (f : Arrow F F' X x Y y) :
    F.obj ((P2.Γ X).obj x) ⟶ F'.obj ((P2.Γ Y).obj y) :=
  onSections F F' f

variable {x y : T}

/-- Square relating two arrows over simultaneous bump. -/
def Bumped (A : RayData I W T) (c : Chart I) (w : Cut W)
    (f : Arrow F F' X x Y y)
    (f' : Arrow F F' X (x + A.bump c w) Y (y + A.bump c w)) : Prop :=
  (charts I F).map (X.map (homOfLE (up A x c w))) ≫ f' =
    f ≫ (charts I F').map (Y.map (homOfLE (up A y c w)))

namespace Bumped

variable {c : Chart I} {w : Cut W}
  {C'' : Type*} [Category* C''] {F'' : C'' ⥤ D} {Z : Sh I T C''} {z : T}
  {f : Arrow F F' X x Y y}
  {f' : Arrow F F' X (x + A.bump c w) Y (y + A.bump c w)}

section
omit [HasLimitsOfShape (Chart I) C] [PreservesColimitsOfShape (Cut W) F]
  [HasLimitsOfShape (Chart I) C']
  [PreservesLimitsOfShape (Chart I) F'] [IsOrderedAddMonoid W]

theorem comp (h : Bumped A c w f f') {g : Arrow F' F'' Y y Z z} {g'}
    (k : Bumped A c w g g') : Bumped A c w (f ≫ g) (f' ≫ g') := by
  unfold Bumped at *
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

theorem map (F : C ⥤ D) {Y : Sh I T C}
    {f : X.obj x ⟶ Y.obj y} {f' : X.obj (x + A.bump c w) ⟶ Y.obj (y + A.bump c w)}
    (h : X.map (homOfLE (up A x c w)) ≫ f' = f ≫ Y.map (homOfLE (up A y c w))) :
    Bumped A c w ((charts I F).map f) ((charts I F).map f') := by
  rw [Bumped, ← Functor.map_comp, h, Functor.map_comp]

theorem zero [Preadditive D] :
    Bumped A c w (0 : Arrow F F' X x Y y) 0 := by simp [Bumped]

end

omit [PreservesColimitsOfShape (Cut W) F] [IsOrderedAddMonoid W] in
theorem send (h : Bumped A c w f f') (hX : OpenPath A X) (hY : OpenPath A Y) :
    F.map (hX.send x c w) ≫ f.app c = sec f' ≫ F'.map (hY.send y c w) := by
  have := hY y c w
  have sq : F.map ((X.map (homOfLE (up A x c w))).app c) ≫ f'.app c =
      f.app c ≫ F'.map ((Y.map (homOfLE (up A y c w))).app c) :=
    NatTrans.congr_app h c
  rw [← cancel_mono (F'.map ((Y.map (homOfLE (up A y c w))).app c)),
    Category.assoc, Category.assoc, ← sq, ← F.map_comp_assoc, hX.to_up,
    ← F'.map_comp, hY.to_up, sec, onSections_π]

end Bumped

omit [HasLimitsOfShape (Chart I) C] [PreservesColimitsOfShape (Cut W) F]
  [HasLimitsOfShape (Chart I) C']
  [PreservesLimitsOfShape (Chart I) F'] [IsOrderedAddMonoid W] in
theorem bumped {r} (f : Across (charts I F) (charts I F') X Y r)
    (h : r x y) (c : Chart I) (w : Cut W) (h') :
    Bumped A c w (f.app x y h) (f.app _ _ h') :=
  f.naturality _ _ h h'

/-- To prove equality of two arrows it's enough to compare on sections after simultaneous
bump, for arrows compatible with the ones in question. -/
theorem arrow_ext_high (hX : DensePath A X) (hY : OpenPath A Y)
    {f g : Arrow F F' X x Y y}
    (h : ∀ c, ∀ᶠ w : Cut W in atTop,
      ∃ f' g', Bumped A c w f f' ∧ Bumped A c w g g' ∧ sec f' = sec g') : f = g := by
  ext c
  apply hX.ext F
  filter_upwards [h c] with w ⟨f', g', hf, hg, e⟩
  rw [hf.send hX.op hY, hg.send hX.op hY, e]

theorem app_ext_high (hX : DensePath A X) (hY : OpenPath A Y)
    {r s} {f : Across (charts I F) (charts I F') X Y r}
    {g : Across (charts I F) (charts I F') X Y s}
    {p : r x y} {q : s x y}
    (h : ∀ c, ∀ᶠ w : Cut W in atTop,
      ∃ p' q', f.Γ.app (x + A.bump c w) (y + A.bump c w) p' = g.Γ.app _ _ q') :
    f.app x y p = g.app x y q := by
  apply arrow_ext_high hX hY
  intro c
  filter_upwards [h c] with w ⟨p', q', e⟩
  exact ⟨_,_,f.bumped p c w p',g.bumped q c w q',e⟩

omit [IsOrderedAddMonoid W] in
theorem OpenPath.Γ_ext (hY : OpenPath A Y) {d : D}
    {f g : d ⟶ F'.obj ((P2.Γ Y).obj y)}
    (h : ∀ c, ∃ w : Cut W,
      f ≫ F'.map ((P2.Γ Y).map (homOfLE (up A y c w))) =
      g ≫ F'.map ((P2.Γ Y).map (homOfLE (up A y c w)))) : f = g := by
  apply map_sec_hom_ext
  intro c
  obtain ⟨w,e⟩ := h c
  rw [← hY.up_to y c w, F'.map_comp, ← Category.assoc, e, Category.assoc]

omit [PreservesColimitsOfShape (Cut W) F] in
theorem Γ_ext_high (hY : OpenPath A Y)
    {r s}
    {f : Across F F' (P2.Γ X) (P2.Γ Y) r} {g : Across F F' (P2.Γ X) (P2.Γ Y) s}
    {p : r x y} {q : s x y}
    (h : ∀ c, ∀ᶠ w : Cut W in atTop,
      ∃ p' q', f.app (x + A.bump c w) (y + A.bump c w) p' = g.app _ _ q') :
    f.app x y p = g.app x y q := by
  apply hY.Γ_ext
  intro c
  obtain ⟨w,p',q',e⟩ := (h c).exists
  exact ⟨w, by rw [← f.naturality (up A x c w) _ p p', e, g.naturality _ (up A y c w) q q']⟩

end

end BSD.P4.Across

end OAI.NumberTheory.BirchSwinnertonDyer
