module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Prices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Raster
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Impl.Emit


@[expose] public section
noncomputable section

/-! ## Growth levels -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Depth.Lv

open CategoryTheory BSD.P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] {r : ℝ}
    {X Y Z : LCat C r} {f f' : X ⟶ Y}
    {ρ σ : Power} {s t : Speed} {p p' q q' : ℝ → ℝ}

/-- Strict schedule for one block. -/
structure Slack (f : X ⟶ Y) (ρ : Power) (s t : Speed) : Prop where
  source : X.toShape.Nonneg
  target : Y.toShape.Nonneg
  bound : ∃ l, LBound r l f.mat ∧ Fits ρ s t l

/-- Speeds for a sublinear schedule, starting with linear. -/
def temper (β : Slow) (s : Speed) : Speed :=
  ⟨(s:ℝ)^β.val.val, Real.rpow_pos_of_pos s.pos _⟩

lemma Fits.temper {l : Label} (h : Fits linear s t l) (β : Slow) :
    Fits β (temper β s) (temper β t) l := by
  refine ⟨?_,fun e => (β.property.ne e).elim⟩
  change (s:ℝ)^_ * _ < (t:ℝ)^_
  rw [Real.exp_mul, ← Real.mul_rpow s.pos.le (Real.exp_pos _).le]
  exact Real.rpow_lt_rpow (mul_nonneg s.pos.le (Real.exp_pos _).le) (fits_linear.mp h).1 β.val.pos

namespace Slack

lemma temper (h : Slack f linear s t) (β : Slow) :
    Slack f β (temper β s) (temper β t) :=
  let ⟨l,hl,hf⟩ := h.bound
  ⟨h.source, h.target, l, hl, hf.temper β⟩

lemma neg (h : Slack f ρ s t) : Slack (-f) ρ s t :=
  let ⟨l,hl,hf⟩ := h.bound
  ⟨h.source, h.target, l, DBound.neg hl, hf⟩

lemma swap_sub (h : Slack (f - f') ρ s t) : Slack (f' - f) ρ s t := by
  simpa only [neg_sub] using h.neg

lemma of_pos (hX : X.toShape.Nonneg) (hY : Y.toShape.Nonneg)
    (h : ∃ a > 0, Delayed a f) (β : Slow) (s : Speed) : Slack f β s s :=
  let ⟨_,ha,l,_,hle,hl⟩ := h
  ⟨hX,hY,l,hl,fits_self.mpr ⟨ha.trans_le hle,fun e => (β.property.ne e).elim⟩⟩

lemma positive (h : Slack f ρ s s) : ∃ a > 0, Delayed a f :=
  let ⟨l,hl,hf⟩ := h.bound
  ⟨_, (fits_self.mp hf).1, l, (), le_rfl, hl⟩

lemma slower (h : Slack f ρ s s) (β : Slow) (t : Speed) : Slack f β t t :=
  of_pos h.source h.target h.positive β t

lemma faster (h : Slack f ρ s s) : ∃ t, Slack f linear t t := by
  obtain ⟨l,hl,hf⟩ := h.bound
  obtain ⟨t,ht,ht'⟩ := exists_between (div_pos one_pos l.pos)
  exact ⟨⟨t,ht⟩, h.source, h.target, l, hl,
    fits_self.mpr ⟨(fits_self.mp hf).1, fun _ => (lt_div_iff₀ l.pos).mp ht'⟩⟩

end Slack

/-- Log radius. -/
abbrev rad (X : LCat C r) (p : ℝ → ℝ) (x : X.ι) : ℝ := p (X.d x)

/-- Inclusion bound between growth levels. -/
def Room (X : LCat C r) (p q : ℝ → ℝ) : Prop :=
  ∃ K, ∀ x, rad X p x ≤ rad X q x + K

namespace Room

lemma refl (X : LCat C r) (p : ℝ → ℝ) : Room X p p :=
  ⟨0, fun _ => (add_zero _).ge⟩

lemma trans (h : Room X p q) (k : Room X q q') : Room X p q' :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := k
  ⟨b+a, fun x => (ha x).trans (by rw [← add_assoc]; gcongr; exact hb x)⟩

lemma rise (X : LCat C r) (ρ : Power) (h : s ≤ t) : Room X (geo ρ s) (geo ρ t) :=
  ⟨0, fun _ => (geo_mono ρ h _).trans (add_zero _).ge⟩

lemma race (hX : X.toShape.Nonneg) (h : ρ.val < σ.val) (s t : Speed) :
    Room X (geo ρ s) (geo σ t) :=
  let ⟨_,h⟩ := geo_race h s t
  ⟨_, fun x => h _ (Int.cast_nonneg (hX x))⟩

lemma exp (hX : X.toShape.Nonneg) (β : Slow) (s t : Speed) :
    Room X (geo β s) (geo linear t) := race hX β.property s t

end Room

variable [HasTower C]

/-- Object at a growth level before germ realization.
The actual object doesn't depend on level; we work in coordinates
scaled according to the radii. -/
abbrev stand (X : LCat C r) : LSeries C r :=
  LSeries.of X.seq.base.tower

variable [Linear ℝ C] {a a' : stand X ⟶ stand Y}

/-- This propagator operator is realized by the given series. -/
def Operates (f : X ⟶ Y) (p q : ℝ → ℝ) (a : stand X ⟶ stand Y) : Prop :=
  Emits f.mat (rad X p) (rad Y q) a.series

namespace Operates

lemma emits (h : Operates f p q a) :
    Emits f.mat (rad X p) (rad Y q) a.series := h

lemma unique (h : Operates f p q a) (k : Operates f p q a') : a = a' :=
  LSeries.ext (h.emits.unique k.emits)

lemma unique_of_eq (h : Operates f p q a) (k : Operates f' p q a') (he : f = f') :
    a = a' := h.unique (he ▸ k)

lemma id : Operates (𝟙 X) p p (𝟙 _) := Emits.id
lemma zero : Operates (0 : X ⟶ Y) p q 0 := Emits.zero

lemma add (h : Operates f p q a) (k : Operates f' p q a') :
    Operates (f + f') p q (a + a') := h.emits.add k.emits

lemma neg (h : Operates f p q a) : Operates (-f) p q (-a) := h.emits.neg

lemma sub (h : Operates f p q a) (k : Operates f' p q a') :
    Operates (f - f') p q (a - a') := h.emits.sub k.emits

lemma id_mono {j : stand X ⟶ stand X} (h : Operates (𝟙 X) p q j) : Mono j :=
  ⟨fun {_ _ _} e =>
    have := h.emits.id_mono
    LSeries.ext ((cancel_mono j.series).mp (congrArg LSeries.Hom.series e))⟩

variable [TowerCost C]

lemma comp {g : Y ⟶ Z} {b : stand Y ⟶ stand Z}
    (h : Operates f p q a) (k : Operates g q q' b) :
    Operates (f ≫ g) p q' (a ≫ b) := h.emits.comp k.emits

lemma pow {f : End X} {a : End (stand X)} (h : Operates f p p a) (n : ℕ) :
    Operates (f ^ n : End X) p p (a ^ n : End (stand X)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact id
  | succ n ih => rw [pow_succ, pow_succ]; exact h.comp ih

end Operates

variable [CostLinear ℝ C] [TowerCost C]

namespace Room

private lemma static (e : Room X p q) : ∃ j, Tame j ∧
    Emits (Mat.id X.seq.base) (rad X p) (rad X q) j := by
  obtain ⟨K,hK⟩ := e
  have hk : ∀ x, rad X p x - K ≤ rad X q x :=
    fun x => sub_le_iff_le_add.mpr (hK x)
  refine ⟨_, (Tame.of_ocost_zero (ocost_inc (X := X.seq.base) hk)).smul (Real.exp K),
    Emits.id_of _ fun x => ?_⟩
  rw [Linear.smul_comp, (emits_inc (X := X.seq.base) hk).id_proj, DSeq.rProj, smul_smul,
    ← Real.exp_add, add_sub_cancel]
  rfl

lemma tame (e : Room X p q) :
    Tame ((Mat.id X.seq.base).emit (rad X p) (rad X q)) := by
  obtain ⟨j,hj,h⟩ := e.static
  rwa [h.emit_eq]

/-- Inclusion. -/
def jump (e : Room X p q) : stand X ⟶ stand X :=
  LSeries.const e.tame

lemma jump_series (e : Room X p q) :
    e.jump.series = Formal.const ((Mat.id X.seq.base).emit (rad X p) (rad X q)) := rfl

lemma operates (e : Room X p q) : Operates (𝟙 X) p q e.jump := by
  obtain ⟨_,_,h⟩ := e.static
  refine Emits.id_of _ fun x => ?_
  rw [jump_series, h.emit_eq, DSeq.rProj_series, DSeq.rProj_series, ← Formal.const_comp,
    h.id_proj]

instance (e : Room X p q) : Mono e.jump := e.operates.id_mono

@[simp] lemma jump_self (e : Room X p p) : e.jump = 𝟙 _ := e.operates.unique .id

@[reassoc] lemma jump_comp (e : Room X p q) (e' : Room X q q') :
    e.jump ≫ e'.jump = (e.trans e').jump :=
  (e.operates.comp e'.operates).unique_of_eq (e.trans e').operates (Category.id_comp _)

end Room

lemma Operates.pre (h : Operates f p q a) (e : Room X p' p) :
    Operates f p' q (e.jump ≫ a) :=
  Category.id_comp f ▸ e.operates.comp h

lemma Operates.post (h : Operates f p q a) (e : Room Y q q') :
    Operates f p q' (a ≫ e.jump) :=
  Category.comp_id f ▸ h.comp e.operates

@[reassoc] lemma Operates.square (h : Operates f p q a) (k : Operates f p' q' a')
    (e : Room X p p') (e' : Room Y q q') :
    e.jump ≫ a' = a ≫ e'.jump :=
  (k.pre e).unique (h.post e')

/-- Convergence in `Formal` of the sum, over depths, to this operator. -/
def SumsTo (f : X ⟶ Y) (p q : ℝ → ℝ) (a : stand X ⟶ stand Y) : Prop :=
  HasSum (fun i : X.ι × Y.ι => X.seq.rProj (rad X p) i.1 ≫ f.mat i.2 i.1 ≫
    Y.seq.rIn (rad Y q) i.2) a.series

private lemma operates_of_price {l : Label} (h : LBound r l f.mat)
    {c : ℝ} (hc : 0 < c) (D : ℝ) (ρ : Power)
    (pay : ∀ x y, rad X p x + l.phi (X.d x) (Y.d y) - rad Y q y ≤
        D - c * (|(X.d x:ℝ)|^ρ.val + |(Y.d y:ℝ)|^ρ.val)) :
    ∃ a, Operates f p q a ∧ SumsTo f p q a := by
  refine (Impl.emit_rpow (S := localSys C r) (F := fun _ : Unit => f.mat) (w := fun _ => 0)
    (r := fun _ => ()) (p := fun _ => rad X p) (q := fun _ => rad Y q)
    h.source h.target (.const _ hc) ρ.pos ρ.le ?_).elim fun hw he =>
      ⟨⟨_,hw⟩,(he ()).1,(he ()).2⟩
  exact h.entries.of_le_add (.const _ D) fun e => by linarith only [pay e.x e.y]

namespace Slack

lemma operator_exists (h : Slack f ρ s t) :
    ∃ a, Operates f (geo ρ s) (geo ρ t) a ∧ SumsTo f (geo ρ s) (geo ρ t) a :=
  let ⟨_,hl,hf⟩ := h.bound
  let ⟨_,hc,D,hp⟩ := hf.price
  operates_of_price hl hc D ρ (fun x y => hp _ _
    (Int.cast_nonneg (h.source x)) (Int.cast_nonneg (h.target y)))

/-- Operator under strict schedule. -/
def operator (h : Slack f ρ s t) : stand X ⟶ stand Y :=
  h.operator_exists.choose

lemma operates (h : Slack f ρ s t) : Operates f (geo ρ s) (geo ρ t) h.operator :=
  h.operator_exists.choose_spec.1

lemma sumsTo (h : Slack f ρ s t) : SumsTo f (geo ρ s) (geo ρ t) h.operator :=
  h.operator_exists.choose_spec.2

end Slack

lemma exists_operates (f : X ⟶ Y) (β : Slow) (s : Speed) :
    ∃ t a, Operates f (geo β s) (geo β t) a :=
  let ⟨l,hl⟩ := f.lbound
  let ⟨t,_,hc,D,hp⟩ := race_signed β l s
  ⟨t, (operates_of_price hl hc D β.val (fun _ _ => hp _ _)).imp fun _ => And.left⟩

lemma eventually_operates (f : X ⟶ Y) (β : Slow) (s : Speed) :
    ∀ᶠ t in Filter.atTop, ∃ a, Operates f (geo β s) (geo β t) a :=
  let ⟨t,_,h⟩ := exists_operates f β s
  Filter.eventually_atTop.mpr ⟨t, fun _ e => ⟨_, h.post (.rise Y β e)⟩⟩

end BSD.Depth.Lv

/-! ## Union -/

namespace BSD.Depth.Lv

open CategoryTheory Limits BSD.P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]
    {r : ℝ} {X Y Z : LCat C r}
    {D : Type*} [Category* D] {β γ : Slow}
    {F : LSeries C r ⥤ D} {s t : Speed}

/-- Colimit over all speeds. -/
structure Nursery (β : Slow) (F : LSeries C r ⥤ D) (X : LCat C r) where
  pool : D
  leg (s : Speed) : F.obj (stand X) ⟶ pool
  rise {s t : Speed} (e : s ≤ t) : F.map (Room.rise X β e).jump ≫ leg t = leg s
  hom_ext {A : D} {g g' : pool ⟶ A} : (∀ s, leg s ≫ g = leg s ≫ g') → g = g'
  has_desc {A : D} (g : Speed → (F.obj (stand X) ⟶ A))
    (h : ∀ {s t} (e : s ≤ t), F.map (Room.rise X β e).jump ≫ g t = g s) :
    ∃ k, ∀ s, leg s ≫ k = g s

attribute [reassoc] Nursery.rise

namespace Nursery

variable (n : Nursery β F X)

section
variable {A : D} (g : Speed → (F.obj (stand X) ⟶ A))
    (h : ∀ {s t} (e : s ≤ t), F.map (Room.rise X β e).jump ≫ g t = g s)
include h

def desc : n.pool ⟶ A := (n.has_desc g h).choose

@[reassoc (attr := simp)] lemma leg_desc (s : Speed) : n.leg s ≫ n.desc g h = g s :=
  (n.has_desc g h).choose_spec s
end

/-- Independence of output speed. -/
@[reassoc] lemma output {p : ℝ → ℝ} {f : Y ⟶ X} {a b : stand Y ⟶ stand X}
    (h : Operates f p (geo β s) a) (k : Operates f p (geo β t) b) :
    F.map a ≫ n.leg s = F.map b ≫ n.leg t := by
  rw [← n.rise (le_max_left s t), ← n.rise (le_max_right s t),
    ← Category.assoc, ← F.map_comp,
    (h.post _).unique (k.post (.rise X β (le_max_right s t))),
    F.map_comp, Category.assoc]

/-- Diagram. -/
@[instance_reducible]
def system (β : Slow) (X : LCat C r) : Speed ⥤ LSeries C r where
  obj _ := stand X
  map e := (Room.rise X β (leOfHom e)).jump
  map_id _ := Room.jump_self _
  map_comp _ _ := (Room.jump_comp ..).symm

variable [HasColimitsOfShape Speed D]

def standard (β : Slow) (F : LSeries C r ⥤ D) (X : LCat C r) : Nursery β F X where
  pool := colimit (system β X ⋙ F)
  leg := colimit.ι (system β X ⋙ F)
  rise e := colimit.w (system β X ⋙ F) (homOfLE e)
  hom_ext h := colimit.hom_ext h
  has_desc {A} g h :=
    let c : Cocone (system β X ⋙ F) :=
      ⟨A, ⟨g, fun _ _ e => (h (leOfHom e)).trans (Category.comp_id _).symm⟩⟩
    ⟨colimit.desc _ c, colimit.ι_desc c⟩

end Nursery

/-- Action on the union. -/
structure Pools (n : Nursery β F X) (m : Nursery β F Y)
    (f : X ⟶ Y) (g : n.pool ⟶ m.pool) : Prop where
  square {s t a} (h : Operates f (geo β s) (geo β t) a) :
    n.leg s ≫ g = F.map a ≫ m.leg t

attribute [reassoc] Pools.square

variable {n : Nursery β F X} {m : Nursery β F Y}
    {f f' : X ⟶ Y} {g g' : n.pool ⟶ m.pool}

namespace Pools

lemma unique (h : Pools n m f g) (k : Pools n m f g') : g = g' := by
  refine n.hom_ext fun s => ?_
  obtain ⟨_,_,ha⟩ := exists_operates f β s
  rw [h.square ha, k.square ha]

lemma unique_of_eq (h : Pools n m f g) (k : Pools n m f' g') (he : f = f') :
    g = g' := h.unique (he ▸ k)

lemma test (h : ∀ s, ∃ t a, Operates f (geo β s) (geo β t) a ∧
    n.leg s ≫ g = F.map a ≫ m.leg t) : Pools n m f g :=
  ⟨fun {s _ _} ha =>
    let ⟨_,_,hb,he⟩ := h s
    he.trans (m.output hb ha)⟩

lemma exists_map (n : Nursery β F X) (m : Nursery β F Y) (f : X ⟶ Y) :
    ∃ g, Pools n m f g := by
  choose t a h using exists_operates f β
  obtain ⟨g,hg⟩ := n.has_desc (fun s => F.map (a s) ≫ m.leg (t s)) (by
    intro s s' e
    rw [← Category.assoc, ← F.map_comp]
    exact m.output ((h s').pre _) (h s))
  exact ⟨_, test fun s => ⟨_, _, h s, hg s⟩⟩

lemma id : Pools n n (𝟙 X) (𝟙 _) :=
  test fun _ => ⟨_,_,.id, by simp⟩

lemma comp {o : Nursery β F Z} {f' : Y ⟶ Z} {g' : m.pool ⟶ o.pool}
    (h : Pools n m f g) (k : Pools m o f' g') :
    Pools n o (f ≫ f') (g ≫ g') := by
  refine test fun s => ?_
  obtain ⟨t,_,ha⟩ := exists_operates f β s
  obtain ⟨_,_,hb⟩ := exists_operates f' β t
  refine ⟨_,_,ha.comp hb,?_⟩
  rw [h.square_assoc ha, k.square hb, F.map_comp, Category.assoc]

variable [Preadditive D] [F.Additive]

lemma zero : Pools n m 0 0 :=
  test fun s => ⟨s,_,.zero,by simp⟩

lemma add (h : Pools n m f g) (k : Pools n m f' g') :
    Pools n m (f + f') (g + g') := by
  refine test fun s => ?_
  obtain ⟨_, ⟨_,ha⟩, ⟨_,hb⟩⟩ :=
    ((eventually_operates f β s).and (eventually_operates f' β s)).exists
  refine ⟨_,_,ha.add hb,?_⟩
  rw [Preadditive.comp_add, h.square ha, k.square hb, F.map_add, Preadditive.add_comp]

lemma neg (h : Pools n m f g) : Pools n m (-f) (-g) := by
  refine test fun s => ?_
  obtain ⟨_,_,ha⟩ := exists_operates f β s
  refine ⟨_,_,ha.neg,?_⟩
  rw [Preadditive.comp_neg, h.square ha, F.map_neg, Preadditive.neg_comp]

lemma sub (h : Pools n m f g) (k : Pools n m f' g') :
    Pools n m (f - f') (g - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

end Pools

def Nursery.map (n : Nursery β F X) (m : Nursery β F Y) (f : X ⟶ Y) :
    n.pool ⟶ m.pool := (Pools.exists_map n m f).choose

lemma Nursery.pools (n : Nursery β F X) (m : Nursery β F Y) (f : X ⟶ Y) :
    Pools n m f (n.map m f) := (Pools.exists_map n m f).choose_spec

section
variable [HasColimitsOfShape Speed D] (β F)

/-- Growth realization, as functor. -/
@[instance_reducible] def harvest : LCat C r ⥤ D where
  obj X := (Nursery.standard β F X).pool
  map f := (Nursery.standard β F _).map _ f
  map_id _ := (Nursery.pools ..).unique .id
  map_comp _ _ := (Nursery.pools ..).unique ((Nursery.pools ..).comp (Nursery.pools ..))

lemma harvest_pools (f : X ⟶ Y) :
    Pools (.standard β F X) (.standard β F Y) f ((harvest β F).map f) :=
  Nursery.pools ..

instance [Preadditive D] [F.Additive] : (harvest β F).Additive where
  map_add := (harvest_pools ..).unique ((harvest_pools ..).add (harvest_pools ..))

end

variable {p q : ℝ → ℝ} {a : stand X ⟶ stand Y}

namespace Nursery

variable (n)

/-- Inclusion into a single level. -/
def sendTo (e : ∀ s, Room X (geo β s) p) : n.pool ⟶ F.obj (stand X) :=
  n.desc (fun s => F.map (e s).jump) (fun _ => by rw [← F.map_comp, Room.jump_comp])

@[reassoc]
lemma leg_sendTo (e : ∀ s, Room X (geo β s) p) (s : Speed) :
    n.leg s ≫ n.sendTo e = F.map (e s).jump :=
  n.leg_desc ..

@[reassoc]
lemma sendTo_jump (e : ∀ s, Room X (geo β s) p) (e' : Room X p q) :
    n.sendTo e ≫ F.map e'.jump = n.sendTo (fun s => (e s).trans e') := by
  refine n.hom_ext fun s => ?_
  rw [leg_sendTo_assoc, leg_sendTo, ← F.map_comp, Room.jump_comp]

/-- Inclusion into an exponential level. -/
def send (hX : X.toShape.Nonneg) (t : Speed) : n.pool ⟶ F.obj (stand X) :=
  n.sendTo fun s => .exp hX β s t

@[reassoc]
lemma leg_send (hX : X.toShape.Nonneg) (s t : Speed) :
    n.leg s ≫ n.send hX t = F.map (Room.exp hX β s t).jump :=
  n.leg_sendTo ..

end Nursery

namespace Pools

@[reassoc]
lemma comm_sendTo (h : Pools n m f g) (k : Operates f p q a)
    (e : ∀ s, Room X (geo β s) p) (e' : ∀ t, Room Y (geo β t) q) :
    n.sendTo e ≫ F.map a = g ≫ m.sendTo e' := by
  refine n.hom_ext fun s => ?_
  obtain ⟨t,_,hb⟩ := exists_operates f β s
  rw [n.leg_sendTo_assoc, h.square_assoc hb, m.leg_sendTo,
    ← F.map_comp, hb.square k (e s) (e' t), F.map_comp]

@[reassoc]
lemma comm_send (h : Pools n m f g) (k : Operates f (geo linear s) (geo linear t) a)
    (hX : X.toShape.Nonneg) (hY : Y.toShape.Nonneg) :
    n.send hX s ≫ F.map a = g ≫ m.send hY t := h.comm_sendTo k ..

end Pools

namespace Nursery

variable (n) (n' : Nursery γ F X)
    (hX : X.toShape.Nonneg) (e : β.val.val < γ.val.val)

include hX e

/-- Inclusion into a union at larger exponent. -/
def relay : n.pool ⟶ n'.pool :=
  n.sendTo (fun s => .race hX e s 1) ≫ n'.leg 1

lemma leg_relay (s t : Speed) :
    n.leg s ≫ n.relay n' hX e = F.map (Room.race hX e s t).jump ≫ n'.leg t := by
  rw [relay, leg_sendTo_assoc]
  exact n'.output (Room.race hX e s 1).operates (Room.race hX e s t).operates

lemma relay_eq (t : Speed) : n.relay n' hX e =
    n.sendTo (fun s => .race hX e s t) ≫ n'.leg t := by
  refine n.hom_ext fun s => ?_
  rw [leg_sendTo_assoc, leg_relay n n' hX e s t]

@[reassoc]
lemma relay_send (t : Speed) :
    n.relay n' hX e ≫ n'.send hX t = n.send hX t := by
  rw [relay, Category.assoc, leg_send, sendTo_jump]
  rfl

end Nursery

@[reassoc]
lemma Pools.comm_relay {n' : Nursery γ F X} {m' : Nursery γ F Y}
    {g' : n'.pool ⟶ m'.pool}
    (h : Pools n m f g) (k : Pools n' m' f g')
    (hX : X.toShape.Nonneg) (hY : Y.toShape.Nonneg)
    (e : β.val.val < γ.val.val) :
    n.relay n' hX e ≫ g' = g ≫ m.relay m' hY e := by
  obtain ⟨t,_,ha⟩ := exists_operates f γ 1
  rw [Nursery.relay, Category.assoc, k.square ha, m.relay_eq _ hY e t,
    h.comm_sendTo_assoc ha _ (fun s => .race hY e s t)]

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
