module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Render


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C] {m : Medium C}

namespace Atlas
variable (a : Atlas C)

def part (x : m.Patch) : a.T :=
  (a.cover _ x.fin.lt_top).choose

def partIso (x : m.Patch) : a.incl.obj (a.part x) ≅ x.chart.obj :=
  (a.cover _ x.fin.lt_top).choose_spec.some

def page (x : m.Patch) : m.Chart where
  obj := a.incl.obj (a.part x)
  inc := x.chart.inc.comp (ap (a.partIso _).hom)
  inj := x.chart.inj.comp (injective_ap _)

lemma page_space (x : m.Patch) : (a.page x).space = x.space := by
  rw [← x.chart_space]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := surjective_ap (a.partIso x).hom v
    exact ⟨_,rfl⟩

lemma part_len (x : m.Patch) : SharedCat.len (a.part x) = x.size := by
  rw [x.size_of_chart (a.page_space _)]
  change _ = (elen (a.incl.obj _)).toReal
  rw [a.len,ENNReal.toReal_ofReal]
  exact Length.chosen.nonneg' _

abbrev E (X : a.T) := El (a.incl.obj X)
abbrev eval {X Y : a.T} (f : X ⟶ Y) : a.E X →ₗ[R C] a.E Y :=
  ap (a.incl.map f)

def enter (x : m.Patch) : a.E (a.part x) →ₗ[R C] m.M := (a.page x).inc

lemma mem (x : m.Patch) (v) : a.enter x v ∈ x := by
  rw [← Medium.Patch.mem_space, ← a.page_space]
  exact ⟨_,rfl⟩

lemma enter_ext {X : a.T} {x : m.Patch} {f g : X ⟶ a.part x}
    (h : ∀ v, a.enter x (a.eval f v) = a.enter x (a.eval g v)) : f = g :=
  a.incl.map_injective (ap_ext fun v => (a.page x).inj (h v))

lemma enter_lift {X : a.T} {x : m.Patch} (f : a.E X →ₗ[R C] m.M)
    (h : ∀ v, f v ∈ x) :
    ∃ g : X ⟶ a.part x, ∀ v, a.enter x (a.eval g v) = f v := by
  obtain ⟨g,e⟩ := (a.page x).lifts f (fun v => by rw [page_space]; exact h v)
  exact ⟨a.incl.preimage g, by intro v; rw [eval,a.incl.map_preimage]; exact e v⟩

lemma eval_comp {X Y Z : a.T} (f : X ⟶ Y) (g : Y ⟶ Z) (v) :
    a.eval (f ≫ g) v = a.eval g (a.eval f v) := by simp [eval]

variable {x y z : m.Patch}

lemma plan (h : x ≤ y) :
    ∃ f : a.part x ⟶ a.part y, ∀ v, a.enter y (a.eval f v) = a.enter x v :=
  a.enter_lift (a.enter x) (fun v => Medium.Patch.le_iff_mem.mp h (a.mem _ v))

def rise (h : x ≤ y) := (a.plan h).choose

@[simp] lemma enter_rise (h : x ≤ y) v :
    a.enter y (a.eval (a.rise h) v) = a.enter x v :=
  (a.plan h).choose_spec v

lemma rise_trans (h : x ≤ y) (k : y ≤ z) : a.rise (h.trans k) = a.rise h ≫ a.rise k :=
  a.enter_ext (by simp [eval_comp])

instance (h : x ≤ y) : Mono (a.rise h) where
  right_cancellation _ _ w := a.enter_ext fun v => by
    rw [← a.enter_rise h,← a.eval_comp,w,a.eval_comp,a.enter_rise]

lemma le_cut {S : Subobject (a.part z)} (h : x ≤ z) :
    S ≤ Subobject.mk (a.rise h) ↔
      ∀ v, a.enter z (a.eval S.arrow v) ∈ x := by
  constructor
  · intro he v
    rw [← Subobject.ofLEMk_comp he,a.eval_comp,a.enter_rise]
    exact a.mem _ _
  · intro he
    obtain ⟨g,e⟩ := a.enter_lift ((a.enter z).comp (a.eval S.arrow)) he
    suffices Subobject.mk S.arrow ≤ Subobject.mk (a.rise h) by simpa using this
    exact Subobject.mk_le_mk_of_comm g (a.enter_ext fun v => by rw [a.eval_comp,a.enter_rise]; exact e v)

def sheet : Sheet m.Patch a.T where
  obj := a.part
  map f := a.rise (leOfHom f)
  map_id _ := a.enter_ext fun v => by rw [a.enter_rise]; simp [eval]
  map_comp _ _ := a.rise_trans ..
  mono _ := inferInstanceAs (Mono (a.rise _))
  inf_cut h k := by
    change imageSubobject (a.rise h) ⊓ imageSubobject (a.rise k) =
      imageSubobject (a.rise _)
    rw [imageSubobject_mono,imageSubobject_mono,imageSubobject_mono]
    apply eq_of_forall_le_iff
    simp [a.le_cut,forall_and]

variable {I K : Type} [Fintype I] [Fintype K] {z' : Ribbon}

def render (s : Master z' I K m) : Render s.dial.toGauge a.T where
  scene := a.sheet.reindex Subtype.val (fun _ _ => rfl)
  len_scene _ := a.part_len _

variable [Linear ℚ C]

/-- Bring endomorphisms of the operator-theater chart back to its object
in the tensor category. -/
def bring (x : m.Patch) : End x.chart.obj ≃ₐ[ℚ] End (a.part x) :=
  let f : End (a.part x) →+* End (a.incl.obj (a.part x)) :=
    { toFun := a.incl.map
      map_one' := a.incl.map_id _
      map_mul' u v := a.incl.map_comp v u
      map_add' _ _ := a.incl.map_add
      map_zero' := a.incl.map_zero _ _ }
  let g : End (a.incl.obj (a.part x)) ≃+* End x.chart.obj :=
    { (a.partIso x).conj with
      map_add' := by
        simp [Iso.conj_apply]
        intro u v
        erw [Preadditive.add_comp, Preadditive.comp_add] }
  (AlgEquiv.ofBijective (g.toRingHom.comp f).toRatAlgHom
    (g.bijective.comp ⟨a.incl.map_injective,a.incl.map_surjective⟩)).symm

end Atlas

variable {I K : Type} [Fintype I] [Fintype K]
  {P : K → Pencil} {z : Ribbon} {q : Quartet}

abbrev combined (t : I → Twist P) : Box (Coord I K) :=
  fun j => (t j.1).box j.2

/-- Twisted block data in a medium. -/
structure Layers (P : K → Pencil) (z : Ribbon) (I : Type) [Fintype I] (m : Medium C) where
  layer : Ctx z I K → (I → Twist P) → m.Patch
  volume a t : (layer a t).size = a.vol
  grow {a c} (h : a ≤ c) t : layer a t ≤ layer c t
  price a t u : layer a (t + u) ≤ layer (a + .box (combined u)) t
  cue {x : Twist P} {n} {y : Fin n → Bar K × Twist P}
    (h : Cue x y) (i a t) : layer a (t + solo i x) ≤
      Finset.univ.sup fun j => layer (a + .bars (solo i (y j).1)) (t + solo i (y j).2)

structure Layers.Carries (l : Layers P z I m) (s : Company z I K m) : Prop where
  ground a : l.layer a 0 = s.space a
  witness {J : Type} [Countable J] (a : J → Ctx z I K) (t : J → I → Twist P)
    (e : Eqs J) (k : J)
    (h : Possible (fun δ j x => x ∈ l.layer (a j + .box (.ball δ)) (t j)) e k) :
    ∃ f : J → s.A, Satisfies e f ∧ s.Pure (f k) ∧
      ∀ j c d, s.board.push (f j) (l.layer c d) ≤ l.layer (c + a j) (d + t j)

structure Recital (P : K → Pencil) (z : Ribbon) (I : Type) [Fintype I] (m : Medium C)
    extends Master z I K m, Layers P z I m where
  carries : toLayers.Carries toCompany
  home (j) : tick j 0 = 1

lemma Layers.Carries.recital {l : Layers P z I m} {s : Company z I K m} (h : l.Carries s) :
    ∃ r : Recital P z I m, r.toLayers = l := by
  have w : s.Witness := by
    constructor
    intro J _ a e k p
    obtain ⟨f,v,u,b⟩ := h.witness a (fun _ => 0) e k (by simp_rw [h.ground]; exact p)
    exact ⟨f,fun j c => by simpa [h.ground] using b j c 0,v,u⟩
  obtain ⟨s',rfl,home⟩ := w.exists_master
  exact ⟨⟨s',l,h,home⟩,rfl⟩

namespace Block
variable (B : Block P z I q)

lemma price (a t u) :
    B.b a (t + u) ≤ B.b (a + .box (combined u)) t := by
  have h (s : Finset I) (a t) :
      B.b a (t + ∑ i ∈ s, solo i (u i)) ≤
      B.b (a + .bars (∑ i ∈ s, solo i (u i).cost)) t := by
    classical
    induction s using Finset.induction_on generalizing a t with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      rw [add_left_comm t,add_comm (solo i (u i)),Ctx.bars_add,← add_assoc a]
      apply le_trans _ (ih ..)
      simpa using B.cue (.cost (u i)) i a (t + ∑ j ∈ s, solo j (u j))
  simpa only [sum_solo u,sum_solo (fun i => (u i).cost), Twist.bars_cost] using h Finset.univ a t

lemma plain_bound (a t) :
    B.b a t ≤ B.b (a + .box (combined t)) 0 := by
  simpa using B.price a 0 t

def hull : Submodule (R B.D) (El B.X) where
  carrier := {x | ∃ a, x ∈ B.b a 0}
  zero_mem' := ⟨0, Subobject.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨a,hx⟩ ⟨c,hy⟩
    exact ⟨a⊔c,Subobject.add_mem _ (mem_of_le (B.mono le_sup_left _) hx)
      (mem_of_le (B.mono le_sup_right _) hy)⟩
  smul_mem' r := by
    rintro x ⟨a,hx⟩
    exact ⟨_, Subobject.smul_mem _ _ hx⟩

lemma b_hull (a t) {x : El B.X} (hx : x ∈ B.b a t) : x ∈ B.hull :=
  ⟨_,mem_of_le (B.plain_bound a t) hx⟩

section
attribute [local instance] Medium.elRat

lemma rational (r : ℚ) {x} (hx : x ∈ B.hull) : r • x ∈ B.hull := by
  obtain ⟨a,y,rfl⟩ := hx
  exact ⟨a,r • y,map_rat_smul _ _ _⟩

@[instance_reducible] def hullRat : Module ℚ B.hull :=
  let U : Submodule ℚ (El B.X) :=
    { carrier := B.hull
      zero_mem' := B.hull.zero_mem
      add_mem' := B.hull.add_mem
      smul_mem' := B.rational }
  inferInstanceAs (Module ℚ U)
end

def safeChart (S : Subobject B.X) (h : ∀ x : El B.X, x ∈ S → x ∈ B.hull) :
    CellChart (C:=B.D) B.hull where
  obj := S
  inc := (ap S.arrow).codRestrict B.hull fun _ => h _ (arrow_mem ..)
  inj _ _ e := injective_ap S.arrow (congrArg Subtype.val e)

lemma safe_mem (S h) (x : B.hull) : x ∈ (B.safeChart S h).space ↔ x.val ∈ S :=
  exists_congr fun _ => Subtype.ext_iff

def stage (a t) := B.safeChart (B.b a t) (fun _ => B.b_hull _ _)

lemma stage_le {a c t u} (h : B.b a t ≤ B.b c u) :
    (B.stage a t).space ≤ (B.stage c u).space := by
  intro x
  unfold stage
  rw [safe_mem,safe_mem]
  exact mem_of_le h

def room : Medium B.D where
  M := B.hull
  rat := B.hullRat
  stages := Set.range fun a => B.stage a 0
  fin := by
    rintro _ ⟨a,rfl⟩
    change esize (B.b a 0) ≠ ⊤
    rw [B.vol]
    exact ENNReal.ofReal_ne_top
  cover x := by
    obtain ⟨a,h⟩ := x.property
    exact ⟨_,⟨a,rfl⟩,(B.safe_mem ..).mpr h⟩
  upper := by
    rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩
    exact ⟨_,⟨a⊔c,rfl⟩,B.stage_le (B.mono le_sup_left _),B.stage_le (B.mono le_sup_right _)⟩

def seat : B.room.M →ₗ[R B.D] El B.X :=
  B.hull.subtype

lemma seat_inj : Function.Injective B.seat := Subtype.val_injective

def patch (a : Ctx z I K) (t : I → Twist P) : B.room.Patch where
  space := (B.stage a t).space
  represented := ⟨B.stage a t,rfl⟩
  bounded := ⟨_,⟨_,rfl⟩,B.stage_le (B.plain_bound ..)⟩

lemma mem_patch (a t x) : x ∈ B.patch a t ↔ B.seat x ∈ B.b a t :=
  B.safe_mem ..

/-- Corresponding finite cuts. -/
def hosts (p : B.room.Patch) (S : Subobject B.X) :=
  p.space.map B.seat = FM.submodule S

lemma hosts_patch (a t) : B.hosts (B.patch a t) (B.b a t) := by
  refine Submodule.ext fun x => ⟨?_,?_⟩
  · rintro ⟨y,h,rfl⟩
    exact (B.mem_patch ..).mp h
  · intro h
    have hx : x ∈ B.hull := B.b_hull _ _ h
    exact ⟨(⟨x,hx⟩ : B.hull),(B.mem_patch ..).mpr h,rfl⟩

namespace hosts
variable {B} {p p' : B.room.Patch} {S T : Subobject B.X}

lemma sup (h : B.hosts p S) (k : B.hosts p' T) :
    B.hosts (p ⊔ p') (S ⊔ T) := by
  unfold hosts at *
  rw [Medium.Patch.space_sup, Submodule.map_sup,h,k,submodule_sup]

lemma inf (h : B.hosts p S) (k : B.hosts p' T) :
    B.hosts (p ⊓ p') (S ⊓ T) := by
  unfold hosts at *
  rw [Medium.Patch.space_inf, Submodule.map_inf _ B.seat_inj,h,k,submodule_inf]

lemma join {ι : Type} {p : ι → B.room.Patch} {S : ι → Subobject B.X}
    (s : Finset ι) (h : ∀ i, B.hosts (p i) (S i)) :
    B.hosts (s.sup p) (s.sup S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hosts,submodule_bot]
  | insert i s _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert]
    exact (h _).sup ih

lemma le (h : B.hosts p S) (k : B.hosts p' T) : p ≤ p' ↔ S ≤ T := by
  unfold hosts at *
  rw [← FM.submodule.le_iff_le,← h, ← k,
    Submodule.map_le_map_iff_of_injective B.seat_inj]
  rfl

lemma size (h : B.hosts p S) : p.size = (esize S).toReal := by
  let c : CellChart (C:=B.D) (El B.X) :=
    ⟨p.chart.obj,B.seat.comp p.chart.inc,B.seat_inj.comp p.chart.inj⟩
  have e : c.space = (ap S.arrow).range := by
    change (B.seat.comp p.chart.inc).range = _
    rw [LinearMap.range_comp, show p.chart.inc.range = _ from p.chart_space]
    exact h
  have b := c.range_bounds _ e.ge
  exact congrArg ENNReal.toReal (le_antisymm (b.2 e.le) (b.1 (injective_ap _)))

lemma term {ι : Type} {p : ι → B.room.Patch} {S : ι → Subobject B.X}
    (t : LatTerm ι) (h : ∀ i, B.hosts (p i) (S i)) :
    B.hosts (t.eval p) (t.eval S) := by
  induction t with
  | atom i => exact h i
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

end hosts

def layers : Layers P z I B.room where
  layer := B.patch
  volume a t := by
    rw [(B.hosts_patch ..).size,B.vol,ENNReal.toReal_ofReal]
    exact Ctx.volOn_nonneg ..
  grow h t := B.stage_le (B.mono h t)
  price _ _ _ := B.stage_le (B.price ..)
  cue h i a t := ((B.hosts_patch ..).le (hosts.join _ (fun _ => B.hosts_patch ..))).mpr
    (B.cue h i a t)

def theater : Theater z I K B.room where
  space x := B.patch x 0
  space_inf x y := by
    ext
    simp [mem_patch,B.meet]
  size_space x := B.layers.volume _ _
  large p := by
    obtain ⟨_,⟨a,rfl⟩,h⟩ := p.bounded
    exact ⟨_,Medium.Patch.space_le_space.mp
      (h.trans (B.stage_le (B.mono a.le_box_cap _)))⟩

def restriction (g : End B.X) (f : B.room.Op) : Prop :=
  ∀ x, B.seat (f x) = ap g (B.seat x)

def crew : Set B.room.Op :=
  {f | B.theater.Bounded f ∧ ∃ g ∈ B.ops, B.restriction g f}

lemma crew_comm : ∀ f ∈ B.crew, ∀ f' ∈ B.crew, Commute f f' := by
  rintro f ⟨_,g,hg,h⟩ f' ⟨_,g',hg',h'⟩
  refine LinearMap.ext fun x => B.seat_inj ?_
  change B.seat (f (f' x)) = B.seat (f' (f x))
  rw [h,h',h',h,← ap_comp,← ap_comp]
  rw [show g' ≫ g = g ≫ g' from (B.comm g hg g' hg').eq]

lemma applies {g : End B.X} {a t}
    (h : ∀ c d, (B.b c d).push g ≤ B.b (a+c) (t+d)) (c d x)
    (hx : x ∈ B.patch c d) :
    ap g (B.seat x) ∈ B.b (c+a) (d+t) := by
  rw [add_comm c, add_comm d]
  exact mem_of_le (h ..) ((mem_push ..).mpr ⟨_, (B.mem_patch ..).mp hx,rfl⟩)

lemma restrict {g : End B.X} {a t} (hg : g ∈ B.ops)
    (h : ∀ c d, (B.b c d).push g ≤ B.b (a+c) (t+d)) :
    ∃ f ∈ B.crew, B.restriction g f := by
  let f : B.room.Op := ((ap g).comp B.seat).codRestrict B.hull (fun x => by
    obtain ⟨_,hx⟩ := B.theater.cover x
    exact B.b_hull _ _ (B.applies h _ _ _ hx))
  have s : B.theater.Shift f (a + .box (combined t)) := by
    intro r x hx
    rw [← add_assoc]
    apply (B.mem_patch ..).mpr
    exact mem_of_le (B.price _ _ _) (B.applies h _ _ _ hx)
  have r : B.restriction g f := fun _ => rfl
  exact ⟨_,⟨s.bounded,g,hg,r⟩,r⟩

lemma carries_company :
    ∃ s : Company z I K B.room, B.layers.Carries s := by
  obtain ⟨s,hs,lift⟩ := B.theater.maximal B.crew (fun _ h => h.1) B.crew_comm
  refine ⟨s,?_,?_⟩
  · rw [hs]; exact fun _ => rfl
  intro J _ a t e k hp
  obtain ⟨g,he,hk,hg⟩ := B.witness a t e k (by
    intro u hku δ hδ
    obtain ⟨x,hm,he,hk⟩ := hp u hku δ hδ
    refine ⟨fun j => B.seat (x j), fun j hj => (B.mem_patch ..).mp (hm j hj),
      fun _ _ h => by rw [← map_sum, ← map_sum, he _ _ h], ?_⟩
    simpa using B.seat_inj.ne hk)
  have h (j) : ∃ f, B.restriction (g j) (s.act f) := by
    obtain ⟨f,hf,r⟩ := B.restrict (hg j).1 (hg j).2
    obtain ⟨_,rfl⟩ := lift f hf
    exact ⟨_,r⟩
  choose f hf using h
  unfold restriction at hf
  refine ⟨f, ?_, ?_, ?_⟩
  · have key (u : Finset J) : B.restriction (∑ j ∈ u, g j) (s.act (∑ j ∈ u, f j)) := by
      classical
      intro x
      induction u using Finset.induction_on with
      | empty => simp
      | insert i u hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add,
          LinearMap.add_apply,map_add,ih,hf]
        exact (ap_add ..).symm
    exact fun _ _ hv => s.inj <| LinearMap.ext fun x => B.seat_inj
      (by rw [key _ x,key _ x,he _ _ hv])
  · intro x y he
    apply B.seat_inj
    have : IsIso (g k) := by
      obtain ⟨u,hu⟩ := hk
      rw [← hu]
      exact ⟨(↑u⁻¹ : End B.X), u.inv_mul, u.mul_inv⟩
    exact injective_ap (g k) (by rw [← hf,← hf,he])
  · intro j c d
    rw [s.push_le]
    intro x hx
    apply (B.mem_patch ..).mpr
    rw [hf]
    exact B.applies (hg j).2 _ _ _ hx

theorem recital :
    ∃ r : Recital P z I B.room, r.toLayers = B.layers ∧
      q.Snapshot r.dial.read r.dial.size := by
  obtain ⟨_,h⟩ := B.carries_company
  obtain ⟨r,e⟩ := h.recital
  refine ⟨_,e,fun i j ne c t => ?_⟩
  simp_rw [Master.dial_read, ← r.carries.ground,e]
  rw [← B.snapshot i j ne c t]
  exact (hosts.term t (fun _ => B.hosts_patch ..)).size

/-- Rendered sharp pairs at source. -/
lemma sharp {r : Recital P z I B.room}
    (snap : q.Snapshot r.dial.read r.dial.size) (sh : q.Sharp) :
    r.dial.SharpPairs r.dial_meets (B.atlas.render r.toMaster) :=
  Dial.Displays.sharpPairs (Dial.displays rfl snap) sh _ _

end Block
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
