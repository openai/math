module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Spotlight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Fresco
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Installation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Screen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Screen.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Compare

/-!
# From installation to comparison at a station

A full seat with canonical tags for paint. The tick solves the
deck and refinement conditions automatically when it is visible at
a level. For incidence and for cochain evaluation, combine the
sector projection with glint: when the root is shown, tags can be
chosen at all vertices matching tile colors simultaneously.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open Common P2 Raw SharedCat Mobile Formal
open scoped Cut Classical FastTower FastRoll

variable {C : P4.Context} {J : Finset ℝ} {p : Nat.Primes} {I : Type}
variable {s t : Faces J} {W : Coloring}


variable {u : Bench C J p} {D : Sheet C} {j : ℕ}
variable {X : Station u.n} {v : View p X.ι} {L L' : OpenNormalSubgroup X.Q}

variable [Fintype I]

public structure Lens {M : FAb} {N : Specimen u D M I} (K : Installation N) where
  coat : N.camera.Coat (E := incl C) (D.wTagObj M.obj)
  fits {s : Faces J} (A : u.Key s) : coat.compatible (K.chart A) (D.tag (item A) M)

lemma Installation.fire {M : FAb} {N : Specimen u D M I} (K : Installation N)
    (f : End M) {P Q} (h : P ≤ Q) :
    N.entry P ≫ N.fire (K.set f) h = D.W.map f.hom ≫ N.entry Q := by
  rw [Negative.entry,Negative.entry,Negative.fire,
    Category.assoc,Ledger.Op.nat_assoc,Ledger.tr_comp,← Category.assoc,K.unit,
    Category.assoc]

/-- Full seat with default tags via global quotient. -/
public structure Lit (u : Bench C J p) (X : Station u.n) (v : View p X.ι) : Prop where
  full : X.seat.full = true
  tag (F x) : X.seat.Tags F x (v.q ∘ x)
  palette {x y} : u.n.Agree x y → v.q x = v.q y

namespace Lit

-- allowing uniform ambient assumptions
variable [IsTopologicalGroup X.Q] [CompactSpace X.Q]
variable (h : Lit u X v)

include h in
lemma allows (L : OpenNormalSubgroup X.Q) : u.allows (v.colors L) :=
  ⟨(v.colors L).loc,fun a => congrArg L.quotient (h.palette a)⟩

/-- Tick visible at this level. -/
def Sharp (X : Station u.n) (L : OpenNormalSubgroup X.Q) : Prop :=
  ∀ x y, L.quotient x = L.quotient y → X.tick x = X.tick y

omit [IsTopologicalGroup X.Q] [CompactSpace X.Q] in
lemma Sharp.mono [IsTopologicalGroup X.Q] [CompactSpace X.Q]
    (k : Sharp X L) (e : L' ≤ L) : Sharp X L' :=
  fun x y a => k x y (L.quotient_eq.mpr (e (L'.quotient_eq.mp a)))

lemma sharp_exists [TotallyDisconnectedSpace X.Q] : ∃ L, Sharp X L := by
  let : TopologicalSpace (X.A ⟶ X.A) := ⊥
  have : DiscreteTopology (X.A ⟶ X.A) := ⟨rfl⟩
  obtain ⟨L,g,e⟩ := (OpenNormalSubgroup.eventually_factor X.lc_tick.continuous).exists
  exact ⟨L,fun x y a => by rw [e x,e y,a]⟩

def key (X : Station u.n) (x : X.Q) : (End X.A)ˣ :=
  ⟨X.tick x,X.tock x,X.tock_tick _,X.tick_tock _⟩

def dye (v : View p X.ι) (c : (v.colors L).Color) : (End X.A)ˣ :=
  key X (L.quotient_surjective c).choose

lemma dye_of (k : Sharp X L) {x c} (e : L.quotient x = c) :
    dye v c = key X x :=
  Units.ext (k _ _ ((L.quotient_surjective _).choose_spec.trans e.symm))

lemma coarse (k : Sharp X L) (e : L' ≤ L) (c : (v.colors L').Color) :
    dye v ((v.coarse e).send c) = dye v c := by
  obtain ⟨x,rfl⟩ := L'.quotient_surjective c
  rw [v.coarse_send,dye_of k rfl,dye_of (k.mono e) rfl]

def spin (v : View p X.ι) : WeilGroup p →* End X.A where
  toFun x := X.M.spin (v.w x)
  map_one' := by rw [map_one,FRep.spin_one]; rfl
  map_mul' x y := by rw [map_mul,FRep.spin_mul]; rfl

lemma action (k : Sharp X L) (c : (v.colors L).Color) (w) :
    (dye v (c * (v.colors L).dye (WeilGroup.deck w))).val =
      (dye v c).val * spin v w := by
  obtain ⟨x,rfl⟩ := L.quotient_surjective c
  rw [v.dye, ← map_mul,dye_of k rfl,dye_of k rfl]
  exact X.tick_mul ..

omit [IsTopologicalGroup X.Q] [CompactSpace X.Q] in
lemma Sharp.splits [IsTopologicalGroup X.Q] [CompactSpace X.Q]
    (k : Sharp X L) : Deck.Splits X.M.obj X.ι L := by
  intro d hd m
  have e : X.M.spin d ≫ X.tick 1 = X.tick 1 := by
    rw [← X.tick_mul]
    exact k _ _ (L.quotient_eq.mpr (by simpa using hd))
  have e' : X.M.spin d = 𝟙 _ := by
    rw [← Category.comp_id (X.M.spin d), ← X.tick_tock 1, ← Category.assoc,e]
  rw [← X.M.spin_apply,e']
  rfl

variable {A : u.Key s} {a : v.Tuple L} {x : Paint}

include h

lemma matched (ha : A.Fit a) (hx : Raw.Good A.star x)
    (g : Shown u.n (a (prong s)) (x (prong s))) :
    ∃ y, X.seat.Tags s.val x y ∧
      ∀ i ∈ s.val, L.quotient (y i) = (a i).color := by
  obtain ⟨d,hd,e⟩ := g
  let z : Paint := fun i => x i * d
  have r : u.n.Rel s.val x z := ⟨d,hd,fun _ _ => .refl _⟩
  refine ⟨_,(h.tag _ z).rel r.symm,fun i hi => ?_⟩
  rw [map_mul, ← eq_mul_inv_iff_mul_eq] at e
  change (v.colors L).paint (x i * d) = _
  rw [map_mul]
  exact eq_mul_inv_iff_mul_eq.mp (ha.good hx e hi)

lemma turn (k : Sharp X L) (ha : A.Fit a) {i j : ℝ} (hi : i ∈ s.val) (hj : j ∈ s.val)
    (hx : Raw.Good A.star x) (g : Shown u.n (a (prong s)) (x (prong s))) :
    (Route.refl X).turn s.val i j x =
      (dye v (a j).color / dye v (a i).color).val := by
  obtain ⟨y,hy,e⟩ := h.matched ha hx g
  rw [Route.turn_tags _ hi hj hy,Route.refl_ab,Category.id_comp,
    dye_of k (e _ hi),dye_of k (e _ hj)]
  rfl

lemma listen (k : Sharp X L) (ha : A.Fit a)
    (f : X.ambient.X j) (hf : Visible L f.1) {i : ℝ} (hi : i ∈ s.val)
    {r : Fin (j+1) → ℝ} (hr : ∀ t, r t ∈ s.val)
    (hx : Raw.Good A.star x) (g : Shown u.n (a (prong s)) (x (prong s))) :
    X.listen s.val i r x f = (dye v (a i).color).val.hom (f.1 (v.hues a r)) := by
  obtain ⟨y,hy,e⟩ := h.matched ha hx g
  have c := hf (v.hues a r) (y ∘ r) (fun t => (v.hues_eq a r t).trans (e _ (hr t)).symm)
  rw [X.listen_tags hi hr hy,dye_of k (e _ hi),c]
  rfl

variable {N : Specimen u D X.A I} {K : Installation N} (z : Lens K)

abbrev lim (D : Sheet C) :
    Stars.FaceLimit ((X.force h.full).systemC .f D ⋙ Pro.const) :=
  (X.force h.full).limitC .f D

abbrev floor (D : Sheet C) :=
  floorFaces (U := u.shop) (h.lim D)

abbrev ev (D : Sheet C) : MapType (D.WC .f) X.M.obj X.ι (h.floor D) :=
  (X.force h.full).evalC .f D J

def fresco : Fresco (U := u.shop) z.coat.form (h.lim D) where
  subd := ((X.force h.full).subdivisionC .f D).post _
  cell A := z.coat.chart (z.fits A)
  spin := K.set.comp (spin v)

omit [IsTopologicalGroup X.Q] [CompactSpace X.Q] h in
lemma transport [IsTopologicalGroup X.Q] [CompactSpace X.Q] (h : Lit u X v)
    {A : u.Key s} {B : u.Key t} (e : A.wheel ≤ B.wheel) :
    (D.tag (item A) X.A).Last (D.tag (item B) X.A)
      (pass D X.A e ≫ D.act (item B) ((Route.refl X).turn t.val (prong s) (prong t)))
      (Atelier.move ((X.force h.full).systemC .f D) e) := by
  erw [← X.system_map h.full D (item A) (item B) (homOfLE e)]
  unfold Atelier.move
  erw [Station.map_force h.full, Station.map_force h.full]
  exact ((D.venueTag _).arrow_relates X.transport e).last

def batch (k : Sharp X L) : (h.fresco z).Batch (v.colors L) where
  allows := h.allows L
  tick c := Units.map K.set (dye v c)
  action c w := by
    rw [Units.coe_map,action k, map_mul]; rfl
  travel {s t A B} e {b β} hb hc := by
    have hi : prong s ∈ t.val := e.1 (prong_mem _)
    have hj := prong_mem t
    rw [← map_div, Units.coe_map]
    apply z.coat.travel (z.fits A) (z.fits B) (h.transport e)
    exact K.travel_proj B (h.allows L) b hc e ((Route.refl X).label_turn hi hj) _
      (fun _ => h.turn k hb hi hj)

open EW (gen)
open FaceRead
omit [IsTopologicalGroup X.Q] [CompactSpace X.Q] h in
@[reassoc]
lemma ev_tread [IsTopologicalGroup X.Q] [CompactSpace X.Q] (h : Lit u X v)
    (A : u.Key s) (hs : s.val.card = j+1) :
    (h.ev D).f j ≫ (F J).π (h.floor D) j s ≫ tread (h.lim D) A =
      Pro.const.map (X.emitC .f D (item A) (vertices s.val hs) (FaceRead.mem _ _)) := by
  refine ((X.force h.full).eval_projC .f D J s hs (item A) le_rfl).trans ?_
  exact congrArg _ (Category.comp_id _)

omit h in
lemma wire (D : Sheet C) {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) :
    (D.wTagObj A).Last (D.wTagObj B) (D.W.map f) ((D.WC .f).map f) :=
  FTag.Relates.last (E := incl C) (D.wTag.relates_map f)

omit h in
lemma spark (D : Sheet C) {A : ModuleCat.{0} ℤ} (m : A) :
    (D.wTagObj EW.Z).Last (D.wTagObj A) (gen D.W m) (gen (D.WC .f) m) :=
  wire D _

omit h in
lemma map_gen_two {D : Sheet C} {A B : ModuleCat.{0} ℤ} {m : A} {n : B}
    {Y Z : IP C} {f : (D.WC .f).obj A ⟶ Y} {g : Y ⟶ Z} {v : (D.WC .f).obj B ⟶ Z}
    (e : gen (D.WC .f) m ≫ f ≫ g = gen (D.WC .f) n ≫ v) :
    gen (PW (D.WC .f)) m ≫ Pro.const.map f ≫ Pro.const.map g =
      gen (PW (D.WC .f)) n ≫ Pro.const.map v :=
  show Pro.const.map (gen (D.WC .f) m) ≫ Pro.const.map f ≫ Pro.const.map g =
      Pro.const.map (gen (D.WC .f) n) ≫ Pro.const.map v from by
    rw [← Pro.const.map_comp,← Pro.const.map_comp,← Pro.const.map_comp,e]

lemma reads (k : Sharp X L) (f : X.ambient.X j) (hf : Visible L f.1)
    (hs : s.val.card = j+1) (a : v.Tuple L) :
    gen (PW (D.WC .f)) f ≫ (h.ev D).f j ≫ (F J).π (h.floor D) j s ≫
         (h.batch z k).mount.inc.app s ≫ (z.coat.form.board (v.colors L)).atTile s a =
      gen (M := X.A.obj) (PW (D.WC .f)) (f.1 (v.hues a (vertices s.val hs))) ≫
        (z.coat.form.board (v.colors L)).leg s a := by
  rw [← Category.assoc ((h.ev D).f _),← Category.assoc]
  apply (h.batch z k).eval_criterion
  intro A ha
  rw [Category.assoc, Category.assoc,ev_tread_assoc _ _ hs]
  have hr := prong_mem s
  have hm := FaceRead.mem s.val hs
  apply map_gen_two
  rw [← Category.assoc,← Category.assoc (z.coat.form.entry _) _ _,
    ← Category.assoc _ _ ((h.fresco z).proj A (Absolute.tag s a))]
  apply z.coat.proj_eq (z.fits A)
    ((spark D f).comp (X.emit_maps D (item A) _ hm).last)
    ((spark D _).comp ((z.coat.entry _).last.comp (z.coat.mark (z.fits A) _)))

  rw [Category.assoc,Category.assoc, Category.assoc]
  exact K.emit_proj A (h.allows L) a (X.label_listen hr hm)
    f _ _ (fun _ => h.listen k ha f hf hr hm)

/-- The system of mounts, by fitting at each level. -/
def screen (k : Sharp X L) : Screen v (h.ev D) z.coat.form where
  spin := (h.fresco z).spin
  unit x := fun e =>
    ((z.coat.entry _).last.comp (z.coat.fire ..).last).unique
      ((wire D _).comp (z.coat.entry _).last) (K.fire (spin v x) e)
  floor := L
  splits := k.splits
  mount e := (h.batch z (k.mono e)).mount
  compat e j := (h.batch z (k.mono j)).inc_refine (h.batch z (k.mono (e.trans j)))
    _ (fun c => congrArg (Units.map K.set) (coarse (k.mono j) e c))
  reads e _ f hf _ hs a := h.reads z (k.mono e) f hf hs a

variable [TotallyDisconnectedSpace X.Q] [IsTopologicalGroup X.H] [CompactSpace X.H]

/-- Local comparison in range from installation. -/
public theorem compare
    (surj : Function.Surjective v.deg)
    (range : ∀ d, d ∈ v.w.range ↔ ∃ n : ℤ, v.deg d = ZHat.gen ^ n)
    (good : Deck.SourceGood X.M.obj X.ι v.deg u.τ)
    {fee : Fee (Pro (IP C))} (up : fee.Upgrade)
    (exp : ∀ W, Expect u.τ (reach J) (z.coat.form.legs W) fee)
    {i : ℤ} (hi : i ≤ reach J) :
    QuasiIsoAt (X.evalC .f D J) i := by
  obtain ⟨L,k⟩ := sharp_exists (X := X)
  have lifts := (h.screen z k).lifts up exp
  have q : QuasiIsoAt (h.ev D) i :=
    (quasiIsoAt_iff_isIso_homologyMap ..).mpr
      (Deck.compare lifts good surj range (fun _ => Mobile.neg) i hi)
  rw [← X.force_eq h.full]
  exact q

end Lit
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
