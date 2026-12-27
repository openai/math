module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Endpoint

/-! # The Shore quotient by compatible projectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Wide P2

namespace Calm

/-- Two cumulative projectors, each strict off an exceptional place:
infinity for `false` and the given prime for `true`. -/
def near (p : Nat.Primes) (i : Bool) : Place ℚ :=
  if i then .finite p else .infinite ()

variable {R : Realization}

/-- A pair of residual projectors with rolled resolution;
see `Wide.Residual.Row`. -/
structure Reef (X : Calm R) where
  p : Nat.Primes
  s : Bool → ℝ
  nonneg (i) : 0 ≤ s i
  J : Bool → (X ⟶ X)
  fits (i) : Fits (J i) (Finsupp.single (near p i) (s i))
  comp (i j) : J i ≫ J j = J j
  complex : Calm R
  low (q) : (complex.X q).ceil ≤ (X.X q).ceil
  roll : Residual.Roll X complex
  fits_x : Fits roll.x 0
  fits_y : Fits roll.y 0
  fits_d : Fits roll.d 0
  lift : Bool → (complex ⟶ complex)
  fits_lift (i) : Fits (lift i) (Finsupp.single (near p i) (s i))
  tail (i) : lift i ≫ roll.y = 0
  resolve (i) : roll.d ≫ lift i + lift i ≫ roll.d + roll.y ≫ J i ≫ roll.x = 𝟙 _

namespace Reef

variable {X : Calm R} (r : Reef X)

/-- Residual at cutoff q. -/
@[instance_reducible] def res (q : ℝ) : Residual (X.X q) where
  p := near r.p
  diff := by simp [near]
  s := r.s
  nonneg := r.nonneg
  J i := (r.J i).app q
  fits i := r.fits i q
  comp i j := congrArg (fun m => Hom.app m q) (r.comp i j)

abbrev pole (i : Bool) := (r.res 0).pole i

@[instance_reducible] def row (q) : Residual.Row (r.res q) where
  Y := r.complex.X q
  frame := r.complex.frame q
  ceil := r.low q
  D := {
    x := r.roll.x.app q
    y := r.roll.y.app q
    d := r.roll.d.app q
    xy := congrArg (fun m => Hom.app m q) r.roll.xy
    xd := congrArg (fun m => Hom.app m q) r.roll.xd
    dd := congrArg (fun m => Hom.app m q) r.roll.dd }
  x := Fee.shift_zero ▸ r.fits_x q
  y := Fee.shift_zero ▸ r.fits_y q
  d := Fee.shift_zero ▸ r.fits_d q
  h i := (r.lift i).app q
  fits i := r.fits_lift i q
  tail i := congrArg (fun m => Hom.app m q) (r.tail i)
  resolve i := congrArg (fun m => Hom.app m q) (r.resolve i)

abbrev ship (q) := (r.row q).gybe (Shore.pack R) (X.frame q)

/-- Chosen endpoint. -/
abbrev cut (q) : Endpoint (r.res q) := (r.ship q).toEndpoint

variable {q t : ℝ}

lemma step (h : q ≤ t) (i) : (r.res q).J i ≫ X.inc h = X.inc h ≫ (r.res t).J i :=
  ((r.J i).tide.comm h).symm

lemma descends (h : q ≤ t) : (r.res q).Descends (r.res t) (X.inc h) :=
  .of_comm (r.step h false)

/-- The Tide quotient. -/
@[instance_reducible] def tide : Tide (Place ℚ) (Log.Raw R.A) where
  X q := (r.cut q).obj
  split q := (r.cut q).frame.isSplit
  inc {q t} h := (r.cut q).induce (r.cut t) (X.inc h)
  fits h := Endpoint.induce_fits _ _ (r.descends h) (X.fits h)
  inc_refl q := by rw [Tide.inc_refl,Endpoint.induce_id]
  inc_inc h k := by
    rw [← Endpoint.induce_comp _ _ _ _ (r.descends k), Tide.inc_inc]

def giveT : X.toTide ⟶ r.tide where
  app q := (r.cut q).proj
  comm h := (Endpoint.proj_induce _ _ (r.descends h)).symm

def takeT (i : Bool) : r.tide ⟶ X.toTide where
  app q := (r.cut q).incl i
  comm h := Endpoint.induce_incl _ _ (r.step h i)

@[instance_reducible] def im : Band.Image X.port.B where
  frame := X.basis
  e := (r.J true).betti
  fits := by simpa [near] using (r.fits true).betti
  idem := by rw [← comp_betti,r.comp]

abbrev B := r.im.band (Shore.pack R)
abbrev pr := r.im.proj (Shore.pack R)
abbrev sec := r.im.incl (Shore.pack R)

end Reef
end Calm

namespace Wide.Notch
variable {C D : Type*} [Category* C] [Category* D] {X Y : C}

@[instance_reducible] def push (x : Notch X) (F : C ⥤ D) : Notch (F.obj X) where
  obj := F.obj x.obj
  incl := F.map x.incl
  proj := F.map x.proj
  incl_proj := by rw [← F.map_comp,x.incl_proj,F.map_id]

namespace Rel
variable {x : Notch X} {y : Notch Y} {f : X ⟶ Y} {g : x.obj ⟶ y.obj}
    (h : x.Rel y f g)
include h

lemma push (F : C ⥤ D) : (x.push F).Rel (y.push F) (F.map f) (F.map g) where
  incl := by simpa [Notch.push] using congrArg F.map h.incl
  proj := by simpa [Notch.push] using congrArg F.map h.proj

variable [IsIso f]

lemma right_inv : g ≫ y.act x (inv f) = 𝟙 _ := by
  rw [h.left,IsIso.hom_inv_id,act_id]

lemma isIso : IsIso g :=
  ⟨_,h.right_inv,by rw [h.right, IsIso.inv_hom_id,act_id]⟩

lemma inv_eq [IsIso g] : inv g = y.act x (inv f) :=
  IsIso.inv_eq_of_hom_inv_id h.right_inv

end Rel
end Wide.Notch

namespace Wide.Band

variable {C : Type*} [Category* C] [Preadditive C]
variable {X Y : Band C}

/-- A retract diagram in strict band arrows. -/
structure Workshop (X : Band C) extends Notch X where
  inF : incl.Fits 1
  outF : proj.Fits 1

namespace Workshop
variable (x : Workshop X) (y : Workshop Y)


@[instance_reducible] def atBand (k l) : Notch (X.B k l) where
  obj := x.obj.B k l
  incl := x.incl.app (x.inF.refl k) (x.inF.refl l)
  proj := x.proj.app (x.outF.refl k) (x.outF.refl l)
  incl_proj := Hom.app_cancel x.incl_proj ..

lemma interval {f : X ⟶ Y} {g : x.obj ⟶ y.obj} (h : x.Rel y.toNotch f g)
    (a : f.Fits 1) (b : g.Fits 1) (k l) :
    (x.atBand k l).Rel (y.atBand k l)
      (f.app (a.refl k) (a.refl l)) (g.app (b.refl k) (b.refl l)) where
  incl := by
    dsimp only [atBand]
    rw [Hom.app_app, Hom.app_app]
    exact Hom.congr_app h.incl ..
  proj := by
    dsimp only [atBand]
    rw [Hom.app_app, Hom.app_app]
    exact Hom.congr_app h.proj ..


lemma tame_act {I : Type} {T : TameSys C} [T.Law] {u : I → ℝ}
    {X Y : I → Band C}
    (x : ∀ i, Workshop (X i)) (y : ∀ i, Workshop (Y i))
    {F : ∀ i, (x i).obj.Frame} {G : ∀ i, (y i).obj.Frame}
    {K : ∀ i, (X i).Frame} {f : ∀ i, X i ⟶ Y i}
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G) (hK : Frame.Tame T u K)
    (hx : MapTame T u (fun i => (x i).incl))
    (hy : MapTame T u (fun i => (y i).proj))
    (hf : MapTame T u f) (a : ∀ i, (f i).Fits 1) :
    MapTame T u (fun i => (x i).act (y i).toNotch (f i)) :=
  hx.comp (hf.comp hy hK hG (.one _) (.one _) a (fun i => (y i).outF)) hF hG
    (.one _) (.one _) (fun i => (x i).inF) (fun i => (a i).comp (y i).outF)

end Workshop
end Wide.Band

namespace Calm.Reef
variable {R : Realization} {X : Calm R} (r : Reef X) {q t : ℝ}

@[instance_reducible]
def desk (q) (v : Place ℚ) (i) (h : v ≠ near r.p i) :
    Band.Workshop ((X.X q).band v) where
  obj := (r.tide.X q).band v
  incl := ((r.cut q).incl i).localMap v
  proj := (r.cut q).proj.localMap v
  incl_proj := by rw [← Wide.Hom.localMap_comp,Endpoint.incl_proj]; rfl
  inF := (r.cut q).incl_fits_away h
  outF := (r.cut q).proj_fits v

lemma desk_rel (h : q ≤ t) (v i) (ne : v ≠ near r.p i) :
    (r.desk q v i ne).Rel (r.desk t v i ne).toNotch
      ((X.inc h).localMap v) ((r.tide.inc h).localMap v) where
  incl := by
    dsimp only [desk]
    rw [← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp]
    exact congrArg (fun m => Wide.Hom.localMap m v) ((r.takeT i).comm h)
  proj := by
    dsimp only [desk]
    rw [← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp]
    exact congrArg (fun m => Wide.Hom.localMap m v) (r.giveT.comm h)

theorem regular : (r.tide.push (Shore.rat R)).Regular := by
  intro q t h v k l
  rw [Tide.push_alphaBand]
  have a := X.regular h v k l
  rw [Tide.push_alphaBand] at a
  obtain ⟨i,ne⟩ := (r.res q).exists_ne v
  have e := (r.desk ..).interval _ (r.desk_rel h v i ne) (X.fits h v) (r.tide.fits h v) k l
  exact @Notch.Rel.isIso _ _ _ _ _ _ _ _ (e.push _) a

abbrev arch (q) : Band.Workshop ((X.X q).band (.infinite ())) :=
  r.desk q _ true (by simp [near])

lemma arch_idemp (q) :
    (r.arch q).idemp = ((r.J true).app q).localMap (.infinite ()) := by
  dsimp only [Notch.idemp,arch,desk]
  rw [← Wide.Hom.localMap_comp,Endpoint.proj_incl]; rfl

@[instance_reducible]
def tower : Band.Workshop X.port.B where
  obj := r.B
  incl := r.sec
  proj := r.pr
  incl_proj := Band.Image.incl_proj ..
  inF := Band.Image.incl_fits _ _
  outF := Band.Image.proj_fits _ _

lemma tower_idemp : r.tower.idemp = (r.J true).betti :=
  Band.Image.proj_incl ..

def beta (q) : (r.tide.X q).band (.infinite ()) ⟶ r.B :=
  (r.arch q).act r.tower.toNotch (X.port.beta q)

lemma beta_fits (q) : (r.beta q).Fits 1 :=
  (r.arch q).inF.comp ((X.port.fits q).comp r.tower.outF)

lemma beta_rel (q) : (r.arch q).Rel r.tower.toNotch (X.port.beta q) (r.beta q) :=
  Notch.rel _ _ (by rw [r.arch_idemp,r.tower_idemp,beta_betti])


@[instance_reducible] def port : r.tide.Port (.infinite ()) where
  B := r.B
  beta := r.beta
  fits := r.beta_fits
  regular q k l :=
    let _ := X.port.regular q k l
    ((r.arch q).interval _ (r.beta_rel q) (X.port.fits q) (r.beta_fits q) k l).isIso
  comm {q t} h := by
    have hd : (r.arch q).Rel (r.arch t).toNotch _ _ := r.desk_rel h _ _ _
    rw [beta, hd.left,X.port.comm]; rfl

lemma port_inv (q k l) :
    inv (r.port.betaBand q k l) =
      (r.tower.atBand k l).act ((r.arch q).atBand k l)
        (inv (X.port.betaBand q k l)) :=
  Notch.Rel.inv_eq (x := (r.arch q).atBand k l) (y := r.tower.atBand k l) (f := X.port.betaBand q k l) (g := r.port.betaBand q k l)
    ((r.arch q).interval _ (r.beta_rel q) (X.port.fits q) (r.beta_fits q) k l)

@[instance_reducible] def extTide :
    XTide (V := Place ℚ) (.infinite ()) (Log.Raw R.A) where
  toTide := r.tide
  frame q := (r.cut q).frame
  port := r.port
  basis := r.im.basis (Shore.pack R)
variable {I K : Type}

/-- Controlled family of resolved projectors. -/
structure Tame (u : I → ℝ) {X : I → Calm R} (r : ∀ i, Reef (X i)) : Prop where
  place (k) : Moderate u (fun i => Place.sizeR (near (r i).p k))
  cost (k) : Moderate u (fun i => (r i).s k)
  good (k) : Good u (fun i => (r i).J k) (fun i => (r i).pole k)
  x : Good u (fun i => (r i).roll.x) 0
  y : Good u (fun i => (r i).roll.y) 0
  d : Good u (fun i => (r i).roll.d) 0
  lift (k) : Good u (fun i => (r i).lift k) (fun i => (r i).pole k)

private lemma singleton {Y : Calm R} {f : X ⟶ Y} {a} (hf : Fits f a) :
    Good (0 : Unit → ℝ) (fun _ => f) (fun _ => a) :=
  ⟨X.tame, Y.tame, f.steady, .const .., fun _ => hf⟩

lemma tame : Tame (0 : Unit → ℝ) (fun _ => r) where
  place _ := .const ..
  cost _ := .const ..
  good k := singleton (r.fits k)
  x := singleton r.fits_x
  y := singleton r.fits_y
  d := singleton r.fits_d
  lift k := singleton (r.fits_lift k)

namespace Tame
variable {X : I → Calm R} {u : I → ℝ} {r : ∀ i, Reef (X i)} (h : Tame u r)
include h

lemma reindex (g : K → I) {w} (d : Poly w (u ∘ g)) :
    Tame w (fun i => r (g i)) :=
  ⟨fun k => ((h.place k).comp g).mono d, fun k => ((h.cost k).comp g).mono d,
    fun k => ((h.good k).reindex g).mono d,
    (h.x.reindex g).mono d, (h.y.reindex g).mono d, (h.d.reindex g).mono d,
    fun k => ((h.lift k).reindex g).mono d⟩

lemma input : Calm.Tame u X :=
  (h.good false).source

lemma im :
    Band.Image.Tame R.W.tameA u (fun i => (r i).im) :=
  ⟨h.input.basis,(h.good true).betti⟩

variable {q t : I → ℝ}

lemma res (hq : Poly u q) :
    Residual.Tame R.W.tameA Place.sizeR u (fun i => (r i).res (q i)) :=
  ⟨h.place,h.cost,fun k => (h.good k).steady.app hq⟩

lemma row (hq : Poly u q) :
    Residual.Row.Tame R.W.tameA Place.sizeR u (fun i => (r i).row (q i)) :=
  ⟨h.res hq, h.d.source.frame hq, h.x.steady.app hq, h.y.steady.app hq,
    h.d.steady.app hq, fun k => (h.lift k).steady.app hq⟩

theorem ship (hq : Poly u q) :
    Residual.Gybe.Test R.W.tameA Place.sizeR u (fun i => (r i).ship (q i)) :=
  (h.row hq).gybe (Shore.pack R) (h.input.frame hq)

theorem cut (hq : Poly u q) :
    Endpoint.Tame R.W.tameA Place.sizeR u (fun i => (r i).cut (q i)) :=
  (h.ship hq).endpoint

lemma inc (hq : Poly u q) (ht : Poly u t) (d : q ≤ t) :
    MapTame R.W.tameA Place.sizeR u (fun i => (r i).tide.inc (d i)) :=
  (h.cut hq).induce (h.cut ht) (h.input.inc hq ht d) (h.input.frame hq)
    (.one ..) (fun i => (X i).fits (d i))


lemma arch_tame (hq : Poly u q) :
    Band.MapTame R.W.tameA u (fun i => ((r i).arch (q i)).incl) :=
  ((h.cut hq).incl true).localMap (v := fun _ => .infinite ()) (.const ..)

lemma tower_tame :
    Band.MapTame R.W.tameA u (fun i => (r i).tower.proj) :=
  h.im.proj (Shore.pack R)

lemma beta (hq : Poly u q) :
    Band.MapTame R.W.tameA u (fun i => (r i).beta (q i)) := by
  have m : Moderate u (fun _ => Place.sizeR (.infinite ())) := .const ..
  have b := h.input.beta hq
  have z := h.im.basis (Shore.pack R)
  exact Band.Workshop.tame_act (fun i => (r i).arch (q i)) (fun i => (r i).tower)
    ((h.cut hq).frame.band m) z ((h.input.frame hq).band m)
    (h.arch_tame hq) h.tower_tame b (fun i => (X i).port.fits _)

lemma test : XTide.Test R.W.tameA Place.sizeR u (fun i => (r i).extTide) where
  frame mq := (h.cut mq).frame.here
  inc mq mt d := (h.inc mq mt d).here
  basis := (h.im.basis (Shore.pack R)).here
  beta mq := (h.beta mq).here
  inv {q _ _} mq mk ml len := by
    have a := (h.im.incl (Shore.pack R)).here.app mk ml mk ml
      (fun i => (r i).tower.inF.refl _) (fun i => (r i).tower.inF.refl _)
    have b := h.input.here.inv mq mk ml len
    have c := ((h.cut mq).proj.here.localMap (v := fun _ => .infinite ()) (.const ..)).app
      mk ml mk ml (fun i => ((r i).arch _).outF.refl _) (fun i => ((r i).arch _).outF.refl _)

    exact (a.comp (b.comp c)).congr (fun i => ((r i).port_inv ..).symm)

lemma extTide :
    XTide.Tame R.W.tameA Place.sizeR u (fun i => (r i).extTide) :=
  fun _ _ g d => (h.reindex g d).test

end Tame

/-- The endpoint quotient, in Calm. -/
@[instance_reducible] def quay : Calm R where
  toXTide := r.extTide
  tame := r.tame.extTide
  regular := r.regular
lemma give_flat : Flat r.giveT 0 := by
  intro q; rw [Fee.shift_zero]; exact (r.cut q).proj_fits

lemma take_flat (k) : Flat (r.takeT k) (r.pole k) :=
  fun q => (r.cut q).incl_fits k

namespace Tame
variable {X : I → Calm R} {u : I → ℝ} {r : ∀ i, Reef (X i)} (h : Tame u r)
include h

theorem quay : Calm.Tame u (fun i => (r i).quay) := h.extTide

lemma still_give :
    Still u (fun i => (X i).toShore) (fun i => (r i).quay.toShore)
      (fun i => (r i).giveT) 0 :=
  ⟨h.input,h.quay,
   fun _ _ g d _ mq => ((h.reindex g d).cut mq).proj,
   .zero .., fun i => (r i).give_flat⟩

lemma still_take (k : Bool) :
    Still u (fun i => (r i).quay.toShore) (fun i => (X i).toShore)
      (fun i => (r i).takeT k) (fun i => (r i).pole k) :=
  ⟨h.quay,h.input,
   fun _ _ g d _ mq => ((h.reindex g d).cut mq).incl k,
   (h.good k).small, fun i => (r i).take_flat k⟩

end Tame

def give : X ⟶ r.quay :=
  ofSingle r.giveT ⟨0,r.tame.still_give⟩

def take (k : Bool) : r.quay ⟶ X :=
  ofSingle (r.takeT k) ⟨r.pole k,r.tame.still_take k⟩


lemma fits_give : Fits r.give 0 := r.give_flat
lemma fits_take (k) : Fits (r.take k) (r.pole k) := r.take_flat k

@[reassoc] theorem give_take (k) : r.give ≫ r.take k = r.J k :=
  ext_app 0 ((r.cut 0).proj_incl k)

@[reassoc] theorem take_give (k) : r.take k ≫ r.give = 𝟙 _ :=
  ext_app 0 ((r.cut 0).incl_proj k)

instance : IsSplitEpi r.give :=
  ⟨⟨⟨r.take false,r.take_give false⟩⟩⟩

@[reassoc] lemma J_give (k) : r.J k ≫ r.give = r.give := by
  rw [← give_take,Category.assoc,take_give,Category.comp_id]

lemma give_betti : r.give.betti = r.pr := by
  rw [← cancel_epi (X.port.beta 0), beta_betti]
  exact (r.beta_rel 0).proj.symm

lemma take_true_betti : (r.take true).betti = r.sec := by
  rw [← cancel_epi (r.quay.port.beta 0), beta_betti]
  exact (r.beta_rel 0).incl.symm

abbrev epic (q) : Epic (r.give.app q) := (r.cut q).epic

theorem ceil (q) : (r.quay.X q).ceil = (X.X q).ceil := (r.ship q).ceil

theorem floor (q) : (r.quay.X q).floor = (X.X q).floor - r.s false := (r.ship q).floor

theorem epic_ceil (q) : (r.epic q).ceil = (X.X q).ceil := (r.ship q).epic_ceil

variable {Y : Calm R} (s : Reef Y)

/-- The induced map (meaningful under compatibility with a projector). -/
def map (f : X ⟶ Y) : r.quay ⟶ s.quay :=
  r.take false ≫ f ≫ s.give

lemma map_app (f : X ⟶ Y) (q) : (r.map s f).app q =
    (r.cut q).induce (s.cut q) (f.app q) := rfl

variable {f : X ⟶ Y} {k l : Bool} (e : r.J k ≫ f = f ≫ s.J l)
include e

lemma descends_map (q) : (r.res q).Descends (s.res q) (f.app q) :=
  .of_comm (i := k) (j := l) (congrArg (fun m => Hom.app m q) e)

@[reassoc] theorem give_map : r.give ≫ r.map s f = f ≫ s.give :=
  ext_app 0 (Endpoint.proj_induce _ _ (r.descends_map s e 0))

@[reassoc] theorem map_take : r.map s f ≫ s.take l = r.take k ≫ f := by
  rw [← cancel_epi r.give,give_map_assoc _ _ e,give_take,give_take_assoc,e]

theorem fits_map {a} (h : Fits f a) : Fits (r.map s f) a :=
  fun q => Endpoint.induce_fits _ _ (r.descends_map s e q) (h q)
omit e

variable {X Y : I → Calm R} {u : I → ℝ} {r : ∀ i, Reef (X i)}

lemma width {v : I → ℝ} (hx : XTide.Width v (fun i => (X i).toXTide))
    (m : ExpLin v (fun i => (r i).s false)) :
    XTide.Width v (fun i => (r i).quay.toXTide) := by
  intro _ _ g d q mq
  have mc := (m.comp g).mono d
  simp only [ceil,floor]
  exact ⟨(hx g d mq).1,(hx g d mq).2.sub mc⟩

namespace Tame
variable {s : ∀ i, Reef (Y i)} (h : Tame u r)
include h

theorem give : Good u (fun i => (r i).give) 0 := h.still_give

theorem take (j) : Good u (fun i => (r i).take j) (fun i => (r i).pole j) := h.still_take j

theorem map {f : ∀ i, X i ⟶ Y i} {a}
    (hs : Tame u s) (hf : Good u f a)
    (e : ∀ i, (r i).J k ≫ f i = f i ≫ (s i).J l) :
    Good u (fun i => (r i).map (s i) (f i)) a :=
  ⟨h.quay,hs.quay,((h.take false).comp (hf.comp hs.give)).steady,
    hf.small,fun i => (r i).fits_map (s i) (e i) (hf.flat i)⟩

end Tame
end Calm.Reef
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
