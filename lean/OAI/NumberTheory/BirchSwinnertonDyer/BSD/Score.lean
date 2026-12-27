module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PaintUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt

/-! ## Beat -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

open Web Ban SharedCat

variable (R)
abbrev root := Raw.unit R.A

abbrev orient : (air R).obj (root R) ≅ R.W.arch :=
  (rawFrame (color R) _).unitIso

variable {R}

lemma ground :
    embed (root R) ≫ (orient R).hom.hom =
      (R.evalUnit (P3.CoeffMod.cyc 0)).hom ≫ R.W.incl := by
  erw [embed, ← cancel_epi (R.discIso (root R)).hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  erw [R.discIso_proj_assoc (X := root R) ()]
  exact (Lat.Hom.disc_incl (Lat.integral_evalProj _ _ _)).symm

variable {U : R.sat.C}

lemma lips :
    lip U (root R) ≫ ((orient R).hom.over U).hom =
      (R.gaugeUnit U 0).hom ≫ (R.sat.over U).map R.W.incl := by
  erw [lip,Ban.over_hom,← Functor.map_comp,ground,Functor.map_comp]
  rfl

abbrev revoice (b : R.W.arch.over U ⟶ R.W.arch.over U) :=
  (orient R).hom.over U ≫ b ≫ (orient R).inv.over U

lemma carries_revoice {a : (R.gauge U 0).obj (root R) ⟶ (R.gauge U 0).obj (root R)}
    {b : R.W.arch.over U ⟶ R.W.arch.over U} {t}
    (ea : a ≫ (R.gaugeUnit U 0).hom = (R.gaugeUnit U 0).hom ≫ t)
    (eb : (R.sat.over U).map R.W.incl ≫ b.hom = t ≫ (R.sat.over U).map R.W.incl) :
    Carries a (revoice b) := by
  erw [Carries,revoice,BanSlice.comp_hom,BanSlice.comp_hom,← Category.assoc,lips,
    Category.assoc,← Category.assoc _ b.hom,eb,Category.assoc,
    ← Category.assoc,← ea,Category.assoc,← Category.assoc (R.gaugeUnit U 0).hom ((R.sat.over U).map _),
    ← lips,Category.assoc,← BanSlice.comp_hom,← Ban.comp_over,Iso.hom_inv_id]
  simp

abbrev rootCircuit (A : Base R.W.arch I) (D : Type) :
    Circuit (A := A) (fun _ => root R) (A.exact.one D) :=
  fun _ => (Vec.pushIso (bright R)).symm

abbrev rootBooth (A : Base R.W.arch I) (D : Type) := board (rootCircuit A D)

variable (A : Base R.W.arch I)

lemma root_lift (i : I × D) :
    (rootBooth A D).lift i ≫ π _ () = (orient R).hom := by
  let f := (rootCircuit A D i).hom
  change ((shine R).map f ≫ liftPi (evalProj _ _)) ≫ _ = _
  erw [Category.assoc,liftPi_π,evalRaw_map_proj]
  have one : f.matrix () () = 1 := rfl
  erw [Fintype.sum_unique (ι := Unit), one]
  simp
  rfl

lemma root_drop (i : I × D) :
    (rootBooth A D).drop i ≫ (orient R).hom = π _ () := by
  erw [← root_lift A i,← Category.assoc, Booth.proj]
  change matrixPi 1 ≫ _ = _
  rw [matrixPi_one,Category.id_comp]

variable (d : Drum R D)

abbrev pedal := ∀ e : d.g.E,
    (R.gauge (d.g.U e) 0).obj (root R) ⟶ (R.gauge (d.g.U e) 0).obj (root R)

abbrev beat (u : I → ℝ) (p : d.pedal) :
    d.Line u (fun _ => root R) (fun _ => root R) :=
  d.mark u (fun _ _ e => p e.val)

variable {G : EdgeKit R.W.arch D} (c : d.Listener G)

def Rings (p : d.pedal) : Prop :=
  ∀ e, Carries (p e) (revoice (c.cast.m e))

lemma air_beat (p : d.pedal) (h : d.Rings c p) :
    ∃ b, d.Taut (d.beat A.u p) b ∧
      d.packet (rootBooth A D) (rootBooth A D) b = c.cast.bar (.const 1) := by
  refine ⟨fun i => revoice (c.cast.m i.2),⟨_,rfl,fun _ _ e => h e.val⟩,?_⟩
  funext e
  apply over_output_ext
  rintro ⟨⟩
  erw [packet,Web.pre,Web.post,revoice,Cast.bar,diag_π,Category.assoc,
    Category.assoc,← Ban.comp_over _ (π _ ()), root_lift]
  erw [Category.assoc,Category.assoc,← Ban.comp_over (orient R).inv,
    Iso.inv_hom_id,Ban.id_over,Category.comp_id,← Category.assoc,
    ← Ban.comp_over,root_drop]
  rfl

lemma chord_beat (p : d.pedal) (h : d.Rings c p) :
    d.Chord c (rootBooth A D) (rootBooth A D) (d.beat A.u p) (G.unit A.exact) := by
  obtain ⟨b,t,e⟩ := d.air_beat A c p h
  exact ⟨_,t,e.symm ▸ c.mask _⟩

variable {A}

abbrev sound (G : EdgeKit R.W.arch D) {x y : A.FCat D} (a : Rod x y) : (G.raw A).Hom x y :=
  (G.raw A).post ((G.raw A).pre a.f (G.mask A a.hs)) a.g

lemma sound_heard {x y : A.FCat D} (a : Rod x y) :
    c.hears (sound G a) (c.cast.wave a) :=
  c.post (c.pre (c.mask a.hs) a.f) a.g

variable {X : I × D → Raw R.A} {x : A.exact.Cat D}
variable (q : Booth X x)

lemma air_one (p : d.pedal) (h : d.Rings c p)
    {F f g C} (ff : Fits q (rootBooth A D) F f) (gg : Fits (rootBooth A D) q C g) :
    ∃ b, d.Taut ((d.tempo _).pre (d.line F)
          ((d.tempo _).post (d.beat A.u p) (d.line C))) b ∧
      d.packet q q b = d.g.post (d.g.pre (run (Proj.frame f)) (c.cast.bar (.const 1)))
        (run (Proj.frame g)) := by
  obtain ⟨b,t,e⟩ := d.air_beat A c p h
  refine ⟨_,(t.post C).pre F,?_⟩
  erw [packet,pre_post,← pre_comp,← funext ff.drop, ← post_comp, ← funext gg.lift,
    ← e, packet, pre_comp, post_comp, ← pre_post, ← pre_post]

variable (m : I → Log.Shape)
abbrev chorus (A : Base R.W.arch I) := A.sig (shaft m)

abbrev listen (A : Base R.W.arch I) :=
  A.changePull (Sigma.fst (β := shaft m))

abbrev seat :=
  q.pull (listen m A.exact)

lemma packet_batch (b) :
    d.packet q q (d.g.batch (shaft m) b) =
    d.g.batch (shaft m) (X := field x.format) (Y := field x.format) (d.packet (seat q m) (seat q m) b) := by
  funext i
  rw [packet,Web.pre,Web.post,Web.batch,Preadditive.sum_comp,Preadditive.comp_sum]
  rfl

set_option maxHeartbeats 50000 in
lemma manifest (p : d.pedal) (h : d.Rings c p)
    (hm : ExpLin A.u (fun i => Fintype.card (m i))) (hs : A.exact.Static m)
    {F f g C}
    (ff : Fits (seat q m) (rootBooth (chorus m A) D) F f)
    (gg : Fits (rootBooth (chorus m A) D) (seat q m) C g) :
    ∃ a, d.Chord c q q
        (d.roll (shaft m) hm
          ((d.tempo _).pre (d.line F)
            ((d.tempo _).post (d.beat (chorus m A).u p) (d.line C)))) a ∧
      a.val = sound G (wand m hs (Proj.frame f) (Proj.frame g)) := by
  obtain ⟨b,t,e⟩ := d.air_one c _ p h ff gg
  let a : Rod x.format x.format := wand m hs (Proj.frame f) (Proj.frame g)
  have j : d.packet q q (d.g.batch (shaft m) b) = c.cast.wave a := by
    erw [wand_wave]
    exact (d.packet_batch q m b).trans (congrArg _ e)
  refine Chord.fromRaw (p := q) (q := q) (Taut.batch (shaft m) hm t) ?_
  erw [j]
  exact d.sound_heard c a

end BSD.P6.Motion.Drum
end

/-! ## Pulse -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum
variable {d : Drum C.R (Cab k)} {p : d.pedal} {c : d.Listener G}

variable (h u d)

abbrev span : (h.wx u).vp ⥤ d.Field I where
  obj X := d.fix X.raw
  map f := d.line f.raw
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (h.span u d).Additive where map_add := rfl

abbrev pulse : Bimod (h.wx u).vp := (d.tempo u).pull (h.span u d)

lemma heart : h.Token u (fun _ => 1) [] (reference C.R u s) := by
  refine Token.model (.one _ (h.wx u).allows) .one ?_
  rw [tm_reference]
  exact h.zone.anchor_conc ..

lemma heart_le : h.tm u (reference C.R u s) ≤ .base (h.wx u).ref := by
  rw [tm_reference]
  exact h.zone.anchor_le ..

abbrev entry : (h.heart u).obj ⟶ vunit (h.wx u).vp :=
  (h.heart u).rep.send ((h.wx u).unitRep _) ((Γ _).map (homOfLE (h.heart_le u)))

lemma entry_split : IsSplitMono (h.entry u) := by
  unfold entry
  refine ((Token.rep _).rel_send ..).mono.mp ?_
  suffices ∀ n, h.tm u (reference C.R u s) = n →
      ∀ l : n ≤ .base (h.wx u).ref,
        Mono ((Γ ((h.wx u).XG (.clear _) (fun _ => 1))).map (homOfLE l)) from
    this _ rfl _
  intro n eq
  rw [tm_reference] at eq
  subst n
  intro le
  have := h.zone.anchor_split (mag u k) (fun p : I × Cab k => p.2.val.dock) (.clear _)
  infer_instance

variable {h u}

lemma pulse_pre {X Y Z : (h.wx u).vp} (f : X ⟶ Y) (a : (h.pulse u d).Hom Y Z) :
    (h.pulse u d).pre f a = (d.tempo u).pre ((h.span u d).map f) a := rfl

lemma pulse_post {X Y Z : (h.wx u).vp} (a : (h.pulse u d).Hom X Y) (f : Y ⟶ Z) :
    (h.pulse u d).post a f = (d.tempo u).post a ((h.span u d).map f) := rfl

section
variable {P Q R' : Type*}
 [Category P] [Preadditive P] [Category Q] [Preadditive Q] [Category R'] [Preadditive R']
 {m : Bimod P} {n : Bimod R'}

abbrev mid (F : P ⥤ Q) (G : Q ⥤ R') [G.Additive]
    (l : Bimod.Map m n (F ⋙ G)) : Bimod.Map m (n.pull G) F where
  edge := l.edge
  add := l.add
  pre := l.pre
  post := l.post

abbrev front (F : Q ⥤ P) [F.Additive] {G : P ⥤ R'}
    (l : Bimod.Map m n G) : Bimod.Map (m.pull F) n (F ⋙ G) where
  edge := l.edge
  add := l.add
  pre f := l.pre (F.map f)
  post a g := l.post a (F.map g)

end

abbrev zipMap (r : J → I) (hr : Lin v (u ∘ r)) :
    Bimod.Map (d.tempo u) (d.tempo v) (d.rows r) where
  edge := d.zip r hr
  add := map_add _
  pre := d.zip_pre r hr
  post := d.zip_post r hr

abbrev stitch (h : C.Covers G s) (r : J → I) (hr : Lin v (u ∘ r)) :
    Bimod.Map (h.pulse u d) (h.pulse v d) ((h.step r hr).pullG (.clear _)) :=
  mid _ (h.span v d) (front (h.span u d) (zipMap d r hr))

abbrev Token.fly {w w' ps n m} (x : h.Token u w ps n) (y : h.Token u w' ps m)
    (f : ∀ i, WOp (w i) (w' i)) {t₀} (l : h.tm u n + t₀ ≤ h.tm u m) :
    x.obj ⟶ y.obj :=
  x.rep.send y.rep (((h.wx u).station.eval ps t₀ f).Γ.app _ _ l)

end BSD.P4.Context.Covers
end

/-! ## Score -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum
variable {w w' : I × Cab k → Wrd ↥s} {n m : NT u s}

abbrev platen (h : C.Covers G s) (u : I → ℝ) (w : I × Cab k → Wrd ↥s)
    (ps : List (Cut (h.wx u).T)) :
    Sh ↥s (NT u s) (Obj (h.wx u).vp) :=
  (h.tm u).functor ⋙ (h.wx u).station.slot w ps

lemma platen_nil (hv : (h.wx u).Valid w) :
    IsPMat (nominalRays u s) (h.platen u w []) :=
  (h.aligned u).pMat ((h.wx u).isPMatG (.clear _) hv)

lemma platen_pm {ps} (e : (⟨w,ps⟩ : (h.wx u).Tray).Blank) :
    IsPMat (nominalRays u s) (h.platen u w ps) :=
  (h.aligned u).pMat e.pm

abbrev Token.display {ps} (x : h.Token u w ps n) :
    RepAt (h.platen u w ps) n x.obj := x.rep

/-- A simultaneous temporary action, with transfer infrastructure. -/
structure Score (h : C.Covers G s) where
  d : Drum C.R (Cab k)
  p : d.pedal
  ear : d.Listener G
  rings : d.Rings ear p

  /-- Placement action on slots. -/
  theta {I : Type} (u : I → ℝ) (x : I × Cab k → Wrd ↥s)
      (ps : List (Cut (h.wx u).T)) :
      Theta (h.pulse u d) (h.platen u x ps)

  theta_π {I : Type} {u : I → ℝ} (x) {ps} (hp : h.CutsOK (u := u) ps) :
      (theta u x []).Natural (theta u x ps) (h.onMap (QSlot.π ((h.wx u).station.X x) _))

  theta_step_model {I : Type} {u : I → ℝ} {J : Type} {v : J → ℝ} (r : J → I) (hr : Lin v (u ∘ r))
      {x y} (hx : (h.wx u).Valid x) (sx : Still x)
      (e : (h.step r hr).word x = y) :
      (h.onStep r hr ((h.step r hr).txnToG (.clear _) hx e)).Matches
        (stitch d h r hr) (theta u x []) (theta v y [])

  theta_eval {I : Type} {u : I → ℝ} {x y} (a : Gate (h.wx u).b ↥s) (ha : a.WF)
      {ps} (e : ps = a.cuts (h.wx u).dial) (hp : h.CutsOK ps)
      (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
      {fee : (h.wx u).T} (hf : (h.wx u).station.Has ps fee f)
      (sg : ∀ i, (f i).Single (a.key i)) (mf : FixedMat f)
      {d₀} (le : fee ≤ (h.tm u).lin d₀) :
      (theta u x ps).Respects (theta u y ps)
        (((h.wx u).station.eval ps fee f).trunc (h.tm u) le)

  entry {I : Type} (u : I → ℝ) :
    (h.pulse u d).Equivar (h.entry u) ((theta u _ []).act (h.heart u).display) (d.beat u p)

namespace Score
variable (S : h.Score)
variable {ps : List (Cut (h.wx u).T)}

abbrev mark (x : h.Token u w ps n) :=
  (S.theta u w ps).act x.display

lemma inc (x : h.Token u w ps n) (y : h.Token u w ps m) (l : n ≤ m) :
    (h.pulse u S.d).Equivar (x.inc y l) (S.mark x) (S.mark y) :=
  (S.theta u w ps).act_le x.display y.display l

lemma proj (x : h.Token u w [] n) (y : h.Token u w ps n) :
    (h.pulse u S.d).Equivar (x.proj y) (S.mark x) (S.mark y) :=
  (S.theta_π w y.cuts).act x.display y.display

lemma step (x : h.Token u w [] n) (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.pulse v S.d).Equivar (x.cmp r hr).hom ((stitch S.d h r hr).edge (S.mark x))
      (S.mark (x.pull r hr)) := by
  have m := (S.theta_step_model r hr x.valid x.still (h.step_word ..)).act
    x.display (x.pull r hr).display
  erw [Txn.trunc_repIso] at m
  exact m

lemma eval
      (x : h.Token u w ps n) (y : h.Token u w' ps m)
      (a : Gate (h.wx u).b ↥s) (ha : a.WF) (e : ps = a.cuts (h.wx u).dial)
      {t₀} {f : ∀ i, WOp (w i) (w' i)} (hf : (h.wx u).station.Has ps t₀ f)
      (sg : ∀ i, (f i).Single (a.key i)) (mf : FixedMat f)
      {n₀} (le : t₀ ≤ (h.tm u).lin n₀) (l : n + n₀ ≤ m)
      (e' : h.tm u n + t₀ ≤ h.tm u m) :
    (h.pulse u S.d).Equivar (x.fly y f e') (S.mark x) (S.mark y) :=
  (S.theta_eval a ha e x.cuts x.still y.still hf sg mf le).act x.display y.display l

lemma arc
    {w ps n w' qs m} {x : h.Token u w ps n} {y : h.Token u w' qs m}
    {f} (a : Arc x y f) :
    (h.pulse u S.d).Equivar f (S.mark x) (S.mark y) := by
  induction a with
  | inc x y l => exact S.inc x y l
  | proj x y => exact S.proj x y
  | arrow x y pf =>
    exact S.eval x y _ pf.works.wf pf.cuts (pf.cuts ▸ pf.works.has)
      pf.works.single pf.fixed (by simp) (add_zero _).le (add_zero _).le

end Score

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
