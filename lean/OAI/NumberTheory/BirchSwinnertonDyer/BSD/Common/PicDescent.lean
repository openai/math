module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

namespace LineBundle

/-- Fiberwise descent datum via the point functor. -/
structure Descent (L : LineBundle X) (u : X ⟶ Y) where
  equiv {S : Type} [CommRing S] {f : R →+* S} {x y : X.pt f} (e : u.app f x = u.app f y) :
    (L.fiber x).LEq (L.fiber y)
  cocycle {S : Type} [CommRing S] {f : R →+* S} {x y z : X.pt f}
      (e : u.app f x = u.app f y) (d : u.app f y = u.app f z) (v) :
    equiv d (equiv e v) = equiv (e.trans d) v
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T}
      {x y : X.pt f} {x' y' : X.pt g}
      (e : u.app f x = u.app f y) (d : u.app g x' = u.app g y')
      (i : S →+* T) (w : i.comp f = g)
      (a : X.map i w x = x') (b : X.map i w y = y') (v) :
    L.map i w b (equiv e v) = equiv d (L.map i w a v)

namespace Descent

variable {u : X ⟶ Y}

abbrev ctx (L : LineBundle X) (h : FpqcEpi u) : Ctx Y :=
  Ctx.lifts (L.framesProj ≫ u) (FpqcEpi.comp L.framesFpqcEpi h)

def ctxMap (L : LineBundle X) (h : FpqcEpi u) : L.frameCtx ⟶ (ctx L h).pull u where
  app s := ⟨⟨_,s⟩,rfl⟩
  naturality i s := Subtype.ext (Total.mapTo_eq ⟨_,s⟩ _ _ i.comm)

variable {L : LineBundle X} (d : Descent L u)

lemma equiv_self {f : R →+* S} (x : X.pt f) (v : L.fiber x) :
    d.equiv (x := x) rfl v = v :=
  (d.equiv (x := x) rfl).injective (d.cocycle rfl rfl v)

variable {h : FpqcEpi u} {p q : Y.Arg}

lemma edge (s t : ctx L h p) : u.app p.ι s.1.point = u.app p.ι t.1.point :=
  s.2.trans t.2.symm

def push (s t : ctx L h p) := s.1.frame.map (d.equiv (edge s t))

lemma push_map (i : p ⟶ q) (s t : ctx L h p) :
    (L.map i.φ i.base.w rfl).frame (d.push s t) =
      d.push ((ctx L h).map i s) ((ctx L h).map i t) :=
  LineMod.Frame.ext (d.naturality (edge s t) (edge ((ctx L h).map i s) ((ctx L h).map i t))
    i.φ i.base.w rfl rfl s.1.frame.val)

def code (h : FpqcEpi u) : (ctx L h).Code where
  app s t := (d.push s t).ratio t.1.frame
  cocycle s t r := by
    rw [LineMod.Frame.eq_ratio_iff,mul_smul,LineMod.Frame.ratio_smul]
    unfold push
    rw [← LineMod.Frame.smul_map,LineMod.Frame.ratio_smul]
    exact LineMod.Frame.ext (d.cocycle (edge s t) (edge t r) _)
  naturality i s t := by
    symm
    rw [LineMod.Frame.eq_ratio_iff, ← push_map]
    exact ((L.map i.φ i.base.w rfl).frame_smul _ _).symm.trans
      (congrArg _ (LineMod.Frame.ratio_smul ..))

open Ctx in
theorem exists_pull (d : Descent L u) (h : FpqcEpi u) :
    ∃ p : Y.Pics, u.pullCls p = L.cl := by
  have e : Code.restrict (ctxMap L h) (Code.pull u (d.code h)) =
      (Recipe.taut L).weight := by
    apply Code.ext
    intro p s t
    have k : s.map (d.equiv (x := p.x) rfl) = s := LineMod.Frame.ext (d.equiv_self ..)
    exact congrArg (fun z => z.ratio t) k
  refine ⟨(d.code h).cl,?_⟩
  rw [← Code.cl_pull, ← Code.cl_restrict _ (ctxMap L h),e,Code.cl_weight]

end Descent

/-- Condition for descent of a rigidified family of line bundles. -/
structure SliceDescent (L : LineBundle (X.prod Y)) (o : X.Const) (u : Y ⟶ Z) where
  root : (L.pull (o.left Y)).Iso 1
  scalars {S : Type} [CommRing S] {f : R →+* S} : (X.bc f).OnlyScalars
  invariant {S : Type} [CommRing S] {f : R →+* S} (y z : Y.pt f) (e : u.app f y = u.app f z) :
    X.sliceCls y L.cl = X.sliceCls z L.cl

namespace SliceDescent

variable {L : LineBundle (X.prod Y)} {o : X.Const} {u : Y ⟶ Z}
variable (d : SliceDescent L o u)
variable {f : R →+* S} {c c' c'' : (Y.bc f).Const}

def frame (y : Y.pt f) : (L.fiber (o.app f,y)).Frame :=
  ⟨_,d.root.frameSection_isFrame.app y⟩

abbrev Rel (u : Y ⟶ Z) (c c' : (Y.bc f).Const) : Prop :=
  u.app f c.value = u.app f c'.value

def Pres (e : (L.sliceConst c).Iso (L.sliceConst c')) : Prop :=
  (d.frame (f := f) c.value).map (e.app (o.bc f).value) = d.frame (f := f) c'.value

lemma exists_iso (h : Rel u c c') : ∃ e : (L.sliceConst c).Iso (L.sliceConst c'), d.Pres e := by
  have k := d.invariant _ _ h
  erw [sliceCls_const L.cl c, sliceCls_const L.cl c'] at k
  exact Iso.exists_normalized k (o.bc f).value _ _

def iso (h : Rel u c c') := (d.exists_iso h).choose

lemma pres (h : Rel u c c') : d.Pres (d.iso h) := (d.exists_iso h).choose_spec

lemma unique (h : Rel u c c') {e : (L.sliceConst c).Iso (L.sliceConst c')} (he : d.Pres e) :
    e = d.iso h :=
  e.rigid _ (.of (o.bc f).value) (OnlyScalars.eval_injective d.scalars _)
    (d.frame (f := f) c.value) (Eq.trans he (Eq.symm (d.pres h)))

lemma iso_trans (h : Rel u c c') (k : Rel u c' c'') :
    (d.iso h).trans (d.iso k) =
      d.iso (c := c) (c' := c'') (h.trans k) := by
  apply d.unique
  exact (congrArg (fun z => LineMod.Frame.map z ((d.iso k).app (o.bc f).value)) (d.pres h)).trans (d.pres k)

lemma frame_map (c : (Y.bc f).Const) (i : S →+* T) :
    ((L.sliceConst c).map i rfl ((o.bc f).naturality (f := .id S) (g:=i) i rfl)).frame
      (d.frame (f := f) c.value) =
        d.frame (f := i.comp f) (c.bc i).value :=
  LineMod.Frame.ext (d.root.frameSection.naturality (f := f) i rfl
    (c.naturality (f := .id S) (g:=i) i rfl))

lemma iso_bc (h : Rel u c c') (i : S →+* T)
    (k : Rel (f := i.comp f) u (c.bc i) (c'.bc i)) :
    (d.iso h).bc i = d.iso k := by
  refine d.unique k ?_
  unfold Pres
  rw [← frame_map, ← frame_map, ← d.pres h]
  exact LineMod.Frame.ext ((d.iso h).naturality i rfl
    ((o.bc f).naturality (f := .id S) (g:=i) i rfl) _).symm

variable (u L) in
abbrev Pair (x : X.pt f) (y z : Y.pt f) :=
  u.app f y = u.app f z → (L.fiber (x,y)).LEq (L.fiber (x,z))

def pair (x : X.pt f) : ∀ y z, Pair L u x y z :=
  Equiv.piCongrLeft (fun y => ∀ z, Pair L u x y z) (Const.equivPoint Y f) fun c =>
    Equiv.piCongrLeft _ (Const.equivPoint Y f) fun c' h =>
      (d.iso (c := c) (c' := c') h).app (f := .id S) x

lemma pair_value (x : X.pt f) (c c' : (Y.bc f).Const) (h : Rel u c c') :
    d.pair x c.value c'.value h = (d.iso h).app (f := .id S) x := by
  change d.pair x (Const.equivPoint Y f c) (Const.equivPoint Y f c') h = _
  rw [pair, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

def equiv {a b : (X.prod Y).pt f}
    (e : (cross (𝟙 X) u).app f a = (cross (𝟙 X) u).app f b) :
    (L.fiber a).LEq (L.fiber b) := by
  obtain ⟨x,y⟩ := a
  obtain ⟨x',z⟩ := b
  have : x = x' := congrArg Prod.fst e
  subst x'
  exact d.pair x y z (congrArg Prod.snd e)

lemma surj (a : Y.pt f) : ∃ c : (Y.bc f).Const, c.value = a :=
  (Const.equivPoint Y f).surjective a

def descent : Descent L (cross (𝟙 X) u) where
  equiv e := d.equiv e
  cocycle := by
    rintro S _ f ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ e k v
    have : x = y := congrArg Prod.fst e
    have : y = z := congrArg Prod.fst k
    subst z y
    change d.pair x b c _ (d.pair x a b _ v) = d.pair x a c _ v
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    have h : Rel u a b := congrArg Prod.snd e
    have h' : Rel u b c := congrArg Prod.snd k
    rw [pair_value,pair_value,pair_value, ← d.iso_trans h h']
    rfl
  naturality := by
    rintro S T _ _ f _ ⟨x,a⟩ ⟨y,b⟩ ⟨x',a'⟩ ⟨y',b'⟩ e k i rfl r s v
    have : x = y := congrArg Prod.fst e
    have : x' = y' := congrArg Prod.fst k
    subst y y'
    change L.map i rfl s (d.pair x a b _ v) =
      d.pair x' a' b' _ (L.map i rfl r v)
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    have : a' = (a.bc i).value := (congrArg Prod.snd r).symm.trans
      (a.naturality (f:=.id S) (g:=i) i rfl)
    have : b' = (b.bc i).value := (congrArg Prod.snd s).symm.trans
      (b.naturality (f:=.id S) (g:=i) i rfl)
    subst a' b'
    rw [pair_value,pair_value]

    have h : Rel u a b := congrArg Prod.snd e
    have h' : Rel (f := i.comp f) u (a.bc i) (b.bc i) := congrArg Prod.snd k
    rw [← d.iso_bc h i h']
    exact (d.iso h).naturality (f := .id S) (g:=i) (x:=x) (y:=x') i rfl (congrArg Prod.fst r) v

end SliceDescent
end LineBundle

namespace Sch
variable {o : X.Const} {p : (X.prod Y).Pics} {u : Y ⟶ Z}

def normalizedClass (o : X.Const) (p : (X.prod Y).Pics) : (X.prod Y).Pics :=
  p - (prodSnd _ _ ≫ o.left _).pullCls p

lemma Normalized.eq (h : Normalized o p) : normalizedClass o p = p := by
  rw [normalizedClass,← pullCls_pullCls,h,map_zero,sub_zero]

lemma normalized (o : X.Const) (p : (X.prod Y).Pics) : Normalized o (normalizedClass o p) := by
  rw [Normalized,normalizedClass,map_sub,sub_eq_zero,pullCls_pullCls]
  rfl

lemma normalizedClass_pull (o : X.Const) (q : (X.prod Z).Pics) (u : Y ⟶ Z) :
    (cross (𝟙 X) u).pullCls (normalizedClass o q) =
      normalizedClass o ((cross (𝟙 X) u).pullCls q) := by
  rw [normalizedClass,map_sub,normalizedClass,pullCls_pullCls,pullCls_pullCls]
  rfl

/-- Fpqc descent for families under scalar rigidity. -/
theorem Normalized.descend
    (hp : Normalized o p)
    (scalars : ∀ {S : Type} [CommRing S] {f : R →+* S}, (X.bc f).OnlyScalars)
    (hu : FpqcEpi u)
    (invariant : ∀ {S : Type} [CommRing S] {f : R →+* S} (y z : Y.pt f),
      u.app f y = u.app f z → X.sliceCls y p = X.sliceCls z p) :
    ∃ q : (X.prod Z).Pics, Normalized o q ∧ (cross (𝟙 X) u).pullCls q = p := by
  induction p using Pics.induction with
  | _ L =>
  obtain ⟨e⟩ := (LineBundle.cl_eq_zero (L := L.pull (o.left Y))).mp hp
  let d : L.SliceDescent o u := ⟨e,scalars,invariant⟩
  have h : FpqcEpi (cross (𝟙 X) u) := by
    rintro S _ f ⟨x,z⟩
    obtain ⟨_,_,i,hi,y,hy⟩ := hu z
    exact ⟨_,_,i,hi,⟨X.map i rfl x,y⟩,Prod.ext rfl hy⟩
  obtain ⟨q,hq⟩ := d.descent.exists_pull h
  exact ⟨_,normalized o q,by rw [normalizedClass_pull,hq,hp.eq]⟩

end Sch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
