module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lyrics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd

/-!
# Working with reindexing: strict form of compatibility

Here `Records F f g` means F takes arrow f to arrow g, with specified
endpoints preserved **on the nose**. This is convenient in depth-grid
reindexings where the object equalities will actually be definitional
but could be expensive. We can transport along such equalities on the
fly, without the defeq recurring under every arrow expression.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Log
open P4.Dawn P4.Snake P4.Maneuver

section
variable {A A' : Type*} [Category* A] [Category* A'] {P : A ⥤ A'}
  {x y z : A} {x' y' z' : A'}

/-- Strict push of an arrow, when we change endpoints along equalities. -/
def send (P : A ⥤ A') (a : P.obj x = x') (b : P.obj y = y') (f : x ⟶ y) :
    x' ⟶ y' := a ▸ b ▸ P.map f

structure Records (P : A ⥤ A') (f : x ⟶ y) (f' : x' ⟶ y') : Prop where
  src : P.obj x = x'
  tgt : P.obj y = y'
  arrow : send P src tgt f = f'

namespace Records

lemma mkSend (P : A ⥤ A') (a : P.obj x = x') (b : P.obj y = y') (f : x ⟶ y) :
    Records P f (send P a b f) :=
  ⟨a,b,rfl⟩

lemma of_eq {f : x ⟶ y} {g : P.obj x ⟶ P.obj y}
    (e : P.map f = g) : Records P f g :=
  ⟨rfl,rfl,e⟩

lemma map_eq {f : x ⟶ y} {g : P.obj x ⟶ P.obj y}
    (h : Records P f g) : P.map f = g :=
  h.arrow

lemma map (P : A ⥤ A') (f : x ⟶ y) : Records P f (P.map f) := of_eq rfl

lemma id (a : P.obj x = x') : Records P (𝟙 x) (𝟙 x') := by
  cases a; exact of_eq (P.map_id _)

lemma comp {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (h : Records P f f') (k : Records P g g') : Records P (f ≫ g) (f' ≫ g') := by
  cases h.src; cases h.tgt; cases k.tgt
  rw [← h.map_eq, ← k.map_eq]
  exact of_eq (P.map_comp ..)

lemma eq {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (h : Records P f f') (k : Records P g g') (e : f = g) : f' = g' := by
  cases e; exact h.arrow.symm.trans k.arrow

lemma tracks {f : x ⟶ y} {f' : x' ⟶ y'} (h : Records P f f') :
    Tracks (eqToIso h.src.symm) (eqToIso h.tgt.symm) f f' := by
  cases h.src; cases h.tgt
  simp [Tracks, h.map_eq]

lemma zero [Preadditive A] [Preadditive A'] [P.Additive]
    (a : P.obj x = x') (b : P.obj y = y') :
    Records P (0 : x ⟶ y) (0 : x' ⟶ y') := by
  cases a; cases b; exact of_eq (P.map_zero ..)

end Records

def sendIso (P : A ⥤ A') (a : P.obj x = x') (b : P.obj y = y') (f : x ≅ y) :
    x' ≅ y' := a ▸ b ▸ P.mapIso f

lemma Records.iso (P : A ⥤ A') (a : P.obj x = x') (b : P.obj y = y') (f : x ≅ y) :
    Records P f.hom (sendIso P a b f).hom := by
  cases a; cases b; exact map ..

variable [Preadditive A] [Preadditive A']

section

variable {X Y : CochainComplex A ℤ} {X' Y' : CochainComplex A' ℤ}

def RecordsComplex (P : A ⥤ A') (X : CochainComplex A ℤ) (X' : CochainComplex A' ℤ) : Prop :=
  ∀ m n, Records P (X.d m n) (X'.d m n)

namespace RecordsComplex
variable (a : RecordsComplex P X X') (b : RecordsComplex P Y Y')
include a

lemma obj (n) : P.obj (X.X n) = X'.X n := (a n n).src

include b

def push (f : X ⟶ Y) : X' ⟶ Y' where
  f n := send P (a.obj n) (b.obj n) (f.f n)
  comm' m n _ := Records.eq
    ((Records.mkSend P (a.obj m) (b.obj m) (f.f m)).comp (b m n))
    ((a m n).comp (.mkSend P (a.obj n) (b.obj n) (f.f n)))
    (f.comm m n)

lemma push_record (f : X ⟶ Y) (n) : Records P (f.f n) ((a.push b f).f n) :=
  .mkSend ..

variable [P.Additive]

omit b in
def replace : Tracks.Replace P X X' :=
  Tracks.Replace.ofTerm (fun n => eqToIso (a.obj n).symm) (fun n => (a n _).tracks)

lemma tracks {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : ∀ n, Records P (f.f n) (f'.f n)) :
    Tracks a.replace b.replace f f' :=
  Tracks.of_term fun n => (h n).tracks

lemma homotopy {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : ∀ n, Records P (f.f n) (f'.f n)) (hg : ∀ n, Records P (g.f n) (g'.f n)) :
    Nonempty (Homotopy f g) → Nonempty (Homotopy f' g') :=
  (a.tracks b hf).send_homotopy (a.tracks b hg)

end RecordsComplex
end

variable {B B' C C' : Type*} [Category* B] [Category* B'] [Category* C] [Category* C']
  [Preadditive B] [Preadditive B'] [Preadditive C] [Preadditive C']
  {Q : B ⥤ B'} {R : C ⥤ C'}
  {F : BiAdd A B C} {F' : BiAdd A' B' C'}

structure StrictPairing (F : BiAdd A B C) (F' : BiAdd A' B' C')
    (P : A ⥤ A') (Q : B ⥤ B') (R : C ⥤ C') : Prop where
  exact_pair {x y : A} {s t : B} (f : x ⟶ y) (g : s ⟶ t) :
    Records R (F.map f g) (F'.map (P.map f) (Q.map g))

namespace StrictPairing

variable (k : StrictPairing F F' P Q R) {s t : B} {s' t' : B'}
include k

lemma pair {f : x ⟶ y} {g : s ⟶ t} {f' : x' ⟶ y'} {g' : s' ⟶ t'}
    (h : Records P f f') (i : Records Q g g') :
    Records R (F.map f g) (F'.map f' g') := by
  cases h.src; cases h.tgt; cases i.src; cases i.tgt
  rw [← h.map_eq, ← i.map_eq]
  exact k.exact_pair ..

lemma obj (a : P.obj x = x') (b : Q.obj s = s') :
    R.obj (F.obj x s) = F'.obj x' s' :=
  (k.pair (.id a) (.id b)).src

lemma flip : StrictPairing F.flip F'.flip Q P R :=
  ⟨fun g f => k.exact_pair f g⟩

lemma stopped {X X'} (h : RecordsComplex P X X') (b : Q.obj s = s') :
    RecordsComplex R (stop F X s) (stop F' X' s') :=
  fun m n => k.pair (h m n) (.id b)

lemma started (a : P.obj x = x') {Y Y'} (h : RecordsComplex Q Y Y') :
    RecordsComplex R (start F x Y) (start F' x' Y') :=
  k.flip.stopped h a

end StrictPairing

lemma reindex_strict {I J : Type*} {S : I → Type*} [∀ i, Ring (S i)] {f : J → I}
    {X Y Z : Control S} {X' Y' Z' : Control (fun j => S (f j))}
    (k : Kronecker X Y Z) (k' : Kronecker X' Y' Z')
    (a : Reindex X f X') (b : Reindex Y f Y') (c : Reindex Z f Z') :
    StrictPairing k.biAdd k'.biAdd a.functor b.functor c.functor :=
  ⟨fun g h => Records.of_eq (k.reindex_map k' a b c g h)⟩

variable {K U : Finset ℝ} {p : ℤ}

/-- What we need of frames in transporting lyrics. -/
structure RecordsArc (P : A ⥤ A') (X : Arc A p K) (X' : Arc A' p K) : Prop where
  curve : RecordsComplex P X.curve X'.curve
  π (n i) : Records P (X.frame.π n i) (X'.frame.π n i)
  ι (n i) : Records P (X.frame.ι n i) (X'.frame.ι n i)

variable {X : Arc A p K} {X' : Arc A' p K} {Y : Arc C p U} {Y' : Arc C' p U}
  {w : B} {w' : B'} {j : K ⊆ U}

lemma RecordsArc.face (a : RecordsArc P X X') (i) :
    P.obj (X.faces.obj i) = X'.faces.obj i :=
  (a.π 0 i).tgt

abbrev mapArc (P : A ⥤ A') [P.Additive] (X : Arc A p K) : Arc A' p K where
  curve := (P.mapHomologicalComplex _).obj X.curve
  faces := X.faces ⋙ P
  frame := X.frame.map P

lemma mapArc_record (P : A ⥤ A') [P.Additive] (X : Arc A p K) :
    RecordsArc P X (mapArc P X) :=
  ⟨fun _ _ => .map .., fun _ _ => .map .., fun _ _ => .map ..⟩

namespace StrictPairing

variable (k : StrictPairing F F' P Q R)
  (a : RecordsArc P X X') (b : Q.obj w = w') (d : RecordsArc R Y Y')
  (h : Hook j F X w Y)
include k a b d h

def bell (i) := sendIso R (k.obj (a.face i) b) (d.face (subfan j i)) (h.bell i)

/-- Transport a hook. -/
def lift : Hook j F' X' w' Y' where
  bell := k.bell a b d h
  pull := d.curve.push (k.stopped a.curve b) h.pull
  square n i := (d.curve.push_record (k.stopped a.curve b) h.pull n).comp
    ((k.pair (a.π n i) (.id b)).comp
      (.iso R (k.obj (a.face i) b) (d.face (subfan j i)) (h.bell i)))
    |>.eq (d.π n (subfan j i)) (h.square n i)

lemma lift_bell (i) :
    Records R (h.bell i).hom ((k.lift a b d h).bell i).hom :=
  .iso ..

lemma lift_pull (n) :
    Records R (h.pull.f n) ((k.lift a b d h).pull.f n) :=
  d.curve.push_record (k.stopped a.curve b) h.pull n

end StrictPairing

/-- Reindex followed by section. -/
structure ReturnAlong (P : A ⥤ A') (Q : A' ⥤ A) : Prop where
  arrow {x y : A} (f : x ⟶ y) : Records Q (P.map f) f

namespace ReturnAlong

variable {G : A' ⥤ A} (r : ReturnAlong P G)
include r

omit [Preadditive A] [Preadditive A'] in
lemma back {f : x ⟶ y} {g : x' ⟶ y'} (h : Records P f g) :
    Records G g f := by
  cases h.src; cases h.tgt
  rw [← h.map_eq]; exact r.arrow _

omit [Preadditive A] [Preadditive A'] in
lemma obj (x : A) : G.obj (P.obj x) = x :=
  (r.arrow (𝟙 x)).src

lemma arc (a : RecordsArc P X X') : RecordsArc G X' X :=
  ⟨fun m n => r.back (a.curve m n), fun n i => r.back (a.π n i), fun n i => r.back (a.ι n i)⟩

end ReturnAlong
end

variable {p : ℤ}

/-! ## Transporting factors -/

structure KeyShift (k k' : Tonality) where
  on (v) : k.P v ⥤ k'.P v
  [additive (v) : (on v).Additive]
  strict (d) : StrictPairing (k.μ d) (k'.μ d) (on d.left) (on d.right) (on d.out)
  assoc (x y z) : Records (on .joint) (k.σ.app x y z).hom
    (k'.σ.app ((on .b).obj x) ((on .a).obj y) ((on .l).obj z)).hom

attribute [instance] KeyShift.additive

variable {k k' : Tonality} {T : Theme}

structure RecordsLyrics (s : KeyShift k k') (l : Lyrics T k p) (l' : Lyrics T k' p) : Prop where
  right : RecordsArc (s.on .b) l.right l'.right
  left : RecordsArc (s.on .l) l.left l'.left
  joint : RecordsArc (s.on .joint) l.joint l'.joint
  back (n) : (s.on .a).obj (l.back n) = l'.back n
  u : (s.on .ba).obj l.u = l'.u
  w : (s.on .al).obj l.w = l'.w
  left_pull (n) : Records (s.on .joint) (l.r.pull.f n) (l'.r.pull.f n)
  right_pull (n) : Records (s.on .joint) (l.s.pull.f n) (l'.s.pull.f n)

namespace RecordsLyrics

variable {s : KeyShift k k'} {l : Lyrics T k p} {l' : Lyrics T k' p}
  (r : RecordsLyrics s l l') (f : l.factors)
include r

def links :
    Links (k'.μ .ba) (k'.μ .al) l'.right.curve l'.back l'.left.curve l'.u l'.w where
  δ n := send _ (r.back (n+1)) (r.back n) (f.δ n)
  η n := send _ r.u ((s.strict .ba).obj (r.right.curve.obj n) (r.back n)) (f.η n)
  e n := send _ ((s.strict .al).obj (r.back n) (r.left.curve.obj n)) r.w (f.e n)

lemma links_delta (n) : Records (s.on .a) (f.δ n) ((r.links f).δ n) := .mkSend ..

lemma links_co (n) : Records (s.on .ba) (f.η n) ((r.links f).η n) := .mkSend ..

lemma links_ev (n) : Records (s.on .al) (f.e n) ((r.links f).e n) := .mkSend ..

/-- Send factors via the strict reindexing. -/
def push : l'.factors where
  toLinks := r.links f
  δδ n := ((r.links_delta f (n+1)).comp (r.links_delta f n)).eq
    (.zero (r.back _) (r.back n)) (f.δδ n)
  η_comm n := Records.eq
    ((r.links_co f n).comp ((s.strict .ba).pair (r.right.curve n (n+1)) (.id (r.back n))))
    ((r.links_co f (n+1)).comp
      ((s.strict .ba).pair (.id (r.right.curve.obj _)) (r.links_delta f n)))
    (f.η_comm n)
  e_comm n := Records.eq
    (((s.strict .al).pair (.id (r.back _)) (r.left.curve n (n+1))).comp (r.links_ev f (n+1)))
    (((s.strict .al).pair (r.links_delta f n) (.id (r.left.curve.obj _))).comp (r.links_ev f n))
    (f.e_comm n)

lemma push_delta (n) : Records (s.on .a) (f.δ n) ((r.push f).δ n) :=
  r.links_delta f n

lemma push_co (n) : Records (s.on .ba) (f.η n) ((r.push f).η n) :=
  r.links_co f n

lemma push_ev (n) : Records (s.on .al) (f.e n) ((r.push f).e n) :=
  r.links_ev f n

lemma push_inFace (n i) :
    Records (s.on .ba) (l.inFace f n i) (l'.inFace (r.push f) n i) :=
  (r.push_co f n).comp ((s.strict .ba).pair (r.right.π n i) (.id (r.back n)))

lemma push_outFace (n i) :
    Records (s.on .al) (l.outFace f n i) (l'.outFace (r.push f) n i) :=
  ((s.strict .al).pair (.id (r.back n)) (r.left.ι n i)).comp (r.push_ev f n)

lemma push_pass (n) :
    Records (s.on .joint) ((f.pass k.σ).f n) (((r.push f).pass k'.σ).f n) := by
  have hassoc : Records (s.on .joint)
    (k.σ.app (l.right.curve.X n) (l.back n) (l.left.curve.X n)).hom
    (k'.σ.app (l'.right.curve.X n) (l'.back n) (l'.left.curve.X n)).hom := by
    rw [← r.right.curve.obj, ← r.left.curve.obj, ← r.back]
    exact s.assoc ..
  exact ((s.strict .bal).pair (r.push_co f n) (.id (r.left.curve.obj n))).comp
    (hassoc.comp ((s.strict .bal').pair (.id (r.right.curve.obj n)) (r.push_ev f n)))

lemma push_turns : l.Turns f → l'.Turns (r.push f) :=
  r.joint.curve.homotopy ((s.strict .bal').stopped r.right.curve r.w)
    (fun n => (r.left_pull n).comp (r.push_pass f n)) r.right_pull

end RecordsLyrics

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
