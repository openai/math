module

public import OAI.NumberTheory.BSD.C06.Lex.Pre
public import OAI.NumberTheory.BSD.Cat.Link

/-!
# Pushing and linking LexMod

Postcomposition by a left exact additive functor `P` between stages, with
naturality and compatibility API patterned on `OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link`.
For postcomposition that needs a lexification step, see `Lax.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness ShaFiniteness.Stage

variable {S T : LexChart} {C D E : Stage}

section push

variable {F G H : LexMod S C}
variable (P : AddFun C D) [P.LExact] (Q : AddFun D E) [Q.LExact]

theorem push_on (F : LexMod S C) (A : VB S.X) :
    (F.push P).on A = P.obj (F.on A) := rfl
theorem push_hom (F : LexMod S C) {A B} (f : A ⟶ᵥ B) :
    (F.push P).hom f = P.map (F.hom f) := rfl
theorem push_id (F : LexMod S C) : F.push (.id C) = F := rfl
theorem push_comp (F : LexMod S C) : F.push (Q.comp P) = (F.push P).push Q := rfl

def Hom.push (e : F.Hom G) : (F.push P).Hom (G.push P) where
  app U := P.map (e.app U)
  naturality U V f := by
    rw [push_map, push_map, ← P.map_comp, ← P.map_comp, e.naturality]

theorem Hom.push_app (e : F.Hom G) (U) :
    (e.push P).app U = P.map (e.app U) := rfl

theorem Hom.push_id (e : F.Hom G) : e.push (.id C) = e := rfl

theorem Hom.push_comp (e : F.Hom G) : e.push (Q.comp P) = (e.push P).push Q := rfl

@[simp] theorem id_push (F : LexMod S C) : F.id.push P = (F.push P).id :=
  Hom.ext fun _ => P.map_id _

theorem Hom.comp_push (e : F.Hom G) (d : G.Hom H) :
    (d.comp e).push P = (d.push P).comp (e.push P) :=
  Hom.ext fun _ => P.map_comp _ _

@[simp] theorem Hom.add_push (e e' : F.Hom G) :
    (e + e').push P = e.push P + e'.push P :=
  Hom.ext fun _ => P.map_add _ _

@[simp] theorem Hom.zero_push : (0 : F.Hom G).push P = 0 :=
  Hom.ext fun _ => P.map_zero

def Iso.push (e : F.Iso G) : (F.push P).Iso (G.push P) where
  app U := P.mapIso (e.app U)
  naturality := (e.hom.push P).naturality

theorem Iso.push_hom (e : F.Iso G) : (e.push P).hom = e.hom.push P := rfl
theorem Iso.push_app (e : F.Iso G) (U) : (e.push P).app U = P.mapIso (e.app U) := rfl
theorem Iso.push_id (e : F.Iso G) : e.push (.id C) = e := rfl
theorem Iso.push_comp (e : F.Iso G) : e.push (Q.comp P) = (e.push P).push Q := rfl

theorem Iso.refl_push (F : LexMod S C) : (Iso.refl F).push P = .refl _ :=
  Iso.ext fun _ => P.mapIso_refl _

theorem Iso.trans_push (e : F.Iso G) (d : G.Iso H) :
    (e.trans d).push P = (e.push P).trans (d.push P) :=
  Iso.ext fun _ => P.mapIso_trans _ _

theorem Iso.symm_push (e : F.Iso G) : e.symm.push P = (e.push P).symm :=
  Iso.ext fun _ => P.mapIso_symm _

theorem Acyclic.push [P.RExact] {A : VB S.X} (h : F.Acyclic A) :
    (F.push P).Acyclic A :=
  acyclic_of_surj fun _ _ _ _ s => P.map_surjective (h.short s).surjective

theorem Exact.push [P.RExact] (h : F.Exact) : (F.push P).Exact :=
  fun _ => (h _).push P

variable (F) {P} {R : AddFun C D} [R.LExact]

def pushMap (e : P.NatTrans R) : (F.push P).Hom (F.push R) :=
  ⟨fun _ => e.app _, fun _ _ _ => e.naturality _⟩

def pushIso (e : P.NatIso R) : (F.push P).Iso (F.push R) :=
  ⟨fun _ => e.app _, fun _ _ _ => e.naturality _⟩

theorem pushMap_app (e : P.NatTrans R) (U) : (F.pushMap e).app U = e.app (F.obj U) := rfl
theorem pushIso_app (e : P.NatIso R) (U) : (F.pushIso e).app U = e.app (F.obj U) := rfl

end push

def rootLink (F : LexMod S C) (P : AddFun C D) [P.LExact] : Link P F (F.push P) :=
  .refl _

namespace Link

variable {P : AddFun C D} [P.LExact]
variable {F G H : LexMod S C} {f g h : LexMod S D}
variable (l : Link P F f) (m : Link P G g) (n : Link P H h)

/-- Extensionality on links. -/
theorem ext_link {l l' : Link P F f} (h : ∀ U, l.link U = l'.link U) : l = l' :=
  Iso.ext fun U => congrArg AddFun.Link.iso (h U)

theorem rootLink_link (F : LexMod S C) (P : AddFun C D) [P.LExact] (U) :
    (F.rootLink P).link U = P.root (F.obj U) := rfl

include l in
theorem acyclic_of [P.RExact] {A} (hF : F.Acyclic A) : f.Acyclic A :=
  l.acyclic (hF.push P)

@[xfer] theorem rel_mapObj (U V : S.Obj) (a : U.vb ⟶ᵥ V.vb) :
    (l.link U).relHom (l.link V) (F.map U V a) (f.map U V a) :=
  ((l.link U).relHom_iff _).mpr (l.naturality U V a)

@[xfer] theorem rel_mapIsoObj (U V : S.Obj) (a : U.vb ≃ᵥ V.vb) :
    (l.link U).relIso (l.link V) (F.mapIso U V a) (f.mapIso U V a) :=
  l.rel_mapObj U V a.hom

@[xfer] theorem rel_hom {A B : VB S.X} (a : A ⟶ᵥ B) :
    (l.link (.ofVB A)).relHom (l.link (.ofVB B)) (F.hom a) (f.hom a) :=
  l.rel_mapObj _ _ _

@[xfer] theorem rel_homIso {A B : VB S.X} (a : A ≃ᵥ B) :
    (l.link (.ofVB A)).relIso (l.link (.ofVB B)) (F.homIso a) (f.homIso a) :=
  l.rel_mapIsoObj _ _ _

@[xfer] theorem rel_toVB (U : S.Obj) :
    (l.link U).relIso (l.link (.ofVB U.vb)) (F.toVB U) (f.toVB U) :=
  l.rel_mapIsoObj _ _ _

/-- Transport a morphism along links. -/
def map (a : F.Hom G) : f.Hom g :=
  m.hom.comp ((a.push P).comp l.symm.hom)

theorem map_app (a : F.Hom G) (U) :
    (l.map m a).app U = (l.link U).map (m.link U) (a.app U) := rfl

def mapIso (a : F.Iso G) : f.Iso g :=
  l.symm.trans ((a.push P).trans m)

theorem mapIso_app (a : F.Iso G) (U) :
    (l.mapIso m a).app U = (l.link U).mapIso (m.link U) (a.app U) := rfl

theorem mapIso_hom (a : F.Iso G) : (l.mapIso m a).hom = l.map m a.hom := rfl

/-- Compatibility of morphisms, pointwise. -/
def relHom (a : F.Hom G) (b : f.Hom g) :=
  ∀ U, (l.link U).relHom (m.link U) (a.app U) (b.app U)

def relIso (a : F.Iso G) (b : f.Iso g) :=
  l.relHom m a.hom b.hom

theorem rel_map (a : F.Hom G) : l.relHom m a (l.map m a) := fun _ => rfl
theorem rel_mapIso (a : F.Iso G) : l.relIso m a (l.mapIso m a) := fun _ => rfl

theorem relHom_iff {a b} : l.relHom m a b ↔ l.map m a = b :=
  ⟨fun h => Hom.ext h, fun h => h ▸ l.rel_map m a⟩

theorem relIso_iff {a b} : l.relIso m a b ↔ l.mapIso m a = b :=
  ⟨fun h => Iso.hom_injective ((l.relHom_iff m).mp h), fun h => h ▸ l.rel_mapIso m a⟩

@[xfer] theorem rel_id : l.relHom l F.id f.id := fun U => (l.link U).rel_id
@[xfer] theorem rel_refl : l.relIso l (.refl F) (.refl f) := l.rel_id

@[xfer] theorem rel_zero : l.relHom m 0 0 := fun U => (l.link U).rel_zero _

namespace relHom
variable {l m n} {a a' : F.Hom G} {b b' : f.Hom g}

@[xfer] theorem app (h : l.relHom m a b) (U) :
    (l.link U).relHom (m.link U) (a.app U) (b.app U) := h U

@[xfer] theorem «on» (h : l.relHom m a b) (A) :
    (l.link (.ofVB A)).relHom (m.link (.ofVB A)) (a.on A) (b.on A) := h _

theorem eq (h : l.relHom m a b) : l.map m a = b := (l.relHom_iff m).mp h

theorem unique (h : l.relHom m a b) (h' : l.relHom m a b') : b = b' := h.eq.symm.trans h'.eq

theorem congr_eq (h : l.relHom m a b) (h' : l.relHom m a' b') (e : a = a') : b = b' :=
  h.unique (e.symm ▸ h')

theorem comm (h : l.relHom m a b) :
    m.hom.comp (a.push P) = b.comp l.hom :=
  Hom.ext fun U => (h U).comm

@[xfer] theorem comp {c d} (k : m.relHom n c d) (h : l.relHom m a b) :
    l.relHom n (c.comp a) (d.comp b) :=
  fun U => (k U).comp (h U)

@[xfer] theorem pre (h : l.relHom m a b) (q : LexChart.Pre T S) :
    (l.pre q).relHom (m.pre q) (a.pre q) (b.pre q) :=
  fun U => h (q.obj U)

end relHom

@[simp] theorem map_add (a a' : F.Hom G) :
    l.map m (a + a') = l.map m a + l.map m a' :=
  Hom.ext fun U => (l.link U).map_add (m.link U) _ _

def mapAdd : F.Hom G →+ f.Hom g := .mk' _ (l.map_add m)

@[simp] theorem map_neg (a : F.Hom G) : l.map m (-a) = -l.map m a :=
  (l.mapAdd m).map_neg _

@[simp] theorem map_sub (a a' : F.Hom G) :
    l.map m (a - a') = l.map m a - l.map m a' :=
  (l.mapAdd m).map_sub _ _

@[simp] theorem map_zero : l.map m 0 = 0 := (l.rel_zero m).eq

namespace relHom
variable {l m} {a a' : F.Hom G} {b b' : f.Hom g}

@[xfer] theorem add (h : l.relHom m a b) (h' : l.relHom m a' b') :
    l.relHom m (a + a') (b + b') := by rw [relHom_iff, map_add, h.eq, h'.eq]

@[xfer] theorem neg (h : l.relHom m a b) : l.relHom m (-a) (-b) := by
  rw [relHom_iff, map_neg, h.eq]

@[xfer] theorem sub (h : l.relHom m a b) (h' : l.relHom m a' b') :
    l.relHom m (a-a') (b-b') := by rw [relHom_iff, map_sub, h.eq, h'.eq]
end relHom

@[simp] theorem map_id : l.map l F.id = f.id := l.rel_id.eq

theorem map_comp (a : G.Hom H) (b : F.Hom G) :
    l.map n (a.comp b) = (m.map n a).comp (l.map m b) :=
  ((m.rel_map n a).comp (l.rel_map m b)).eq

theorem relHom_iff_comm {a : F.Hom G} {b : f.Hom g} :
    l.relHom m a b ↔ m.hom.comp (a.push P) = b.comp l.hom :=
  ⟨fun h => h.comm, fun h U =>
    ((l.link U).relHom_iff _).mpr (congrArg (fun c => c.app U) h)⟩

namespace relIso
variable {l m n} {a a' : F.Iso G} {b b' : f.Iso g}

@[xfer] theorem hom (h : l.relIso m a b) : l.relHom m a.hom b.hom := h

@[xfer] theorem app (h : l.relIso m a b) (U) :
    (l.link U).relIso (m.link U) (a.app U) (b.app U) := h U

@[xfer] theorem «on» (h : l.relIso m a b) (A) :
    (l.link (.ofVB A)).relIso (m.link (.ofVB A)) (a.on A) (b.on A) := h _

theorem eq (h : l.relIso m a b) : l.mapIso m a = b := (l.relIso_iff m).mp h

theorem unique (h : l.relIso m a b) (h' : l.relIso m a b') : b = b' := h.eq.symm.trans h'.eq

theorem congr_eq (h : l.relIso m a b) (h' : l.relIso m a' b') (e : a = a') : b = b' :=
  h.unique (e.symm ▸ h')

@[xfer] theorem trans (h : l.relIso m a b) {c d} (k : m.relIso n c d) :
    l.relIso n (a.trans c) (b.trans d) :=
  k.hom.comp h.hom

@[xfer] theorem symm (h : l.relIso m a b) : m.relIso l a.symm b.symm :=
  fun U => (h.app U).symm

@[xfer] theorem pre (h : l.relIso m a b) (q : LexChart.Pre T S) :
    (l.pre q).relIso (m.pre q) (a.pre q) (b.pre q) :=
  fun U => h (q.obj U)

end relIso

@[simp] theorem mapIso_refl : l.mapIso l (.refl F) = .refl f := l.rel_refl.eq

theorem mapIso_symm (a : F.Iso G) :
    m.mapIso l a.symm = (l.mapIso m a).symm :=
  (l.rel_mapIso m a).symm.eq

theorem mapIso_trans (a : F.Iso G) (b : G.Iso H) :
    l.mapIso n (a.trans b) = (l.mapIso m a).trans (m.mapIso n b) :=
  ((l.rel_mapIso m a).trans (m.rel_mapIso n b)).eq

@[xfer] theorem rel_preMap {q r : LexChart.Pre T S} (a : q.Hom r) :
    (l.pre q).relHom (l.pre r) (F.preMap a) (f.preMap a) :=
  fun U => l.rel_mapObj _ _ (a.app U)

@[xfer] theorem rel_preIso {q r : LexChart.Pre T S} (a : q.Iso r) :
    (l.pre q).relIso (l.pre r) (F.preIso a) (f.preIso a) :=
  l.rel_preMap a.hom

/-- Change of target. -/
def change (l' : Link P F g) : f.Iso g := l.symm.trans l'

theorem rel_change (l' : Link P F g) :
    l.relIso l' (.refl F) (l.change l') :=
  fun U => (l.link U).rel_change (l'.link U)

section

variable (P)

theorem rel_push (a : F.Hom G) : (F.rootLink P).relHom (G.rootLink P) a (a.push P) :=
  fun _ => P.root_map _

theorem rel_pushIso (a : F.Iso G) :
    (F.rootLink P).relIso (G.rootLink P) a (a.push P) :=
  rel_push P a.hom

theorem rootLink_map (a : F.Hom G) :
    (F.rootLink P).map (G.rootLink P) a = a.push P :=
  (rel_push P a).eq

theorem rootLink_mapIso (a : F.Iso G) :
    (F.rootLink P).mapIso (G.rootLink P) a = a.push P :=
  (rel_pushIso P a).eq

end

def id (F : LexMod S C) : Link (.id C) F F := F.rootLink _

theorem id_link (F : LexMod S C) (U) : (id F).link U = .id _ := rfl

@[simp] theorem id_map (a : F.Hom G) : (id F).map (id G) a = a :=
  rootLink_map (.id C) a
@[simp] theorem id_mapIso (a : F.Iso G) : (id F).mapIso (id G) a = a :=
  rootLink_mapIso (.id C) a

section chain
variable {Q : AddFun D E} [Q.LExact] {x y : LexMod S E}

def comp (r : Link Q f x) (l : Link P F f) : Link (Q.comp P) F x :=
  (Iso.push Q l).trans r

theorem comp_link (r : Link Q f x) (l : Link P F f) (U) :
    (r.comp l).link U = (r.link U).comp (l.link U) := rfl

@[simp] theorem id_comp : (id f).comp l = l := rfl

@[simp] theorem comp_id : l.comp (id F) = l :=
  ext_link fun U => (l.link U).comp_id

variable {l m}

theorem relHom.trans {a b c} {r : Link Q f x} {s : Link Q g y}
    (h : l.relHom m a b) (k : r.relHom s b c) :
    (r.comp l).relHom (s.comp m) a c :=
  fun U => (h U).trans (k U)

theorem relIso.trans_link {a b c} {r : Link Q f x} {s : Link Q g y}
    (h : l.relIso m a b) (k : r.relIso s b c) :
    (r.comp l).relIso (s.comp m) a c :=
  h.hom.trans k.hom

variable (l m)

theorem comp_map (r : Link Q f x) (s : Link Q g y) (a : F.Hom G) :
    (r.comp l).map (s.comp m) a = r.map s (l.map m a) :=
  ((l.rel_map m a).trans (r.rel_map s _)).eq

theorem comp_mapIso (r : Link Q f x) (s : Link Q g y) (a : F.Iso G) :
    (r.comp l).mapIso (s.comp m) a = r.mapIso s (l.mapIso m a) :=
  ((l.rel_mapIso m a).trans_link (r.rel_mapIso s _)).eq

/-- Complete a pair given composite and first link. -/
def factor (r : Link (Q.comp P) F x) (l : Link P F f) : Link Q f x :=
  (Iso.push Q l).symm.trans r

theorem factor_link (r : Link (Q.comp P) F x) (l : Link P F f) (U) :
    (r.factor l).link U = (r.link U).factor (l.link U) := rfl

@[simp] theorem factor_comp (r : Link (Q.comp P) F x) (l : Link P F f) :
    (r.factor l).comp l = r :=
  ext_link fun U => (r.link U).factor_comp (l.link U)

@[simp] theorem comp_factor (r : Link Q f x) (l : Link P F f) : (r.comp l).factor l = r :=
  ext_link fun U => (r.link U).comp_factor (l.link U)

end chain

section pull

variable {R : AddFun C D} [R.LExact]

def pull (e : R.NatIso P) : Link R F f :=
  (F.pushIso e).trans l

theorem pull_link (e : R.NatIso P) (U) : (l.pull e).link U = (l.link U).pull e := rfl

@[simp] theorem pull_map (e : R.NatIso P) (a : F.Hom G) :
    (l.pull e).map (m.pull e) a = l.map m a :=
  Hom.ext fun U => (l.link U).pull_map (m.link U) e _

@[simp] theorem pull_relHom (e : R.NatIso P) (a : F.Hom G) (b : f.Hom g) :
    (l.pull e).relHom (m.pull e) a b ↔ l.relHom m a b := by
  rw [relHom_iff, pull_map, relHom_iff]

@[simp] theorem pull_relIso (e : R.NatIso P) (a : F.Iso G) (b : f.Iso g) :
    (l.pull e).relIso (m.pull e) a b ↔ l.relIso m a b :=
  pull_relHom ..

end pull

end Link
end OAI.NumberTheory.BSD.LexMod

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Square
open BSD

variable {X Y : LexChart} {A B C D : Stage}
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable [L.LExact] [R.LExact] [T.LExact] [S.LExact]
variable {a a' : LexMod X A} {b b' : LexMod X B}
variable {c c' : LexMod X C} {d d' : LexMod X D}
variable (σ : Square L R T S)

variable (l : LexMod.Link L a c) (r : LexMod.Link R b d)
variable (t : LexMod.Link T a b) (s : LexMod.Link S c d)

/-- Commutativity of a square of links. -/
def LexCompat :=
  ∀ U, σ.Compat (l.link U) (r.link U) (t.link U) (s.link U)

def lexRight : LexMod.Link R b d :=
  ((s.comp l).pull σ.toNatIso).factor t

def lexBottom : LexMod.Link S c d :=
  σ.symm.lexRight t l r

theorem lexCompat_right : σ.LexCompat l (σ.lexRight l t s) t s :=
  fun U => σ.compat_right (l.link U) (t.link U) (s.link U)

theorem lexCompat_bottom : σ.LexCompat l r t (σ.lexBottom l r t) :=
  fun U => σ.compat_bottom (l.link U) (r.link U) (t.link U)

namespace LexCompat

variable {σ l r t s}

theorem app (h : σ.LexCompat l r t s) (U) :
    σ.Compat (l.link U) (r.link U) (t.link U) (s.link U) := h U

theorem eq (h : σ.LexCompat l r t s) :
    r.comp t = (s.comp l).pull σ.toNatIso :=
  LexMod.Link.ext_link fun U => (h U).eq

theorem symm (h : σ.LexCompat l r t s) : σ.symm.LexCompat t s l r :=
  fun U => (h U).symm

theorem pre (h : σ.LexCompat l r t s) (q : LexChart.Pre Y X) :
    σ.LexCompat (l.pre q) (r.pre q) (t.pre q) (s.pre q) :=
  fun U => h (q.obj U)

variable {l' : LexMod.Link L a' c'} {r' : LexMod.Link R b' d'}
variable {t' : LexMod.Link T a' b'} {s' : LexMod.Link S c' d'}

theorem map (h : σ.LexCompat l r t s) (h' : σ.LexCompat l' r' t' s') (f : a.Hom a') :
    r.map r' (t.map t' f) = s.map s' (l.map l' f) :=
  LexMod.Hom.ext fun U => (h U).map (h' U) (f.app U)

theorem relHom (h : σ.LexCompat l r t s) (h' : σ.LexCompat l' r' t' s')
    {f : a.Hom a'} {g : b.Hom b'} {k : c.Hom c'} {m : d.Hom d'}
    (hl : l.relHom l' f k) (ht : t.relHom t' f g) :
    r.relHom r' g m ↔ s.relHom s' k m :=
  forall_congr' fun U => (h U).relHom (h' U) (hl U) (ht U)

end LexCompat
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Square
