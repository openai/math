module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Single
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton.Basis
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Valid

/-!
# Universal table

Kinds: any Single pen. Tiles: placement of the pen on a face of same shape.
`word`: product along a list of tiles. On patterns (disjoint supports), this is PD
on the full support. This gives a skeleton `page` by reading the Euler polynomial
of the product. Anchors give a live page. Thus we have quaternionic labels on
all kinds simultaneously, intrinsic to this single universal skeleton.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori.Syn

open Sheet Pen Eul Loop Loop.Moves Shapes
open scoped Quaternion RealInnerProductSpace

structure Kind (T : Tower) (C : Sheet) [C.Linear KB] [C.Length] where
  face : Face
  pen : Pen T C
  single : Single face pen

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
local notation "K" => Kind T C
local notation "TK" => Tile K

instance : Deck K where
  shape k := k.face.shape
  Seats k := {f : Face // f.shape = k.face.shape}
  face _ s := s.val
  shape_face _ s := s.property
  fresh k s :=
    let ⟨f,hf,d⟩ := Face.fresh s k.face.shape
    ⟨⟨f,hf⟩, d⟩

def Kind.atFace (k : K) {f : Face} (s : f.shape = shape k) : TK :=
  ⟨k,⟨f,s⟩⟩

def Kind.home (k : K) : TK := k.atFace (f:=k.face) rfl

@[simp] lemma Kind.kind_atFace (k : K) {f : Face} (s : f.shape = shape k) :
    (k.atFace s).kind = k := rfl
@[simp] lemma Kind.face_atFace (k : K) {f : Face} (s : f.shape = shape k) :
    (k.atFace s).face = f := rfl
@[simp] lemma Kind.kind_home (k : K) : k.home.kind = k := rfl
@[simp] lemma Kind.face_home (k : K) : k.home.face = k.face := rfl

def ink (x : TK) : Pen T C := place x.kind.pen x.kind.face x.face

@[simp] lemma ink_supp (x : TK) : (ink x).supp = x.supp := rfl

lemma ink_single [T.BasicLaws] (x : TK) : Single x.face (ink x) :=
  x.kind.single.placed x.shape_face

lemma ink_home [T.BasicLaws] (k : K) : (ink k.home).Peer k.pen :=
  place_same_peer k.single.toPD

variable [C.Tensor]

def word : List TK → Pen T C
  | [] => constant T 1
  | x :: l => (ink x).prod (word l)

@[simp] lemma word_supp (l : List TK) : (word l).supp = foot l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [word,ih]

def page : Page K := fun l => (word l).ep Ob.rk

/-- Quaternionic label of a kind, in the gauge determined by the compass. -/
def label (a : Compass K) (k : K) : ℍ := a.val page (fwd k)

variable [T.Laws] [Pen.Laws] [C.Reg]

lemma word_nil : (word ([] : List TK)).IsOne := constant_isOne

variable [C.Compatible KB] [C.Biexact]
variable {x y : Tile (Kind T C)} {l m : List (Tile (Kind T C))}

lemma word_pd (p : Pattern l) : (word l).PD (foot l) := by
  induction l with
  | nil => exact word_nil.pd
  | cons x l ih =>
    obtain ⟨d,p⟩ := pattern_cons.mp p
    exact (ink_single x).prod (ih p) d

lemma word_one (x : TK) : (word [x]).Peer (ink x) :=
  Peer.prod_unit (ink_single x).fine word_nil

lemma word_home (k : K) : (word [k.home]).Peer k.pen :=
  (word_one _).trans (ink_home k)

lemma word_pair (d : Disjoint x.supp y.supp) :
    (word [x,y]).Peer ((ink x).prod (ink y)) :=
  (ink_single x).fine.peer.prod (word_one _) (by simpa)

lemma word_append (p : Pattern (l ++ m)) :
    (word (l ++ m)).Peer ((word l).prod (word m)) := by
  induction l with
  | nil => exact (Peer.unit_prod word_nil (word_pd p).fine).symm
  | cons x l ih =>
    obtain ⟨d,p⟩ := pattern_cons.mp p
    obtain ⟨pl,pm,dlm⟩ := pattern_append.mp p
    obtain ⟨dxl,dxm⟩ := show Disjoint x.supp (foot l) ∧ Disjoint x.supp (foot m) by simpa using d
    refine ((ink_single x).fine.peer.prod (ih p) (by simpa using d)).trans ?_
    exact (Peer.prod_assoc (ink_single x).fine (word_pd pl).fine (word_pd pm).fine
      (by simpa) (by simpa) (by simpa)).symm

private lemma word_perm (p : Pattern l) (s : l.Perm m) : (word l).Peer (word m) := by
  induction s with
  | nil => exact (word_pd p).fine.peer
  | cons x _ ih =>
    obtain ⟨d,p⟩ := pattern_cons.mp p
    exact (ink_single x).fine.peer.prod (ih p) (by simpa)
  | swap y x l =>
    simp only [pattern_cons,foot_cons,Finset.disjoint_union_right] at p
    obtain ⟨⟨dxy,dx⟩,dy,p⟩ := p
    have X := (ink_single x).fine
    have Y := (ink_single y).fine
    have L := (word_pd p).fine
    have dx' : Disjoint (ink x).supp (word l).supp := by simpa
    have dy' : Disjoint (ink y).supp (word l).supp := by simpa
    exact (Peer.prod_assoc X Y L dxy dx' dy').symm.trans
      (((Peer.prod_swap X Y dxy).prod L.peer (by simp [dx,dy])).trans
        (Peer.prod_assoc Y X L dxy.symm dy' dx'))
  | trans s _ ih ih' => exact (ih p).trans (ih' (p.perm s))

private lemma page_change (px : Pattern (x::l)) (py : Pattern (y::l))
    (he : x.kind = y.kind) (W) :
    page (y::l) (W.ren (x.face.perm y.face)) = page (x::l) W := by
  have hs : x.face.shape = y.face.shape := by rw [x.shape_face,y.shape_face,he]
  have m := x.face.maps_perm y.face
  have left := m.axes hs
  obtain ⟨dx,p⟩ := pattern_cons.mp px
  have dy := (pattern_cons.mp py).1
  have eqOn : Set.EqOn (x.face.perm y.face) _root_.id (foot l) :=
    fun _ hi => Face.perm_outside
      (Finset.disjoint_left.mp dx.symm hi) (Finset.disjoint_left.mp dy.symm hi)
  have right := (AxisBij.refl _).congr eqOn.symm
  have both := left.union right dy
  refine Peer.ep_rank_perm (s:=x.supp ∪ foot l) (word_pd py).fine (by simpa) ?_ W
  refine (ink_single y).fine.peer_ren_prod_of (word_pd p).fine (by simpa)
    left (by simpa using right) ?_ ((word_pd p).fine.peer_ren_fixed (word_supp _) eqOn)
  rw [ink, ink, he]
  exact ren_place_peer y.kind.single.fine y.kind.single.supp hs y.shape_face m

variable [C.Rectangle] [C.ProductLength]

lemma skeleton : Skeleton (page (T:=T) (C:=C)) where
  shell p := (word_pd p).shell
  sunny p := (word_pd p).sunny
  perm p s := (word_perm p s).ep_rank
  change {x y _} px py _ he := by
    refine ⟨x.face.perm y.face, x.face.maps_perm y.face, ?_, page_change px py he⟩
    intro _ hz
    exact Face.maps_perm_outside ((pattern_cons.mp px).1.mono_right (supp_subset hz))
      ((pattern_cons.mp py).1.mono_right (supp_subset hz))
  split p _ _ hu hv := by
    obtain ⟨pl,pm,d⟩ := pattern_append.mp p
    have hl := word_pd pl
    have hm := word_pd pm
    rw [page, (word_append p).ep_rank]
    exact (hl.ready hm d).product.ep_split_rank hl.fine hm.fine (hl.prod hm d).fine
      _ _ (by simpa) (by simpa)
  diag x s t := by
    rw [page, (word_one x).ep_rank]
    exact (ink_single x).ep_diag s t

omit [C.Rectangle] [C.ProductLength] in
private lemma pair_anchor (k : K) {f : Face} (s : f.shape = shape k)
    (d : Disjoint k.face.supp f.supp) :
    TestsPair page k.home (k.atFace s)
      (fun W => ((k.pen.prod (place k.pen k.face f)).obj
        (W + (1/2 : ℚ) • HMat.diagId (k.face.supp ∪ f.supp))).rk) := by
  have pf := k.single.placed s
  have pd := k.single.toPD.prod pf.toPD d
  have peer : (word [k.home,k.atFace s]).Peer (k.pen.prod (place k.pen k.face f)) :=
    (word_pair (x:=k.home) (y:=k.atFace s) d).trans ((ink_home k).prod pf.fine.peer d)
  refine ⟨(1/2 : ℚ) • HMat.diagId (k.face.supp ∪ f.supp), fun W hw hw0 => ?_⟩
  dsimp only
  rw [add_comm W, page, peer.ep_rank, pd.ep]
  exact ((HMat.PD.diagId _).rat_smul (by norm_num)).add_nonneg hw hw0

lemma live_page (h : Anchors T C) : ∃ a : Compass K, LivePage page a := by
  choose e f F se sf dj single g0 gi using h
  let k (c : Color) : K := ⟨e c,F c,single c⟩
  refine ⟨⟨k,se⟩,skeleton,skeleton.live _ (fun c => ?_)⟩
  have s : (f c).shape = shape (k c) := (sf c).trans (se c).symm
  exact ⟨(k c).home,(k c).atFace s,_,rfl,rfl,dj c,pair_anchor (k c) s (dj c),g0 c,gi c⟩

/-- Synthesize an arrow of the requested shape and quaternionic label. -/
def Has (a : Compass K) (src tgt : Color) (q : ℍ) : Prop :=
  ∃ k : K, shape k = ⟨src,tgt⟩ ∧ label a k = q

omit [C.Rectangle] [C.ProductLength] in
lemma has_rev {a : Compass K} (live : LivePage page a)
    {c d : Color} {q : ℍ} (hq : ‖q‖ = 1) (has : Has a c d q) :
    Has a d c (star q) := by
  obtain ⟨k,s,rfl⟩ := has
  let r : K := ⟨k.face.rv,k.pen,k.single.rv⟩
  refine ⟨r, Shape.ext (congrArg Shape.tgt s) (congrArg Shape.src s), ?_⟩
  obtain ⟨y,ey,dj⟩ := Tile.fresh k k.face.supp
  have dx : Disjoint k.home.supp y.supp := dj.symm
  have dr : Disjoint r.home.supp y.supp := by
    change Disjoint k.face.rv.supp _
    rw [Face.supp_rv]
    exact dj.symm
  have peer : (ink r.home).Peer (ink k.home) :=
    (ink_home r).trans (ink_home k).symm
  have eq : page [r.home,y] = page [k.home,y] :=
    ((word_pair dr).trans ((peer.prod (ink_single y).fine.peer dr).trans
      (word_pair dx).symm)).ep_rank
  have cx := live.cross (x:=rv (fwd k.home)) (y:=rv (fwd y)) dx
    (by simp [fwd,ey]) (by simp [fwd,ey])
  have cr := live.cross (x:=fwd r.home) (y:=rv (fwd y)) dr
    (by simp [fwd,ey]; rfl) (by simp [fwd,ey]; rfl)
  simp only [fwd, Move.edge_rv, Move.inRow_rv, Move.outRow_rv, Move.inRow_mk, Move.outRow_mk,
    Pick.row_a, Pick.row_b, Move.blue_rv, Move.blue_mk, ey, Kind.kind_home, live.val_rv] at cr cx
  rw [eq] at cr
  have en : ‖star (label a k)‖ = 1 := by rw [norm_star,hq]
  apply live.saturated en.le
  calc
    _ = ⟪star (label a k), star (label a k)⟫ :=
      mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (cr.symm.trans cx)
    _ = 1 := by rw [real_inner_self_eq_norm_sq,en,one_pow]

end OAI.NumberTheory.BSD.RADCOM.Ori.Syn
