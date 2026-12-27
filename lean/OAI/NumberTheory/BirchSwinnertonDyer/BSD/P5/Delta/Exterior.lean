module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Ply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelSee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FiSensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Rudder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Puff

/-!
# Exterior extension of Frobenius

Use literal cellular peeling (P4) and the column formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat Skip

namespace Vector

universe h

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R] [HasVectors P] [HasVectors Q] [HasVectors R]

variable {X : Obj P} {Y : Obj Q} {x y : R}
variable {F : P ⥤ R} {G : Q ⥤ R} [F.Additive] [G.Additive] [Vec.Push F] [Vec.Push G]

def raw (r : Viewer F X x) (v : Vec X) : Vec x :=
  r.vec (Vec.push (Obj.change F) v)

lemma peer {Y : Obj P} (r : Viewer F X x) (s : Viewer F Y y)
    (f : X ⟶ Y) (v) : (raw r v).ap (r.peer s f) = raw s (v.ap f) := by
  rw [raw,raw, Viewer.peer, RepBy.ap_send, Vec.push_ap]

attribute [local instance] Vec.pushComp

lemma extends_vec (K : P ⥤ Q) [K.Additive] [Vec.Push K]
    (h : Vec.SamePush F (K ⋙ G))
    (r : Viewer F X x) (s : Viewer G Y y)
    (k : (Obj.change K).obj X ⟶ Y) :
    ∃ f : x ⟶ y, ∀ v, (raw r v).ap f =
      raw s ((Vec.push (Obj.change K) v).ap k) := by
  cases h.symm
  refine ⟨r.send s ((Obj.change G).map k), fun v => ?_⟩
  rw [raw,raw, RepBy.ap_send, ← Vec.push_ap, Obj.vec_change_comp]

end Vector

namespace PrintSlice

open WX

variable {C : Context} {W : WX C} {x : W.Box} {X : Dress C}

variable (s : W.Probe) (hx : x.Film s.i X)

/-- Gauge coordinates of a sensor vector. -/
abbrev read (u : Vec (x.xs s)) := Vector.raw (hx.chart s) u

abbrev emit (v : Vec x.sec) : Vec (x.xs s) :=
  (hx.solid.test s).vec v

attribute [local instance] Vec.pushComp

lemma read_emit (v) : read s hx (emit s hx v) =
    Vec.push s.raw (hx.sees.vec v) := by
  have h : (Box.trace s hx.solid).Travel _ v (emit s hx v) := Skip.travel ..
  have same : Vec.SamePush (s.change ⋙ s.forget) (VP.eval s.i ⋙ s.raw) :=
    .of_unit rfl .rfl
  exact Vec.push_injective (reps _) <|
    (h.seq ((hx.chart s).travel_ray s.forget _)).compare
      ((hx.sees.travel v).seq (travel_rep_id s.raw _))
      ((Vec.SamePush.change_comp ..).symm.trans (same.change.trans (.change_comp ..)))
      (hx.chart_spec s)

lemma hit (a : Subsingleton W.α) (i) : ∃ u, read s hx u = (s.raw.obj X.raw).dot i := by
  obtain ⟨v,h⟩ := hx.sees.dot a i
  exact ⟨emit s hx v, (read_emit ..).trans ((congrArg _ h).trans (Raw.push_dot ..))⟩

variable {L M : W.Limb} {x : L.wx.Box} {y : M.wx.Box} {z : W.Box}
  {Y Z : Dress C}
  (b : L.PeelBox M x y z)
  (hx : x.Film s.i X) (hy : y.Film s.i Y) (hz : z.Film s.i Z)

abbrev work := b.toPeelTray.qWeft hx.sees.blank hy.sees.blank hz.sees.blank

/-- Exterior product on sensor vectors. -/
abbrev lay (u : Vec (x.xs (L.probe s))) (v : Vec (y.xs (M.probe s))) :=
  (work s b hx hy hz).sensor hx.solid hy.solid hz.solid s ⟨_,u⟩ ⟨_,v⟩

abbrev pair := b.vec hx.sees.blank hy.sees.blank hz.sees.blank

lemma lay_emit (p q) :
    lay s b hx hy hz (emit (L.probe s) hx p) (emit (M.probe s) hy q) =
      ⟨_,emit s hz (pair s b hx hy hz p q)⟩ :=
  ((work s b hx hy hz).test_pt hx.solid hy.solid hz.solid s ⟨_,p⟩ ⟨_,q⟩).symm.trans
    (congrArg _ (b.pt ..))

lemma enlarge {R : Type*} [Ring R] {S T : Subring R} (h : S ≤ T) :
    Vec.SamePush (RawOver.forget S) (RawOver.enlarge h ⋙ RawOver.forget T) :=
  .of_unit rfl .rfl

/-- Linearity after enlarging support gives the slice arrow. -/
lemma arrow (q : Vec y.sec) :
    ∃ f : s.raw.obj X.raw ⟶ s.raw.obj Z.raw, ∀ u,
      ∃ v, lay s b hx hy hz u (emit (M.probe s) hy q) = ⟨_,v⟩ ∧
        (read (L.probe s) hx u).ap f = read s hz v := by
  obtain ⟨d,k,h⟩ := (work s b hx hy hz).linear hx.solid hy.solid hz.solid s
    ⟨_, emit (M.probe s) hy q⟩ ((L.probe s).tw L.wx.dial x.d)
  obtain rfl : d = s.tw W.dial z.d :=
    congrArg Pt.deg ((h (emit (L.probe s) hx 0)).symm.trans (lay_emit s b hx hy hz 0 q))
  obtain ⟨f,w⟩ := Vector.extends_vec (L.step.probePull s)
    (enlarge _) (hx.chart (L.probe s)) (hz.chart s) k
  exact ⟨f,fun u => ⟨_, h u, w u⟩⟩

lemma dot_ext {R : Type*} [Ring R] {X Y : Raw R} {f g : X ⟶ Y}
    (e : ∀ i, (X.dot i).ap f = (X.dot i).ap g) : f = g :=
  Raw.col_ext (by simpa using e)

/-- This slice is reduction of the genuine exterior slice; test on dots. -/
lemma ink (a : Subsingleton W.α) {S T U : Subring C.R.A}
    (c : Cross S T U) (left : X.raw.over S) (right : Y.raw.over T)
    (q : Vec y.sec) {j} (hq : hy.sees.vec q = Y.raw.dot j) (u) :
    ∃ v, lay s b hx hy hz u (emit _ hy q) = ⟨_,v⟩ ∧
      (read (L.probe s) hx u).ap (s.raw.map ((X.peel Y Z).ink j)) = read s hz v := by
  obtain ⟨f,h⟩ := arrow s b hx hy hz q
  suffices f = s.raw.map ((X.peel Y Z).ink j) from this ▸ h u
  apply dot_ext
  intro i
  obtain ⟨p,hp⟩ := hx.sees.dot a i
  obtain ⟨v,e,k⟩ := h (emit _ hx p)
  rw [lay_emit] at e
  obtain rfl := eq_of_heq (Pt.mk.inj e).2
  have m : hz.sees.vec (pair s b hx hy hz p q) =
      (X.raw.dot i).ap ((X.peel Y Z).ink j) := by
    rw [pair, ← b.peel_vec hx.sees hy.sees hz.sees, hp, hq]
    exact (Knot.ink_dot c left right ..).symm
  erw [read_emit,hp,read_emit,m] at k
  rw [← Raw.push_dot]
  exact k.trans (Vec.push_ap ..).symm

abbrev changeWord {W : WX C} (x : W.Box) (w : W.α → Wrd W.I) : W.Box :=
  { x with w }

variable {u : W.α → Wrd L.I} {v : W.α → Wrd W.I}
  {X' Z' : Dress C}
  (b' : L.PeelBox M (changeWord x u) y (changeWord z v))
  (hx' : (changeWord x u).Film s.i X')
  (hz' : (changeWord z v).Film s.i Z')
  {f : x.skin (L.probe s) ⟶ (changeWord x u).skin (L.probe s)}
  {g : z.skin s ⟶ (changeWord z v).skin s}

open scoped Kronecker

lemma tones {i : L.I} (m : (L.probe s).sense.Moored ((L.probe s).cuts L.wx.dial x.ps) i)
    (n : s.sense.Moored (s.cuts W.dial z.ps) (L.e i))
    {A} (fa : (L.probe s).sense.Tints i f A)
    {B} (gb : s.sense.Tints (L.e i) g B)
    (link : B.submatrix (b'.weave s.i).e (b.weave s.i).e = A ⊗ₖ 1) (p q) :
    (lay s b hx hy hz p q).ap g =
      lay s b' hx' hy hz' (p.ap ((Γmap f).app _)) q :=
  let t := work s b hx hy hz
  let r := work s b' hx' hy hz'
  Sense.woven_tints _ _ _ _ _ _
    (t.desc hx.solid hy.solid hz.solid s) (r.desc hx'.solid hy.solid hz'.solid s)
    _ _ (hx.solid.regSense _) (hx'.solid.regSense _) (hy.solid.regSense _)
    ((t.core_solid hz.solid).regSense _) ((r.core_solid hz'.solid).regSense _)
    m n fa gb link _ _

/-- Thus compatibility on sensor vectors gives the square in coordinates. -/
lemma square (a : Subsingleton W.α) {S T U : Subring C.R.A}
    (c : Cross S T U) (left : X.raw.over S) (right : Y.raw.over T) (left' : X'.raw.over S)
    (e : ∀ p q, (lay s b hx hy hz p q).ap g =
      lay s b' hx' hy hz' (p.ap ((Γmap f).app _)) q)
    (j) :
    (hx.chart (L.probe s)).peer (hx'.chart (L.probe s)) ((Γmap f).app _) ≫
      s.raw.map ((X'.peel Y Z').ink j) =
    s.raw.map ((X.peel Y Z).ink j) ≫ (hz.chart s).peer (hz'.chart s) ((Γmap g).app _) := by
  apply dot_ext
  intro i
  obtain ⟨p,hp⟩ := hit (L.probe s) hx a i
  obtain ⟨q,hq⟩ := hy.sees.dot a j
  obtain ⟨v,u,k⟩ := ink s b hx hy hz a c left right q hq p
  obtain ⟨v',u',k'⟩ := ink s b' hx' hy hz' a c left' right q hq (p.ap ((Γmap f).app _))
  have r := e p (emit _ hy q)
  rw [u,u',Pt.ap] at r
  obtain rfl := eq_of_heq (Pt.mk.inj r).2
  unfold read at *
  rw [← hp,Vec.ap_comp,Vec.ap_comp,k,Vector.peer,Vector.peer]
  exact k'

end PrintSlice

open P3 Filter
open scoped Kronecker
variable {s : Setting} {X Y Z : Scene s} {k c : ℝ}

namespace Scene.Joint

variable (e : X.Joint Y.toGround Z)
  (A : Blank X (.lead k c)) (B : Blank Y .stripe) (D : Blank Z (.lead k c))

variable (P : Blank X .stripe) (Q : Blank Z .stripe)

/-- Knot (scalar). -/
abbrev silk := P.dress.peel B.dress Q.dress

abbrev satin := A.dress.peel B.dress D.dress

namespace Side

variable {W : WX s.C} {i : W.α} {L M : W.Limb}
  (l : L.wx.Covers X.face i) (r : M.wx.Covers Y.face i) (z : W.Covers Z.face i)
  (a : L.Apart M)

abbrev radio {W : WX s.C} {i} (t : W.Covers X.face i) (n : ℕ) : Radio s :=
  ⟨Platform.ofCover t X.nonempty,n⟩

abbrev lap {q} (A : Blank X q) {W : WX s.C} {i} (t : W.Covers X.face i) :=
  A.medal (P := Platform.ofCover t X.nonempty) t.subset

abbrev seam {q} (A : Blank X q) (D : Blank Z q) :=
  WX.Limb.PeelBox.of_peel (lap A l).sees (lap B r).sees (lap D z).sees z.one a
    (e.peel A B.ware D)

abbrev flash (_A : Blank X (.lead k c)) {W : WX s.C} {i} (t : W.Covers X.face i)
    (v : s.V) (n) :=
  let h := radio t n
  h.y.flash (h.cuts (h.P.cuts X)) s.Y (h.P.a k) c v

private lemma painted {W : WX s.C} {i} (t : W.Covers X.face i)
    {v : s.V} {u} {N} (sh : (s.Y.obj.localRep s.p).Shines c N v u)
    (le : X.voltage ≤ N) (n) :
    (radio t n).y.Tints ((radio t n).P.a k) (flash A t v n)
      ((s.Y.printAt ((radio t n).P.a k) c).putVec none (Brume.ofMist s.p ∘ u)) := by
  have f := (X.flood (radio t n) t.subset A.mem).mono le
  rw [flash]
  dsimp only
  rw [Sense.flash_eq _ f sh,Sense.beam_puff _ f.moored]
  exact Sense.tints_puff ..

lemma pair {q} (F : Blank X q) (G : Blank Z q) (d h) :
    HEq ((seam e B l r z a F G).weave i |>.e (d,h)) d :=
  (seam e B l r z a F G).pair_heq (lap F l).sees.blank.valid i d h

include e B l r z a

lemma beam {v : s.V} {u} {N} (sh : (s.Y.obj.localRep s.p).Shines c N v u)
    (h : X.voltage ≤ N) (k' : Z.voltage ≤ N) (n j) :
    P.beam A v n ≫ (s.chip n).map ((satin A B D).ink j) =
    (s.chip n).map ((silk B P Q).ink j) ≫ Q.beam D v n := by
  let x := radio l n
  let y := radio z n
  have hx : x.P.Has X.face := l.subset
  have hy : y.P.Has Z.face := z.subset
  have index : L.e (x.P.a k) = y.P.a k :=
    (W.k i).injective (((L.sub i).eq _).trans
      ((hx.ka A.mem).trans (hy.ka D.mem).symm))
  have mx := (X.flood x hx A.mem).moored
  have my := (Z.flood y hy D.mem).moored
  have bx := P.gives_beam A x hx (v := v) ⟨u,sh.mono h⟩
  have by' := Q.gives_beam D y hy (v := v) ⟨u,sh.mono k'⟩
  change _ = P.beam A v n at bx
  change _ = Q.beam D v n at by'
  rw [← bx,← by']
  refine PrintSlice.square y.p (seam e B l r z a P Q)
    (lap P l) (lap B r) (lap Q z)
    (seam e B l r z a A D) (lap A l) (lap D z)
    (f := flash A l v n) (g := flash D z v n)
    z.one e.cross P.over B.over A.over ?_ j
  have gb : y.y.Tints (L.e (x.P.a k)) (flash D z v n)
      ((s.Y.printAt (y.P.a k) c).putVec none (Brume.ofMist s.p ∘ u)) := by
    rw [index]; exact painted D z sh k' n
  refine PrintSlice.tones _ _ _ _ _ _ _ _ mx (index.symm ▸ my)
    (painted A l sh h n) gb ?_
  apply Matrix.ext
  rintro ⟨d,⟨⟩⟩ ⟨g,⟨⟩⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.submatrix_apply]
  erw [eq_of_heq (pair e B l r z a A D d ()), eq_of_heq (pair e B l r z a P Q g ())]
  rfl

end Side

include e in
lemma ink_beam {v} (h : s.Y.Clear s.p c (max X.voltage Z.voltage) v) (n j) :
    P.beam A v n ≫ (s.chip n).map ((satin A B D).ink j) =
    (s.chip n).map ((silk B P Q).ink j) ≫ Q.beam D v n := by
  obtain ⟨u,sh⟩ := h
  exact X.block.pair Y.block (by simpa using e.disjoint) Z.block
    fun _ _ _ _ a l r z => Side.beam e A B D P Q l r z a sh
      (le_max_left ..) (le_max_right ..) n j

include e in
@[reassoc] lemma ink_col (v j) :
    P.col A v ≫ s.peek ((satin A B D).ink j) =
    s.peek ((silk B P Q).ink j) ≫ Q.col D v := by
  rw [s.peek_lift,s.peek_lift]
  exact s.visa.square_left <| (s.Y.eventually_clear s.p c _ v).mono fun _ h =>
    Eventually.of_forall fun n => e.ink_beam A B D P Q h n j

include e in
lemma drives (g j) :
    s.peek ((satin A B D).ink j) ≫ D.drive D g =
      A.drive A g ≫ s.peek ((satin A B D).ink j) := by
  refine A.col_ext X.stripe fun v => ?_
  rw [e.ink_col_assoc A B D X.stripe Z.stripe, Blank.col_drive, Blank.col_drive_assoc,
    e.ink_col A B D X.stripe Z.stripe]

abbrev loom : Ply (Rim.left (q := .lead k c) B.ware) :=
  ⟨X,Z,e,A,D⟩

include e

/-- Ink slices generate. -/
lemma ext_ink {f g : D.metal ⟶ D.metal}
    (h : ∀ j, s.peek ((satin A B D).ink j) ≫ f = s.peek ((satin A B D).ink j) ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← s.peek_id,
    ← (e.loom A B D).total,s.peek_sum,Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [s.peek_comp,Category.assoc,Category.assoc]
    exact congrArg _ (h j)

lemma peel_extends (d : ℕ) (g : s.Endo) (f : A.raw ⟶ A.raw)
    (u : s.Over X.face f) (h : s.peek f = d • A.drive A g) :
    s.peek ((satin A B D).map (satin A B D) f (𝟙 _)) = d • D.drive D g := by
  refine e.ext_ink A B D fun j => ?_
  rw [Preadditive.comp_nsmul,e.drives,← Preadditive.nsmul_comp,← h,← s.peek_comp,← s.peek_comp]
  exact congrArg _ ((e.loom A B D).tight.ink_map e.cross A.over B.over _ u j)

variable (A : Blank X (.lead s.k.o c)) (D : Blank Z (.lead s.k.o c))

include B in
/-- Exterior extension of each Frobenius power. With one denominator
cleared, the integral matrix extends via the peeling knot. -/
theorem extends_rotation (w) :
    ∃ d : ℕ, 0 < d ∧ ∃ f, s.Over X.face f ∧
      s.cash.map f = d • (A.rotation w).get ∧
      s.cash.map ((satin A B D).map (satin A B D) f (𝟙 _)) = d • (D.rotation w).get := by
  obtain ⟨d,pos,f,h⟩ := Wallet.clears (A.rotation w).get
  have hd : ∀ n : ℕ, s.QOver X.face (n • (A.rotation w).get) := by
    intro n
    induction n with
    | zero => rw [zero_smul]; exact .zero
    | succ n ih => rw [succ_nsmul]; exact ih.add (A.rotation w).over
  have u : s.QOver X.face (s.cash.map f) := h.symm ▸ hd d
  refine ⟨d,pos,f,u,h,s.H.map_injective ?_⟩
  rw [Functor.map_nsmul,(D.rotation w).paid, Blank.turn_hold]
  refine e.peel_extends A B D _ _ _ u ?_
  rw [Setting.peek,h,Functor.map_nsmul,(A.rotation w).paid, Blank.turn_hold]

end Scene.Joint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
