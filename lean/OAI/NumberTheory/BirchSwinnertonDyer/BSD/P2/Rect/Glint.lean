module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Polars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Wings

/-!
# Naturality of dual external product

Check in wings (two disjoint windows and combined window). The product
on sections lifts to the arcs at varying window, hence relates the
obstruction increase arrows as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

open Stage
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J U : Type} [Finite I] [Finite J] [Finite U]
variable {s t z : Set A} {q : Forked s t z} {d : Stage}

theorem Bay.square {C : Type*} [Category* C] [Preadditive C]
    {F G F' G' : Net (I → Arc Pole) C} {V W V' W' : Net (I → Pole) C}
    {o p : I → ℝ} {f : F ⟶ G} {g : F' ⟶ G'} {a : V ⟶ W} {b : V' ⟶ W'}
    (h : Bay (OB o) (OB p) f a) (i : Bay (OB o) (OB p) g b)
    {l : V ⟶ V'} {r : W ⟶ W'} (w : a ≫ r = l ≫ b) {x y} (u : x ≤ y) :
    ∃ s t, step f u ≫ t = s ≫ step g u ∧
      Same (l.app (reps (OB o) x)) s ∧ Same (r.app (reps (OB p) y)) t := by
  cases h.secs; cases i.secs
  have e : f ≫ h.right.liftNat i.right r = h.left.liftNat i.left l ≫ g := by
    apply h.left.nat_ext i.right
    intro a
    rw [NatTrans.comp_app,NatTrans.comp_app,ArcLaw.liftNat_app,ArcLaw.liftNat_app]
    exact NatTrans.congr_app w a
  refine ⟨_,_,step_square e u,?_,?_⟩
  · rw [← h.left.liftNat_app i.left]; exact (h.calL.natural i.calL i.left ..).symm
  · rw [← h.right.liftNat_app i.right]; exact (h.calR.natural i.calR i.right ..).symm

variable {k : I ↪ A}

namespace WindowLaw
variable {V : ScalarCore (d.page A r) L M} (H : WindowLaw d V)

@[instance_reducible]
def onArc (f : Set.range k ⊆ s) :
    d.Row I ⥤ Net (I → Arc Pole) (RawOver (M s)) :=
  H.hereArc k ⋙ (Functor.whiskeringRight _ _ _).obj (RawOver.enlarge (M.mono f))

theorem onBay (f : Set.range k ⊆ s) {a b : d.Row I} (h : a ≤ b) :
    Bay (OB a.val.offset) (OB b.val.offset) ((H.onArc f).go h) ((onWin V f).go h) :=
  (H.hereBay k h).post (RawOver.enlarge (M.mono f))

end WindowLaw

variable {S : Type*} [Ring S] {K : Plot S} {N : Support A S} {e : Stage}
variable {W : Scalar (d.page A r) L M}
variable {D E D' E' F F' : Point A}

lemma hereMul_congr (V : Scalar (d.page A r) L M)
    {i : (d.page A r).On s D} {j : (d.page A r).On t E} {k : (d.page A r).On z F} {h}
    {i' : (d.page A r).On s D'} {j' : (d.page A r).On t E'} {k' : (d.page A r).On z F'} {h'}
    (x : D = D') (y : E = E') (v : F = F') :
    Same (V.hereMul q i j k h) (V.hereMul q i' j' k' h') := by subst x; subst y; subst v; rfl

namespace Mirror
variable (m : Mirror d e W K N)

theorem faces_step (l : Set.range k ⊆ s) {a a' : e.Row I} (h : a ≤ a') {x x'} (u : x ≤ x')
    {i : (e.page A r).On s D} {i' : (e.page A r).On s D'} {n}
    (p : D = winKey r k a.val x) (p' : D' = winKey r k a'.val x') :
    Faces m.pair (m.core.hereMap i i' n)
      (step ((m.H.onArc l).go (m.p.anti h)) (back_anti (center r) u)) := by
  subst D D'
  apply Faces.of_raw
  exact m.core_key k h u

theorem faces_id {a : e.Row I} (l : Set.range k ⊆ s) (x) :
    Faces m.pair (𝟙 (m.core.here ((e.keyOn r k a x).enlarge l)))
      (𝟙 (W.here ((d.keyOn r k (m.p.reflect a) (peer r (-a.val) x)).enlarge l))) := by
  have aux {E E'} (i : (e.page A r).On s E) (j : (d.page A r).On s E')
      (p : τ r E = E') : Faces m.pair (𝟙 (m.core.here i)) (𝟙 (W.here j)) := by
    subst E'; exact Faces.id ..
  exact aux _ _ (τ_key m.hr ..)

variable (w : Wings q I J U) {a a' : e.Row I} {x x' : I → Pole}

@[instance_reducible]
def jointArc (h : a ≤ a') (b : e.Row J) (v) :=
  sliceNat ((m.H.onArc w.bound).go
    (w.row_le (m.p.anti h) (le_refl (m.p.reflect b)))) w.i (back (center r) (w.pads v))

theorem jointBay (h : a ≤ a') (b : e.Row J) (v) :
    Bay (OB (-a'.val).offset) (OB (-a.val).offset) (m.jointArc w h b v)
      (sliceNat ((onWin W.toScalarCore w.bound).go
        (w.row_le (m.p.anti h) (le_refl (m.p.reflect b)))) w.i (w.pads (peer r (-b.val) v))) := by
  let o (c : e.Row I) := (w.comb (-c.val) (-b.val)).offset
  have l (c) : o c ∘ w.i = (-c.val).offset := funext fun _ => w.off_i ..
  have t (c j) : o c (w.j j) = (-b.val).offset j := w.off_j ..
  refine (m.H.onBay w.bound (w.row_le (m.p.anti h) (le_refl (m.p.reflect b)))).slice
    (l a') (l a) ?_ ?_
  · intro i hi
    obtain ⟨j,rfl⟩ := (w.covers i).resolve_left hi
    exact (t a j).trans (t a' j).symm
  · intro i hi
    obtain ⟨j,rfl⟩ := (w.covers i).resolve_left hi
    change obsRep (o a' (w.j j)) (center r - w.pads v (w.j j)) = w.toYoke.pads _ (w.j j)
    rw [t,Yoke.pads_j,Yoke.pads_j]; rfl

theorem jointFaces (h : a ≤ a') (u : x ≤ x') (b : e.Row J) (v) :
    Faces m.pair
      (m.core.hereMap ((w.lon r a x).boxplus (w.ron r b v) q) ((w.lon r a' x').boxplus (w.ron r b v) q)
        (Twist.boxplus_le_boxplus r (winKey_mono _ h u) le_rfl))
      (step (m.jointArc w h b v) (back_anti (center r) u)) := by
  refine (m.faces_step w.bound (w.row_le h (le_refl b)) (w.pack_le u (le_refl v))
    (w.key ..) (w.key ..)).replace ?_
  have e (c) : m.p.reflect (w.row c b) = w.row (m.p.reflect c) (m.p.reflect b) :=
    Subtype.ext (w.comb_neg ..).symm
  have k (y) : back (center r) (w.pack y v) =
      puts w.i (back (center r) (w.pads v)) (back (center r) y) :=
    (puts_map (fun p => obs (center r - p)) ..).symm
  refine ((Same.go _ (e a') (e a) _ (w.row_le (m.p.anti h) le_rfl)).stepped _).trans ?_
  exact Same.step_congr _ (k x') (k x) _ (puts_mono _ _ (back_anti (center r) u))

theorem tracks_mul (a : e.Row I) (b : e.Row J) (x v) :
    Tracks m.pair
      (m.ops.hereMul q (w.lon r a x) (w.ron r b v)
        ((w.lon r a x).boxplus (w.ron r b v) q) le_rfl)
      (w.mul W (m.p.reflect a) (m.p.reflect b) (peer r (-a.val) x) (peer r (-b.val) v)) := by
  refine (m.tracks q _ _ _ rfl).replace ?_
  have l := τ_key m.hr w.lk a.val x
  have j := τ_key m.hr w.rk b.val v
  exact hereMul_congr W l j
    ((τ_sum m.hr ((w.lon r a x).disjoint (w.ron r b v) q)).trans
      ((congrArg₂ (Twist.boxplus r) l j).trans (w.key ..)))

theorem move (h : a ≤ a') (u : x ≤ x') (b : e.Row J) (v) :
    let i := w.lon r a x
    let i' := w.lon r a' x'
    let j := w.ron r b v
    (N.kron q).map (m.ops.hereMap i i' (winKey_mono _ h u)) (𝟙 _) ≫
      m.ops.hereMul q i' j (i'.boxplus j q) le_rfl =
    m.ops.hereMul q i j (i.boxplus j q) le_rfl ≫
      m.ops.hereMap _ _ (Twist.boxplus_le_boxplus r (winKey_mono _ h u) le_rfl) := by
  let c := m.p.reflect b
  let y := peer r (-b.val) v
  obtain ⟨_,_,k,l,l'⟩ :=
    ((m.H.onBay w.lb (m.p.anti h)).post (w.tens W c y)).square (m.jointBay w h b v)
      (w.mulNat_natural W (m.p.anti h) c y) (back_anti (center r) u)
  rw [step_post] at k
  exact ((m.faces_step w.lb h u rfl rfl).kron q (m.faces_id (a := b) w.rb v)).turn
    (m.jointFaces w h u b v)
    ((m.tracks_mul w a b x v).replace l')
    ((m.tracks_mul w a' b x' v).replace l)
    k

theorem moves : m.Moves := by
  intro s t z q D D' E i i' j h
  obtain ⟨_,k,a,a',x,x',rfl,rfl,f⟩ := Stage.present_two i.good i'.good
  obtain ⟨_,l,b,v,rfl,g⟩ := Stage.present_one j.good
  have n : a ≤ a' := (winKey_le h).1
  exact m.move
    (.make q k l (f.le.trans (Set.union_subset i.span i'.span)) (g.le.trans j.span))
    n (winKey_le h).2 b v

@[instance_reducible]
def scalar : Scalar (e.page A r) K N := m.spark.scalar (m.taut m.moves).laws

end Mirror
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
