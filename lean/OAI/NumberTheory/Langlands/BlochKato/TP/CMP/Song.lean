module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Affix
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Exam

/-!
# Slot readings at raw fans

Standalone helpers for the cube and cell arguments.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {F : Coef → Fabric R (Paint K)} {W : Nominal R} {B : Album W}

/-- The stack collected at a short fan (exactness does not need shortness). -/
abbrev Album.pour (B : Album W) (S M) (X : Fan) (d) :=
  (B.fil M X.test).stack S ((B.fil M X.test).mer S) d

namespace Affix

variable {k k' : Set (Paint K)} {X Y : Fan} {i : ℕ} {S : Finset VPlace}
variable (A : Affix F B)

/-- Flexible spelling for cut set and root. -/
structure At (X : Fan) (k : Set (Paint K)) (i : ℕ) : Prop where
  cut : A.cut X.test = k
  root : X.root = i

lemma uncoloredAt (X) : A.At X (X.cut K) X.root := ⟨A.uncolored X,rfl⟩

variable {A}

def At.port (x : A.At X k i) (M) : Port (F M) k (A.Z M X.test) X.face i :=
  (A.place M X.test x.cut).reroot (x.root ▸ X.rooted)

variable (g : A.Credible) (x : A.At X k i) (y : A.At Y k' i)

lemma At.on (x : A.At X k i) (g : A.Credible) (M) :
    (x.port M).raft.On (B.fil M X.test) (A.stamp M X.test) := by
  rcases x with ⟨_,rfl⟩
  exact g.place_on ..

/-- Prefix reading, P to H¹. -/
def At.top (x : A.At X k i) (S M d) : B.p S M X →ₗ[R] (Hold (F M) k i d).H 1 :=
  (x.port M).raft.readPrefix (B.fil M X.test) (A.stamp M X.test) S d

abbrev ear (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (i) (v : VPlace) (t : ℝ) :=
  tack K i (t • Pin.base v)

/-- Reading local bands as tagged-slot cycles. -/
def At.side (x : A.At X k i) (M) (d : Holes) (v t) :
    (B.fil M X.test).tail v (d v) →ₗ[R]
      (Hold (F M) (insert (ear K i v t) k) i d).cycles 0 :=
  (x.port M).raft.bandRead (B.fil M X.test) (A.stamp M X.test)
    d v (d v+t) ((F M).cut k _ _)

/-- Reading ordinary slots as global kernel tuples. -/
def At.feed (x : A.At X k i) (g : A.Credible) (S M d) :=
  (B.fil M X.test).onTails S d ∘ₗ ((x.on g M).cycleEquiv d).toLinearMap

namespace Credible
include g

variable (M : Coef) {a : Dye M} {d : Holes} {t : ℝ}

lemma top_surj (ne : S.Nonempty) (hd : Here S d) : Surjective (x.top S M d) :=
  (x.on g M).prefix_surj hd ne

lemma top_exact (hd : Here S d) :
    Function.Exact (B.pour S M X d) (x.top S M d) :=
  (x.on g M).prefix_exact hd

lemma side_tag (d v) (ht : 0 ≤ t) :
    (x.port M).raft.Tag d v (d v+t) ((F M).cut k (ear K i v t) _) := by
  unfold ear
  rw [← drip_single]
  exact Port.tag (x.on g M).toOK d v t ht

lemma side_surj (d v) (ht : 0 ≤ t) : Surjective (x.side M d v t) :=
  (x.on g M).bandRead_surj (g.side_tag x M d v ht) (by simpa)

lemma side_zero (d v) (ht : 0 ≤ t) (z) :
    x.side M d v t z = 0 ↔ z.val ∈ (B.fil M X.test).tail v (d v+t) :=
  (x.on g M).bandRead_zero (g.side_tag x M d v ht) z

lemma feed_exact (hd : Here S d) :
    Function.Exact (x.feed g S M d) (B.pour S M X d) := by
  intro z
  rw [(B.fil M X.test).stack_exact rfl hd z]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := ((x.on g M).cycleEquiv d).surjective u
    exact ⟨v,rfl⟩
  · rintro ⟨u,rfl⟩; exact ⟨_,rfl⟩

lemma feed_inj (ne : S.Nonempty) (d) : Injective (x.feed g S M d) :=
  ((x.on g M).good.onTails_inj ne).comp ((x.on g M).cycleEquiv d).injective

include x y

lemma toAt (kXY : X ≤ Y) (a) : (F M).To k' a k a :=
  g.place_to M y.cut x.cut (Fan.test_mono kXY) _

lemma over (kXY : X ≤ Y) (d : Holes) :
    (y.port M).raft.Over (x.port M).raft (A.plain M (Fan.test_mono kXY))
      (d:=d) (d':=d) (g.toAt x y M kXY _).map :=
  ⟨g.place_fits M y.cut x.cut (Fan.test_mono kXY)
    (Pegs.drip (y.port M).here _).neg⟩

lemma moves (kXY : X ≤ Y) (v t) :
    (y.port M).raft.Moves (x.port M).raft (A.plain M (Fan.test_mono kXY)) v t t := by
  rintro z ⟨d,le,w,rfl⟩
  exact ⟨d,le,_,((g.over x y M kXY d).comm w).symm⟩

variable {M} (o : B.Basic) (ha : a.Action) (kXY : X ≤ Y)
include o ha

lemma top_send (hd : Here S d) (p) :
    (g.toAt x y M kXY _).map.H 1 (y.top S M d p) = x.top S M d (B.send S a kXY p) := by
  let h := Fan.test_mono kXY
  have m : (B.fil M Y.test).mer S ≤ ((B.fil M X.test).mer S).comap (B.plain M h).glob := by
    intro z hz
    refine Curve.Fil.mem_mer _ |>.mpr fun v hv => ?_
    rw [← (B.plain M h).comm]
    exact o.plain_tail M h v 0 (.inr rfl) ((Curve.Fil.mem_mer _).mp hz v hv)
  unfold Album.send Curve.Fil.proj
  rw [o.switch_same ha _ (x.root.trans y.root.symm),dite_eq_left m]
  exact (g.plain_sync M h).onPrefix (y.on g M) (x.on g M) (g.over x y M kXY d)
    (fun v => g.moves x y M kXY v _) hd hd m p

lemma side_send (d v) (ht : 0 ≤ t)
    (f : (F M).To (insert (ear K i v t) k') (-drip K i d)
         (insert (ear K i v t) k) (-drip K i d)) (z w)
    (e : (B.switch a (Fan.test_mono kXY)).loc v z.val = w.val) :
    f.map.cycles 0 (y.side M d v t z) = x.side M d v t w := by
  rw [o.switch_same ha _ (x.root.trans y.root.symm)] at e
  refine (g.plain_sync M _).band (y.on g M) (x.on g M) (g.over x y M kXY d)
    (g.moves x y M kXY v _) (g.side_tag y M _ _ ht) (g.side_tag x M _ _ ht)
    f.map ?_ z w e
  intro u
  unfold Fabric.cut Fabric.res
  rw [Fabric.To.map_trans, Fabric.To.map_trans]

lemma feed_send (d z) (v : ↥S) :
    (B.switch a (Fan.test_mono kXY)).loc v (y.feed g S M d z v) =
    x.feed g S M d ((g.toAt x y M kXY _).map.cycles 0 z) v := by
  rw [o.switch_same ha _ (x.root.trans y.root.symm)]
  change (B.plain M (Fan.test_mono kXY)).loc v
    ((B.curve M Y.test).ev v ((y.on g M).cycleRead d z)) = _
  rw [(B.plain M _).comm, (g.plain_sync M _).cycle
    (y.on g M) (x.on g M) (g.over x y M kXY d)]
  rfl

end Credible
end Affix

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
