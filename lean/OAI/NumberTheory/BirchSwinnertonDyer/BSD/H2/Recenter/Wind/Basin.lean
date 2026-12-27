module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Region
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Transverse geometry

Recenter a raw geometry. The transverse region in the moving-basepoint
ultralimit is stable for every operation, using the spreading-path
argument for lattice and block hull operations. All thermal laws carry
over. We get longitudinal translations (`tau`) in the recentered raw
geometry. These and continuation (`ride`) commute with register actions,
products, blocks and shifts.

Also retain geometries in the zero-speed part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Wind
open CAT _root_.Filter Filter Topology CategoryTheory MonoidalCategory

variable {G : Rig} {X : Raw G} (W : Wind X) {A B T : G}

abbrev patch (A) : Set (W.wide.pt A) := (W.dir A).region 0

private lemma closed (A) : IsClosed (W.patch A) := (W.dir A).isClosed_region 0

def slot (a : ℝ) (x : X.pt A) : W.patch A := (W.dir A).enterBack 0 a x

lemma seat_slot (a : ℝ) (x : X.pt A) :
    Raw.Seat (W.slot a x).1 (fun t => W.flow x (t+a)) :=
  (W.dir A).rep_enterBack 0 a x

lemma dense_slot (A) : DenseRange (Function.uncurry (W.slot (A := A))) :=
  (W.dir A).dense_enterBack 0

variable [X.Geo]

lemma slot_early (x : X.pt A) {a b : ℝ} (h : b ≤ a) :
    W.slot b (W.flow x (a-b)) = W.slot a x := by
  unfold slot flow
  rw [Direction.enterBack_flow _ _ _ _ (sub_nonneg.2 h), add_sub_cancel]

omit [X.Geo] in
@[elab_as_elim] lemma slot_ind {P : W.patch A → Prop} (x : W.patch A) (c : IsClosed {x | P x})
    (h : ∀ a x, P (W.slot a x)) : P x :=
  (W.dense_slot A).induction_on x c (fun i => h i.1 i.2)

@[elab_as_elim] lemma slot_ind₂ {P : W.patch A → W.patch B → Prop}
    (x : W.patch A) (y : W.patch B)
    (c : IsClosed {p : W.patch A × W.patch B | P p.1 p.2})
    (h : ∀ a x y, P (W.slot a x) (W.slot a y)) : P x y := by
  refine ((W.dense_slot A).prodMap (W.dense_slot B)).induction_on
    (p := fun p => P p.1 p.2) (x,y) c ?_
  rintro ⟨⟨a,u⟩,b,v⟩
  change P (W.slot a u) (W.slot b v)
  rw [← W.slot_early u (min_le_left a b), ← W.slot_early v (min_le_right a b)]
  exact h ..

lemma slot_act (a) (e : A ≅ B) (x : X.pt A) :
    e ◃ (W.slot a x).1 = (W.slot a (e ◃ x)).1 :=
  ((W.seat_slot ..).act e).eq_of_ae (W.seat_slot ..)
    (.of_forall fun _ => W.act_flow ..)

lemma slot_shift (a c) (x : X.pt A) :
    shift c (W.slot a x).1 = (W.slot a (shift c x)).1 :=
  ((W.seat_slot ..).shift c).eq_of_ae (W.seat_slot ..)
    (.of_forall fun _ => (flow_shift ..).symm)

lemma slot_ten (a) (x : X.pt A) (y : X.pt B) :
    (W.slot a x).1 ⊗ₛ (W.slot a y).1 = (W.slot a (x ⊗ₛ y)).1 :=
  ((W.seat_slot ..).ten (W.seat_slot ..)).eq_of_ae (W.seat_slot ..)
    (.of_forall fun _ => W.ten_flow ..)

lemma slot_blk (a) (s : SumFrame A B T) (x : X.pt A) (y : X.pt B) :
    s⟬(W.slot a x).1,(W.slot a y).1⟭ = (W.slot a s⟬x,y⟭).1 :=
  ((W.seat_slot ..).blk (W.seat_slot ..) s).eq_of_ae (W.seat_slot ..)
    (.of_forall fun _ => W.blk_flow ..)

lemma sort_mem (x y : W.patch A) :
    x.1 ⊓ y.1 ∈ W.patch A ∧ x.1 ⊔ y.1 ∈ W.patch A := by
  refine W.slot_ind₂ x y (IsClosed.inter ?_ ?_) ?_
  · exact (W.closed A).preimage (by fun_prop)
  · exact (W.closed A).preimage (by fun_prop)
  · intro a x y
    exact (spread_sort _ (track (W.dir A) a x) (track _ a y)).region
      ((W.seat_slot a x).inf (W.seat_slot a y)).rep
      ((W.seat_slot a x).sup (W.seat_slot a y)).rep

lemma hull_mem (s : SumFrame A B T) (z : W.patch T) :
    rst s z.1 ∈ W.patch B ∧ prj s.swap z.1 ∈ W.patch B := by
  refine W.slot_ind z (IsClosed.inter ?_ ?_) ?_
  · exact (W.closed B).preimage ((W.wide.continuous_restr s).comp continuous_subtype_val)
  · exact (W.closed B).preimage ((W.wide.continuous_proj _).comp continuous_subtype_val)
  · intro a z
    exact (W.spread_grade s (track (W.dir T) a z)).region
      ((W.seat_slot a z).restr s).rep ((W.seat_slot a z).proj s.swap).rep

lemma move_mem (c) (x : W.patch A) : shift c x.1 ∈ W.patch A := by
  refine W.slot_ind x ?_ ?_
  · exact (W.closed A).preimage (by fun_prop)
  · intro a x; rw [W.slot_shift]; exact (W.slot ..).2

lemma act_mem (e : A ≅ B) (x : W.patch A) : e ◃ x.1 ∈ W.patch B := by
  refine W.slot_ind x ?_ ?_
  · exact (W.closed B).preimage ((W.wide.continuous_act e).comp continuous_subtype_val)
  · intro a x; rw [W.slot_act]; exact (W.slot ..).2

lemma ten_mem (x : W.patch A) (y : W.patch B) : x.1 ⊗ₛ y.1 ∈ W.patch (A ⊗ B) := by
  refine W.slot_ind₂ x y ?_ ?_
  · exact (W.closed _).preimage
      ((W.wide.continuous_ten A B).comp (f := fun p : W.patch A × W.patch B => (p.1.1,p.2.1)) (by fun_prop))
  · intro a x y; rw [W.slot_ten]; exact (W.slot ..).2

lemma blk_mem (s : SumFrame A B T) (x : W.patch A) (y : W.patch B) :
    s⟬x.1,y.1⟭ ∈ W.patch T := by
  refine W.slot_ind₂ x y ?_ ?_
  · exact (W.closed T).preimage
      ((W.wide.continuous_blk s).comp (f := fun p : W.patch A × W.patch B => (p.1.1,p.2.1)) (by fun_prop))
  · intro a x y; rw [W.slot_blk]; exact (W.slot ..).2


def basin : W.wide.Region where
  set := W.patch
  zero_mem A := (W.dir A).zero_mem_region _
  sup_mem h k := (W.sort_mem ⟨_,h⟩ ⟨_,k⟩).2
  inf_mem h k := (W.sort_mem ⟨_,h⟩ ⟨_,k⟩).1
  shift_mem a _ h := W.move_mem a ⟨_,h⟩
  act_mem e _ h := W.act_mem e ⟨_,h⟩
  ten_mem h k := W.ten_mem ⟨_,h⟩ ⟨_,k⟩
  blk_mem s _ _ h k := W.blk_mem s ⟨_,h⟩ ⟨_,k⟩
  proj_mem s _ h := (W.hull_mem s.swap ⟨_,h⟩).2
  restr_mem s _ h := (W.hull_mem s ⟨_,h⟩).1

/-- Raw transverse geometry. -/
def coast : Raw G := W.basin.raw

instance : W.coast.Geo where
  cat A := inferInstanceAs (CAT0 ((W.dir A).region 0))
  complete A := inferInstanceAs (CompleteSpace ((W.dir A).region 0))

instance [X.Conical] : W.coast.Conical where
  cone A := inferInstanceAs (IsCone ((W.dir A).region 0))

instance [X.Factor] : W.coast.Factor := inferInstanceAs W.basin.raw.Factor

lemma obeys {L : Law} (h : X.Obeys L) : W.coast.Obeys L :=
  W.basin.emb.obeys (Raw.obeys_ulAt (.of_forall fun _ => h))

def ride (a : ℝ) (x : X.pt A) : W.coast.pt A := W.slot a x

def tau (A) : Splitter (W.coast.pt A) := (W.dir A).long 0

def val (x : W.coast.pt A) : W.wide.pt A := x.1

lemma ext {x y : W.coast.pt A} (h : W.val x = W.val y) : x = y :=
  Subtype.ext h

lemma ride_val (a) (x : X.pt A) : W.val (W.ride a x) = (W.slot a x).1 := rfl

def Rep (x : W.coast.pt A) (f : ℝ → X.pt A) : Prop := Raw.Seat (W.val x) f

lemma rep_ride (a) (x : X.pt A) :
    W.Rep (W.ride a x) (fun t => W.flow x (t+a)) :=
  W.seat_slot ..

lemma rep_pi (x : X.pt A) : W.Rep (W.ride 0 x) (W.flow x) :=
  (W.dir A).rep_enter 0 x

lemma rep_zero (A) : W.Rep (0 : W.coast.pt A) (W.flow 0) :=
  Raw.seat_zeroAt (o := W.origin)

lemma exists_rep (x : W.coast.pt A) : ∃ f, W.Rep x f := ⟨_,Raw.seat _⟩

namespace Rep

variable {W} {x x' : W.coast.pt A} {y : W.coast.pt B}
  {f f' : ℝ → X.pt A} {g : ℝ → X.pt B} (h : W.Rep x f)
include h

lemma seat : Raw.Seat (W.val x) f := h

lemma unique (k : W.Rep x' f) : x = x' := W.ext (h.seat.unique k)

lemma congr (e : ∀ᶠ t in (transverseFilter : Filter ℝ), f t = f' t) : W.Rep x f' :=
  h.seat.congr e

lemma eq (k : W.Rep x' f') (e : ∀ t, f t = f' t) : x = x' :=
  (h.congr (.of_forall e)).unique k

lemma dist_lim (k : W.Rep x' f') :
    Tendsto (fun t => dist (f t) (f' t)) (transverseFilter : Filter ℝ) (𝓝 (dist x x')) :=
  h.seat.dist_lim k.seat

lemma le (k : W.Rep x' f') (e : ∀ t, f t ≤ f' t) : x ≤ x' :=
  h.seat.le k.seat (.of_forall e)

lemma act (e : A ≅ B) : W.Rep (e ◃ x) (fun t => e ◃ f t) :=
  h.seat.act e

lemma shift (a) : W.Rep (shift a x) (fun t => shift a (f t)) :=
  h.seat.shift a

lemma ten (k : W.Rep y g) : W.Rep (x ⊗ₛ y) (fun t => f t ⊗ₛ g t) :=
  h.seat.ten k.seat

lemma blk (k : W.Rep y g) (s : SumFrame A B T) :
    W.Rep s⟬x,y⟭ (fun t => s⟬f t,g t⟭) :=
  h.seat.blk k.seat s

lemma inf (k : W.Rep x' f') : W.Rep (x ⊓ x') (fun t => f t ⊓ f' t) :=
  h.seat.inf k.seat

lemma sup (k : W.Rep x' f') : W.Rep (x ⊔ x') (fun t => f t ⊔ f' t) :=
  h.seat.sup k.seat

lemma centered (hf : ∀ t, Centered (f t)) : Centered x :=
  tendsto_nhds_unique_of_eventuallyEq ((W.rep_zero A).seat.cross_lim h.seat
    (W.rep_zero A).seat h.seat) tendsto_const_nhds
    (.of_forall fun t => (W.centered A t).cross_between (hf t) ..)

end Rep

lemma dense_ride (A) : DenseRange (Function.uncurry (W.ride (A := A))) :=
  W.dense_slot A

@[elab_as_elim] lemma ind {P : W.coast.pt A → Prop} (x) (c : IsClosed {x | P x})
    (h : ∀ a x, P (W.ride a x)) : P x :=
  W.slot_ind (P := P) x c h

@[elab_as_elim] lemma ind₂ {P : W.coast.pt A → W.coast.pt B → Prop}
    (x y) (c : IsClosed {p : W.coast.pt A × W.coast.pt B | P p.1 p.2})
    (h : ∀ a x y, P (W.ride a x) (W.ride a y)) : P x y :=
  W.slot_ind₂ (P := P) x y c h

lemma dist_ride_le (a) (x y : X.pt A) : dist (W.ride a x) (W.ride a y) ≤ dist x y :=
  (W.dir A).short_enterBack 0 ..

lemma dist_pi (x y : X.pt A) : Tendsto (fun t => dist (W.flow x t) (W.flow y t)) atTop
    (𝓝 (dist (W.ride 0 x) (W.ride 0 y))) :=
  (W.dir A).dist_enter 0 ..

lemma continuous_ride (a) (A) : Continuous (W.ride a (A := A)) :=
  (W.dir A).continuous_enterBack 0 continuous_const continuous_id'

lemma ride_mono (a) : Monotone (W.ride a (A := A)) :=
  fun x y h => (W.rep_ride a x).le (W.rep_ride a y) (fun _ => W.mono _ h)

lemma ride_centered (a) {x : X.pt A} (hx : Centered x) : Centered (W.ride a x) :=
  (W.rep_ride a x).centered (fun _ => W.centered_flow hx _)

lemma pi_zero (A) : W.ride 0 (0 : X.pt A) = 0 := (W.dir A).enter_base 0

lemma ride_act (a) (e : A ≅ B) (x : X.pt A) :
    W.ride a (e ◃ x) = e ◃ W.ride a x :=
  W.ext (W.slot_act a e x).symm

lemma ride_shift (a t) (x : X.pt A) :
    W.ride a (shift t x) = shift t (W.ride a x) :=
  W.ext (W.slot_shift a t x).symm

lemma ride_ten (a) (x : X.pt A) (y : X.pt B) :
    W.ride a (x ⊗ₛ y) = W.ride a x ⊗ₛ W.ride a y :=
  W.ext (W.slot_ten a x y).symm

lemma ride_blk (a) (s : SumFrame A B T) (x : X.pt A) (y : X.pt B) :
    W.ride a s⟬x,y⟭ = s⟬W.ride a x,W.ride a y⟭ :=
  W.ext (W.slot_blk a s x y).symm

lemma tau_speed (A) : (W.tau A).speed = (W.dir A).speed :=
  (W.dir A).long_speed 0

lemma tau_ride (s a) (x : X.pt A) :
    (W.tau A).shift s (W.ride a x) = W.ride (s+a) x :=
  (W.dir A).long_shift_enterBack 0 s a x

lemma tau_pi (s) (x : X.pt A) :
    (W.tau A).shift s (W.ride 0 x) = W.ride s x :=
  (W.dir A).long_shift_enter 0 s x

lemma tau_zero (s) (A) : (W.tau A).shift s 0 = W.ride s 0 := by
  rw [← W.tau_pi, W.pi_zero]

lemma ride_early (x : X.pt A) {a b : ℝ} (h : b ≤ a) :
    W.ride b (W.flow x (a-b)) = W.ride a x :=
  W.slot_early x h

lemma pi_flow (x : X.pt A) {t} (ht : 0 ≤ t) :
    W.ride 0 (W.flow x t) = (W.tau A).shift t (W.ride 0 x) :=
  (W.dir A).enter_flow 0 x ht

section
variable {U V M N J K : Type*}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace J] [TopologicalSpace K] [T2Space K]

lemma closed_comm {f : U → J} {g : M → K} {α : U → M} {γ : J → K}
    (cf : Continuous f) (cg : Continuous g)
    (ca : Continuous α) (cc : Continuous γ) :
    IsClosed {x | g (α x) = γ (f x)} :=
  isClosed_eq (cg.comp ca) (cc.comp cf)

lemma closed_comm₂ {f : U → V → J} {g : M → N → K}
    {α : U → M} {β : V → N} {γ : J → K}
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (ca : Continuous α) (cb : Continuous β) (cc : Continuous γ) :
    IsClosed {p : U × V | g (α p.1) (β p.2) = γ (f p.1 p.2)} :=
  isClosed_eq (cg.comp (ca.prodMap cb)) (cc.comp cf)

end

lemma continuous_tau (s) (A) : Continuous ((W.tau A).shift s) := by fun_prop

lemma tau_act (s) (e : A ≅ B) (x : W.coast.pt A) :
    e ◃ (W.tau A).shift s x = (W.tau B).shift s (e ◃ x) := by
  refine W.ind x ?_ ?_
  · exact closed_comm (W.coast.continuous_act e) (W.coast.continuous_act e)
      (W.continuous_tau s A) (W.continuous_tau s B)
  · intro a u
    rw [tau_ride,← ride_act,← ride_act,tau_ride]

lemma tau_shift (s t) (x : W.coast.pt A) :
    shift t ((W.tau A).shift s x) = (W.tau A).shift s (shift t x) := by
  refine W.ind x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro a u
    rw [tau_ride,← ride_shift,← ride_shift,tau_ride]

lemma tau_ten (s) (x : W.coast.pt A) (y : W.coast.pt B) :
    (W.tau A).shift s x ⊗ₛ (W.tau B).shift s y =
      (W.tau (A ⊗ B)).shift s (x ⊗ₛ y) := by
  refine W.ind₂ x y ?_ ?_
  · exact closed_comm₂ (W.coast.continuous_ten A B) (W.coast.continuous_ten A B)
       (W.continuous_tau s _) (W.continuous_tau s _) (W.continuous_tau s _)
  · intro a u v
    rw [tau_ride,tau_ride,← ride_ten,← ride_ten,tau_ride]

lemma tau_blk (s) (l : SumFrame A B T) (x : W.coast.pt A) (y : W.coast.pt B) :
    l⟬(W.tau A).shift s x,(W.tau B).shift s y⟭ = (W.tau T).shift s l⟬x,y⟭ := by
  refine W.ind₂ x y ?_ ?_
  · exact closed_comm₂ (W.coast.continuous_blk l) (W.coast.continuous_blk l)
       (W.continuous_tau s _) (W.continuous_tau s _) (W.continuous_tau s _)
  · intro a u v
    rw [tau_ride,tau_ride,← ride_blk,← ride_blk,tau_ride]

instance [X.AllTight] : W.coast.AllTight where
  tight A := by
    constructor
    intro x y
    refine W.ind₂ x y ?_ ?_
    · exact isClosed_near
    · intro a u v
      exact (near u v).map _ (W.continuous_ride a A) (W.ride_mono a) (W.ride_shift a)

section
variable [X.Conical]

lemma norm_pi (x : X.pt A) : dist 0 (W.ride 0 x) = dist 0 x :=
  (W.dir A).norm_enter x

lemma coord_pi (x : X.pt A) :
    (W.tau A).coord 0 (W.ride 0 x) = pair x (W.dir A).point :=
  (W.dir A).coord_enter_pair x

lemma scale_ride {t} (ht : 0 ≤ t) (a) (x : X.pt A) :
    scale t (W.ride a x) = W.ride (t*a) (scale t x) :=
  (W.dir A).scale_enterBack ht a x

lemma scale_pi (t) (x : X.pt A) :
    scale t (W.ride 0 x) = W.ride 0 (scale t x) :=
  (W.dir A).scale_enter t x

end

lemma still_dist (h : (W.dir A).speed = 0) (x y : X.pt A) :
    dist (W.ride 0 x) (W.ride 0 y) = dist x y :=
  (W.dir A).dist_enter_eq_of_zero 0 h x y

lemma still_rep (h : (W.dir A).speed = 0) (x : X.pt A) :
    W.Rep (W.ride 0 x) (fun _ => x) :=
  (W.rep_pi x).congr (.of_forall fun _ => by simp [flow,(W.dir A).speed_eq_zero.1 h])

def retain {H : Rig} {Y : Raw H} {F : H ⥤ G} [F.Additive] [F.Braided] {c : ℝ}
    (f : Y.Embedding X F c) (h : ∀ A, (W.dir (F.obj A)).speed = 0) :
    Y.Embedding W.coast F c where
  pos := f.pos
  map x := W.ride 0 (f.map x)
  dist_map x y := by rw [still_dist W (h _), f.dist_map]
  map_zero _ := by rw [f.map_zero, pi_zero]
  map_sup x y := by
    rw [f.map_sup]
    exact (W.still_rep (h _) _).unique ((W.still_rep (h _) (f.map x)).sup (W.still_rep (h _) _))
  map_inf x y := by
    rw [f.map_inf]
    exact (W.still_rep (h _) _).unique ((W.still_rep (h _) (f.map x)).inf (W.still_rep (h _) _))
  map_shift _ _ := by rw [f.map_shift, ride_shift]
  map_act _ _ := by rw [f.map_act, ride_act]
  map_ten _ _ := by rw [f.map_ten, ride_act, ride_ten]
  map_blk _ _ _ := by rw [f.map_blk, ride_blk]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Wind
