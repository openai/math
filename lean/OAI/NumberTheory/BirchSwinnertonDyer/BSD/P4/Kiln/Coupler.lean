module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Copier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone

/-!
# Whiskering across ports

Brushes and their whiskerings are compatible with land
isomorphisms on safe panels coupled by single marker zones.
This applies both on the empty panel and on single beacons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short BSD.Bound Urn

set_option maxHeartbeats 30000

variable {R : Realization} [R.World]
variable {α I J K : Type}
  [Finite I] [LinearOrder I]
  [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {a c : Budget α}
  {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K}
  {w w' : α → Wrd I} {v v' : α → Wrd J}
  {V : Set I} {W : Set K}
  {P : Panel a I} {Q : Panel a J}

variable {p : Nat.Primes} {ps : List (Cut (STw p I))}

/-- Zone fitting a marker. -/
structure Spool (V : Set I) (ps : List (Cut (STw p I))) (z : WZone I) : Prop where
  wf : z.WFAt p
  cuts : z.scuts p = ps
  fits {k} : BrushKey V k → z.Fits k

variable {s : Sonde R a A} {z : WZone I}

lemma Spool.restr (h : Spool V ps z) (S : Sense R p I) :
    S.Restr (z.scuts p) ps := by rw [h.cuts]; exact fun _ => .refl _ _

omit [Finite I] [LinearOrder I] in
lemma Spool.brush (h : Spool V ps z) {x y} (f : Brush V x y) :
    ∀ k ∈ f.op.keys, z.Fits k :=
  fun _ hk => h.fits (f.keys _ hk)

omit [Finite I] [LinearOrder I] in
lemma Spool.nil : Spool (I := I) (p := p) ∅ [] .glob where
  wf := trivial
  cuts := rfl
  fits := by
    rintro _ (rfl|⟨_,h,_⟩)
    · simp
    · exact h.elim

omit [Finite I] [LinearOrder I] [R.World] in
lemma Spool.beacon (x : I) (d : Cut (Ctrl a.u ℝ)) :
    Spool {x} ((Panel.beacon x d).on s)
      (WKey.pin x (.infinite ratInf) ⟨d.val s.i,d.property s.i⟩).zone where
  wf := by rw [WKey.wfAt_zone]; simp
  cuts := by
    rw [Panel.beacon, iarch_eq]
    exact congrArg (fun g => [g]) (plate_cut_archMark s x d).symm
  fits := by
    rintro _ (rfl|⟨i,h,d',rfl⟩)
    · simp
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨⟨_,d.property s.i⟩,le_rfl⟩

/-- Coupled safe panels with matching zones. -/
structure Coupler (R : Realization) [R.World] (A : α → AxBlock ℝ I) (C : α → AxBlock ℝ K)
    (P : Panel a I) (V : Set I) (U : Panel c K) (W : Set K) (e : I ↪ K) : Prop where
  safe : P.Safe
  endSafe : U.Safe
  maps : Set.MapsTo e V W
  active : OpenOn R A P V
  endActive : OpenOn R C U W
  zone (t : Sonde R c C) :
    ∃ z, Spool V (P.on (t.over a A id)) z ∧ Spool W (U.on t) (z.reaxis e)

variable {e : I ↪ K}

lemma Coupler.nil :
    Coupler R A C (.nil (b := a)) ∅ (.nil (b := c)) ∅ e :=
  ⟨Panel.safe_nil, Panel.safe_nil, Set.mapsTo_empty _ _, openOn_empty _ _ _,
   openOn_empty _ _ _, fun _ => ⟨_, Spool.nil, Spool.nil⟩⟩

lemma Coupler.beacon (le : a.LinLe c) (x : I) (d : Cut (Ctrl a.u ℝ)) :
    Coupler R A C (.beacon x d) {x}
      (.beacon (e x) (d.onIndex id le.lin)) {e x} e :=
  ⟨Panel.safe_beacon _ _, Panel.safe_beacon _ _, by simp,
    (Panel.armed_beacon _ _).openOn _ _, (Panel.armed_beacon _ _).openOn _ _,
    fun _ => ⟨_, Spool.beacon .., Spool.beacon ..⟩⟩

namespace Spool

variable (S : Sense R p I)
variable {ms : List (Cut (STw p J))} {qs : List (Cut (STw p K))}
  {x x' : Wrd I} {y y' : Wrd J}

abbrev Reg (ps : List (Cut (STw p I))) := ∀ x, QSlot.Regular (S.X x) ps

lemma Reg.pm {S : Sense R p I} (h : Reg S ps) (x) :
    IsPMat S.rays (S.slot x ps) :=
  (S.isPMat x).qslot (h x)

variable {D : AxBlock (P3.Refinement.Axis 0) J} {E : AxBlock (P3.Refinement.Axis 0) K}
variable (rp : Reg S ps) (rm : Reg (S.withB D) ms) (rq : Reg (S.withB E) qs)
include rp rq

lemma growRel (h : S.B.Sub e E)
    (s : Spool V ps z) (t : Spool W qs (z.reaxis e))
    (m : Set.MapsTo e V W) (b : Brush V x x') (d d') :
    ((S.grow e h x).qslot d).NatRel ((S.grow e h x').qslot d')
      (signal S b ps) (signal (S.withB E) (b.reaxis e m) qs) := by
  refine Txn.natRel_pt ?_ (rq.pm _).toIsWeak
    (rp.pm _).spannedHigh (rp.pm _).spannedHigh ?_
  · exact LegTwist.inflateTMap_rays _ _ _
  intro v
  symm
  refine Pt.eq_of_le ?_ rfl
  erw [signal, signal, Sat.ap_nat, Sat.ap_nat]
  exact S.pt_eval_grow_le e h (rp x) d d' s.wf (s.restr _) (t.restr _)
    (b.avail.ready _) ((b.reaxis e m).avail.ready _) (s.brush _) (t.brush _)
    (fun _ _ => WOp.testMat_reaxis ..) (silent_fee ..) (silent_fee ..) (map_zero _).le v

variable {f : J ↪ K} (h : S.B.Sub e E) (k : D.Sub f E) (hd : Disjoint S.B.s D.s)
include rm

lemma leftRel (s : Spool V ps z) (t : Spool W qs (z.reaxis e))
    (m : Set.MapsTo e V W) (b : Brush V x x') (d d') :
    ((S.stack e f h k hd x y).qslot d).NatRel ((S.stack e f h k hd x' y).qslot d')
      (signal S b ps) (𝟙 ((S.withB D).slot y ms))
      (signal (S.withB E) ((b.reaxis e m).right (y.reaxis f)) qs) := by
  refine Stack.natRel_pt ?_ ?_ (rq.pm _).toIsWeak
    (rp.pm _).spannedHigh (rm.pm _).spannedHigh
    (rp.pm _).spannedHigh (rm.pm _).spannedHigh ?_
  · exact LegTwist.joinMap_left_rays _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _
  intro v u
  rw [Pt.ap_id]
  symm
  refine Pt.eq_of_le ?_ rfl
  erw [signal, signal, Sat.ap_nat, Sat.ap_nat]
  exact S.pt_eval_stack_left_le e f h k hd (rp x) (rm y) d d' s.wf (s.restr _) (t.restr _)
    (b.avail.ready _) (((b.reaxis e m).right (y.reaxis f)).avail.ready _) (s.brush _) (t.brush _)
    (by simp) (silent_fee ..) (silent_fee ..) (map_zero _).le v u

lemma rightRel {V : Set J} {z : WZone J} (s : Spool V ms z) (t : Spool W qs (z.reaxis f))
    (m : Set.MapsTo f V W) (b : Brush V y y') (d d') :
    ((S.stack e f h k hd x y).qslot d).NatRel ((S.stack e f h k hd x y').qslot d')
      (𝟙 (S.slot x ps)) (signal (S.withB D) b ms)
      (signal (S.withB E) ((b.reaxis f m).left (x.reaxis e)) qs) := by
  refine Stack.natRel_pt ?_ ?_ (rq.pm _).toIsWeak
    (rp.pm _).spannedHigh (rm.pm _).spannedHigh
    (rp.pm _).spannedHigh (rm.pm _).spannedHigh ?_
  · exact LegTwist.joinMap_left_rays _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _
  intro v u
  rw [Pt.ap_id]
  symm
  refine Pt.eq_of_le ?_ rfl
  erw [signal, signal, Sat.ap_nat, Sat.ap_nat]
  exact S.pt_eval_stack_right_le e f h k hd (rm y) (rp x) d d' s.wf (s.restr _) (t.restr _)
    (b.avail.ready _) (((b.reaxis f m).left (x.reaxis e)).avail.ready _) (s.brush _) (t.brush _)
    (by simp) (silent_fee ..) (silent_fee ..) (map_zero _).le u v

end Spool

namespace Coupler
section grow
variable {U : Panel c K} (le : a.LinLe c) (h : ∀ i, (A i).Sub e (C i))

lemma grow (M : Coupler R A C P V U W e) (b : BrushAll V w w')
    {x y} (hy : growTw R id le e x = y) (d d') :
    (Seen.grow id _).map (M.active.arrow b x) ≫
      (((growPort R id le e h w').panel P U d').land x y hy).hom =
    (((growPort R id le e h w).panel P U d).land x y hy).hom ≫
      M.endActive.arrow (fun i => (b i).reaxis e M.maps) y := by
  subst y
  funext t
  let s := t.over a A id
  obtain ⟨_,r,r'⟩ := M.zone t
  have h := Spool.growRel s.sense
    (M.safe.regular _ _ s) (M.endSafe.regular _ _ t) ((h t.i).map phy)
    r r' M.maps (b s.i) (d t) (d' t)
  exact without_expected_type h.land (t.tw_grow A id le e x).symm

end grow

end Coupler

/-! ## Reducing seen stack squares to relations of sensor operations -/

section
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
variable {X X' : Sh I T C} {Y Y' : Sh J U D} {Z Z' : Sh K V E}
  {μ : BiAdd C D E} {τ σ : TMap₂ T U V}

/-- Heterogeneous version of `NatRel`, to compare across ports. -/
def Compat (S : Stack μ τ X Y Z) (S' : Stack μ σ X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') : Prop :=
  ∀ x y z (e : τ x y = z) (e' : σ x y = z),
    μ.map ((Γmap f).app x) ((Γmap g).app y) ≫ (S'.land x y z e').hom =
      (S.land x y z e).hom ≫ (Γmap h).app z

lemma compat {S : Stack μ τ X Y Z} {S' : Stack μ τ X' Y' Z'}
    {f g h} (r : S.NatRel S' f g h) :
    Compat S S' f g h :=
  fun _ _ _ e _ => r.land e

end

section
open Scan

variable {X X' : ∀ s : Sonde R a A, s.Room}
  {Y Y' : ∀ t : Sonde R a B, t.Room}
  {Z Z' : ∀ t : Sonde R a C, t.Room}

def Read {x} (f : ∀ s, X s ⟶ X' s)
    (g : shelf (.ord a I) X x ⟶ shelf (.ord a I) X' x) : Prop :=
  natApp (.ord a I) f x = g

omit [LinearOrder I] in
lemma Read.id (X : ∀ s : Sonde R a A, s.Room) (x) :
    Read (x := x) (fun s => 𝟙 (X s)) (𝟙 _) := by
  funext s
  change (Γmap (𝟙 (X s))).app _ = _
  rw [Γmap_id]
  rfl

lemma Read.signal (o : OpenOn R A P V) (b : BrushAll V w w') (x) :
    Read (fun s => Kiln.signal s.sense (b s.i) (P.on s)) (o.arrow b x) := rfl

variable {k : ∀ i, Forked (A i).s (B i).s (C i).s}
  {τ : TMap₂ (OTb a I) (OTb a J) (OTb a K)}
  (P : StackPort (.ord a I) (.ord a J) (.ord a K) k τ X Y Z)
  (P' : StackPort (.ord a I) (.ord a J) (.ord a K) k τ X' Y' Z')

lemma land_square {f : ∀ s, X s ⟶ X' s} {g : ∀ s, Y s ⟶ Y' s} {i : ∀ s, Z s ⟶ Z' s}
    {x y z} (e : τ x y = z) {u v w}
    (hu : Read (x := x) f u) (hv : Read (x := y) g v) (hw : Read (x := z) i w)
    (h : ∀ t, Compat (P.test t) (P'.test t)
      (f (t.withBlock A)) (g (t.withBlock B)) (i t)) :
    (Seen.tensor k).map u v ≫ (P'.land x y z e).hom =
      (P.land x y z e).hom ≫ w := by
  unfold Read at *
  subst u v w z
  exact funext fun t => h t _ _ _ (P.degree t x y) (P'.degree t x y)

end

namespace Coupler
variable {U : Panel a K} {f : J ↪ K}
  (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
  (hd : ∀ i, Disjoint (A i).s (B i).s)

lemma left (M : Coupler R A C P V U W e) (hq : Q.Safe) (b : BrushAll V w w')
    {x y z} (hz : joinTw R a e f x y = z) (d d') :
    (Seen.tensor _).map (M.active.arrow b x) (𝟙 (seat R B v y Q)) ≫
      (((stackPort R a e f h k hd w' v).panel P Q U d').land x y z hz).hom =
    (((stackPort R a e f h k hd w v).panel P Q U d).land x y z hz).hom ≫
      M.endActive.arrow (fun i => ((b i).reaxis e M.maps).right ((v i).reaxis f)) z :=
  land_square ((stackPort R a e f h k hd w v).panel P Q U d)
    ((stackPort R a e f h k hd w' v).panel P Q U d') hz
    (.signal M.active b x) (.id _ y)
    (.signal M.endActive (fun i => ((b i).reaxis e M.maps).right ((v i).reaxis f)) z) (fun t =>
    let ⟨_,r,r'⟩ := M.zone t
    without_expected_type compat (Spool.leftRel (y := v t.i) (t.withBlock A).sense
      (M.safe.regular _ _ (t.withBlock A)) (hq.regular _ _ (t.withBlock B))
      (M.endSafe.regular _ _ t)
      ((h t.i).map phy) ((k t.i).map phy) (AxBlock.disjoint_map phy (hd t.i))
      r r' M.maps (b t.i) (d t) (d' t)))

lemma right {V : Set J} (M : Coupler R B C Q V U W f) (hp : P.Safe) (b : BrushAll V v v')
    {x y z} (hz : joinTw R a e f x y = z) (d d') :
    (Seen.tensor _).map (𝟙 (seat R A w x P)) (M.active.arrow b y) ≫
      (((stackPort R a e f h k hd w v').panel P Q U d').land x y z hz).hom =
    (((stackPort R a e f h k hd w v).panel P Q U d).land x y z hz).hom ≫
      M.endActive.arrow (fun i => ((b i).reaxis f M.maps).left ((w i).reaxis e)) z :=
  land_square ((stackPort R a e f h k hd w v).panel P Q U d)
    ((stackPort R a e f h k hd w v').panel P Q U d') hz
    (.id _ x) (.signal M.active b y)
    (.signal M.endActive (fun i => ((b i).reaxis f M.maps).left ((w i).reaxis e)) z) (fun t =>
    let ⟨_,r,r'⟩ := M.zone t
    without_expected_type compat (Spool.rightRel (x := w t.i) (t.withBlock A).sense
      (hp.regular _ _ (t.withBlock A)) (M.safe.regular _ _ (t.withBlock B))
      (M.endSafe.regular _ _ t)
      ((h t.i).map phy) ((k t.i).map phy) (AxBlock.disjoint_map phy (hd t.i))
      r r' M.maps (b t.i) (d t) (d' t)))

end Coupler

/-!
## Resolving land isomorphisms

To lift an isomorphism, resolve the source identity by a sum
of composites through another object. If each factor lifts
on both sides and the intermediate comparison lifts, then
so does the original.
-/

section

variable {P C : Type*} [Category* P] [Category* C] {F : P ⥤ C}
  {a b c d : C} {u : Rig F a} {v : Rig F b} {w : Rig F c} {z : Rig F d}
  {e : a ≅ b} {e' : c ≅ d}

def Paired (u : Rig F a) (v : Rig F b) (e : a ≅ b)
    (w : Rig F c) (z : Rig F d) (e' : c ≅ d)
    (f : a ⟶ c) : Prop :=
  u.Lift w f ∧ v.Lift z (e.inv ≫ f ≫ e'.hom)

lemma paired {f : a ⟶ c} {g : b ⟶ d} (hf : u.Lift w f) (hg : v.Lift z g)
    (sq : f ≫ e'.hom = e.hom ≫ g) :
    Paired u v e w z e' f :=
  ⟨hf, by rwa [sq, Iso.inv_hom_id_assoc]⟩

variable [Preadditive P] [Preadditive C] [F.Additive]
variable {ι : Type*} [Fintype ι]

lemma lift_sum {f : ι → (a ⟶ b)} (h : ∀ i, u.Lift v (f i)) :
    u.Lift v (∑ i, f i) :=
  Finset.sum_induction f _ (fun _ _ => Rig.Lift.add) (u.lift_zero v) (fun i _ => h i)

lemma resolved (he : w.LIso z e') {f : ι → (a ⟶ c)} {g : ι → (c ⟶ a)}
    (eq : ∑ i, f i ≫ g i = 𝟙 _)
    (hf : ∀ i, Paired u v e w z e' (f i))
    (hg : ∀ i, Paired w z e' u v e (g i)) :
    u.LIso v e where
  hom := by
    rw [← Category.id_comp e.hom, ← eq, Preadditive.sum_comp]
    refine lift_sum (fun i => ((hf i).1.comp (he.hom.comp (hg i).2)).congr ?_)
    simp
  inv := by
    rw [← Category.comp_id e.inv, ← eq, Preadditive.comp_sum]
    refine lift_sum (fun i => ((hf i).2.comp (he.inv.comp (hg i).1)).congr ?_)
    simp

end

lemma through_resolution
    (o : OpenOn R A P V) (x)
    {ι : Type*} [Fintype ι] {f : ι → BrushAll V w w'} {g : ι → BrushAll V w' w}
    (eq : ∀ i p t, ∑ j, (g j i).op.mat p t * (f j i).op.mat p t = 1)
    {D : Type*} [Category* D] [Preadditive D]
    (F : Seen R a A ⥤ D) [F.Additive] :
    ∑ j, F.map (o.arrow (f j) x) ≫ F.map (o.arrow (g j) x) = 𝟙 _ := by
  simp only [← F.map_comp, ← F.map_sum]
  rw [← F.map_id]
  apply congrArg
  refine (Evidence.sum _ (fun j _ => (o.evidence (f j) x).comp
    (o.evidence (g j) x))).eq_id o.accurate ?_
  intro s t _
  simp only [Finset.sum_apply]
  exact eq ..

/-- A whiskering operation on brushes (over axes embedding `e`). -/
structure Yoke (α : Type) (e : I ↪ K) where
  obj : (α → Wrd I) → (α → Wrd K)
  map {w w' : _} {V : _} {W : _} (m : Set.MapsTo e V W) :
    BrushAll V w w' → BrushAll W (obj w) (obj w')

namespace Yoke

def grow (α) (e : I ↪ K) : Yoke α e where
  obj w i := (w i).reaxis e
  map m b i := (b i).reaxis e m

def left (e : I ↪ K) (f : J ↪ K) (v : α → Wrd J) : Yoke α e where
  obj w i := (w i).reaxis e * (v i).reaxis f
  map m b i := ((b i).reaxis e m).right ((v i).reaxis f)

def right (e : I ↪ K) (f : J ↪ K) (w : α → Wrd I) : Yoke α f where
  obj v i := (w i).reaxis e * (v i).reaxis f
  map m b i := ((b i).reaxis f m).left ((w i).reaxis e)

section
variable {U : Panel c K} (Y : Yoke α e) (M : Coupler R A C P V U W e)
    (u : Urn R a A w) (z : Urn R c C (Y.obj w))
    (u' : Urn R a A w') (z' : Urn R c C (Y.obj w'))

def Link (f : BrushAll V w w') : Prop :=
  u.Paints u' M.safe f ∧ z.Paints z' M.endSafe (Y.map M.maps f)

/-- A brush resolution (of the identity on `w`) whose factors
lift on both sides of the port. -/
def Twin : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → BrushAll V w w') (g : ι → BrushAll V w' w),
    (∀ i p t, ∑ j, (g j i).op.mat p t * (f j i).op.mat p t = 1) ∧
    (∀ j, Y.Link M u z u' z' (f j)) ∧ (∀ j, Y.Link M u' z' u z (g j))

variable {Y M u z u' z'}

lemma Twin.lIso (T : Y.Twin M u z u' z') (x y)
    (F : Seen R a A ⥤ Seen R c C) [F.Additive]
    {X : Rig (saw R c C) (F.obj (seat R A w x P))}
    {X' : Rig (saw R c C) (F.obj (seat R A w' x P))}
    {i j} (h : X'.LIso (z'.rig M.endSafe y) j)
    (hf : ∀ f, Y.Link M u z u' z' f →
      Paired X (z.rig M.endSafe y) i X' (z'.rig M.endSafe y) j (F.map (M.active.arrow f x)))
    (hg : ∀ g, Y.Link M u' z' u z g →
      Paired X' (z'.rig M.endSafe y) j X (z.rig M.endSafe y) i (F.map (M.active.arrow g x))) :
    X.LIso (z.rig M.endSafe y) i :=
  let ⟨_,_,_,_,eq,a,b⟩ := T
  resolved h (through_resolution M.active x eq F)
    (fun l => hf _ (a l)) (fun l => hg _ (b l))

end

section grow

variable {U : Panel c K} {M : Coupler R A C P V U W e}
    {le : a.LinLe c} {h : ∀ i, (A i).Sub e (C i)}
    {u : Urn R a A w} {z : Urn R c C (fun i => (w i).reaxis e)}
    {u' : Urn R a A w'} {z' : Urn R c C (fun i => (w' i).reaxis e)}

lemma Twin.grows (T : (grow α e).Twin M u z u' z')
    (ha : (growTw R id le e).Arranges P.cuts U.cuts)
    (g : u'.GrowsAt id le e h z' M.safe M.endSafe) :
    u.GrowsAt id le e h z M.safe M.endSafe := by
  intro d x y hy
  have d' := (growPort R id le e h w').descends_panel P U
    (u'.reg M.safe) (z'.reg M.endSafe) ha
  refine T.lIso x y (Seen.grow id _) (g d' x y hy) ?_ ?_
  · intro b hb
    exact paired ((hb.1.run x).push _) (hb.2.run y) (M.grow le h b hy d d')
  · intro b hb
    exact paired ((hb.1.run x).push _) (hb.2.run y) (M.grow le h b hy d' d)

end grow

variable {U : Panel a K} {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R a A w} {t : Urn R a B v}
    {z : Urn R a C (fun i => (w i).reaxis e * (v i).reaxis f)}

lemma Twin.blendsLeft {M : Coupler R A C P V U W e}
    {u' : Urn R a A w'} {z' : Urn R a C (fun i => (w' i).reaxis e * (v i).reaxis f)}
    (T : (left e f v).Twin M u z u' z') (hq : Q.Safe)
    (ha : (joinTw R a e f).Arranges P.cuts Q.cuts U.cuts)
    (g : u'.BlendsAt t e f h k hd z' M.safe hq M.endSafe) :
    u.BlendsAt t e f h k hd z M.safe hq M.endSafe := by
  intro d x y j hj
  have d' := (stackPort R a e f h k hd w' v).descends_panel P Q U
    (u'.reg M.safe) (t.reg hq) (z'.reg M.endSafe) ha
  refine T.lIso x j ((Seen.tensor _).right _) (g d' x y j hj) ?_ ?_
  · intro b hb
    exact paired ((hb.1.run x).tensor _ (Rig.lift_id _)) (hb.2.run j) (M.left h k hd hq b hj d d')
  · intro b hb
    exact paired ((hb.1.run x).tensor _ (Rig.lift_id _)) (hb.2.run j) (M.left h k hd hq b hj d' d)

lemma Twin.blendsRight {V : Set J} {M : Coupler R B C Q V U W f}
    {t' : Urn R a B v'} {z' : Urn R a C (fun i => (w i).reaxis e * (v' i).reaxis f)}
    (T : (right e f w).Twin M t z t' z') (hp : P.Safe)
    (ha : (joinTw R a e f).Arranges P.cuts Q.cuts U.cuts)
    (g : u.BlendsAt t' e f h k hd z' hp M.safe M.endSafe) :
    u.BlendsAt t e f h k hd z hp M.safe M.endSafe := by
  intro d x y j hj
  have d' := (stackPort R a e f h k hd w v').descends_panel P Q U
    (u.reg hp) (t'.reg M.safe) (z'.reg M.endSafe) ha
  refine T.lIso y j ((Seen.tensor _).left _) (g d' x y j hj) ?_ ?_
  · intro b hb
    exact paired ((Rig.lift_id _).tensor _ (hb.1.run y)) (hb.2.run j) (M.right h k hd hp b hj d d')
  · intro b hb
    exact paired ((Rig.lift_id _).tensor _ (hb.1.run y)) (hb.2.run j) (M.right h k hd hp b hj d' d)

end Yoke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln
