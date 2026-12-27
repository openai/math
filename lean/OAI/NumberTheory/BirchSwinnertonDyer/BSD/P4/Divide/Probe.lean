module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Comatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Heel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Solving by probes

We want Sat arrows X to Y prescribed (up to paying the fee) after many probes out
of Y. A finite set of probes is joint mono on each section space (the set
may depend on the twist!). If Y sections are represented and the probe
sections merely embed into represented objects, this joint mono is split.
So for high sections there is a candidate obtained by such a splitting.
It works provided that after each of a family of functors, jointly faithful
on representatives, we can solve finitely many prescription equations
(arbitrarily many, or just the finite set plus one).
-/

variable {I J T U A B : Type*} [Finite I] [Finite J]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* A] [Category* B] [Abelian A] [Abelian B]
    {ι : Type} {X Y : Sh I T A} {d e : T} {p : Cut T}

namespace Probe
variable {Z : ι → Sh I T A} {S : Sh I T A}

/-- Jointly monic *finite subsets* on each twist. -/
def Net (m : ∀ i, Y ⟶ Z i) : Prop :=
  ∀ d, ∃ (S : Type) (_ : Fintype S) (i : S → ι),
    Sees (fun j => send (m (i j)) d)

variable {m : ∀ i, Y ⟶ Z i} {w : ∀ i, X ⟶ Z i}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma Net.sees (n : Net m) (d) : Sees (fun i => send (m i) d) := by
  obtain ⟨_,_,i,t⟩ := n d
  exact fun _ a b h => t a b (fun j => h (i j))

abbrev rhs (w : X ⟶ S) (l : d ≤ e) :=
  send w d ≫ (Γ S).map (homOfLE l)

def Solves (m : Y ⟶ S) (w : X ⟶ S) (l : d ≤ e) (a : (Γ X).obj d ⟶ (Γ Y).obj e) : Prop :=
  a ≫ send m e = rhs w l

def Soluble (m : ∀ i, Y ⟶ Z i) (w : ∀ i, X ⟶ Z i) (l : d ≤ e) : Prop :=
  ∃ a, ∀ i, Solves (m i) (w i) l a

section

variable [LinearOrder I] {R : Type} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] [IsDirectedOrder R] {r : RayData I R T}
    [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]
    [HasColimitsOfShape (Cut R) A] {X' : Sh I T A}

lemma Net.ext (n : Net m) (hx : r.IsSheaf X') (hy : r.IsSheaf Y)
    {f g : Sat X' Y d} (h : ∀ i, f.append (m i) = g.append (m i)) : f = g := by
  refine Sat.ext_Γ_high hx hy (.of_forall fun x =>
    n.sees (x+d) _ _ (fun i => ?_))
  rw [← send_append, ← send_append, h]

lemma Net.ext_nat (n : Net m) (hx : r.IsSheaf X') (hy : r.IsSheaf Y)
    {f g : X' ⟶ Y} (h : ∀ i, f ≫ (m i) = g ≫ (m i)) : f = g := by
  have : Sat.ofNat f = Sat.ofNat g :=
    n.ext hx hy (fun i => by rw [Sat.ofNat_append, Sat.ofNat_append, h])
  simpa only [Sat.nat_ofNat] using congrArg Sat.nat this

lemma Net.assemble (n : Net m) (hx : r.IsSheaf X) (hy : r.IsSheaf Y)
    (hz : ∀ i, r.IsSheaf (Z i))
    (h : ∀ᶠ d in r.high, Soluble m w (le_add_of_nonneg_right (a:=d) p.property)) :
    ∃ f : Sat X Y p.val, ∀ i, f.append (m i) = pay p (w i) := by
  choose a ha using fun d (s : Soluble m w (le_add_of_nonneg_right (a:=d) p.property)) => s
  obtain ⟨f,hf⟩ := hx.sat_lift_high hy h a (by
    intro x y hx hy xy
    apply n.sees
    intro i
    rw [Category.assoc,ha,Category.assoc,send_naturality, ← Category.assoc (a ..),ha,
      rhs,rhs,send_naturality_assoc,Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl)
  refine ⟨f,fun i => Sat.ext_Γ_high hx (hz i) (h.mono fun x t => ?_)⟩
  rw [send_append,send_pay,hf x t]
  exact ha x t i

end

/-- After applying F, for each probe eventually on a filter of solutions. -/
def Local (m : ∀ i, Y ⟶ Z i) (w : ∀ i, X ⟶ Z i) (l : d ≤ e) (F : A ⥤ B) : Prop :=
  ∃ L : Filter (F.obj ((Γ X).obj d) ⟶ F.obj ((Γ Y).obj e)), L.NeBot ∧
    ∀ i, ∀ᶠ a in L, a ≫ F.map (send (m i) e) = F.map (rhs (w i) l)

section
variable [LinearOrder I] [LinearOrder J] {F : A ⥤ B} {τ : TMap T U}
    {X' Y' : Sh J U B} {Z' : ι → Sh J U B}

/-- Obtain local solubility with the benefit of transactions.
Probes moving naturally to the target. -/
lemma local_of_txn {l : d ≤ e}
    (x : Txn F τ X X') (y : Txn F τ Y Y')
    (m' : ∀ i, Y' ⟶ Z' i) (w' : ∀ i, X' ⟶ Z' i)
    (z : ∀ i, Txn F τ (Z i) (Z' i))
    (post : ∀ i, y.NatRel (z i) (m i) (m' i))
    (want : ∀ i, x.NatRel (z i) (w i) (w' i))
    (h : ∃ L : Filter _, L.NeBot ∧
      ∀ i, ∀ᶠ a in L, Solves (m' i) (w' i) (τ.monotone l) a) : Local m w l F := by
  obtain ⟨L,_,h⟩ := h
  refine ⟨L.map (fun a => (x.app d).hom ≫ a ≫ (y.app e).inv),inferInstance,
    fun i => eventually_map.mpr ((h i).mono ?_)⟩
  intro a s
  rw [← cancel_mono ((z i).app e).hom]
  simp only [Category.assoc]
  rw [(post i).comm,Iso.inv_hom_id_assoc,s,rhs,rhs,F.map_comp_assoc,
    (z i).naturality,(want i).comm_assoc]

lemma local_pushed {l : d ≤ e}
    (x : Txn F τ X X') (y : Txn F τ Y Y')
    (m' : ∀ i, Y' ⟶ Z' i) (w' : ∀ i, X' ⟶ Z' i)
    (z : ∀ i, Txn F τ (Z i) (Z' i))
    (post : ∀ i, y.NatRel (z i) (m i) (m' i))
    (want : ∀ i, x.NatRel (z i) (w i) (w' i))
    {D : Type*} [Category* D] [Abelian D] (G : B ⥤ D)
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {t : U} (ht : τ d ≤ t) (et : τ e = t)
    (h : ∃ L : Filter _, L.NeBot ∧
      ∀ i, ∀ᶠ a in L, Solves ((Sh.push G).map (m' i)) ((Sh.push G).map (w' i)) ht a) :
    Local m w l (F ⋙ G) := by
  subst t
  exact local_of_txn (x.trans (.push G _)) (y.trans (.push G _)) _ _
    (fun i => (z i).trans (.push G _))
    (fun i => Txn.rel_ofNat.mp ((post i).ofNat.trans (Txn.natRel_push G _).ofNat))
    (fun i => Txn.rel_ofNat.mp ((want i).ofNat.trans (Txn.natRel_push G _).ofNat)) h

end

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
/-- A candidate solution using a finite family of probes and
a splitting. After any additive F with local solutions it works. -/
lemma Local.candidate {l : d ≤ e} {F : A ⥤ B} [F.Additive]
    (h : Local m w l F) {S : Type} [Fintype S] {i : S → ι}
    {r : ∀ j, (Γ (Z (i j))).obj e ⟶ (Γ Y).obj e}
    (split : ∑ j, send (m (i j)) e ≫ r j = 𝟙 _)
    (k : ι) :
    F.map ((∑ j, rhs (w (i j)) l ≫ r j) ≫ send (m k) e)
      = F.map (rhs (w k) l) := by
  obtain ⟨L,_,h⟩ := h
  obtain ⟨a,t,u⟩ := ((eventually_all.mpr (fun j => h (i j))).and (h k)).exists
  rw [F.map_comp,← u]
  congr 1
  rw [← Category.comp_id a,← F.map_id,← split,F.map_sum,F.map_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [F.map_comp,← t,F.map_comp,Category.assoc])

end Probe

variable {P : Type*} [Category* P] [Preadditive P]
    {κ : Type*} {D : κ → Type*} [∀ i, Category* (D i)]

/-- Jointly faithful on representatives. -/
def Checks (F : ∀ i, Obj P ⥤ D i) : Prop :=
  ∀ ⦃X Y⦄, (reps P).essImage X → (reps P).essImage Y →
    ∀ (f g : X ⟶ Y), (∀ i, (F i).map f = (F i).map g) → f = g

variable [HasFiniteBiproducts P]

lemma Sees.split {S : Type} [Fintype S] {X : Obj P} {Y : S → Obj P}
    {f : ∀ j, X ⟶ Y j} (h : Sees f)
    (x : (reps P).essImage X)
    (y : ∀ j, ∃ p, ∃ r : Y j ⟶ (reps P).obj p, Mono r) :
    ∃ r : ∀ j, Y j ⟶ X, ∑ j, f j ≫ r j = 𝟙 _ := by
  choose p a m using y
  have := (h.after a).mono
  obtain ⟨⟨⟨u,t⟩⟩⟩ := Obj.splitMono x (Obj.repr_biproduct (fun _ =>
    Functor.obj_mem_essImage ..)) (biproduct.lift (fun j => f j ≫ a j))
  refine ⟨fun j => a j ≫ biproduct.ι (fun i => (reps P).obj (p i)) j ≫ u, ?_⟩
  rw [← t,lift_sum,Preadditive.sum_comp]
  simp only [Category.assoc]

namespace Probe

variable [LinearOrder I] {R : Type} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] [IsDirectedOrder R] {r : RayData I R T}
    {Z : ι → Sh I T (Obj P)}
    {X Y : Sh I T (Obj P)} {m : ∀ i, Y ⟶ Z i} {w : ∀ i, X ⟶ Z i}
    {F : ∀ i, Obj P ⥤ D i} [∀ i, Abelian (D i)] [∀ i, (F i).Additive]

lemma Net.soluble (n : Net m)
    (x : (reps P).essImage ((Γ X).obj d))
    (y : (reps P).essImage ((Γ Y).obj e))
    (z : ∀ i, IsPMat r (Z i))
    (check : Checks F) {l : d ≤ e}
    (h : ∀ k, Local m w l (F k)) : Soluble m w l := by
  obtain ⟨S,_,i,t⟩ := n e
  obtain ⟨u,s⟩ := t.split y (fun j => (z (i j)).embed e)
  refine ⟨∑ j, rhs (w (i j)) l ≫ u j, fun j => ?_⟩
  obtain ⟨_,g,_⟩ := (z j).embed e
  rw [Solves, ← cancel_mono g]
  refine check x (Functor.obj_mem_essImage ..) _ _ (fun k => ?_)
  rw [(F k).map_comp,(h k).candidate s j, ← (F k).map_comp]

/-- Pay for a solution: it suffices to have local solubility
after additive functors jointly faithful on representatives. -/
lemma Net.paid (n : Net m)
    (x : IsPMat r X) (y : IsPMat r Y) (z : ∀ i, IsPMat r (Z i))
    (check : Checks F)
    (h : ∀ (d : T) (k : κ), Local m w (le_add_of_nonneg_right (a:=d) p.property) (F k)) :
    ∃ f : Sat X Y p.val, ∀ i, f.append (m i) = pay p (w i) := by
  refine n.assemble x.toIsSheaf y.toIsSheaf (fun i => (z i).toIsSheaf) ?_
  filter_upwards [x.repr_high, (r.high_shift p.val).eventually y.repr_high] with d xd yd
  exact n.soluble xd yd z check (h d)

end Probe
end BSD.P4.Divide

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut
open scoped NNReal

/-!
# The outgoing probes

Prescription problem at a pair of Tate cutoffs: use every piece
to *any higher* target cutoff. Postcompose by rise and drop to the piece,
to which we prescribe the exact signal.

Finite detection uses large target cutoff to buy mass for a comb.
Probes move under transactions. We record local solubility after
a step (then at hard precision) when the moved cutoffs
are affordable.
-/

namespace Voyage

variable {C : Context} {W V : WX C}
    (v : Voyage W) (a b : Tide W.b.u)

/-- Index for the exact prescription. -/
structure Request where
  top : Tide W.b.u
  le : b ≤ top
  z : Cut W.T
  F : v.Focus z
  good : F.Good a top

abbrev tap (z t) : v.target b ⟶ v.portY z t :=
  v.rise v.y b t v.rim ≫ v.visit z t

abbrev probes (r : v.Request a b) := v.tap b r.z r.top
abbrev wants (r : v.Request a b) := r.good.want

lemma pm_source : IsPMat W.rays (v.source a) :=
  (Clean.bare (v.okX a)).sky_pm

lemma pm_target : IsPMat W.rays (v.target b) :=
  (v.clean (v.okY b)).sky_pm

lemma pm_probes (r : v.Request a b) : IsPMat W.rays (v.portY r.z r.top) :=
  (r.F.clean (v.okY r.top)).sky_pm

variable {v a b}

lemma Out.net (o : v.Out) (a b) : Probe.Net (v.probes a b) := by
  intro d
  obtain ⟨t,l,k⟩ := ((eventually_ge_atTop b).and (v.plentiful d a)).exists
  have h : (Comb.close a t (size C)).Usable a t := Comb.usable_close ..
  refine ⟨Fin _,inferInstance,fun j => ⟨t,l,_,v.focus (h.piece j).short,h.piece j⟩,?_⟩
  have := v.mono_rise v.y l o.y_ne d
  simp only [probes,tap,← send_comp]
  exact (o.sees_sky h k).before _

variable (s : W.Step V) (l : V.b.Light)

variable (v a b)

abbrev archMove := Obj.change s.archPass.p

abbrev srcTxn : Txn (archMove s) s.tm (v.source a) ((v.shift s l).source (a.shift s)) :=
  (v.mate_bare s l v.x a).skyTxn

abbrev tgtTxn : Txn (archMove s) s.tm (v.target b) ((v.shift s l).target (b.shift s)) :=
  (v.mate s l v.y b).skyTxn

namespace Request
variable {v a b} (r : v.Request a b)

abbrev later :=
  (v.shift s l).tap (b.shift s) (s.tm.cut r.z) (r.top.shift s)

abbrev laterWant := (r.good.shift s l).want

abbrev txn : Txn (archMove s) s.tm (v.portY r.z r.top)
    ((v.shift s l).portY (s.tm.cut r.z) (r.top.shift s)) :=
  (r.F.mate s l v.y r.top).skyTxn

lemma rel_post :
    (v.tgtTxn b s l).NatRel (r.txn s l) (v.probes a b r) (r.later s l) :=
  let m := v.mate s l v.y r.top
  (v.rel_rise s l v.y b r.top (v.mate s l v.y b) m r.le).pasteComp
    (m.rel_drop_sky (r.F.mate s l v.y r.top) .more .more)

lemma rel_want :
    (v.srcTxn a s l).NatRel (r.txn s l) (v.wants a b r) (r.laterWant s l) :=
  ((v.mate_bare s l v.x a).rel_drop_sky (r.F.mate s l v.x a) .nil .nil).pasteComp
    (r.good.rel_signal s l)

end Request

variable {v a b}

lemma tap_solves {N d e} {l : d ≤ e} {f : v.RX a b N d e} {t z} {F : v.Focus z}
    {h : F.Good a t} (s : Follows l (liftTo f t) h) :
    Probe.Solves ((Sh.push (W.changeMist N)).map (v.tap b z t))
      ((Sh.push (W.changeMist N)).map h.want) l f := by
  change Probe.Solves (dusk N (v.tap b z t)) (dusk N h.want) l f
  rw [Probe.Solves,tap,← dusk_comp,← send_comp,← Category.assoc]
  exact s

lemma map_fee (d : W.T) (ε) :
    s.tm (d + (v.yfee ε).val) =
      s.tm d + ((v.shift s l).yfee ε).val := by
  rw [s.tm.add]
  exact congrArg _ (congrArg Subtype.val (s.tm_pinCut ..))

abbrev mistMove (N) := archMove s ⋙ V.changeMist N

lemma Out.local_step (o : v.Out)
    {ε} (pos : 0 < ε) (a b) (d : W.T) (N : Amount V.b.u)
    (budget : ∀ t : Tide W.b.u, (v.shift s l).Affordable (b.shift s)
      (s.tm d + ((v.shift s l).yfee ε).val) (t.shift s)) :
    Probe.Local (v.probes a b) (v.wants a b) (v.le_y d ε) (mistMove s N.val) := by
  refine Probe.local_pushed (v.srcTxn a s l) (v.tgtTxn b s l)
    (Request.later s l) (Request.laterWant s l) (Request.txn s l)
    (Request.rel_post s l) (Request.rel_want s l) (V.changeMist N.val)
    ((v.shift s l).le_y _ ε) (map_fee s l d ε) ?_
  exact ((o.shift s l).floats (a.shift s) N pos (budget b)).elim
    fun L u => ⟨L,u.1,fun r =>
      (u.2 (Tide.shift_le s r.le) (budget r.top) (r.good.shift s l)).mono
        (fun _ e => tap_solves e)⟩

end Voyage
end BSD.P4.Divide

end OAI.NumberTheory.BirchSwinnertonDyer
