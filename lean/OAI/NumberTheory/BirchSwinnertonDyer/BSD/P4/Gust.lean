module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortWind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Estimate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Test.Socket.SocketDigit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Breeze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Whistle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Static step and wind estimates

The archive has two basic price rules.

* A record starting at log cutoff zero and ending at a higher
  log cutoff r, linear in v, with price EW, runs at the same delays
  if the target has division estimates (Breeze). This applies to
  simple Pond steps by the arithmetic estimates.
* Binary clock digits have zero delay, with extra charge proportional
  to the digit index n, via the fixed-cutoff pressure estimate. The
  proportionality can be chosen small. And, even as the tameness
  parameter sees log of n, the budget need not.

The arithmetic inputs are on the local Laurent operations.
In particular for digits, the displacement estimate passes
to *all* terms before taking the weight. Only then do we
introduce the small surcharge.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log Wide OpenPort P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth

local notation "Places" => Place ℚ
variable {R : Realization} {I : Type} {u v l r : I → ℝ}
    {p : I → Places}

namespace Shore

variable {X Y : I → Shore R} {q : I → ℝ} {f : ∀ i, X i ⟶ Y i}

lemma Tame.glow (t : Tame u X) (w : Width v X) (hv : Poly u v) (hq : Lin v q) :
    Glow u v (fun i => (X i).sea (q i)) :=
  let z := w id (.refl _) hq
  ⟨hv,t.frame (hv.trans hq.poly),z.1,z.2⟩

lemma ARuns.lit {U V : I → L R} {g : ∀ i, U i ⟶ V i}
    (h : ARuns u v l r g) (hv : Poly u v) :
    Runs u v l r (fun i => ((lit R.W).map (g i)).mat) :=
  let ⟨_,c,b,t⟩ := h.regular hv
  ⟨_,c,R.W.visibleA.pwt b t⟩

lemma EW.arch_zero (h : EW u v p 0 0 l r f) (hv : Poly u v) (hy : ∀ i, Good (Y i)) :
    Runs u v l r (fun i => (archLMap (p i) (f i)).mat) :=
  (h.la.lit hv).congr fun i =>
    congrArg MatSystem.Hom.mat (archL_eq _ (hy i) (h.reaches i).spec).symm

lemma EW.archive (h : EW u v p 0 q l r f) (hv : Poly u v)
    (hp : Moderate u (fun i => (p i).sizeR)) (hq : Lin v q) (e : 0 ≤ q)
    (hy : Breeze u Y) :
    Runs u v l r (fun i => (archLMap (p i) (f i)).mat) := by
  have inst i := (hy.point i).good.isoL _ (e i) (p i)
  have ri := hy.runs hv (.const _ 0) hq hp e _ (fun _ => IsIso.hom_inv_id _)
  exact ((h.la.lit hv).post ri h.span.left.neg.exp).congr fun i =>
    congrArg MatSystem.Hom.mat
      (((IsIso.eq_comp_inv _).mpr (archL_rule' _ (hy.point i).good (e i) (h.reaches i).spec)).symm)

end Shore

lemma Calm.Good.runsY {X Y : I → Calm R} {f : ∀ i, X i ⟶ Y i}
    {s : I → Finset Places} {a b c : I → Wide.Pole Places}
    (h : Good u f c)
    (hx : Glow u v (fun i => ((X i).toShore).sea 0))
    (hy : Glow u v (fun i => ((Y i).toShore).sea 0))
    (mc : PoleCtrl v c)
    (ms : SmallSet Place.sizeR u s) (ma : PoleCtrl v a) (mb : PoleCtrl v b)
    (hs : ∀ i, Shore.arch ∈ s i) :
    Runs u v 0 0 (fun i => (litYMap (s i) (a i) (b i) (hs i) ((f i).sea 0)).mat) := by
  let π : (Σ i, ↥(s i)) → I := Sigma.fst
  have e := (h.reindex π).ew (mc.comp π) (.const _ 0)
    ((ms.comp π).mem (fun x => x.2.property))
  exact hx.liftLit (l := fun _ => 0) (r := 0) hy ms ma mb hs (.const ..)
    (g := fun i => (f i).sea 0)
    ((e.rep (fun x => (f (π x)).rep 0)).lit (hx.poly.comp π))

open Slice
variable {B : Basin} {c : I → Cove B}
    {a b : ∀ i, (c i).Test}

namespace Slice.Test.Control

lemma bay (h : Control u v a) : Control u v (fun i => (c i).bay (a i)) :=
  h.incl (fun i => (c i).domain_le)

lemma glow (h : Control u v a) (s : Sounder u v) (Y : Primary) :
    Glow u v (fun i => (((c i).bare Y).obj (a i)).sea 0) :=
  Shore.Tame.glow (h.bay.buoy_tame s Y) (h.bay.buoy_width s Y) s.slow (.const ..)

end Slice.Test.Control

namespace OpenPort.Cove.Control

variable (hc : Cove.Control v c) (s : Sounder u v)
include hc s

private lemma stepL (Y : Primary) (hp : ExpLin v (fun i => (p i).sizeR))
    (e : ∀ i, (c i).Step (a i) (b i))
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hs : ∀ i, (e i).Simple) :
    Runs u v (fun i => (e i).lo) (fun i => (e i).upper)
      (fun i => (archLMap (p i) (((c i).bare Y).step (e i))).mat) := by
  have hq := Pond.Step.lin_hike e hb (.const v 0)
  have h := Context.beach_ew (C := B.toContext) (p := fun i => (c i).paddle)
    s Y e ha hb hs (hc.priced _) (.const v 0) hq hp (fun i => .inl ((e i).hike_switch 0))
  exact (h.archive s.slow (s.mod hp) hq (fun i => (e i).le_hike 0)
    (B.breeze_buoy _ hb.bay s.slow)).widen (s.poly h.span.left)
      (s.poly (Pond.Step.lin_upper e hb)) (fun _ => le_rfl) (fun _ => Pond.Step.hi_le_upper _)

lemma staticSailsL (Y : Primary) (hp : ExpLin v (fun i => (p i).sizeR)) :
    Pond.Sails (weightSys _) u v (fun i => (c i).pondL Y (p i)) where
  edge t _ _ e ha hb hs := by
    simp only [Cove.pondL_step]
    exact (hc.comp t).stepL (s.comp t) Y (hp.comp _) e ha hb hs

lemma staticSailsY {Y : Primary} (y : ∀ i, Entry (c i).S Y) :
    Pond.Sails (weightSys _) u v (fun i => (c i).pondY ⟨Y,y i⟩) where
  edge {J} t a b e ha hb hs := by
    let π : (Σ j, ↥(opens (c (t j)).S)) → J := Sigma.fst
    have k := s.comp t
    have p : BasicSet Place.sizeR _ _ := (hc.comp t).places
    simp only [Cove.pondY_step,archY_sum]
    exact (ha.glow k Y).lift (hb.glow k Y) (p.small k.slow)
      (.zero _) (.zero _) (fun _ => arch_mem_opens _) (Pond.Step.lin_range e hb).1.neg.exp
      (f := fun j v => archLMap v (((c (t j)).bare Y).step (e j)))
      ((hc.comp (t ∘ π)).stepL (k.comp π) Y p.joint (fun x => e x.1)
        (ha.comp π) (hb.comp π) (fun _ => hs _))

end OpenPort.Cove.Control

/-! ## Digit cuts -/

namespace OpenPort.Cove

private lemma digit (hc : Cove.Control v c)
    (s : Sounder u v) (ha : Test.Control u v a)
    (k : ∀ i, (a i).Socket) (leaf : ∀ i, (a i).Leaf (k i).j)
    (n : I → ℕ) (Y : Primary) (hp : Moderate u (fun i => (p i).sizeR)) :
    Runs (fun i => |u i| + ell (n i)) v 0 0
      (fun i => Real.exp (-(Clock.ε * n i)) •
        (archLMap (p i) (((c i).bare Y).cut (a i) ((k i).stripe (n i)))).mat) ∧
    Runs (fun i => |u i| + ell (n i)) v 0 0
      (fun i => Real.exp (-(Clock.ε * n i)) •
        (archYMap _ 0 0 (arch_mem_opens (c i).S)
          (((c i).bare Y).cut (a i) ((k i).stripe (n i)))).mat) := by
  let w i := |u i| + ell (n i)
  have hw : Poly w u := by unfold w; growth_bound
  have hn : Moderate w (fun i => n i) := by unfold Moderate w; growth_bound
  have r := ((ha.bay.rock_speed s).forPrim Y (.const _ 0)).mono hw
  have ms := (hc.places.small s.slow).mono hw
  have glow := (ha.glow s Y).mono hw

  obtain ⟨_,_,hh,e,b,t⟩ := r.stripe_urge (fun i => (k i).stripe_sector (n i))
    (fun i => (Ribbon.mem_leaves _).mpr (leaf i)) hn (.const ..)
    (fun i => by rw [add_comm]; exact (k i).ticks_cost (n i))
    (fun i _ ht => (k i).mem_ticks _ ((B.rock_times _).subset ht))

  have rep i := (B.rock_valid ((c i).bay (a i))).rep_prism Y ((k i).stripe (n i)) 0
  constructor
  · have kl := t.kbitL hh (hp.mono hw)
    exact (kl.windDigit Clock.ε_pos r.poly (.refl _) e b).congr
      (fun i => by erw [archL_eq _ ((c i).good Y (a i)) (rep i)])
  · have ky := (t.kbitEnds hh ms (.zero _) (.zero _) (fun _ => arch_mem_opens _) glow glow).2
    exact (ky.windDigit Clock.ε_pos r.poly (.refl _) e b).congr
      (fun i => by erw [archY_eq _ _ _ _ ((c i).good Y (a i)) (rep i)])

lemma Control.blowsL (hc : Cove.Control v c) (s : Sounder u v)
    (Y : Primary) (hp : ExpLin v (fun i => (p i).sizeR)) :
    Pond.Blows u v (fun i => (c i).pondL Y (p i)) :=
  Pond.Blows.of_leaf s.slow (fun i => (c i).pondL_laws ..)
    (fun t _ ha => ((hc.staticSailsL s Y hp).reindex t).format ha)
    (fun t _ k n ha l => (digit (hc.comp t) (s.comp t) ha k l n Y ((s.mod hp).comp t)).1)

lemma Control.blowsY (hc : Cove.Control v c) (s : Sounder u v)
    {Y : Primary} (y : ∀ i, Entry (c i).S Y) :
    Pond.Blows u v (fun i => (c i).pondY ⟨Y,y i⟩) :=
  Pond.Blows.of_leaf s.slow (fun i => (c i).pondY_laws ..)
    (fun t _ ha => ((hc.staticSailsY s y).reindex t).format ha)
    (fun t _ k n ha l => (digit (hc.comp t) (s.comp t) ha k l n Y
      (p := fun _ => Shore.arch) (.const ..)).2)

lemma staticKeepL (d : Cove B) (Y : Primary) (p : Places) : (d.pondL Y p).KeepsTime :=
  ((Control.const (0 : Unit → ℝ) d).blowsL ⟨.refl _, .const ..⟩ Y (p := fun _ => p)
    (.const ..)).keepsTime ()

lemma staticKeepY (d : Cove B) (Y : Entries d.S) : (d.pondY Y).KeepsTime :=
  ((Control.const (0 : Unit → ℝ) d).blowsY ⟨.refl _, .const ..⟩
    (fun _ => Y.property)).keepsTime ()

end OpenPort.Cove
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
