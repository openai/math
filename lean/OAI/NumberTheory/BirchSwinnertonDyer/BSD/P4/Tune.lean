module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Radio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Calibrating on high twists is enough

Build the chart operation and slots by ray sheaf density.
The calibration equations also persist to these slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}



open Across _root_.Filter

private theorem drop_rep (p : Nat.Primes) {X : SliceR U} {Y : Raw C.R.A}
    {f g : (reps _).obj X ⟶ (reps _).obj ((C.R.gauge U 0).obj Y)}
    (h : ∀ n, (drop U ⟨p,n⟩).map f = (drop U ⟨p,n⟩).map g) : f = g := by
  obtain ⟨f,rfl⟩ := (reps _).map_surjective f
  obtain ⟨g,rfl⟩ := (reps _).map_surjective g
  congr 1
  refine (C.R.sep_gauge U (fun n => p.val^n)
    (fun k => pow_unbounded_of_one_lt k p.prop.one_lt) Y).map ?_
  intro n
  apply (reps _).map_injective
  exact h n

theorem drop_ext (p : Nat.Primes) {X Y : Obj (House C.R W.b W.B)}
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y)
    {f g : (Filter W U i).obj X ⟶ (Filter W U i).obj Y}
    (h : ∀ n, (drop U ⟨p,n⟩).map f = (drop U ⟨p,n⟩).map g) : f = g := by
  obtain ⟨x,⟨j⟩⟩ := hx
  obtain ⟨y,⟨k⟩⟩ := hy
  rw [← cancel_epi ((Filter W U i).map j.hom), ← cancel_mono ((Filter W U i).map k.inv)]
  apply drop_rep (X := (pick W i U).obj x) (Y := (VP.eval i).obj y) p
  intro n
  erw [Functor.map_comp, Functor.map_comp, h, Functor.map_comp _ (_ ≫ g), Functor.map_comp _ _ g]
abbrev rays (W : WX C) := W.dial.rays

variable {d e : W.T}

theorem Match.plus (h : Match t W i d e) {z : W.T} (nn : 0 ≤ z) (l : (z.eval i).leg = 0) :
    Match t W i (d+z) (e+z) := by
  constructor
  · exact show (d.eval i).leg + (z.eval i).leg = 0 by rw [h.src,l,zero_add]
  · exact show (e.eval i).leg + (z.eval i).leg = 0 by rw [h.tgt,l,zero_add]
  · refine TMatch.add_same t (fun j => realAxis (W.k i j)) h.match_twist
      (v := (z.eval i).twist) ?_
    have : 0 ≤ z.eval i := (W.dial.eval i).monotone' nn
    exact this.1

theorem stable : StableMatch (rays W) (Match t W i) :=
  fun _ _ h c w => h.plus (by simpa using (up (rays W) 0 c w)) (by
    unfold rays WX.dial
    rw [Dial.leg_rays, LegTwist.bump_rays]
    rfl)
variable {x y : Word W}


lemma pm (hx : W.Valid x) : IsPMat (rays W) (W.station.X x) :=
  (W.station.scan hx).pm

abbrev Full (x : Word W) (d : W.T) := (reps _).essImage ((Γ (W.station.X x)).obj d)

namespace Beam

variable (a : Beam t W i) (hx : W.Valid x) (hy : W.Valid y)

def Tuned (m : Paired t W i x y) (f : Operation t W i x y) : Prop :=
  ∀ d e h, a.Broadcast hx hy m h (f.Γ.app d e h)

/-- Calibrated operation exists. -/
def Heard (m : Paired t W i x y) : Prop :=
  ∃ f, a.Tuned hx hy m f

variable (m : Paired t W i x y)

theorem broadcast_unique (hd : Full x d) (he : Full y e)
    {h : Match t W i d e} {f g} (hf : a.Broadcast hx hy m h f) (hg : a.Broadcast hx hy m h g) :
    f = g :=
  drop_ext default hd he (fun _ => (hf _).detects (hg _))

open scoped SharedCat.Cut

/-- High twists suffice for existence. -/
theorem heard_high
    (sol : ∀ d e (h : Match t W i d e), Full x d → Full y e → ∃ f, a.Broadcast hx hy m h f) :
    a.Heard hx hy m := by
  let r d e := Match t W i d e ∧ Full x d ∧ Full y e
  choose u read using show ∀ d e (h : r d e), ∃ f, a.Broadcast hx hy m h.1 f from
    fun d e h => sol d e h.1 h.2.1 h.2.2
  have pat d e (h : Match t W i d e) c :
      ∀ᶠ w : Cut (Ctrl W.b.u ℝ) in atTop, r (d+(rays W).bump c w) (e+(rays W).bump c w) := by
    filter_upwards [(rays W).path_eventually (pm hx).repr_high d c,
      (rays W).path_eventually (pm hy).repr_high e c]      with w hw kw using ⟨stable h c w,hw,kw⟩
  let v : Across.One (Filter W U i) (Γ (W.station.X x)) (Γ (W.station.X y)) r :=
    { app := u
      naturality := by
        intro d d' e e' hd he h h'
        apply drop_ext default h.2.1 h'.2.2
        intro n
        let b := Power.mk default n
        refine Link.Reads.detects ?_
          ((read d e h b).comp ((radio W i U b).atSec_inc (wave i b hy) he))
        erw [← (a.air m b).Γ.naturality ((tw W i b).monotone hd) ((tw W i b).monotone he)
          (h.1.small b) (h'.1.small b)]
        exact ((radio W i U b).atSec_inc (wave i b hx) hd).comp (read d' e' h' b) }
  have op := openPath (pm hy).toIsWeak
  obtain ⟨f,high⟩ := lift_high (densePath (pm hx).toIsSheaf) op pat v
  refine ⟨f,fun d e h b =>
    (radio W i U b).atSec_high _ _ f.Γ (a.air m b).Γ op _ _ _ _ (fun c => ?_)⟩
  obtain ⟨w,k⟩ := (pat d e h c).exists
  refine ⟨w,k.1,k.1.small b,?_⟩
  rw [high _ _ k.1 k]
  exact read _ _ k b


lemma Tuned.normal {a : Beam t W i}
    {f} (h : a.Tuned (validOne _) (validOne _) (paired_one ..) f) :
    (unitCap W U i).hom ≫ f.Γ.app _ _ (match_base t W i) =
      (reps _).map t.nom ≫ (unitCap W U i).hom := by
  obtain ⟨g,bf,nom⟩ := a.seed_unit
  have hd : Full (1 : Word W) (LegTwist.base W.ref) :=
    ⟨_, ⟨(W.unitRep (.clear _)).iso.symm⟩⟩
  rw [← a.broadcast_unique _ _ _ hd hd (h _ _ _) bf] at nom
  exact nom

end Beam

section

variable (a : Active t W i) (m : Paired t W i x y)

abbrev Heard := a.beam.Heard (a.valid _) (a.valid _) m

theorem heard_high
    (sol : ∀ d e (h : Match t W i d e), Full x d → Full y e → ∃ f, a.Broadcast m h f) :
    a.Heard m :=
  a.beam.heard_high _ _ m sol

theorem heard_one : a.Heard (paired_one ..) :=
  a.heard_high _ (fun _ _ h _ _ => a.seed_exists h)

def TunedFlow (w : Flow t W i) : Prop :=
  ∀ ⦃x y⦄ (m : Paired t W i x y), a.beam.Tuned (a.valid _) (a.valid _) m (w.move m)

variable {m a}

lemma TunedFlow.normal {w : Flow t W i} (h : a.TunedFlow w) : w.Normal := by
  exact (h (paired_one ..)).normal

end


variable {ps qs : List (Cut W.T)}

abbrev Corner (t : Mask.Test C.R A U) (W : WX C) (i : W.α) :=
  Corners (Match t W i)

variable (W i) in
abbrev sl (b : Power) := (s W i b).cuts W.dial

lemma Corner.small (h : Corner t W i ps qs d e) (b : Power) :
    Corners (t.OMatch (sensor W i b)) (sl W i b ps) (sl W i b qs)
      (tw W i b d) (tw W i b e) := by
  refine ⟨h.top.small _, fun p ph => ?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ph
  obtain ⟨q,hq,k⟩ := h.side _ hp
  refine ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
  simpa only [TMap.sub,TMap.coe_cut] using k.small b

variable (i U)

abbrev deck (x : Word W) (ps : List (Cut W.T)) (d : W.T) :=
  (Filter W U i).obj ((Γ (W.station.slot x ps)).obj d)

abbrev dials (b : Power) (x : Word W) (ps : List (Cut W.T)) (d : W.T) :=
  (Fr U (sensor W i b)).obj
    ((Γ ((sensor W i b).slot (x i) (sl W i b ps))).obj (tw W i b d))

abbrev antenna (b : Power) (sx : W.station.Slot ps x) (d : W.T) :
    Link (drop U b) (deck i U x ps d) (dials i U b x ps d) :=
  (radio W i U b).atSec (sx.test (s W i b)) d

variable {i U}

namespace Beam

variable (a : Beam t W i) (m : Paired t W i x y)
abbrev play (h : Corner t W i ps qs d e) (b : Power) :
    dials i U b x ps d ⟶ dials i U b y qs e :=
  ((a.air m b).qslot _ _).Γ.app _ _ (h.small b)


variable {a m} {hx : W.Valid x} {hy : W.Valid y}

theorem Tuned.reads {f : Operation t W i x y} (hf : a.Tuned hx hy m f)
    (sx : W.station.Slot ps x) (sy : W.station.Slot qs y)
    (h : Corner t W i ps qs d e) (b : Power) :
    (antenna i U b sx d).Reads (antenna i U b sy e)
      ((f.qslot ps qs).Γ.app d e h)
      (a.play m h b) := by
  refine (radio W i U b).tracks_slot (wave i b hx) (wave i b hy) f (a.air m b)
    (fun d e h _ => hf d e h b) ps qs _ _ (sx.test _) (sy.test _)
    ((W.station.scan sx.valid).natRel_π sx.reg sx.regSense _)
    ((W.station.scan sy.valid).natRel_π sy.reg sy.regSense _)
    (openPath sy.scan.pm.toIsWeak)
    (sx.reg.epi_high (pm hx).conc_high)
    ?_ d e h (h.small b)
  intro d e he c w
  have k := (stable.corners _ _) he.1 c w
  exact ⟨k,Corner.small k _⟩

end Beam


end BSD.P4.Active
/-! ## Pulse: the horizontal square at a power, and integral descent -/

namespace BSD.P4.Across

open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
  {X Y U V : T ⥤ C} {r s : T → T → Prop} {cost fee : T}
  (m : Across.One F X Y r) (n : Across.One F U V s) (f : Sat X U cost) (g : Sat Y V fee)
  {d e d' e' : T}

abbrev Square (h : r d e) (k : s d' e') (hd : d + cost ≤ d') (he : e + fee ≤ e') :=
  F.map (f.app d d' hd) ≫ n.app d' e' k = m.app d e h ≫ F.map (g.app e e' he)

lemma square_to (h : r d e) (k : s d' e') (hd : d + cost ≤ d') (he : e + fee ≤ e')
    {D₁ E₁ D₂ E₂} (a : d ≤ D₁) (b : e ≤ E₁) (c : d' ≤ D₂) (z : e' ≤ E₂)
    (h' : r D₁ E₁) (k' : s D₂ E₂) (hd' : D₁ + cost ≤ D₂) (he' : E₁ + fee ≤ E₂)
    (sq : Square m n f g h' k' hd' he') :
    (F.map (f.app d d' hd) ≫ n.app d' e' k) ≫ F.map (V.map (homOfLE z)) =
    (m.app d e h ≫ F.map (g.app e e' he)) ≫ F.map (V.map (homOfLE z)) := by
  unfold Square at sq
  rw [Category.assoc, ← n.naturality c z k k', ← Category.assoc,
      ← F.map_comp, f.post, ← f.pre (homOfLE a) hd', F.map_comp, Category.assoc, sq,
      m.naturality_assoc a b h h', ← F.map_comp, g.pre, ← g.post he (homOfLE z),
      F.map_comp, Category.assoc]

end BSD.P4.Across

namespace BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Active t W i)


open Across _root_.Filter

variable {x x' y y' : Word W} {ps qs : List (Cut W.T)} {k l : WKey W.I}
  {d e d' e' cost fee : W.T} {b : Power}
  {F : SatOp W x x' ps cost} {G : SatOp W y y' qs fee}
  {f : WOp (x i) (x' i)} {g : WOp (y i) (y' i)}

namespace Horizontal

variable (U) (b : Power)

/-- The finite horizontal arrow at a given power. -/
abbrev beep (hf : Horizontal W i b.p k F f) (hd : d + cost ≤ d') :
    dials i U b x ps d ⟶ dials i U b x' ps d' :=
  (Fr U (sensor W i b)).map ((f.eval _ _).Γ.app _ _ ((hf.rel b.n).fee hd))

lemma reads (hf : Horizontal W i b.p k F f) (hd : d + cost ≤ d') :
    (antenna i U b hf.src d).Reads (antenna i U b hf.tgt d')
      ((Filter W U i).map (F.Γ.app d d' hd))
      (hf.beep U b hd) :=
  (radio W i U b).atSec_rel _ _ (hf.rel b.n) _ _ hd

end Horizontal

/-- The finite horizontal compatibility needed. -/
def Pulse : Prop :=
  ∀ (b : Power) {x x' y y' : Word W} (m : Paired t W i x y) (m' : Paired t W i x' y')
    {ps qs cost fee} {F : SatOp W x x' ps cost} {G : SatOp W y y' qs fee}
    {k l f g} (hf : Horizontal W i b.p k F f) (hg : Horizontal W i b.p l G g)
    (_ : k.Parallel l) (_ : ∀ z, HEq (f.mat b.p z) (g.mat b.p z))
    {d e d' e'} (h : Corner t W i ps qs d e) (h' : Corner t W i ps qs d' e')
    (hd : d + cost ≤ d') (he : e + fee ≤ e'),
  hf.beep U b hd ≫ a.beam.play m' h' b = a.beam.play m h b ≫ hg.beep U b he

private lemma bump_fee (j : d + cost ≤ d') (z : W.T) :
    d + z + cost ≤ d' + z :=
  add_right_comm d z cost ▸ add_le_add_left j z

open scoped SharedCat.Cut

variable {a}

theorem TunedFlow.coherent {w : Flow t W i} (tuned : a.TunedFlow w)
    (pulse : a.Pulse) : w.Coherent := by
  constructor
  intro x x' y y' m m' ps qs cost fee F G p k l f g hf hg hk hm d e d' e' h h' hd he
  have px := hf.src.scan.pm
  have py := hg.tgt.scan.pm
  apply (openPath py.toIsWeak).Γ_ext
  intro c
  obtain ⟨z,X,Y⟩ := (((rays W).path_eventually px.repr_high d c).and
    ((rays W).path_eventually py.repr_high e' c)).exists
  let H := (stable.corners _ _) h c z
  let H' := (stable.corners _ _) h' c z
  let D := bump_fee hd ((rays W).bump c z)
  let E := bump_fee he ((rays W).bump c z)
  refine ⟨z,square_to _ _ F.Γ G.Γ h h' hd he
    (up ..) (up ..) (up ..) (up ..) H H' D E ?_⟩
  refine drop_ext p X Y ?_
  intro n
  let b : Power := ⟨p,n⟩
  refine ((hf.reads U b D).comp ((tuned m').reads hf.tgt hg.tgt H' b)).detects ?_
  rw [pulse b m m' hf hg hk hm H H' D E]
  exact ((tuned m).reads hf.src hg.src H b).comp (hg.reads U b E)

end BSD.P4.Active

end OAI.NumberTheory.BirchSwinnertonDyer
