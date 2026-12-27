module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Return
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Lane

/-!
# The return pushout

Apply the categorical extension mechanism with

* `S`: first edge
* `P`: long marker
* `D`: residual twist
* `Y`: top twist = input + P = D+S

The long marker has been chosen so it admits a wire-return (reel)
at D. The reel retains an initial segment `P'`.
Width at D guarantees the pushout.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}
    (t : Tier N Φ A B) (w : N.Fabric I)
    {D Y : N.Weft I} {P S : Cut (OTb b.bump I)}

/-- Return core data (excluding readings). -/
structure Reprise (D Y : N.Weft I) (P S : Cut (OTb b.bump I)) where
  up : UpBy D Y S
  lit (i : N.Pt) : Lit R (i.pre B) (i.pre w.word) (D i) .nil
  reel : t.station w D [P] ⟶ t.station w D []
  ret : t.tap w D [P] ≫ reel = 𝟙 _

variable {t w}

namespace Reprise
variable (d : Reprise t w D Y P S)

def frame : FrameBack (t.station w D []) (t.station w Y [])
    (t.station w D [P]) (t.station w Y [S+P]) where
  read := t.tap w D [P]
  inc := t.hop w d.up.ride
  tail := t.hop w (d.up.tail (add_comm P S)).first
  viewL := t.tap w Y [S+P]
  pull := d.reel
  retract := d.ret

  sq := by
    have g := N.secure_one S
    have r := d.up.tail (add_comm P S) (ps:=[])
    refine push_of_ses ?_ (d.up.cut.ses t w g d.lit) (r.exact t w g) (r.mono t w g) ?_
    · simp only [Tier.tap,Tier.hops]
    · exact t.hops ..

lemma reads_prefix {p : Cut (OTb b.bump I)} (h : p ≤ P)
    (retains : d.reel ≫ t.tap w D [p] = t.hop w (.snip h)) :
    d.frame.back ≫ t.tap w Y [S+p] =
      t.hop w (.snip (add_le_add le_rfl h)) := by
  apply FrameBack.computes
  · dsimp only [frame]
    have e := (Category.assoc _ _ (t.hop w (d.up.tail (add_comm p S)).first)).symm.trans
      (congrArg (· ≫ _) retains)
    simp only [Tier.tap,Tier.hops] at e ⊢
    exact e.symm
  · exact t.hops ..


variable {p : Cut (OTb b.bump I)} {T F : N.Weft I}

/-- Feed in a slot and divide. -/
lemma fill (h : p ≤ P) (incr : UpBy T Y P) (trim : UpBy F Y p)
    (gap : ∀ i, T i ≤ F i)
    (retains : d.reel ≫ t.tap w D [p] = t.hop w (.snip h)) :
    ∃ f : t.station w T [S] ⟶ t.station w F [],
      f ≫ t.hop w trim.ride = t.hop w (incr.tail rfl).first ≫ d.frame.back ∧
      f ≫ t.tap w F [S] = t.hop w (.inc gap) ∧
      t.tap w T [S] ≫ f = t.hop w (.inc gap) := by
  let z := t.hop w (incr.tail (p:=S) (ps:=[]) rfl).first
  obtain ⟨f,up,toS⟩ := t.through w trim (p:=S) rfl (z ≫ d.frame.back)
    (t.hop w (.inc gap)) (by
      rw [Category.assoc,d.reads_prefix h retains]
      simp only [z,Tier.hops])
  refine ⟨f,up,toS,?_⟩
  have view : t.tap w T [S] ≫ z = t.hop w incr.ride ≫ d.frame.viewL := by
    simp only [frame,z,Tier.tap,Tier.hops]
  have := t.higher_mono w trim
  rw [← cancel_mono (t.hop w trim.ride),Category.assoc,up,← Category.assoc,view,
    Category.assoc,d.frame.right,Category.comp_id,Tier.hops]

end Reprise
end BSD.P4.Short.Net


/-!
# Reading the reprise
-/

namespace BSD.P4.Short.Net.Reprise
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {t : Tier N Φ A B} {w : N.Fabric I} {s : Audience N} {k : Stencil s I}
    {D Y : N.Weft I} {P S : Cut (OTb b.bump I)}

variable (d : Reprise t w D Y P S)
    (h : Ready C B w)

/-- Geometric input for a reading on the return pushout. -/
structure Lighted (_d : Reprise t w D Y P S) (h : Ready C B w)
    (k : Stencil s I) : Prop where
  fitsS : k.Fits w.keys [S]
  fitsP : k.Fits w.keys [P]
  guard (i a) : (k.add [S] i a).Guard (i.pinCut P)
  lit (i a) : Lit R (i.pre B) (i.pre w.word) (D i) (k.panel i a)
  detect (i a) : Epi (t.fade w k i a D [])
  fever : h.Fever k D [P]

variable (c : Lighted d h k) {qs : N.Ps I} (g : k.Fits w.keys qs)


variable (i : N.Pt) (a : s i)

include c in
lemma push_shadow :
    IsPushout
      (t.dim w k i a (x:=D) (.sub (List.nil_subset [P])))
      (t.dim w k i a d.up.ride)
      (t.dim w k i a (d.up.tail (add_comm P S)).first)
      (t.dim w k i a (.sub (List.nil_subset _))) := by
  have q := (c.fitsS i a).safe
  have r := d.up.tail (add_comm P S) (ps:=[])
  refine push_of_ses ?_ (d.up.cut.dim_ses t w q (c.lit i a))
    (r.dim_exact t w q) (r.dim_mono t w q) ?_
  · simp only [Tier.dims]
  · exact t.dims ..

def marked : d.frame.Marked
    (h.port t c.fitsP D)
    (h.port t (c.fitsS.add c.fitsP) Y)
    (h.scope t g Y)
    ⟨i,a⟩ where
  D' := t.shadow w k i a D []
  B' := t.shadow w k i a Y []
  pD := t.fade w k i a D []
  pB := t.fade w k i a Y []
  detect := c.detect i a
  read := t.dim w k i a (.sub (List.nil_subset [P]))
  inc := t.dim w k i a d.up.ride
  tail := t.dim w k i a (d.up.tail (add_comm P S)).first
  viewL := t.dim w k i a (.sub (List.nil_subset [S+P]))
  later := t.dim w k i a (.sub (List.nil_subset qs))
  sq := d.push_shadow h c i a
  read_comm := t.darken w k i a _
  inc_comm := t.darken w k i a _
  tail_comm := h.dim_covers t i a _ _ _
  view_comm := t.darken w k i a _
  later_comm := h.fade_scope t i a g


variable {T : N.Weft I}

lemma enters (inc : UpBy T Y P) :
    FrameBack.Enters (d.marked h c g i a)
      (h.port t c.fitsS T) (t.hop w (inc.tail rfl).first) := by
  have r := d.up.tail (add_comm P S) (ps:=[])
  refine FrameBack.enters_of_guard _ _ _
    (t.dim w k i a r.last)
    (r.dim_exact t w (c.fitsS i a).safe)
    (h.dim_lsm t i a c.fitsP (c.fitsS.add c.fitsP) c.fitsS r c.fever)
    (t.dim w k i a (inc.tail rfl).first)
    (h.dim_lift t i a c.fitsS (c.fitsS.add c.fitsP) _)
    (h.dim_covers t i a c.fitsS (c.fitsS.add c.fitsP) _)
    ?_
  refine (t.dims w k i a (inc.tail rfl).first r.last).trans ?_
  exact t.dim_zero w k i a _ (c.guard i a) (inc i).le


lemma reads (inc : UpBy T Y P)
    (rr : (h.port t c.fitsP D).Reads (h.scope t g D) d.reel) :
    (h.port t c.fitsS T).Reads (h.scope t g Y)
      (t.hop w (inc.tail rfl).first ≫ d.frame.back) :=
  FrameBack.readable (m:=h.port t c.fitsP D) (l:=h.port t (c.fitsS.add c.fitsP) Y)
    _ _
    (rr.comp ((h.reflects g g _ _ d.up.ride d.up.ride).lens t))
    (fun _ => ⟨_, d.enters h c g _ _ inc⟩)


variable {p : Cut (OTb b.bump I)} {F : N.Weft I}

lemma hoist (g : k.Fits w.keys [p])
    (short : p ≤ P) (incr : UpBy T Y P) (trim : UpBy F Y p)
    (gap : ∀ i, T i ≤ F i)
    (retains : d.reel ≫ t.tap w D [p] = t.hop w (.snip short))
    (warm : h.Fever k F [P])
    (rr : (h.port t c.fitsP D).Reads (h.scope t (c.fitsP.add g) D) d.reel) :
    ∃ f : t.station w T [S] ⟶ t.station w F [],
      f ≫ t.tap w F [S] = t.hop w (.inc gap) ∧
        t.tap w T [S] ≫ f = t.hop w (.inc gap) ∧
        (h.port t c.fitsS T).Reads (h.scope t c.fitsP F) f := by
  obtain ⟨f,e,tf,gt⟩ := d.fill short incr trim gap retains
  refine ⟨f,tf,gt,?_⟩
  apply (h.tap t _).cancel
  have hs := h.strong t c.fitsP (c.fitsP.add g) g (trim.tail rfl) warm
  apply hs.cancel
  have hr := d.reads h c _ incr rr
  rw [← e] at hr
  refine (hr.comp (h.tap t _).reads).congr ?_
  simp only [Tier.tap, Category.assoc, Tier.hops]

end BSD.P4.Short.Net.Reprise

end OAI.NumberTheory.BirchSwinnertonDyer
