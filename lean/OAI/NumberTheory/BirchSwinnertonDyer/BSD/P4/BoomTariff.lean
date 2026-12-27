module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TightPole.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortBetti

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound
namespace BSD.P4
open Wide

open Depth P2 Log

variable {R : Realization} {I : Type} {u : I → ℝ}

namespace Shore

@[expose] public section

/-- Family estimate of slope one, regime L. -/
abbrev Rate (u : I → ℝ) {X Y : I → L R} (f : ∀ i, X i ⟶ Y i) : Prop :=
  RWt R.W.tameA .L u (fun _ => Label.basic) (fun i => (f i).mat)

def SplitRate (u : I → ℝ) {X Y Z : I → L R} (f : ∀ i, X i ⟶ Y i)
    (g : ∀ i, Y i ⟶ Z i) : Prop :=
  ∃ s : ∀ i, Splitting (f i) (g i), Rate u (fun i => (s i).r) ∧ Rate u (fun i => (s i).s)

end -- public
open Docks Laurent

-- Direct construction from estimates and loss bounds.

theorem SplitRate.ofLiteral {X Y Z : I → L R} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    {x : ∀ i, (X i).seq ⟶ (Y i).seq} {y : ∀ i, (Y i).seq ⟶ (Z i).seq}
    (s : ∀ i, Splitting (x i) (y i))
    (hr : ZeroLag R.W.tameA .L u (fun i => (s i).r))
    (hs : ZeroLag R.W.tameA .L u (fun i => (s i).s))
    (e : ∀ i, (f i).mat = (x i).mat)
    (d : ∀ i, (g i).mat = (y i).mat) :
    SplitRate u f g :=
  ⟨fun i => (s i).liftRank (hr.bound i).isRMap (hs.bound i).isRMap (e i) (d i), hr, hs⟩

theorem fringe {X Y : I → DSeq (Raw R.A)} {f : ∀ i, X i ⟶ Y i} {k : I → ℤ}
    (h : DSeq.Tame R.W.tameA u f) (m : Poly u (fun i => (k i : ℝ)))
    (p : ∀ i, (f i).Fringe (k i)) :
    ZeroLag R.W.tameA .L u f :=
  .of_drop h ((Poly.const _ 2).mul m.abs) (fun i => (p i).drop)

section
variable {X Y Z : I → Shore R} {q r : ℝ} {a b : I → Caps}

abbrev StrictSize (u : I → ℝ) (X : I → Shore R) := XTide.Tight u (fun i => (X i).toXTide)

local notation "P" => Raw.pack _

theorem actΓ_bound (hX : Tame u X) (hY : Tame u Y) (tx : StrictSize u X)
    {f : ∀ i, (X i).X q ⟶ (Y i).X r}
    (hf : MapTame R.W.tameA Place.sizeR u f)
    (e : ∀ i, (f i).Fits 1)
    (ma : TightPole u a) (mb : TightPole u b) :
    ZeroLag R.W.tameA .L u (fun i =>
      ((X i).home P q (a i)).actΓ ((Y i).home P r (b i)) (f i)) :=
  fringe ((hX.home q P ma).actΓ (hY.home r P mb) hf (.one ..) e)
    (tx.home_H q P ma) (fun i => Model.actΓ_fringe _ _ (e i))

public theorem rate_raise (hX : Tame u X)
    (tx : XTide.Tight u (fun i => (X i).toXTide)) (ma : TightPole u a) (mb : TightPole u b)
    (d : q ≤ r) (k : ∀ i, Below (a i) (b i)) :
    Rate u (fun i => (X i).raise d (k i)) := by
  simp only [raise_eq]
  exact actΓ_bound hX hX tx (hX.inc (.const _ q) (.const _ r) (fun _ => d))
    (fun i => (X i).fits d) ma mb

end

section
variable {X Y Z : I → Calm R} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    {q : ℝ} {a : I → Caps}

public theorem rate_sectionMap (hf : Calm.Good u f 0)
    (tx : XTide.Tight u (fun i => (X i).toXTide)) (ma : TightPole u a)
    (p : ∀ i, (f i).carry.Pays q (a i) q (a i)) :
    Rate u (fun i => (p i).sectionMap) := by
  simp only [Calm.sectionMap_eq]
  refine actΓ_bound hf.source hf.target tx (hf.steady.app (.const _ q)) (fun i => ?_) ma ma
  simpa using hf.flat i q

abbrev TightC (u : I → ℝ) (X : I → Calm R) := XTide.Tight u (fun i => (X i).toXTide)

theorem split_sectionMap (hf : Calm.Good u f 0) (hg : Calm.Good u g 0)
    {e : ∀ i, ESES ((f i).app q) ((g i).app q)}
    (he : ESES.Tame R.W.tameA Place.sizeR u e)
    (tx : TightC u X) (ty : TightC u Y) (tz : TightC u Z) (ma : TightPole u a)
    (p : ∀ i, (f i).carry.Pays q (a i) q (a i))
    (p' : ∀ i, (g i).carry.Pays q (a i) q (a i)) :
    SplitRate u (fun i => (p i).sectionMap) (fun i => (p' i).sectionMap) := by
  simp only [Calm.sectionMap_eq]
  have pq := Poly.const u q
  have t := he.Γ (hf.source.frame pq) (hf.target.frame pq) (hg.target.frame pq)
    (hf.source.home q (Raw.pack _) ma) (hf.target.home q (Raw.pack _) ma)
    (hg.target.home q (Raw.pack _) ma)
    (hf.steady.app pq) (hg.steady.app pq)
  have m := (tx.home_H q (Raw.pack _) ma).max
    ((ty.home_H q (Raw.pack _) ma).max (tz.home_H q (Raw.pack _) ma))
  simp only [← Int.cast_max] at m
  exact .ofLiteral _
    (fringe t.r m (fun i => (e i).Γ_r_fringe ..))
    (fringe t.s m (fun i => (e i).Γ_s_fringe ..))
    (fun _ => rfl) (fun _ => rfl)

def bandSplitting {A B C : Band (Raw R.A)} {s : A ⟶ B} {t : B ⟶ C}
    (x : A.Coords) (y : B.Coords) (z : C.Coords) (d : Splitting s t) :
    Splitting (s.laurent x y) (t.laurent y z) where
  r := d.r.laurent y x
  s := d.s.laurent z y
  zero := by rw [Band.Hom.laurent_comp, d.zero, Band.Hom.laurent_zero]
  i_r := by rw [Band.Hom.laurent_comp, d.i_r, Band.Hom.laurent_id]
  s_p := by rw [Band.Hom.laurent_comp, d.s_p, Band.Hom.laurent_id]
  total := by rw [Band.Hom.laurent_comp, Band.Hom.laurent_comp, ← Band.Hom.laurent_add,
    d.total, Band.Hom.laurent_id]

theorem bandLag {b : ∀ i, (X i).port.B ⟶ (Y i).port.B}
    (hX : Calm.Tame u X) (hY : Calm.Tame u Y)
    (h : Band.MapTame R.W.tameA u b) (k : ∀ i, (b i).Fits 1) :
    ZeroLag R.W.tameA .L u (fun i => (b i).laurent (X i).basis.coords (Y i).basis.coords) :=
  .of_drop (h.laurent hX.basis.coords hY.basis.coords (.one _) k) (.const _ 0)
    (fun i => (k i).laurent_drop ..)

public theorem rate_betti (hf : Calm.Good u f 0) :
    Rate u (fun i => (f i).carry.betti) :=
  bandLag (X:=X) (Y:=Y) hf.source hf.target hf.betti fun i => by simpa using (hf.flat i).betti

theorem split_betti (hX : Calm.Tame u X) (hY : Calm.Tame u Y) (hZ : Calm.Tame u Z)
    {e : ∀ i, Splitting (f i).betti (g i).betti}
    (hr : Band.MapTame R.W.tameA u (fun i => (e i).r))
    (hs : Band.MapTame R.W.tameA u (fun i => (e i).s))
    (k : ∀ i, (e i).r.Fits 1 ∧ (e i).s.Fits 1) :
    SplitRate u (fun i => (f i).carry.betti) (fun i => (g i).carry.betti) :=
  .ofLiteral (fun i => bandSplitting
    (X i).basis.coords (Y i).basis.coords (Z i).basis.coords (e i))
    (bandLag hY hX hr (fun i => (k i).1))
    (bandLag hZ hY hs (fun i => (k i).2))
    (fun _ => rfl) (fun _ => rfl)

end
end Shore

namespace LaneRig
open Shore

variable (B : Basin) {D : I → Design} {n : I → ℤ} {M N O : Primary}
  {v : I → ℝ} {q : ℝ} {a : I → Caps} (f : M ⟶ N) (g : N ⟶ O)

public theorem rate_betti (r : LaneRig u v D n) :
    Rate u (fun i => (B.hubCoeff (D i) f (n i)).carry.betti) :=
  Shore.rate_betti (r.hubCoeff B f)

public theorem split_betti (h : Coeff.Designated f.hom g.hom) (r : LaneRig u v D n) :
    SplitRate u (fun i => (B.hubCoeff (D i) f (n i)).carry.betti)
      (fun i => (B.hubCoeff (D i) g (n i)).carry.betti) :=
  Shore.split_betti (r.hub_tame B M) (r.hub_tame B N) (r.hub_tame B O)
    (r.hubBetti B f g h).1 (r.hubBetti B f g h).2
    (fun i => B.hubBetti_strict f g h (D i) (n i))

public theorem rate_sectionMap (r : LaneRig u (ell ∘ u) D n) (ma : TightPole u a)
    (p : ∀ i, (B.hubCoeff (D i) f (n i)).carry.Pays q (a i) q (a i)) :
    Rate u (fun i => (p i).sectionMap) :=
  Shore.rate_sectionMap (r.hubCoeff B f) (r.hub_width B M).tight_of_ell ma p

public theorem split_sectionMap (h : Coeff.Designated f.hom g.hom) (r : LaneRig u (ell ∘ u) D n)
    (ma : TightPole u a)
    (p : ∀ i, (B.hubCoeff (D i) f (n i)).carry.Pays q (a i) q (a i))
    (p' : ∀ i, (B.hubCoeff (D i) g (n i)).carry.Pays q (a i) q (a i)) :
    SplitRate u (fun i => (p i).sectionMap) (fun i => (p' i).sectionMap) :=
  Shore.split_sectionMap (r.hubCoeff B f) (r.hubCoeff B g)
    (r.hubSES B f g h (.const _ q))
    (r.hub_width B M).tight_of_ell (r.hub_width B N).tight_of_ell (r.hub_width B O).tight_of_ell
    ma p p'

end LaneRig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
