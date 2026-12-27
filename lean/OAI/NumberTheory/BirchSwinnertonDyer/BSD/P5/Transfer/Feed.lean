module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Spool

/-!
# An exact gauge on the whole port prefix

And a lift of it, on the very same disk. To ensure portability
(e.g. while reindexing to candidates for the worst-case price),
we'll record two price tests just for the section gadget at a
single pole, not the whole gauging setup.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open Casing
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X Z : Sounding C s}
  {x y : Caps s} {p p' j H H' : Cut T}
  {W : Weather T}
variable {B : Type} [Fintype B]

namespace Sea
variable (s)

/-- The infinity pole at the prefix presentation. -/
abbrev alpha (H j : Cut T) : Cut T :=
  H + j + j * s.rest

/-- Home presentation. -/
abbrev home (H j) := s.triple (s.alpha H j) (-j) (-j)

/-- Pole for the carrying lift at this cut. Increase giant by α+j. -/
abbrev carry (H j) := s.triple (s.alpha H j) (s.alpha H j) (-j)

variable {s}

lemma tunnel (hp : s.alpha H j ≤ p) : Tall H (s.triple p (-j) (-j)) := by
  intro i
  have e := Int.cast_le (R:=ℝ) |>.mpr (hp i)
  rw [Caps.degree_triple]
  simp only [alpha,Cut.add_apply,Cut.mul_apply,Cut.neg_apply,Int.cast_add,
    Int.cast_mul,Int.cast_neg] at e ⊢
  linarith

lemma home_tall : Tall H (s.home H j) := tunnel le_rfl

lemma gap (hp : s.alpha H j ≤ p) :
    Enough H (s.triple p (-j) (-j)) (-p) (-(s.alpha H j)) := by
  refine ⟨Cut.neg_le_neg hp,fun i => ?_⟩
  simp [Caps.degree_triple,alpha]
  linarith

variable (s) (pos : 1 ≤ H) (hj : H ≤ j)
include pos hj

lemma alpha_pos : H ≤ s.alpha H j := by
  intro i
  have hj' := le_trans zero_le_one ((pos i).trans (hj i))
  exact le_trans (le_add_of_nonneg_right hj') (le_add_of_nonneg_right
    (mul_nonneg hj' (s.rest_nonneg i)))

lemma alpha_neg : -(s.alpha H j) ≤ j := by
  intro i
  have h := le_trans zero_le_one (pos i)
  exact (neg_nonpos.mpr (h.trans (s.alpha_pos pos hj i))).trans (h.trans (hj i))

lemma home_long : Long H (s.home H j) (-(s.alpha H j)) j := by
  refine ⟨s.alpha_neg pos hj,fun i => ?_⟩
  simp only [home,Caps.degree_triple,Cut.neg_apply,Int.cast_neg]
  have h := Int.cast_nonneg (R:=ℝ) (le_trans zero_le_one ((pos i).trans (hj i)))
  linarith [mul_nonneg h (Int.cast_nonneg (s.rest_nonneg i)),Int.cast_le (R:=ℝ) |>.mpr (hj i)]

lemma carry_enough : Enough H (s.carry H j) (-(s.alpha H j)) j := by
  refine ⟨s.alpha_neg pos hj,fun i => ?_⟩
  simp [carry,alpha,Caps.degree_triple]
  linarith

lemma carry_tall : Tall H (s.carry H j) := by
  obtain ⟨a,b⟩ := s.carry_enough pos hj
  intro i
  linarith [Int.cast_le (R:=ℝ) |>.mpr (a i),b i]

end Sea

open scoped ENNReal
variable {r : C → ℝ≥0∞}

/-- Size and gauge package at reserve H. -/
structure Cabin (r : C → ℝ≥0∞) (R : Beacon B C s) (H : Cut T) extends Rig R H where
  small (k l) : Windows.Caliber r T (dot T (prim.bar s.arch k l).disk).seq
  nonneg (i) : (R.M.Y.seq i).Nonneg
  caliber : Windows.Caliber r T R.M.Y.seq

/-- Information to carry along with a spool. In particular
we want a section of the quotient; this will be leg followed
by reading the home band. The two price tests here are in ordinary
scalar coordinates. -/
structure Feed (R : Beacon B C s) (H j : Cut T) (q : Spool r R.M.Y j) where
  fits : H ≤ j
  high : R.X.High (s.carry H j)
  leg : dot T q.disk ⟶ R.X.E (s.carry H j)
  lift : leg ≫ R.M.spread high = q.t
  length : Cut T
  long : Signal H (s.carry H j) (-(s.alpha H j)) length
  hear (b) : Good (leg ≫ R.G.peek high length b)
  heard : Response (R.G.peek high length)
    (R.X.readA high j ≫ R.M.boundary s.arch (s.alpha H j) j ≫ q.s)

variable {R : Beacon B C s} {q : Spool r R.M.Y j}
namespace Feed
variable (f : Feed R H j q) (m : Cabin r R H)
include f m

theorem past : R.M.Past j := m.past.mono f.fits

lemma leg_paid : plain.Fare (m.prim.col (s.carry_tall m.pos f.fits)) f.leg :=
  (m.decode _ f.long).use (fun b => plain_iff.mpr (f.hear b))

lemma home_paid :
    (m.prim.bar s.arch (-(s.alpha H j)) j).Fare plain
      (R.M.boundary s.arch (s.alpha H j) j ≫ q.s) :=
  (m.prim.seat (s.carry_tall m.pos f.fits) _ (Caps.arch_neg _) (s.carry_enough m.pos f.fits)).use
    (f.heard.pay (m.toMount.peek _ _))

end Feed

/-! ## Constructing feeds -/
namespace Cabin
variable (m : Cabin r R H)

private lemma home (hj : H ≤ j) :
    let d := R.M.boundary s.arch (s.alpha H j) j
    let a := m.prim.bar s.arch (-(s.alpha H j)) j
    ∃ g, g ≫ d = R.M.face j ∧ R.M.face j ≫ g = g ∧ a.Fare a (d ≫ g) := by
  have h := R.M.single (m.past.mono hj) (s.alpha_neg m.pos hj) (m.prim.high Sea.home_tall)
  obtain ⟨_,_,ret,_⟩ := h.split
  obtain ⟨q,t,e⟩ := (m.prim.detect Sea.home_tall _ (Caps.arch_neg _) (s.home_long m.pos hj)).retraction ret
  obtain ⟨_,gd,fg,dg⟩ := h.adjust q e
  refine ⟨_,gd,fg,?_⟩
  rw [dg]
  exact (Fare.id _).sub (t.comp (m.prim.read _ _ (Caps.arch_neg _) _))

include m

/-- The seat is through the displayed summand: this is
lifting via rectangle sections. -/
theorem feed (hj : H ≤ j) :
    ∃ q : Spool r R.M.Y j, Nonempty (Feed R H j q) := by
  let a := m.prim.bar s.arch (-(s.alpha H j)) j
  let d := R.M.boundary s.arch (s.alpha H j) j
  let face := R.M.Y.pref j
  have split : a.put ≫ a.run = 𝟙 _ := m.prim.perfect ..
  obtain ⟨g,gd,fg,t⟩ : ∃ g, g ≫ d = face ∧ face ≫ g = g ∧ a.Fare a (d ≫ g) := m.home hj
  have y := s.carry_tall m.pos hj
  let c := m.prim.col y
  let rd := R.X.readA (m.prim.high y) j
  let spr := R.M.spread (m.prim.high y)
  have eq : spr ≫ face = rd ≫ d := (R.M.read_boundary _ (m.past.mono hj)).symm
  obtain ⟨l,u,ld⟩ : ∃ l, a.Fare c l ∧ l ≫ rd = 𝟙 _ :=
    (m.prim.seat y _ (Caps.arch_neg _) (s.carry_enough m.pos hj)).section'
  -- Extend by zero off the quotient.
  let leg := a.run ≫ (d ≫ g) ≫ l
  let f := leg ≫ spr
  let b := g ≫ a.put
  have fb : face ≫ b = b := (reassoc_of% fg) a.put
  have bleg : b ≫ leg = g ≫ l := by
    simp only [b, leg, Category.assoc]
    rw [reassoc_of% split, reassoc_of% gd, reassoc_of% fg]
  have co : b ≫ f ≫ face = face := by
    simp only [f,Category.assoc,reassoc_of% bleg,eq,reassoc_of% ld,gd]
  have reco : f ≫ b ≫ f = f := by
    rw [← fb]
    simp only [f,Category.assoc,reassoc_of% bleg,reassoc_of% eq]
    simp only [leg,Category.assoc,reassoc_of% ld,reassoc_of% gd,reassoc_of% fg]

  obtain ⟨k,_,sig,_⟩ := long_enough (s.carry H j) (-(s.alpha H j)) H 0
  refine ⟨⟨m.nonneg,m.caliber,a.disk,m.small _ _,b,f,fb,co,reco⟩,
    ⟨hj,m.prim.high y,leg,rfl,k,sig,fun z => ?_, (m.decode y sig).response ?_⟩⟩
  · exact plain_iff.mp ((a.pay_run.comp (t.comp u)).comp (m.toMount.peek y k z))
  · apply (m.prim.read y s.arch (Caps.arch_neg _) _).comp
    change a.Fare plain (d ≫ g ≫ a.put)
    rw [← Category.assoc]
    exact t.comp a.pay_put

end Cabin

/-! ### Following the gauge on a variable subfamily

We need the case of a reindexing to a trim test (size linear in
horizon); use horizon itself as the size there.
-/

abbrev Profile.test (T : Profile I) (e : J → I) : Profile J :=
  ⟨_,fun _ => T.nonneg _,_,.refl (T.t ∘ e)⟩

abbrev Cut.resize {u v : I → ℝ} (p : Cut u) (k : Lin v u) : Cut v :=
  ⟨_,p.bound.mono k⟩

namespace Panel
abbrev resize {T' : Profile I} (k : Lin T' T) : Panel C T ⥤ Panel C T' where
  obj X := ⟨X.atI,X.format.mono k.poly⟩
  map f := ⟨f.atI, let ⟨_,h⟩ := f.bound; ⟨_,h.mono k.poly⟩⟩

@[reducible] def sample (e : J → I) (k : (T.reindex e).Trim) :
    Panel C T ⥤ Panel C (T.test e) := pull e ⋙ resize k

instance (e : J → I) (k : (T.reindex e).Trim) :
    (sample (C:=C) e k).Additive where
  map_add := by intros; rfl

lemma Good.sample {A B : I → C} {f : dot T A ⟶ dot T B} (h : Good f)
    (e : J → I) (k : (T.reindex e).Trim) :
    Good ((sample e k).map f) :=
  .of (h.test e k)

lemma Soot.sample {P Q : Panel C T} {f : P ⟶ Q} (h : Soot f)
    (e : J → I) (k : (T.reindex e).Trim) :
    Soot ((sample e k).map f) := by
  refine ⟨fun {L} d _ _ a b => ?_⟩
  let F : Panel C ((T.test e).reindex d) ⥤ Panel C (T.reindex (e ∘ d)) :=
    resize (T.lin.comp (e ∘ d))
  exact .of ((h.probe (e ∘ d) (F.map a) (F.map b)).test id (k.comp d))

end Panel


lemma Casing.Response.test {ι : Type} [Fintype ι] {P : Panel C T} {A B : I → C}
    {f : ι → (P ⟶ dot T A)} {g : P ⟶ dot T B}
    (h : Response f g) (e : J → I) (k : (T.reindex e).Trim) :
    Response (fun i => (sample e k).map (f i)) ((sample e k).map g) := by
  obtain ⟨_,q,w⟩ := h
  exact ⟨_, fun i => (q i).sample e k, by
    simpa only [Functor.map_sub,Functor.map_sum,Functor.map_comp] using! w.sample e k⟩

abbrev Sea.test (s : Sea T h) (e : J → I) (k : (T.reindex e).Trim) :
    Sea (T.test e) h :=
  { s.reindex e with bound := (s.bound.comp e).mono k }

abbrev Beacon.test (R : Beacon B C s) (e : J → I) (k : (T.reindex e).Trim) :
    Beacon B C (s.test e k) :=
  ⟨⟨_,_,((R.X.reindex e).tame).mono k.poly⟩,⟨_,_,((R.Z.reindex e).tame).mono k.poly⟩,
    ⟨_,_,(R.M.reindex e).tame.mono k.poly⟩,
    ⟨_,_,(R.N.reindex e).tame.mono k.poly⟩,
    ⟨_,fun b => ((R.G.reindex e).tame b).mono k.poly, fun _ _ => R.G.fits _ _⟩⟩

abbrev Spool.test {P : Panel C T} {j} (q : Spool r P j)
    (e : J → I) (k : (T.reindex e).Trim) :
    Spool r ((sample e k).obj P) (j ∘ e) :=
  ⟨fun _ => q.nonneg _,(q.caliber.reindex e).mono k,_,(q.size.reindex e).mono k,
   (sample e k).map q.s,(sample e k).map q.t,
   congrArg (sample e k).map q.pref_s, congrArg (sample e k).map q.collect,
   congrArg (sample e k).map q.recover⟩

def Feed.test (f : Feed R H j q) (e : J → I) (k : (T.reindex e).Trim) :
    Feed (R.test e k) ((H.reindex e).resize k) ((j.reindex e).resize k) (q.test e k) where
  fits i := f.fits (e i)
  high i := f.high (e i)
  leg := (sample e k).map f.leg
  lift := congrArg (sample e k).map f.lift
  length := (f.length.reindex e).resize k
  long i := f.long (e i)
  hear b := (f.hear b).sample e k
  heard := f.heard.test e k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
