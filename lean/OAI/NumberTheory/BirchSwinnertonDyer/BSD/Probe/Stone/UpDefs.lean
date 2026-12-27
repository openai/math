module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.UpCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Ultra.Ultra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Channel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped NNReal ENNReal

universe u

namespace BSD.Probe.Stone

variable {P : Probe.{u}} (B : P.Stone) (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)

@[instance_reducible]
def upScale : (P.upScale F w).Stone where
  X U := Ultra.Envelope F (fun i => B.X (U i))
  fwd a := Ultra.map F (fun i => B.fwd (Up.run a i))
  fwd_id U := by
    rw [← Ultra.map_id]
    exact Ultra.map_congr F ((Up.run_id U).mono fun _ h => by rw [h, fwd_id])
  fwd_comp a b := by
    rw [← Ultra.map_comp]
    exact Ultra.map_congr F ((Up.run_comp a b).mono fun _ h => by rw [h, fwd_comp])

abbrev up : P.up.Stone := B.upScale (hyperfilter ℕ) (fun _ => 1)

variable {B F w} {U V : (P.upScale F w).C}

def upPoint {U : (P.upScale F w).C} (x : ∀ i, B.X (U i)) : (B.upScale F w).X U :=
  Ultra.point F _ x

theorem fwd_upPoint (a : U ⟶ V) (x : ∀ i, B.X (U i)) :
    (B.upScale F w).fwd a (upPoint x) = upPoint (fun i => B.fwd (Up.run a i) (x i)) :=
  Ultra.map_point ..

variable {A D : Type*}

/-- The label `x` is represented by sequence `y`. -/
def Rep (x : (B.upScale F w).L U A) (y : ∀ i, B.L (U i) A) : Prop :=
  ∀ u, ∀ᶠ i in (F : Filter ℕ), x (upPoint u) = y i (u i)

variable {x x' : (B.upScale F w).L U A} {y y' : ∀ i, B.L (U i) A}

theorem exists_rep (x : (B.upScale F w).L U A) : ∃ y, Rep x y :=
  Ultra.exists_rep x

theorem exists_of_finite [Finite A] (y : ∀ i, B.L (U i) A) :
    ∃ x : (B.upScale F w).L U A, Rep x y :=
  Ultra.of_finite y

theorem Rep.congr (h : Rep x y) (e : ∀ᶠ i in (F : Filter ℕ), y i = y' i) : Rep x y' :=
  Ultra.Rep.congr h e

theorem Rep.eq_iff (h : Rep x y) (h' : Rep x' y') :
    x = x' ↔ ∀ᶠ i in (F : Filter ℕ), y i = y' i :=
  Ultra.Rep.eq_iff h h'

theorem Rep.forall_iff (h : Rep x y) (p : A → Prop) :
    (∀ u, p (x u)) ↔ ∀ᶠ i in (F : Filter ℕ), ∀ u, p (y i u) :=
  Ultra.Rep.forall_iff h p

theorem Rep.map (h : Rep x y) (f : A → D) :
    Rep (x.map f) (fun i => (y i).map f) :=
  Ultra.Rep.map h f

theorem Rep.pull (h : Rep x y) (a : V ⟶ U) :
    Rep ((B.upScale F w).pull a x) (fun i => B.pull (Up.run a i) (y i)) :=
  Ultra.Rep.comap h _

namespace Privacy

variable (F w)

def seqChannel (q : ℕ → B.Privacy) : (B.upScale F w).Channel where
  rel x y := ∃ u v, upPoint u = x ∧ upPoint v = y ∧
    ∀ᶠ i in (F : Filter ℕ), (q i).agree (u i) (v i)
  fwd := by
    rintro U V a _ _ ⟨u,v,rfl,rfl,h⟩
    rw [fwd_upPoint, fwd_upPoint]
    exact ⟨_,_,rfl,rfl,h.mono fun _ huv => huv.fwd _⟩
  eq_quiet := by
    rintro U hU _ _ ⟨u,v,rfl,rfl,h⟩
    apply Ultra.bit_ext
    intro b
    obtain ⟨i,hu,hv,hq,ha⟩ :=
      ((Ultra.rep_bit (l := F) b u).and ((Ultra.rep_bit b v).and
        (((Up.quiet_iff U).mp hU).and h))).exists
    exact hu.trans ((ha _ ((q i).bit_quiet hq (b i))).trans hv.symm)

def star (q : ℕ → B.Privacy) : (B.upScale F w).Privacy :=
  (seqChannel F w q).privacy

abbrev up (q : B.Privacy) : B.up.Privacy :=
  star (hyperfilter ℕ) (fun _ => 1) (fun _ => q)

end Privacy

open Privacy

theorem Rep.respects (h : Rep x y) (q : ℕ → B.Privacy) :
    (seqChannel F w q).respects x ↔ ∀ᶠ i in (F : Filter ℕ), (q i).read (y i) := by
  constructor
  · intro hx
    apply Ultra.eventually_forall_of_forall_seq
    intro u
    apply Ultra.eventually_forall_of_forall_seq
    intro v
    by_cases ha : ∀ᶠ i in (F : Filter ℕ), (q i).agree (u i) (v i)
    · filter_upwards [h u, h v] with i hu hv _
      rw [← hu, ← hv]
      exact hx _ _ ⟨u,v,rfl,rfl,ha⟩
    · rw [not_eventually, Ultrafilter.frequently_iff_eventually] at ha
      exact ha.mono fun _ hn ha => (hn ha).elim
  · rintro hr _ _ ⟨u,v,rfl,rfl,ha⟩
    obtain ⟨i,hu,hv,hi,hri⟩ := ((h u).and ((h v).and (ha.and hr))).exists
    exact hu.trans ((hri _ _ hi).trans hv.symm)

theorem Rep.read_of (h : Rep x y) (q : ℕ → B.Privacy)
    (hr : ∀ᶠ i in (F : Filter ℕ), (q i).read (y i)) :
    (Privacy.star F w q).read x :=
  ((h.respects q).mpr hr).read

theorem Rep.read (h : Rep x y) (q : ℕ → B.Privacy) :
    (Privacy.star F w q).read x ↔ Loc (fun a => ∀ᶠ i in (F : Filter ℕ),
      (q i).read (B.pull (Up.run a i) (y i))) := by
  rw [Privacy.star, Channel.read_iff]
  exact ⟨fun hx => hx.mono fun a => ((h.pull a).respects q).mp,
    fun hx => hx.mono fun a => ((h.pull a).respects q).mpr⟩

namespace Privacy

theorem star_mono {p q : ℕ → B.Privacy} (h : ∀ᶠ i in (F : Filter ℕ), p i ≤ q i) :
    star F w p ≤ star F w q := by
  refine (Channel.privacy_le ..).mpr ?_
  intro U x hx
  obtain ⟨y,hy⟩ := exists_rep x
  exact hy.read_of q ((((hy.respects p).mp hx).and h).mono fun _ hh => hh.1.mono hh.2)

variable (F w)

theorem star_inf (p q : ℕ → B.Privacy) :
    star F w (fun i => p i ⊓ q i) = star F w p ⊓ star F w q := by
  refine le_antisymm (le_inf (star_mono (Eventually.of_forall fun _ => inf_le_left))
    (star_mono (Eventually.of_forall fun _ => inf_le_right))) (le_iff.mpr ?_)
  intro U x hx
  obtain ⟨y,hy⟩ := exists_rep x
  rw [read_inf, hy.read, hy.read] at hx
  rw [hy.read]
  exact (hx.1.and hx.2).mono fun _ hh =>
    (hh.1.and hh.2).mono fun _ => (read_inf ..).mpr

theorem star_top : star F w (fun _ => (⊤ : B.Privacy)) = ⊤ := by
  apply top_unique
  refine le_iff.mpr ?_
  intro U x _
  obtain ⟨y,hy⟩ := exists_rep x
  exact hy.read_of _ (Eventually.of_forall fun _ => read_top _)

@[gcongr]
theorem up_mono {p q : B.Privacy} (h : p ≤ q) : p.up ≤ q.up :=
  star_mono (Eventually.of_forall fun _ => h)

theorem up_inf (p q : B.Privacy) : (p ⊓ q).up = p.up ⊓ q.up :=
  star_inf _ _ (fun _ => p) (fun _ => q)

theorem up_top : (⊤ : B.Privacy).up = ⊤ :=
  star_top _ _

end Privacy

end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
