module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.WordSetIsolation

/-!
# Constraints on one or several ordered phases

The `Guide` sets the scene for work on a phase. It specifies context,
optional flags on this phase (ordinary? regular?), and constraints
on earlier phases (anchors). In this file:

* A special use of `Never` for regular phases: ban actual words.
* Narrowing cluster bounds by the block partition.
* Dropping anchors.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sixfold.Cut.Db
open Words

variable (d : Db)

abbrev ctx (g : G) : K := (d.guide g).1

/-! ### Guide lookup -/

theorem singleGet (g k o r)
    (h : d.guide g = (k,(o,r),0,0,0)) : d.Single g k o r := h

theorem doubleGet (g k a)
    (h : d.guide g = (k,(false,false),1,a,0)) : d.Double g k a := h

theorem tripleGet (g k a b)
    (h : d.guide g = (k,(false,false),2,a,b)) : d.Triple g k a b := h

lemma followsSingle {g k o r W θ} (s : d.Single g k o r) (f : d.fits k W)
    (ho : o = true → W.ord θ) (hr : r = true → ∃ w, W.plot θ w) :
    d.Follows g W θ := by
  constructor <;> rw [s]
  · exact f
  · exact ho
  · exact hr
  · trivial

lemma followsBasic {g k W θ} (s : d.Single g k false false)
    (f : d.fits k W) : d.Follows g W θ :=
  d.followsSingle s f (by simp) (by simp)

theorem banRegular (k g x) (s : d.Single g k true true)
    (n : d.Never g ((x,x),(x,x))) : d.Ban k x := by
  intro W h
  rintro ⟨w,hw,wx⟩
  obtain ⟨θ,ho,r⟩ := W.actual_ord hw
  apply n W θ (d.followsSingle s h (fun _ => ho) (fun _ => ⟨w,r⟩))
  have ht t : d.tether (W.plot.cl θ t) (x,x) := by
    rw [W.plot.cl_singleton r t]
    exact ⟨⟨w,rfl,wx⟩,Set.singleton_subset_iff.mpr wx⟩
  exact ⟨ht false,ht true⟩

/-! ### Block narrowing -/

lemma hit.mono {d : Db} {X x y} (h : d.hit X x)
    (sub : d.Included x y) : d.hit X y := by
  obtain ⟨w,hw,wx⟩ := h
  exact ⟨w,hw,sub wx⟩

private lemma narrow {k i u a a' W θ t}
    (iso : d.Iso k true i) (f : d.fits k W)
    (ui : d.Included u i) (m : d.Meet a i a')
    (old : d.tether (W.plot.cl θ t) (u,a)) :
    d.tether (W.plot.cl θ t) (u,a') := by
  refine ⟨old.1, ?_⟩
  change _ ⊆ d.words a'
  rw [m]
  exact Set.subset_inter old.2 (iso W θ t f (old.1.mono ui))

theorem widen (g u a v b i j a' b')
    (l : d.Iso (d.ctx g) true i) (r : d.Iso (d.ctx g) true j)
    (ui : d.Included u i) (vj : d.Included v j)
    (ml : d.Meet a i a') (mr : d.Meet b j b')
    (n : d.Never g ((u,a'),(v,b'))) :
    d.Never g ((u,a),(v,b)) :=
  fun W θ f t => n W θ f
    ⟨d.narrow l f.fits ui ml t.1, d.narrow r f.fits vj mr t.2⟩

/-! ### Anchors -/

lemma followsDouble {g k a W θ} (e : d.Double g k a) :
    d.Follows g W θ ↔ d.fits k W ∧ ∃ α, α < θ ∧ θ < α+1 ∧ d.tied W α a := by
  constructor
  · rintro ⟨f,_,_,p⟩
    rw [e] at f p
    exact ⟨f,p⟩
  · rintro ⟨f,p⟩
    constructor <;> rw [e]
    · exact f
    · simp
    · simp
    · exact p

lemma followsTriple {g k a b W θ} (e : d.Triple g k a b) :
    d.Follows g W θ ↔ d.fits k W ∧
      ∃ α β, α < β ∧ β < θ ∧ θ < α+1 ∧ d.tied W α a ∧ d.tied W β b := by
  constructor
  · rintro ⟨f,_,_,p⟩
    rw [e] at f p
    exact ⟨f,p⟩
  · rintro ⟨f,p⟩
    constructor <;> rw [e]
    · exact f
    · simp
    · simp
    · exact p

theorem dropFirst (k g h a b t)
    (e : d.Triple g k a b) (e' : d.Double h k b)
    (n : d.Never h t) : d.Never g t := by
  intro W θ w
  obtain ⟨f,α,β,ab,bt,ta,_,v⟩ := (d.followsTriple e).mp w
  exact n W θ ((d.followsDouble e').mpr ⟨f,β,bt,by linarith,v⟩)

theorem dropSecond (k g h a b t)
    (e : d.Triple g k a b) (e' : d.Double h k a)
    (n : d.Never h t) : d.Never g t := by
  intro W θ w
  obtain ⟨f,α,β,ab,bt,ta,u,_⟩ := (d.followsTriple e).mp w
  exact n W θ ((d.followsDouble e').mpr ⟨f,α,ab.trans bt,ta,u⟩)
