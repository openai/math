module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Pool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Reel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier.Key.Peak

/-!
# Camera from initial row data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped FastTower FastRoll
open Mobile

variable [Fintype I]
variable {J : Finset ℝ} {s t : Faces J} {i j : ℝ}
variable {W V : Coloring} {a b : ℝ → Tile p W}

-- allowing uniform ambient assumptions

variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Abelian C] [SubobjectComplete C] [LengthInf C]

variable {τ : Prop} {Z : C} {U : Atelier J p}
variable {A : U.Key s} {B : U.Key t}
variable (N : Negative J I p τ Z)

namespace Negative

variable {P Q : Runs I p}

abbrev pencil (A : U.Key s) (i : ℝ) : Cut Seam :=
  ⟨A.edge i,(A.edge_ok i).nn⟩

abbrev stroke (A : U.Key s) (i : ℝ) : Cut (T I p) :=
  seamCut (N.axis i) (N.axis (prong s)) (pencil A i)

lemma stroke_internal (hi : Outer s i) :
    Internal (N.axes s) (N.stroke A i) :=
  Internal.edge (N.here hi.1) (N.here (prong_mem s))

abbrev blot (A : U.Key s) (P : Runs I p) (i) :=
  N.roll.ideal P N.D (N.stroke A i)

/-- Sum of the spoke ideals. -/
def fuzz (A : U.Key s) (P : Runs I p) : Subobject (N.X P) :=
  ⨆ i, ⨆ (_ : Outer s i), N.blot A P i

lemma fuzz_le {S : Subobject (N.X P)} :
    N.fuzz A P ≤ S ↔ ∀ i, Outer s i → N.blot A P i ≤ S := by
  simp [fuzz]

lemma blot_fuzz (hi : Outer s i) : N.blot A P i ≤ N.fuzz A P :=
  N.fuzz_le.mp le_rfl i hi

lemma fuzz_push (f : N.X P ⟶ N.X Q)
    (h : ∀ i, Outer s i → (N.blot A P i).push f ≤ N.blot A Q i) :
    (N.fuzz A P).push f ≤ N.fuzz A Q := by
  simp only [fuzz, Subobject.push_iSup]
  exact iSup_mono fun i => iSup_mono (h i)

lemma fuzz_forward (e : P ≤ Q) : (N.fuzz A P).push (N.r e) ≤ N.fuzz A Q :=
  N.fuzz_push _ fun _ _ => N.roll.forward ..

variable {α β : Tag p W s}

lemma fuzz_fire (f : N.B.Op) (h : P ≤ Q) :
    (N.fuzz A _).push (N.fire f h) ≤ N.fuzz A _ := by
  rw [fire,Subobject.push_comp]
  exact (Subobject.push_mono _ (N.fuzz_push _ fun _ _ => (f.roll τ).ideal ..)).trans
    (N.fuzz_forward _)

variable [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] [AB5OfSize.{0,0} C]

abbrev shine (α : Tag p W s) : N.X (N.shardRow α) ⟶ N.X (N.full s) :=
  N.split.beam (N.base.good _) α

lemma shine_fuzz (α : Tag p W s) :
    (N.fuzz A _).push (N.shine α) ≤ N.fuzz A _ :=
  N.fuzz_push _ (fun _ hi => N.split.beam_push _ α (N.stroke_internal hi))

omit [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] [AB5OfSize.{0,0} C] in
lemma shard_at [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] [AB5OfSize.{0,0} C]
    (α : Tag p W s) (hi : i ∈ s.val) :
    (N.shardRow α).d (N.axis i) = (α.loc i).event :=
  (N.mask_at _ hi).trans (α.mask_event hi)

lemma shard_miss (hi : Outer s i)
    (h : Miss (α.loc i).hull (α.loc (prong s)).hull (A.edge i)) :
    N.fuzz A (N.shardRow α) = ⊤ := by
  have e : N.blot A (N.shardRow α) i = ⊤ :=
    N.sound.roll_miss (N.base.good _) (N.here hi.1) (N.here (prong_mem _))
      (N.ne hi.1 (prong_mem _) hi.2)
      (N.shard_at α hi.1) (N.shard_at α (prong_mem _)) (A.edge_ok i).compact h
  exact top_unique (e.ge.trans (N.blot_fuzz hi))

/-- A thin window keeps all sufficiently deep radial kernels in its ideal. -/
lemma line_blot (h : A.Fit a) (hi : Outer s i) :
    ∃ r, 0 ≤ r ∧ N.line s a i (prong s) r ≤ N.blot A (N.atRow s a) i := by
  obtain ⟨r,k⟩ := h.thin hi
  refine ⟨max r 0,le_max_right ..,?_⟩
  exact N.sound.dust_thin (N.base.good _) (N.here hi.1) (N.here (prong_mem _))
    (N.ne hi.1 (prong_mem _) hi.2)
    (N.event_at hi.1) (N.event_at (prong_mem _))
    (A.edge_ok i).compact (k.mono (le_max_left ..))

lemma lock_fuzz (h : A.Fit a) :
    ∃ d, N.lock s a d ≤ N.fuzz A (N.atRow s a) := by
  have hr := prong_mem s
  have leaf {i} (hi : Outer s i) :
      ∃ r, 0 ≤ r ∧ N.line s a i (prong s) r ≤ N.fuzz A (N.atRow s a) :=
    let ⟨r,t,k⟩ := N.line_blot h hi
    ⟨r,t,k.trans (N.blot_fuzz hi)⟩
  apply N.deep
  intro i hi j hj n
  obtain rfl|ni := eq_or_ne i (prong s)
  · obtain ⟨r,_,k⟩ := leaf ⟨hj,n.symm⟩
    exact ⟨r,N.B.dust_swap.le.trans k⟩
  obtain ⟨r,tr,k⟩ := leaf ⟨hi,ni⟩
  obtain rfl|nj := eq_or_ne j (prong s)
  · exact ⟨r,k⟩
  obtain ⟨r',tr',k'⟩ := leaf ⟨hj,nj⟩
  exact ⟨_, (N.sound.dust_triangle (N.base.good _)
    (N.here hi) (N.here hj) (N.here hr)
    (N.ne hi hj n) (N.ne hi hr ni) (N.ne hj hr nj)
    (N.event_at hr) tr tr').trans (sup_le k k')⟩

lemma fuzz_lock (hw : U.Allows W) (s : Faces J) (a : ℝ → Tile p W) (d : Wind I) :
    ∃ A : U.Key s, A.Center a ∧ N.fuzz A (N.atRow s a) ≤ N.lock s a d := by
  obtain ⟨A,h,k⟩ := Atelier.Key.centered hw s a (fun i => N.sum a d i (prong s))
  refine ⟨A,h,N.fuzz_le.mpr (fun i hi => ?_)⟩
  exact (N.sound.dust_thick (N.base.good _) (N.here hi.1) (N.here (prong_mem _))
    (A.edge_ok i).compact (k i)).trans (N.line_lock hi.1 (prong_mem _) hi.2)

abbrev camera : Camera J I p Z where
  toLayout := N.toLayout
  X := N.X
  r := N.r
  r_id _ := N.roll.tr_id ..
  Op := N.B.Op
  fire := N.fire
  fire_two := N.fire_two
  fire_one := N.fire_one
  entry := N.entry
  entry_r := N.entry_r
  shutter := N.shutter
  stable := N.stable
  fly_fit := N.fly_fit
  agree _ _ _ _ h := N.lock_anti (fun i k => (h i k).ge)
  shine := N.shine
  shine_spot _ := N.split.beam_spot ..
  shine_zero e := N.split.beam_zero _ e
  total_beam := N.split.total_beam ..
  fuzz := N.fuzz
  fuzz_fire := N.fuzz_fire
  shine_fuzz := N.shine_fuzz
  fuzz_miss h k := h.lift _ (fun _ hi e => k (N.shard_miss hi e))
  lock_fuzz := N.lock_fuzz
  fuzz_lock := N.fuzz_lock

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
