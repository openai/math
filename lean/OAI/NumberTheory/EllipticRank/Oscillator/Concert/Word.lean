module
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Keys
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Leaf

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

open Stove

/-- Admissible: can fit short sampler into stabilization depth,
and each channel qualifies. -/
structure Works (d : ℕˢ) (k : Keys E) : Prop where
  fit : d + snip ≤ short
  ok (j : ℕˢ) : j < 2^d → Tuneful (k j)

/-- Keyed throughout on X. -/
def Hears (d : ℕˢ) (k : Keys E) (X : Packet E ⟶ᵢ B) : Prop :=
  ∀ j < 2^d, Keyed X (k j)

theorem Works.size (w : Works d k) : d ≤ short :=
  le_trans (by standardize; omega) w.fit

theorem Works.full (w : Works d k) : d ≤ full := w.size.trans short_full

theorem Works.joint (w : Works d k) (v : Works d l) : Works d (jointKeys k l) :=
  ⟨w.fit,fun j h => by rw [jointKeys_val]; exact (w.ok j h).prod (v.ok j h)⟩

theorem Hears.of (a : Hears d k X) (f : hFactors X Y) : Hears d k Y :=
  fun j h => (a j h).of f

theorem Hears.joint (a : Hears d k X) (b : Hears d l X) :
    Hears d (jointKeys k l) X :=
  fun j h => by rw [jointKeys_val]; exact (a j h).prod (b j h)

open Arena.Pt

theorem near_bake [Oven V] {f g : ℕˢ → V.Pt} {s : Scale} (a : d ≤ full)
    (lf : Legal f) (lg : Legal g) (h : ∀ j < 2^d, (f j).Near s (g j)) :
    (bake d f).Near s (bake d g) := by
  obtain ⟨j,hj,e⟩ := worse_d a lf lg
  rtrop [h j hj,d_nonneg (bake d f) (bake d g)]

namespace Console

variable (c : Console E V)

/-- Channel word point: midpoint tree over the leaf points
(which themselves use the *long* sampler, atop this Console's center). -/
def word (d : ℕˢ) (k : Keys E) := bake d fun j => c.leaf (k j)

variable [Oven V]

@[legal] theorem legal_word : Legal c.word := by unfold word; legal

theorem word_mod (w : Works d k) :
    songS.Mod ((c.word d k).d c.center).val := by
  obtain ⟨j,hj,e⟩ := worse_d w.full
    (f:=fun j => c.leaf (k j)) (g:=fun _ => c.center)
    (by legal) (by legal)
  rw [bake_const w.full] at e
  change (c.word d k).d c.center ≤ _ at e
  have u := w.ok j hj
  rtrop [d_nonneg (c.word d k) c.center,c.leaf_le u,u.gentle]

theorem words_mod (w : Works d k) {e} (v : Works e l) :
    songS.Mod ((c.word d k).d (c.word e l)).val := by
  rtrop [c.word_mod w,c.word_mod v,d_triangle (c.word d k) c.center (c.word e l),
    d_comm c.center (c.word e l), d_nonneg (c.word d k) (c.word e l)]

theorem match_word {s : Scale} (lo : songS ≤ s) (hi : s ≤ sampleS)
    (w : Works d k) (v : Works d l)
    (h : ∀ j < 2^d, Relates s (k j) (l j)) :
    (c.word d k).Near s (c.word d l) :=
  near_bake w.full (by legal) (by legal) fun j hj =>
    c.leaf_near (w.ok j hj) (v.ok j hj) (by trop [(w.ok j hj).gentle])
      (by trop) hi (h j hj)

theorem word_congr (h : ∀ j < 2^d, k j = l j) :
    c.word d k = c.word d l :=
  bake_congr (by legal) (by legal) (fun j hj => by rw [h j hj])
