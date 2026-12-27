module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.High

/-!
# Normalization along small clear cuts

Interface to the arithmetic limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

universe u

variable {A B : Arith} {U : Glass A} {W : Glass B}

/-- Isometric embedding of cut diagrams into an ambient. The ambient
cut `f ⊥` plays the role of zero on the diagram. -/
structure Lens (U : Glass A) (W : Glass B) where
  app : Cut U → Cut W
  dr (x y) : dirDist (app x) (app y) = dirDist x y
  top : app ⊤ = ⊤

instance : CoeFun (Lens U W) fun _ => Cut U → Cut W := ⟨Lens.app⟩

/-- Degree and slope law preserved. -/
structure Lens.Pure (f : Lens U W) : Prop where
  rat {x} : Ratl x → Ratl (f x)
  pay {x} : Ratl x → cost (f x) = cost x
  grade {x y} : Band x y → put (f x) (f y) = put x y

/-- Amplified copy of a neutral, with its diagram. -/
structure Amp (U : Glass A) (B : Arith) where
  room : Glass B
  view : Lens U room
  full : view ⊥ = ⊥
  pure : view.Pure

def ultra : Filter ℕ := Filter.hyperfilter ℕ
instance : NeBot ultra := inferInstanceAs (NeBot (Filter.hyperfilter ℕ : Filter ℕ))

/-- Normalizing scale at each index. We allow product syntax so a
passive factor for each scale can itself be chosen as a product. -/
inductive Scale
  | atom (f : ℕ → ℝ) (pos : ∀ n, 0 < f n)
  | pair (l r : Scale)

namespace Scale

def val : Scale → ℕ → ℝ
  | .atom f _ => f
  | .pair l r => fun n => l.val n * r.val n

instance : CoeFun Scale fun _ => ℕ → ℝ := ⟨val⟩
instance : Mul Scale := ⟨pair⟩

lemma pos (m : Scale) (n : ℕ) : 0 < m n := by
  induction m with
  | atom _ hp => exact hp n
  | pair _ _ hl hr => exact mul_pos hl hr

lemma mul_apply (m k : Scale) (n : ℕ) :
    (m*k : Scale) n = m n * k n := rfl

/-- Normalized convergence. -/
def Goes (m : Scale) (f : ℕ → ℝ) (r : ℝ) := Tendsto (fun n => f n / m n) ultra (𝓝 r)

end Scale

abbrev Series (U : Glass A) := ℕ → Cut U

/-- Cheap quotient kernels. -/
structure Cheap (m : Scale) (k : Series U) : Prop where
  rat : ∀ n, Ratl (k n)
  cheap : m.Goes (fun n => cost (k n)) 0

/-- A sequence of clear cuts of bounded normalized rank.
Typically a thin seam, with `m` the sequence of pulse masses. -/
structure Frame (m : Scale) (U : Glass A) where
  d : Series U
  free : ∀ n, Free (d n)
  small : ∃ r, m.Goes (fun n => size (d n)) r

/-- A radix drop taking one clear sequence **onto** another. -/
def Onto {m : Scale} {V : Glass A} (S : Frame m U) (T : Frame m V) (f : Drop U V) :=
  ∀ n, pre f (T.d n) = S.d n ⊔ pre f ⊥

/-- Realization of normalized limit comparisons. -/
class Gigs (A : Arith.{u}) where
  limit : Arith.{u}
  carrier {m} {W : Glass A} (S : Frame m W) : Glass limit
  /-- Restrict a sequence to the frame, amplify, then pass to the limit. -/
  res {m} {W : Glass A} (S : Frame m W) (x : Series W) : Cut (carrier S)
  res_bot {m} {W : Glass A} (S : Frame m W) : res S (fun _ => ⊥) = ⊥
  res_top {m} {W : Glass A} (S : Frame m W) : res S (fun _ => ⊤) = ⊤
  res_inf {m} {W : Glass A} (S : Frame m W) (x y : Series W) :
    res S (fun n => x n ⊓ y n) = res S x ⊓ res S y
  size_res {m} {W : Glass A} (S : Frame m W) (x : Series W) :
    m.Goes (fun n => size (S.d n ⊓ x n)) (size (res S x))
  cost_res {m} {W : Glass A} (S : Frame m W) (x : Series W) (r : ℝ) :
    (∀ᶠ n in ultra, Ratl (x n) ∧ cost (x n) ≤ m n * r) →
    Ratl (res S x) ∧ cost (res S x) ≤ r
  ceiling_res {m} {W : Glass A} (S : Frame m W) (x : Series W) {d y z} :
    (∀ n, Ceiling d (x n)) → UpperPart d y z →
    y ≤ res S x → z ≤ res S x
  realize_drop {m} {U V : Glass A} {S : Frame m U} {T : Frame m V}
      (f : Drop U V) (h : Onto S T f) :
    ∃ d : Drop (carrier S) (carrier T),
      ∀ x, pre d (res T x) = res S (fun n => pre f (x n))
  /-- Projection onto an amplified neutral by a cheap spectator quotient.

  The codimension hypothesis says the projected clear sequence fills
  the amplified copy of U in normalized rank. -/
  cover {m} {W U V : Glass A} (S : Frame m W)
      (f : Drop W (U ⧓ V)) (k : Series V)
      (cheap : Cheap m k)
      (unit : m.Goes (fun n => cod (k n)) 1)
      (fill : cod (res S (fun n => pre f (⊥ ⊞ₑ k n))) = dim U) :
    ∃ P : Amp U limit, ∃ d : Drop (carrier S) P.room,
      ∀ x, pre d (P.view x) = res S (fun n => pre f (x ⊞ₑ k n))

export Gigs (carrier res res_bot res_top res_inf size_res cost_res ceiling_res)

namespace Lens
variable (f : Lens U W) {x y : Cut U}

attribute [simp] top dr

@[ext] lemma ext (g : Lens U W) (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  exact Lens.mk.injEq .. |>.mpr (funext h)

@[simp] lemma le_iff : f x ≤ f y ↔ x ≤ y := by
  rw [← dirDist_eq_zero,dr,dirDist_eq_zero]

lemma mono (h : x ≤ y) : f x ≤ f y := f.le_iff.mpr h

@[simp] lemma cod_eq (x) : cod (f x) = cod x := by
  simpa using f.dr ⊤ x

lemma size_eq (h : f ⊥ = ⊥) (x) : size (f x) = size x := by
  simpa only [h,dirDist_bot] using f.dr x ⊥

lemma sup (x y) : f (x ⊔ y) = f x ⊔ f y := by
  refine (cod_eq_of_le (sup_le (f.mono le_sup_left) (f.mono le_sup_right)) ?_).symm
  apply le_of_eq
  have h := f.dr x y
  rw [dirDist_cod,dirDist_cod,f.cod_eq] at h
  rw [f.cod_eq]
  exact sub_right_inj.mp h

lemma inf (x y) : f (x ⊓ y) = f x ⊓ f y := by
  refine cod_eq_of_le (le_inf (f.mono inf_le_left) (f.mono inf_le_right)) ?_
  apply ge_of_eq
  have h := f.dr x y
  rw [dirDist_cod',dirDist_cod',f.cod_eq] at h
  rw [f.cod_eq]
  exact sub_left_inj.mp h

lemma continuous : Continuous f.app :=
  (isometry_iff_dist_eq.mpr fun _ _ => by simp [dist_eq_dirDist_add]).continuous

variable {Z : Glass B}

def through (g : Drop Z W) : Lens U Z where
  app x := pre g (f x)
  dr x y := by simp
  top := by simp

@[simp] lemma through_app (g : Drop Z W) (x) : f.through g x = pre g (f x) := rfl

namespace Pure

variable {f}

lemma band (p : f.Pure) (h : Band x y) : Band (f x) (f y) :=
  ⟨p.rat h.lo,p.rat h.hi,f.mono h.le⟩

lemma through (p : f.Pure) (g : Drop Z W) : (f.through g).Pure where
  rat hx := (p.rat hx).pre g
  pay hx := (cost_pre g (p.rat hx)).trans (p.pay hx)
  grade h := (put_pre g (p.band h).hi (p.band h).le).trans (p.grade h)

lemma free (p : f.Pure) (hx : Free x) : Free (f x) :=
  ⟨p.rat hx.rat,(p.pay hx.rat).trans hx.cost_zero⟩

lemma upper (p : f.Pure) {d} (h : UpperPart d x y) :
    UpperPart d (f x) (f y) :=
  h.transfer (p.band h.toBand) (p.grade h.toBand)

end Pure
end Lens

lemma ultra_le : ultra ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact hyperfilter_le_cofinite

namespace Scale

variable {m k : Scale} {f g : ℕ → ℝ} {r s : ℝ}

namespace Goes

lemma lim (h : m.Goes f r) : Tendsto (fun n => f n / m n) ultra (𝓝 r) := h

lemma congr (h : m.Goes f r) (e : f =ᶠ[ultra] g) : m.Goes g r :=
  h.lim.congr' (e.mono fun _ i => congrArg (· / _) i)

lemma le (h : m.Goes f r) (i : m.Goes g s) (j : ∀ᶠ n in ultra, f n ≤ g n) : r ≤ s :=
  le_of_tendsto_of_tendsto h.lim i.lim
    (j.mono fun n i => div_le_div_of_nonneg_right i (m.pos n).le)

lemma eq (h : m.Goes f r) (i : m.Goes f s) : r = s := tendsto_nhds_unique h.lim i.lim

lemma add (h : m.Goes f r) (i : m.Goes g s) :
    m.Goes (fun n => f n + g n) (r+s) := by simpa only [Goes,add_div] using h.lim.add i.lim

lemma sub (h : m.Goes f r) (i : m.Goes g s) :
    m.Goes (fun n => f n - g n) (r-s) := by simpa only [Goes,sub_div] using h.lim.sub i.lim

lemma mul (h : m.Goes f r) (i : k.Goes g s) :
    (m*k : Scale).Goes (fun n => f n * g n) (r*s) := by
  simpa only [Goes,mul_apply,← div_mul_div_comm] using h.lim.mul i.lim

lemma const_mul (a : ℝ) (h : m.Goes f r) :
    m.Goes (fun n => a*f n) (a*r) := by simpa only [Goes,mul_div_assoc] using h.lim.const_mul a

lemma mul_const (h : m.Goes f r) (a : ℝ) :
    m.Goes (fun n => f n*a) (r*a) := by simpa only [mul_comm a] using h.const_mul a

lemma squeeze {v : ℕ → ℝ} (h : m.Goes f r) (i : m.Goes g r)
    (j : ∀ᶠ n in ultra, f n ≤ v n ∧ v n ≤ g n) :
    m.Goes v r :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' h.lim i.lim
    (j.mono fun n hn => div_le_div_of_nonneg_right hn.1 (m.pos n).le)
    (j.mono fun n hn => div_le_div_of_nonneg_right hn.2 (m.pos n).le)

end Goes

lemma goes_zero (m : Scale) : m.Goes (fun _ => 0) 0 := by
  simp only [Goes,zero_div]
  exact tendsto_const_nhds

lemma goes_self (m : Scale) : m.Goes m 1 := by
  simp only [Goes,div_self (m.pos _).ne']
  exact tendsto_const_nhds

end Scale

variable {m : Scale}

lemma Cheap.of_free {k : Series U} (h : ∀ n, Free (k n)) : Cheap m k :=
  ⟨fun n => (h n).rat,m.goes_zero.congr (Eventually.of_forall fun n => (h n).cost_zero.symm)⟩

namespace Frame
variable [Gigs A] (S : Frame m U)

lemma goes : m.Goes (fun n => size (S.d n)) (dim (carrier S)) := by
  simpa [res_top] using size_res S (fun _ => ⊤)

lemma dr (x y : Series U) :
    m.Goes (fun n => dirDist (S.d n ⊓ x n) (y n))
      (dirDist (res S x) (res S y)) := by
  simpa only [dirDist, res_inf, inf_assoc] using
    (size_res S x).sub (size_res S (fun n => x n ⊓ y n))

lemma cod_res (x : Series U) :
    m.Goes (fun n => dirDist (S.d n) (x n)) (cod (res S x)) := by
  simpa [res_top] using S.dr (fun _ => ⊤) x

lemma le_res {x y : Series U} (h : ∀ᶠ n in ultra, S.d n ⊓ x n ≤ y n) :
    res S x ≤ res S y :=
  dirDist_nonpos.mp ((S.dr x y).le m.goes_zero <| h.mono fun _ => dirDist_nonpos.mpr)

lemma mono {x y : Series U} (h : ∀ᶠ n in ultra, x n ≤ y n) :
    res S x ≤ res S y :=
  S.le_res (h.mono fun _ i => inf_le_right.trans i)

end Frame

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
