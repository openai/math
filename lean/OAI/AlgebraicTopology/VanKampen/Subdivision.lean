module

public import OAI.AlgebraicTopology.VanKampen.Paths
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace OAI

@[expose] public section

/-!
# Subdivision on the interval

First the value along a path within one open set. Then along a continuous map of the whole
interval into the space, construct a function `I → G` parallel for the local transports.
-/

namespace AlgebraicTopology.VanKampen
noncomputable section

open Set
open scoped unitInterval
variable {X Y G : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type*} {x y : X}

scoped instance contractibleInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace (by exact ⟨0, left_mem_Icc.mpr zero_le_one⟩)

-- General subspace operations

def into (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
@[simp] lemma into_apply (U : Set X) (x : U) : into U x = x.val := rfl

-- paths staying in U

def restrictPath (p : Path x y) (U : Set X) (h : ∀ t, p t ∈ U) : Path
    (⟨x, by simpa using h 0⟩ : U) ⟨y, by simpa using h 1⟩ where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

@[simp] lemma restrictPath_val (p : Path x y) (U : Set X) (h : ∀ t, p t ∈ U) (t : I) :
    (restrictPath p U h t).val = p t := rfl

/-- The overlap condition can be expressed without inclusions or endpoint casts. -/
def AgreesOnOverlaps {U : ι → Set X} (T : ∀ i, Transport (U i) G) : Prop :=
  ∀ i j, ∀ {a b : U i} {c d : U j} (p : Path a b) (q : Path c d),
    (∀ t, (p t).val = (q t).val) → (T i).path p = (T j).path q

/-- Straight segment, degenerate and descending cases allowed. -/
def segmentPath (a b : I) : Path a b where
  toFun := Set.Icc.convexComb a b
  continuous_toFun := Set.Icc.continuous_convexComb a b
  source' := by simp
  target' := by simp

@[simp] lemma segmentPath_apply (a b t : I) : segmentPath a b t = Set.Icc.convexComb a b t := rfl
lemma segmentPath_within {a b : I} (h : a ≤ b) (t) : segmentPath a b t ∈ Icc a b :=
  ⟨Icc.le_convexComb h t, Icc.convexComb_le h t⟩

def clip (a b : I) : C(I, I) := ⟨fun t => max a (min b t), by fun_prop⟩
lemma clip_mem {a b : I} (h : a ≤ b) (t) : clip a b t ∈ Icc a b :=
  ⟨le_max_left .., max_le h (min_le_left ..)⟩
lemma clip_eq {a b t : I} (h : t ∈ Icc a b) : clip a b t = t := by
  change max a (min b t) = t; rw [min_eq_right h.2, max_eq_right h.1]

variable {a b c d r s : I}
namespace Transport
variable {U : Set X} (T : Transport U G) (p : C(I, X))

/-- Local value. Only needed with weakly increasing endpoints and image inside U. Here `U`
could also be a closed set or any set. -/
def subpathValue (h : a ≤ b) (m : MapsTo p (Icc a b) U) :=
  T.path (restrictPath ((segmentPath a b).map p.continuous) U (fun t => m (segmentPath_within h t)))

lemma subpathValue_agreesOnOverlaps {A : ι → Set X} {T : ∀ i, Transport (A i) G}
    (w : AgreesOnOverlaps T) (i j)
    (h : a ≤ b) (m n) : (T i).subpathValue p h m = (T j).subpathValue p h n := w i j _ _ (fun _ => rfl)

lemma subpathValue_via {u v : Y} (h : a ≤ b) (m : MapsTo p (Icc a b) U) (f : C(Y, U)) (q : Path u v)
    (e : ∀ t, p (segmentPath a b t) = (f (q t)).val) : T.subpathValue p h m = (T.pull f).path q :=
  T.path_congr (p := restrictPath ((segmentPath a b).map p.continuous) U _)
    (q := q.map f.continuous) (fun t => Subtype.ext (e t))

/-- Restriction with domain still the whole interval. -/
def clipped (h : a ≤ b) (m : MapsTo p (Icc a b) U) : C(I, U) where
  toFun t := ⟨p (clip a b t), m (clip_mem h t)⟩
  continuous_toFun := (p.continuous.comp (clip a b).continuous).subtype_mk _

lemma subpathValue_clipped (h : a ≤ b) (k : r ≤ s) (m : MapsTo p (Icc a b) U) (ha : a ≤ r)
    (hb : s ≤ b) (u : MapsTo p (Icc r s) U) : T.subpathValue p k u =
    (T.pull (clipped p h m)).path (segmentPath r s) := by
  apply T.subpathValue_via p ; intro t
  change p _ = p (clip _ _ _)
  rw [clip_eq (Icc_subset_Icc ha hb (segmentPath_within k t))]

/-- Invariance under a constant parameter path. -/
lemma subpathValue_const (h : a ≤ b) (m : MapsTo p (Icc a b) U) (x : X)
    (e : ∀ t ∈ Icc a b, p t = x) : T.subpathValue p h m = 1 := by
  have hx := m (left_mem_Icc.mpr h)
  change p a ∈ U at hx; rw [e a (left_mem_Icc.mpr h)] at hx
  let q : U := ⟨x, hx⟩
  rw [← path_refl T q]
  apply T.path_congr
  intro t
  exact Subtype.ext (e _ (segmentPath_within h t))

lemma subpathValue_id (m : MapsTo p (Icc a a) U) : T.subpathValue p le_rfl m = 1 := by
  apply T.subpathValue_const p _ m (p a)
  simp

lemma subpathValue_join (hab : a ≤ b) (hbc : b ≤ c) (m₁ : MapsTo p (Icc a b) U)
    (m₂ : MapsTo p (Icc b c) U) (m : MapsTo p (Icc a c) U) :
    T.subpathValue p hab m₁ * T.subpathValue p hbc m₂ = T.subpathValue p (hab.trans hbc) m := by
  rw [T.subpathValue_clipped p (hab.trans hbc) hab m le_rfl hbc,
      T.subpathValue_clipped p (hab.trans hbc) hbc m hab le_rfl,
      T.subpathValue_clipped p (hab.trans hbc) (hab.trans hbc) m le_rfl le_rfl]
  rw [← path_trans]; apply path_homotopic; apply SimplyConnectedSpace.paths_homotopic

/-- Global transports restricted to U agree with the local value. -/
lemma subpathValue_pull (S : Transport X G) (U : Set X) (h : a ≤ b) (m) :
    (S.pull (into U)).subpathValue p h m = (S.pull p).path (segmentPath a b) := by
  unfold subpathValue
  rw [path_pull, path_pull]
  apply S.path_congr; intro t; rfl

end Transport

variable {U : ι → Set X} (T : ∀ i, Transport (U i) G)
    (p : C(I, X))

/-- Parallel from `0` up to `d`; this doesn't prescribe the initial value. -/
def Parallel (k : I → G) (d : I) : Prop :=
  ∀ i {a b : I} (hab : a ≤ b) (_ : b ≤ d) (m : MapsTo p (Icc a b) (U i)),
    k a * (T i).subpathValue p hab m = k b

namespace Parallel
variable {p T}

lemma monoEnd {k : I → G} (h : Parallel T p k d) (e : c ≤ d) : Parallel T p k c :=
  fun i _ _ hab hbc m => h i hab (hbc.trans e) m

/-- Extend a parallel function one interval. -/
lemma step (w : AgreesOnOverlaps T) {k : I → G} (h : Parallel T p k a) (e : a ≤ b) (i : ι)
    (m : MapsTo p (Icc a b) (U i)) :
    ∃ l : I → G, (∀ t, t ≤ a → l t = k t) ∧ Parallel T p l b := by
  classical
  let N (t : I) (hx : t ∈ Icc a b) :=
    k a * (T i).subpathValue p hx.1 (m.mono_left (Icc_subset_Icc_right hx.2))
  let l (t : I) := if h : t ∈ Icc a b then N t h else k t
  have old {t : I} (ha : t ≤ a) : l t = k t := by
    unfold l; split_ifs with hh
    · obtain rfl := le_antisymm ha hh.1; simp [N, Transport.subpathValue_id]
    · rfl
  have new (t : I) (ha : a ≤ t) (hb : t ≤ b) : l t = N t ⟨ha, hb⟩ :=
    dite_eq_left (show t ∈ Icc a b from ⟨ha, hb⟩)
  have on_new (r s : I) (har : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) (j : ι)
      (hn : MapsTo p (Icc r s) (U j)) : l r * (T j).subpathValue p hrs hn = l s := by
    have hm := m.mono_left (Icc_subset_Icc har hs)
    rw [Transport.subpathValue_agreesOnOverlaps p w j i hrs hn hm, new r har (hrs.trans hs), new s (har.trans hrs) hs]
    dsimp only [N]
    rw [mul_assoc, Transport.subpathValue_join (m := m.mono_left (Icc_subset_Icc_right hs))]
  refine ⟨l, fun _ => old, ?_⟩
  intro j r s hrs hs hj
  rcases le_total s a with hx|hx
  · rw [old (hrs.trans hx), old hx]; apply h j
    exact hx
  rcases le_total a r with hy|hy
  · exact on_new r s hy hrs hs j hj
  · have h₁ := hj.mono_left (Icc_subset_Icc_right hx)
    have h₂ := hj.mono_left (Icc_subset_Icc_left hy)
    have hh : l r * (T j).subpathValue p hy h₁ = l a := by rw [old hy, old le_rfl, h j hy le_rfl]
    rw [← (T j).subpathValue_join p hy hx h₁ h₂ _, ← mul_assoc, hh, on_new a s le_rfl hx hs]

variable (ou : ∀ i, IsOpen (U i)) (cu : ∀ x, ∃ i, x ∈ U i)
include ou cu

lemma partition (p : C(I, X)) : ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
    ∀ n, ∃ i, MapsTo p (Icc (t n) (t (n+1))) (U i) := by
  obtain ⟨t, t0, tm, ⟨n, hn⟩, m⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (ou i).preimage p.continuous) (fun x _ => mem_iUnion.mpr (cu (p x)))
  exact ⟨t, t0, tm, ⟨n, hn n le_rfl⟩, m⟩

theorem extend (w : AgreesOnOverlaps T) (p : C(I, X)) : ∃ k : I → G, k 0 = 1 ∧ Parallel T p k 1 := by
  obtain ⟨t, e, m, ⟨n, hn⟩, q⟩ := partition ou cu p
  suffices ∀ j, ∃ k : I → G, k 0 = 1 ∧ Parallel T p k (t j) by
    simpa only [hn] using this n
  intro j; induction j with
  | zero =>
    rw [e]; refine ⟨fun _ => 1, rfl, ?_⟩
    intro _ a b hab hb hq
    obtain rfl : a = b := le_antisymm hab (hb.trans bot_le)
    rw [Transport.subpathValue_id, mul_one]
  | succ j h =>
    obtain ⟨k, k0, h⟩ := h
    obtain ⟨i, hm⟩ := q j
    obtain ⟨l, hl, he⟩ := step w h (m (Nat.le_succ j)) i hm
    exact ⟨l, (hl 0 bot_le).trans k0, he⟩

lemma uniqueOn {k l : I → G} (h : Parallel T p k d) (g : Parallel T p l d) (a : I)
    (ha : a ≤ d) (e : k 0 = l 0) : k a = l a := by
  obtain ⟨t, t0, m, ⟨n, hn⟩, q⟩ := partition ou cu p
  suffices ∀ j, k (min a (t j)) = l (min a (t j)) by
    rw [← min_eq_left (show a ≤ 1 from le_top), ← hn]
    exact this n
  intro j; induction j with
  | zero => simpa only [t0, min_eq_right (show (0 : I) ≤ a from bot_le)] using e
  | succ j eq =>
    obtain ⟨i, hi⟩ := q j
    rcases le_total a (t j) with hle|hle
    · rwa [min_eq_left (hle.trans (m (Nat.le_succ j))), ← min_eq_left hle]
    rw [min_eq_right hle] at eq
    have hrs := le_min hle (m (Nat.le_succ j))
    have hb := (min_le_left a (t (j+1))).trans ha
    have hj := hi.mono_left (Icc_subset_Icc_right (min_le_right a _))
    rw [← h i hrs hb hj, ← g i hrs hb hj, eq]

end Parallel
end
end AlgebraicTopology.VanKampen

end

end OAI
