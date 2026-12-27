module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Second
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! # Meridian via a small square -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient Filter _root_.Topology Topology
open scoped unitInterval

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}

/-- Free loop occurrences. -/
def Around (p : Arc x x) (q : Arc y y) : Prop :=
  ∃ s : Arc x y, p.trans s = s.trans q

lemma around_iff (p : Arc x x) (q : Arc y y) :
    Around p q ↔ ∃ s : Arc x y, p = s.trans (q.trans s.symm) := by
  refine ⟨fun ⟨s,h⟩ => ⟨s,?_⟩,?_⟩
  · rw [← trans_assoc, ← h, trans_assoc]
    simp
  · rintro ⟨s,rfl⟩
    exact ⟨s,by simp [trans_assoc]⟩

variable {p : Arc x x} {q : Arc y y} {r : Arc z z}

lemma Around.trans (h : Around p q) (k : Around q r) : Around p r := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨s.trans t,by rw [← trans_assoc,hs,trans_assoc,ht,← trans_assoc]⟩

lemma Around.cast (h : Around p q) (e : z=x) : Around (p.cast e e) q := by
  subst z
  simpa using h

lemma Around.map (h : Around p q) (f : C(X,Y)) : Around (p.map f) (q.map f) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s.map f,by rw [← map_trans,hs,map_trans]⟩


lemma around_homotopy (p : Arc x x) {f g : C(X,Y)} (F : f.Homotopy g) :
    Around (p.map f) (p.map g) := by
  refine ⟨mk (F.evalAt x),?_⟩
  induction p using Path.Homotopic.Quotient.ind
  exact Quotient.sound (Path.Homotopic.map_trans_evalAt F _)

lemma Around.trace (h : Around p q) : traceOf p = traceOf q := by
  obtain ⟨s,rfl⟩ := (around_iff ..).mp h
  rw [← trans_assoc,trace_conj]

lemma Around.refl (h : Around p (.refl y)) : p = .refl _ := by
  obtain ⟨s,rfl⟩ := (around_iff ..).mp h
  simp

lemma Around.corner (h : Around p q) {test d} {f : C(X,Y)}
    (k : Corner d f q test) : Corner d f p test := by
  refine ⟨fun t => ?_,fun n => Around.refl ((k.2 n) ▸ h)⟩
  obtain ⟨s,rfl⟩ := (around_iff ..).mp h
  have tr (a : Arc y y) : traceOf ((s.trans (a.trans s.symm)).map f) = traceOf (a.map f) :=
    (((around_iff ..).mpr ⟨s,rfl⟩).map f).trace
  obtain ⟨a,b,ha,hb,e⟩ := k.1 t
  refine ⟨_,_,(tr a).trans ha,(tr b).trans hb,?_⟩
  simpa [trans_assoc] using congrArg (fun c => s.trans (c.trans s.symm)) e
end

abbrev Rim := {p : I × I // p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

instance : CompactSpace Rim :=
  isCompact_iff_compactSpace.mp (isClosed_eq continuous_fst continuous_const |>.union <|
    isClosed_eq continuous_fst continuous_const |>.union <|
    isClosed_eq continuous_snd continuous_const |>.union <|
    isClosed_eq continuous_snd continuous_const).isCompact

namespace Rim

def start : Rim := ⟨(0,0),.inl rfl⟩
def stop : Rim := ⟨(1,1),.inr (.inl rfl)⟩
def east : Rim := ⟨(1,0),.inr (.inl rfl)⟩
def north : Rim := ⟨(0,1),.inl rfl⟩

def bottom : Path start east where
  toFun t := ⟨(t,0),by simp⟩
  source' := rfl
  target' := rfl

def right : Path east stop where
  toFun t := ⟨(1,t),by simp⟩
  source' := rfl
  target' := rfl

def left : Path start north where
  toFun t := ⟨(0,t),by simp⟩
  source' := rfl
  target' := rfl

def top : Path north stop where
  toFun t := ⟨(t,1),by simp⟩
  source' := rfl
  target' := rfl

def rim : Arc start start :=
  ((mk bottom).trans (mk right)).trans ((mk left).trans (mk top)).symm

lemma rim_trans :
    rim.trans ((mk left).trans (mk top)) = (mk bottom).trans (mk right) := by
  rw [rim, trans_assoc, symm_trans, trans_refl]

variable {X : Type} [TopologicalSpace X]

lemma cast_trans {x y z : X} (p : Arc x y) (q : Arc y z)
    {x' y' z'} (hx : x'=x) (hy : y'=y) (hz : z'=z) :
    (p.cast hx hy).trans (q.cast hy hz) = (p.trans q).cast hx hz := by
  subst x' y' z'
  simp

lemma comm (f : C(Rim,X)) (a : f start = f east) (b : f start = f north)
    (c : f start = f stop)
    (i : ∀ t, f (bottom t) = f (top t))
    (j : ∀ t, f (left t) = f (right t)) :
    let g := ((mk bottom).map f).cast rfl a
    let h := ((mk left).map f).cast rfl b
    (rim.map f).trans (h.trans g) = g.trans h := by
  intro g h
  have e : g = ((mk top).map f).cast b c :=
    congrArg mk (Path.ext (funext i))
  have d : h = ((mk right).map f).cast a c :=
    congrArg mk (Path.ext (funext j))
  conv_lhs => rw [e]
  conv_rhs => rw [d]
  unfold g h
  rw [← cast_rfl_rfl (rim.map _),cast_trans,cast_trans,cast_trans,
    ← map_trans,← map_trans,← map_trans,rim_trans]

end Rim

open Rim

structure Tile (Y : Type) [TopologicalSpace Y] [AddCommGroup Y] where
  d : Frame (Hull Y)
  e : ℝ × ℝ →+ Y
  cont : Continuous e
  ker s t : e (s,t)=0 → (∃ z : ℤ, s=z) ∧ ∃ z : ℤ, t=z
  x : e (1,0) = 0
  y : e (0,1) = 0
  hor v (p : Path v v) : (∀ t : I, p t = v + e (t,0)) → traceOf (mk p) = d.x
  ver v (p : Path v v) : (∀ t : I, p t = v + e (0,t)) → traceOf (mk p) = d.y

namespace Tile
variable {Y : Type} [TopologicalSpace Y] [AddCommGroup Y] (T : Tile Y)
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
variable {a b : X} {i : C(X,Y)} {z : Y} {r : ℝ}

def shoot (z : Y) (r : ℝ) (u : Rim) :=
  z + T.e (r * (u.1.1 - 1/2), r * (u.1.2 - 1/2))

/-- A based loop freely represented by a square. -/
def Glow (i : C(X,Y)) (z : Y) (r : ℝ) (p : Arc a a) : Prop :=
  ∃ f : C(Rim,X), (∀ u, i (f u) = T.shoot z r u) ∧ Around p (rim.map f)

lemma zero (u) : T.shoot z 0 u = z := by
  rw [shoot,zero_mul,zero_mul, show (0,0)=(0:ℝ×ℝ) from rfl,map_zero,add_zero]


variable {T} {p : Arc a a}

lemma Glow.cast (h : T.Glow i z r p) (e : b=a) : T.Glow i z r (p.cast e e) := by
  subst b
  simpa using h

lemma Glow.map (h : T.Glow i z r p) (g : C(X,Z)) (j : C(Z,Y)) (n : ℕ)
    (w : ∀ x, j (g x) = n • i x) :
    T.Glow j (n • z) (n*r) (p.map g) := by
  obtain ⟨f,u,k⟩ := h
  refine ⟨g.comp f,?_,by rw [Path.Homotopic.Quotient.map_comp]; exact k.map g⟩
  intro t
  rw [ContinuousMap.comp_apply,w,u,shoot,shoot,smul_add,← map_nsmul]
  simp only [Prod.smul_mk,nsmul_eq_mul,mul_assoc]

lemma collapse (h : T.Glow i z 0 p) (hi : Injective i) : p = .refl _ := by
  obtain ⟨f,k,hq⟩ := h
  have c (u) : f u = f start := hi (by rw [k,k,zero,zero])
  have e (q : Arc start start) : q.map f = .refl _ := by
    induction q using Path.Homotopic.Quotient.ind
    rw [← mk_map,← mk_refl]
    apply congrArg PathQ.mk
    exact Path.ext (funext fun _ => c _)
  rw [e] at hq
  exact hq.refl

lemma whole (h : T.Glow i z 1 p) (hi : Injective i) : Corner T.d i p True := by
  obtain ⟨f,k,hq⟩ := h
  refine hq.corner ⟨fun _ => ?_,by simp⟩
  have v (u) : i (f u) = i (f start) + T.e (u.1.1,u.1.2) := by
    rw [k,k,shoot,shoot,add_assoc,← map_add]
    simp [start,sub_eq_add_neg,add_comm]
  have h₁ (t) : f (bottom t) = f (top t) := by
    apply hi
    rw [v (bottom t),v (top t)]
    change _ + T.e (t,0) = _ + T.e (t,1)
    rw [show ((t:ℝ),(1:ℝ)) = ((t:ℝ),0)+(0,1) by simp, map_add,T.y,add_zero]
  have h₂ (t) : f (left t) = f (right t) := by
    apply hi
    rw [v (left t),v (right t)]
    change _ + T.e (0,t) = _ + T.e (1,t)
    rw [show ((1:ℝ),(t:ℝ)) = (0,(t:ℝ))+(1,0) by simp, map_add,T.x,add_zero]
  refine ⟨_,_,?_,?_,comm f (h₂ 0) (h₁ 0) ((h₁ 0).trans (h₂ 1)) h₁ h₂⟩
  · apply T.hor
    exact fun t => v _
  · apply T.ver
    exact fun t => v _

variable (T)

lemma avoids (hr : r ∈ Set.Ioc 0 1) (u : Rim) : T.shoot z r u ≠ z := by
  rw [Ne,shoot,add_eq_left]
  intro h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := T.ker _ _ h
  have k {s : I} {n : ℤ} (hn : r * (s - 1/2) = (n:ℝ)) : s ≠ 0 ∧ s ≠ 1 := by
    have hr₀ := hr.1
    have hr₁ := hr.2
    have l : (-1:ℝ) < n := by nlinarith [s.prop.1]
    have g : (n:ℝ) < 1 := by nlinarith [s.prop.2]
    norm_cast at l g
    obtain rfl : n = 0 := by omega
    constructor <;> rintro rfl <;> norm_num at hn <;> linarith
  rcases u.prop with e|e|e|e
  · exact (k ha).1 e
  · exact (k ha).2 e
  · exact (k hb).1 e
  · exact (k hb).2 e

variable [ContinuousAdd Y]

lemma continuous (z) : Continuous (fun a : ℝ × Rim => T.shoot z a.1 a.2) :=
  continuous_const.add (T.cont.comp (by fun_prop))

omit [AddCommGroup Y] [ContinuousAdd Y] in
lemma lift (hi : IsEmbedding i) (g : Z → Y) (hg : Continuous g)
    (h : ∀ t, g t ∈ Set.range i) :
    ∃ f : C(Z,X), ∀ t, i (f t) = g t := by
  choose f hf using h
  exact ⟨⟨f,hi.continuous_iff.mpr (by rwa [show i ∘ f = g from funext hf])⟩,hf⟩


variable {T}

lemma stretch (hi : IsEmbedding i) (h : T.Glow i z r p) {s : ℝ} (q : Path r s)
    (k : ∀ t u, T.shoot z (q t) u ∈ Set.range i) :
    T.Glow i z s p := by
  obtain ⟨f,e,hf⟩ := h
  obtain ⟨g,v⟩ := lift hi (fun a : I × Rim => T.shoot z (q a.1) a.2)
    ((T.continuous z).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun _ => k _ _)
  let j : C(Rim,X) := ⟨fun u => g (1,u), by fun_prop⟩
  let H : f.Homotopy j := ⟨g,fun x => hi.injective (by rw [e]; simpa using v (0,x)), fun _ => rfl⟩
  exact ⟨j,fun u => by simpa [j] using v (1,u),hf.trans (around_homotopy rim H)⟩

variable (T) [T1Space Y]

lemma near {w : Y} (ne : z ≠ w) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ u, T.shoot z r u ≠ w := by
  obtain ⟨s,t,op,_,m,n,k⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) isCompact_univ
    (isClosed_singleton.isOpen_compl.preimage (T.continuous z)) (by
      rintro ⟨r,u⟩ ⟨(rfl : r = 0),_⟩
      exact ne_of_eq_of_ne (T.zero u) ne)
  exact (op.eventually_mem (m rfl)).mono (fun r hr u => @k (r,u) ⟨hr,n (Set.mem_univ u)⟩)

lemma glow (hi : IsEmbedding i) [PathConnectedSpace X] (a : X) {J : Type} [Finite J]
    (ob : J → Y) (lands : ∀ y, (∀ j, y ≠ ob j) → y ∈ Set.range i) (z : Y) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Arc a a, T.Glow i z r p := by
  have k : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j u, T.shoot z r u ≠ ob j := by
    refine eventually_all.mpr fun j => ?_
    by_cases e : z=ob j
    · subst z
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] using fun _ hr => T.avoids hr
    exact (T.near e).filter_mono nhdsWithin_le_nhds
  filter_upwards [k] with r h
  obtain ⟨f,hf⟩ := lift hi (T.shoot z r)
    ((T.continuous z).comp (continuous_const.prodMk continuous_id))
    (fun u => lands _ (fun j => h j u))
  exact ⟨_,f,hf,(around_iff ..).mpr ⟨PathQ.some a _,rfl⟩⟩

lemma corner (hi : IsEmbedding i) (z w : Y)
    (lands : ∀ y, y ≠ w → y ∈ Set.range i) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {a} (p : Arc a a), T.Glow i z r p → Corner T.d i p (z=w) := by
  by_cases e : z=w
  · subst w
    simp only
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r hr a p hp
    refine whole (stretch hi hp (.segment r 1) (fun t u => lands _ (T.avoids ?_ u))) hi.injective
    rw [Path.segment_apply]
    exact (convex_Ioc ..).mapsTo_lineMap hr ⟨one_pos,le_rfl⟩ t.prop
  obtain ⟨b,c,m,n,k⟩ := exists_Icc_mem_subset_of_mem_nhds (T.near e)
  filter_upwards [mem_nhdsWithin_of_mem_nhds n] with r hr a p hp
  refine ⟨fun t => (e t).elim, fun _ =>
    collapse (stretch hi hp (.segment r 0) (fun t u => lands _ (k ?_ u))) hi.injective⟩
  rw [Path.segment_apply]
  exact (convex_Icc ..).mapsTo_lineMap hr m t.prop

end Tile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
