module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P3.Jump
open BSD.Common.Hodge BSD.SharedCat FM

universe v u

variable {p : Nat.Primes} {ι κ : Type}

/-- No repetition, even in opposite orientations. -/
def Independent (a : ι → Marker.Ori) : Prop :=
  Function.Injective (fun i => (a i).marker)

/-- Pullback of regions, unit ball on added axes. -/
def Challenge.extend (e : ι → κ) (q : Challenge p ι) : Challenge p κ :=
  ({x | x ∘ e ∈ q.1 ∧ ∀ j ∉ Set.range e, ‖x j‖ ≤ 1}, q.2)

/-- Steep tests for vanishing. -/
def lowerTests (i : ι) (c : Cp p) (s : ℝ) : Set (Challenge p ι) :=
  (fun r : ℝ => ({x | (∀ j, ‖x j‖ ≤ 1) ∧ ↑r ≤ valp p (x i - c)}, r * s)) ''
    Set.Ioi 0

/-- Steep tests for bounded degree. -/
def upperTests (p : Nat.Primes) (i : ι) (s : ℝ) : Set (Challenge p ι) :=
  (fun r : ℝ => ({x | (∀ j ≠ i, ‖x j‖ ≤ 1) ∧ ↑(-r) ≤ valp p (x i)}, -r * s)) ''
    Set.Ioi 0

structure WindowData (p : Nat.Primes) (C : Type u) [Category.{v} C] where
  V : C
  /-- Duration, valuation units. Nonnegative. -/
  D : ℝ
  wt : ℝ
  /-- Ultrafilter on scale k. -/
  u : Ultrafilter ℕ
  tail : ℝ → Subobject V
  ops : Marker.Ops (Cp p) (End V)
  tube : {ι : Type} → [Finite ι] → (ι → Marker.Ori) → Set (Challenge p ι) → Subobject V

variable {C : Type u} [Category.{v} C]

namespace WindowData

variable (W : WindowData p C)

/-- Synthetic picture of a family of literal lattices. -/
def pic [Finite ι] (a : ι → Marker.Ori) (X : ℕ → Mlat p ι) : Subobject W.V :=
  W.tube a (tests W.u a X)

variable [Abelian C]

/-- Jet (vanishing subobject). -/
def jet (m : Marker.Ori) (c : Cp p) (s : ℝ) : Subobject W.V :=
  kernelSubobject (W.ops.tay m c s)

/-- Frequency subobject. -/
def freq (m : Marker.Ori) (I : NonemptyInterval ℝ) : Subobject W.V :=
  imageSubobject (W.ops.proj m I)

end WindowData

structure Window (p : Nat.Primes) (C : Type u) [Category.{v} C] [Abelian C]
    [Length C] [Length.Complete C] extends WindowData p C where
  D_nonneg : 0 ≤ D
  wt_nonneg : 0 ≤ wt
  len_V : len V = D * wt
  u_atTop : (u : Filter ℕ) ≤ atTop
  u_dvd (n : ℕ) (hn : 0 < n) : ∀ᶠ k in (u : Filter ℕ), n ∣ k

  tail_anti : Antitone tail
  size_tail (r) : size (tail r) = max (D - max r 0) 0 * wt
  tail_zero : tail 0 = ⊤
  tail_D : tail D = ⊥

  laws : ops.Laws (fun c => ‖c‖ = 1)
  repl_tail (m c I r) : (tail r).push (ops.repl m c I) ≤ tail r
  repl_cont (m c I) :
    Tendsto (fun c' => rk (ops.repl m c' I - ops.repl m c I : End V)) (𝓝 c) (𝓝 0)
  size_freq (m : Marker.Ori) {I} (h : I ≤ m.span) :
    size (toWindowData.freq m I) = I.length / m.aperture * len V

  /-- Joint detection for centers with distinct residues. -/
  crt {ι : Type} [Fintype ι] (m : Marker.Ori) (c : ι → Cp p) (d : ι → ℝ)
      (hc : ∀ i, ‖c i‖ ≤ 1) (hsep : Pairwise (fun i j => ‖c i - c j‖ = 1))
      (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ m.aperture)
      (x : El V) (hx : x ∈ toWindowData.freq m (m.head (∑ i, d i)))
      (hk : ∀ i, x ∈ toWindowData.jet m (c i) (d i)) :
    x = 0

  /-- Depth estimates for a jet match between short bands.
  Precision 1; error allowed for band lengths, testing at slope R. -/
  depth_match (m : Marker.Ori) (A B : NonemptyInterval ℝ) (c : Cp p) (v R : ℝ)
      (hA : A ≤ m.span) (h0 : A.fst = 0) (hB : B ≤ m.span)
      (hv : 0 ≤ v) (hc : valp p c = ↑v) (hR : max D v < R)
      (hsA : A.length ≤ 1) (hsB : B.length ≤ 1)
      (x y : El V) (hx : x ∈ toWindowData.freq m A) (hy : y ∈ toWindowData.freq m B)
      (hxy : x - y ∈ toWindowData.jet m c 1) (t : ℝ) (ht : t ≤ D) :
    (y ∈ tail t → x ∈ tail (min D (t + v * B.fst) - R * A.length)) ∧
    (x ∈ tail t → y ∈ tail (t - v * B.fst - R * B.length))

  tube_mono {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a)
      {S S'} (h : ∀ q ∈ S, ∃ q' ∈ S', q ≤ q') :
    tube a S' ≤ tube a S
  tube_finite {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) (S) :
    tube a S = ⨅ T, ⨅ (_ : T ⊆ S), ⨅ (_ : T.Finite), tube a T
  tube_empty {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) :
    tube a ∅ = ⊤
  tube_extend {ι κ : Type} [Finite ι] [Finite κ] (b : κ → Marker.Ori)
      (hb : Independent b) (e : ι → κ) (he : Function.Injective e) (S) :
    tube b (Challenge.extend e '' S) = tube (b ∘ e) S
  tube_unit {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) (d) :
    tube a {({x | ∀ i, ‖x i‖ ≤ 1}, d)} = tail d
  tube_lower {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) (i)
      (c : Cp p) (hc : ‖c‖ ≤ 1) (s) :
    tube a (lowerTests i c s) = toWindowData.jet (a i) c s
  tube_upper {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) (i) (s) :
    tube a (upperTests p i s) = toWindowData.jet (a i).flip 0 ((a i).aperture - s)

  repl_tube {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a)
      (S) (m : Marker.Ori) (h : ∀ i, m.marker ≠ (a i).marker) (c I) :
    (tube a S).push (ops.repl m c I) ≤ tube a S

  le_size_pic {ι : Type} [Fintype ι] {a : ι → Marker.Ori} (ha : Independent a) (X) :
    limitMass u a D X * wt ≤ size (toWindowData.pic a X)
  size_pic {ι : Type} [Fintype ι] {a : ι → Marker.Ori} (ha : Independent a)
      {X} (h : Replica u a X) :
    size (toWindowData.pic a X) = limitMass u a D X * wt
  pic_split {ι : Type} [Fintype ι] {a : ι → Marker.Ori} (ha : Independent a)
      {X Y Z} (hx : Replica u a X)
      (h : ∀ᶠ k in (u : Filter ℕ),
        cube p a k ⊓ X k = (cube p a k ⊓ Y k) ⊔ (cube p a k ⊓ Z k)) :
    toWindowData.pic a X = toWindowData.pic a Y ⊔ toWindowData.pic a Z
  pic_levels {ι : Type} [Fintype ι] {a : ι → Marker.Ori} (ha : Independent a)
      {α : Type} [Finite α] (c : α → TriTest p ι) :
    toWindowData.pic a (levels c) = tube a (Set.range fun i => (c i).q)

namespace Window

variable [Abelian C] [Length C] [Length.Complete C] (W : Window p C)

theorem tube_anti [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) :
    Antitone (W.tube a) :=
  fun _ _ h => W.tube_mono ha fun q hq => ⟨q, h hq, le_rfl⟩

theorem pic_le [Finite ι] {a : ι → Marker.Ori} (ha : Independent a)
    {X S} (h : S ⊆ tests W.u a X) :
    W.pic a X ≤ W.tube a S :=
  W.tube_anti ha h

theorem pic_mono [Finite ι] {a : ι → Marker.Ori} (ha : Independent a)
    {X Y : ℕ → Mlat p ι} (h : ∀ᶠ k in (W.u : Filter ℕ), cube p a k ⊓ X k ≤ Y k) :
    W.pic a X ≤ W.pic a Y :=
  W.pic_le ha (tests_anti h)

theorem mem_jet {m c s} {x : El W.V} :
    x ∈ W.jet m c s ↔ ap (W.ops.tay m c s) x = 0 :=
  mem_kernelSubobject ..

theorem mem_freq {m I} {x : El W.V} :
    x ∈ W.freq m I ↔ ap (W.ops.proj m I) x = x := by
  rw [WindowData.freq, mem_imageSubobject]
  refine ⟨?_, fun h => ⟨x,h⟩⟩
  rintro ⟨y,rfl⟩
  rw [← ap_comp]
  exact congrArg (fun f => ap f y) (W.laws.proj_absorb m (le_refl I))

private theorem proj_invariant (m) (S : Subobject W.V)
    (h : ∀ c J, S.push (W.ops.repl m c J) ≤ S)
    (I) : S.push (W.ops.proj m I) ≤ S := by
  have aux (d) (x : El W.V) (hx : x ∈ S) : ap (W.ops.tay m 0 d) x ∈ S :=
    mem_of_le (h 0 (m.head d)) ((mem_push ..).mpr ⟨x,hx,rfl⟩)
  refine FM.le_iff.mpr fun {y} hy => ?_
  obtain ⟨x,hx,rfl⟩ := (mem_push ..).mp hy
  rw [W.laws.proj_eq]
  change ap (_ - _ : W.V ⟶ W.V) x ∈ S
  rw [ap_sub]
  exact S.sub_mem (aux _ x hx) (aux _ x hx)

theorem proj_tail (m I r) : (W.tail r).push (W.ops.proj m I) ≤ W.tail r :=
  W.proj_invariant m _ (fun _ _ => W.repl_tail ..) I

theorem proj_tube [Finite ι] {a : ι → Marker.Ori} (ha : Independent a)
    (S) (m : Marker.Ori) (h : ∀ i, m.marker ≠ (a i).marker) (I) :
    (W.tube a S).push (W.ops.proj m I) ≤ W.tube a S :=
  W.proj_invariant m _ (W.repl_tube ha S m h) I

end Window

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
