module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Grove
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Raven
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tech

/-!
# Holding Laurent vectors in scalar cycles

After explicit representatives over a common amount at the root x,
a finite spot equation on an edge gives a Laurent switching equation there.
Mail respects representation, and for vertex inputs a common amount
always suffices if the axes are radially regular and timing-compatible.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

/-!
## Holding Laurent vectors
-/

section

open Studio Local CMP Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B} (g : A.Billed)
  (p : ℕ) [Fact p.Prime] {I : Type} [Fintype I]
variable {X Y : Test} {x y : ℕ} {k j : Set (Paint K)} {d e : Paint K}

variable {m n : ℕ}

abbrev cedar (S : Spools R (Paint K)) (p : ℕ) [Fact p.Prime] (m : ℕ) (x : ℕ) (k) (d) :=
  (S.F (digit p m)).cap [tick K p x] k d

abbrev treeVec (B : Album S.nominal) (p : ℕ) [Fact p.Prime] (m : ℕ)
    (X : Test) (I : Type) [Finite I] := brookVec B p m X (vee p) I

/-- Hold a vector on a fan by scalar cycles in a width. -/
def Holds (h : Bower A X x k) (l : Growth x d)
    (z : I → (cedar S p m x k d).cycles 0)
    (a : treeVec B p m X I) :=
  ∀ i, leaf g p _ h l (z i) = branch B p m X (vee p) i a

/-- Assemble to a vector. -/
def graft (m) (h : Bower A X x k) (l : Growth x d) :
    (I → (cedar S p m x k d).cycles 0) →ₗ[R] treeVec B p m X I :=
  collect B p m X (vee p) ∘ₗ LinearMap.piMap (fun _ => leaf g p _ h l)

lemma holds_graft (o : B.Basic) (h : Bower A X x k) (l : Growth x d)
    (z : I → (cedar S p m x k d).cycles 0) :
    Holds g p h l z (graft g p m h l z) :=
  fun i => (branch_collect p m X (vee p) o i (fun i => leaf g p _ h l (z i))).symm

section

variable {p g} {h : Bower A X x k} {l : Growth x d}
    {z : I → (cedar S p m x k d).cycles 0}
    {a : treeVec B p m X I}

lemma Holds.raven (o : B.Basic) (b : Holds g p h l z a)
    {h' : Bower A Y y j} {l' : Growth y e} {q : Y ≤ X}
    (r : Raven g p (digit p m) h' l' h l q) :
    Holds g p h' l' (fun i => r.send.cycles 0 (z i)) ((B.plain _ q).loc _ a) := by
  intro i
  rw [r.plain,b,branch_plain o]

lemma Holds.follows (o : B.Basic) (b : Holds g p h l z a)
    {l' : Growth x e} {z' : I → (cedar S p n x k e).cycles 0}
    {a' : treeVec B p n X I}
    (b' : Holds g p h l' z' a')
    (i : n ≤ m) {c} (f : Growth x c) (ld : d ≤ c) (le : e ≤ c)
    (eq : ∀ j, ((S.F (digit p n)).capUp _ _ ld).f
          ((((S.warp p).cap _ _ _).down i).f (z j).val) =
        ((S.F (digit p n)).capUp _ _ le).f (z' j).val) :
    (B.map (digits.down p I i) X).loc _ a = a' := by
  apply branch_ext o
  intro j
  rw [branch_down o,← b' j,← b j,← leaf_down,
    ← leaf_up _ _ _ _ l f ld,← leaf_up _ _ _ _ l' f le]
  exact congrArg _ (Subtype.ext (eq j))

end

lemma holds_mark (o : B.Basic)
    (h : Bower A X x k) (l : Growth x d)
    (h' : Bower A Y y j) (q : X ≤ Y)
    (r : (S.F (digit p m)).CapTo [tick K p y] j 0 [tick K p x] k 0)
    (nd : 0 ≤ d)
    (z : I → (cedar S p m y j 0).cycles 0)
    (t : S.nominal.val (digits p m I))
    (eq : ∀ i, (z i).val = ((S.F (digit p m)).slotCap _ _ _).f
      (S.mark p I m i j t).val) :
    Holds g p h l (fun i =>
      ((S.F (digit p m)).capUp _ _ nd).cycles 0 (r.map.cycles 0 (z i)))
      (B.nomL _ X (vee p) t) := by
  intro i
  have e : z i = ((S.F (digit p m)).slotCap _ _ _).cycles 0 (S.mark p I m i j t) :=
    Subtype.ext (eq i)
  erw [leaf_up _ _ _ _ .zero, leaf_plain _ _ _ _ _ h' .zero q,
    e, leaf_mark _ _ _ o, o.plain_nomL, branch_nom o]

variable {p} {J : Type} [Fintype J]

/-- Laurent comparison from a piece-spot comparison at a common width. -/
lemma holds_eq
    (g : A.Illustrated)
    (o : B.Operates) (ink : Ink p I J) (ok : Gleaming ink m (vee p))
    {X : Fan} (h : Bower A X.test x k) (l : Growth x d)
    {y E} (hy : X.leaves = {y}) (he : turn ((X.win y).run K) = E)
    (q : X.test ≤ Y) (ey : Y.root = y)
    {a b : treeVec B p m X.test I} {c : treeVec B p m Y I}
    {t : S.nominal.val (digits p m J)}
    {z u v : I → (cedar S p m x k d).cycles 0}
    {w : J → (cedar S p m x k d).cycles 0}
    (hz : Holds g.toBilled p h l z a)
    (hu : Holds g.toBilled p h l u b)
    (hv : Holds g.toBilled p h l v ((B.plain _ q).loc _ c))
    (hw : Holds g.toBilled p h l w (B.nomL _ _ _ t))
    {L : Lit p (S.F (digit p m)) (tick K p x)} (pl : L.Placed)
    (spot : ∀ gx gy A Z, Prints m A (air ink gx gy) → Prints m Z (glow ink gx gy) →
      ∀ i, ∃ (F : GField) (U : Spot p), Face.orbit p gx ∈ U ∧
        ∃ r : (S.F (digit p m)).CapTo [tick K p x] k d [tick K p x]
            {seam x y (E.piece F (F.proj (gx * gy⁻¹)))} d,
          r.map.f ((L.capOne _ _ U.sector.ind).f
            ((z i).val + (u i).val - (∑ j, A i j • (v j).val) - (∑ j, Z i j • (w j).val))) = 0) :
    a = (B.switch (ink.a m) q).loc (vee p) c - b +
      B.flash (ink.a m) (vee p) (ink.l m) X.test x y t := by
  obtain rfl : X.test.root = x := h.root
  subst y
  refine gleam_eq o ink ok q (q.1.1 Y.rooted) b a c t ?_
  intro f _ a' b' ha hb i
  obtain ⟨F,U,onU,r,eq⟩ := spot _ _ _ _ ha hb i
  have H := leaf_spot g pl h hy he l f U onU F r
    (z i + u i - (∑ j, a' i j • v j) - (∑ j, b' i j • w j))
    (by
      simp only [AddSubgroupClass.coe_sub,
        AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul]
      exact eq)
  simp only [map_sub, map_add, map_sum, map_zsmul, hz _, hu _, hv _, hw _,
    branch_plain o.toBasic, branch_nom o.toBasic] at H
  rwa [Album.At,← sub_sub]

end

/-!
## Common amount and post
-/

section

open Studio Local Fabric
open scoped DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {k j : Set D} {d e : D} {x y : ℝ →+o D}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {s : Shader p I}
  {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} {a c : ℝ} {m : ℕ}

lemma Postage.tech
    {f : F.cap [y] j e ⟶d F.cap [x] k d} (w : Postage p f)
    {l : Lit p F y} (t : F.CapSeen y [x] k d)
    (z : F.CapTo [y] j 0 [x] k 0) (nd : 0 ≤ d)
    {ne : 0 ≤ e} {u : I → F.cap [y] j 0} {v : I → F.cap [y] j e}
    (h : s.Tech ρ a c m (l.capOne j e) (across (F.capUp _ _ ne) u) v) :
    s.Tech ρ a c m (l.capAct t) (across (F.capUp _ _ nd) (across z.map u)) (across f v) := by
  have q := F.capUpTo [x] k nd
  have eq : across q.map (across z.map u) = across f (across (F.capUp _ _ ne) u) :=
    funext fun i => (z.map_trans q _).trans (w.start ne _ (u i)).symm
  unfold capUp
  rw [eq]
  exact h.map _ _ (w.comm l t)

end

open Studio Local CMP Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B} (g : A.Billed)
  (p : ℕ) [Fact p.Prime]
variable {X Y : Test} {x y : ℕ} {k j : Set (Paint K)} {d e : Paint K}

def Ticks (x : ℕ) (e : Paint K) := ∃ w, 0 ≤ w ∧ e = tick K p x w

variable {p}

def Ticks.growth (h : Ticks p x e) : Growth x e := by
  rw [h.choose_spec.2]
  exact Growth.tick ..

lemma Ticks.nn (h : Ticks p x e) : 0 ≤ e := by
  rw [h.choose_spec.2]
  exact map_nonneg _ h.choose_spec.1

abbrev sprout (x : ℕ) := (Fan.vertex x).test

lemma sprout_bower : Bower A (sprout x) x ∅ := ⟨rfl,A.vertex_cut x⟩

/-- Choose a growth and two mail carriers. Given a floor d in x-width,
and vertex fees ticked in x,y, we ship both vertices to a common x
width at least d. -/
lemma meeting (M : Coef) (h : Bower A X x k) (l : Growth x d) (nd : 0 ≤ d)
    (qx : X ≤ sprout x) (qy : X ≤ sprout y)
    (rx : (S.F M).RadReg (tick K p x) k) (ry : (S.F M).RadReg (tick K p y) k)
    (a : (S.F M).CoTimer (tick K p x) (tick K p y) k)
    (b : (S.F M).CoTimer (tick K p y) (tick K p x) k)
    {ex ey} (tx : Ticks p x ex) (ty : Ticks p y ey) :
    ∃ w, ∃ r : Growth x w, d ≤ w ∧
      Nonempty (Raven g p M h r sprout_bower tx.growth qx) ∧
      Nonempty (Raven g p M h r sprout_bower ty.growth qy) := by
  obtain ⟨u,nu,gr⟩ := y_grant p M ry b ty.choose_spec.1
  rw [← ty.choose_spec.2] at gr
  let f := tick K p x u
  let w := d + ex + f
  have hw : d + ex ≤ w := le_add_of_nonneg_right (map_nonneg _ nu)
  have hd : d ≤ w := (le_add_of_nonneg_right tx.nn).trans hw
  have nf : f ≤ w := le_add_of_nonneg_left (add_nonneg nd tx.nn)
  have hx : ex ≤ w := (le_add_of_nonneg_left nd).trans hw
  exact ⟨w,(l.add tx.growth).add (.tick p u),hd,
    raven g p M h _ _ _ qx rx (.refl _ _ _) (.refl _ _ _) (nd.trans hd)
      tx.choose_spec.1 tx.choose_spec.2 (Set.empty_subset _) (.of_nonneg (sub_nonneg.mpr hx)),
    raven g p M h _ _ _ qy ry a b (nd.trans hd)
      ty.choose_spec.1 ty.choose_spec.2 (Set.empty_subset _) (gr.mono (sub_le_sub nf le_rfl))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
