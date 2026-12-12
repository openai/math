import OAI.Geometry.ExoticSphere.Annulus.DigonRigidity
import OAI.Geometry.Skein.SignedDisk.LeastDegree

/-!
Represent a pairing of ordered boundary points by a circle-free planar web and compute its degree
cost.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Annulus.ParallelCores.PlanarLines
open Function Set Skein.SignedDisk.WebSector
open Skein.BoundaryWord (SymmetricGroupThree)
open scoped Classical

variable {F C : Type} {a b : BoundaryDegree}

def PreservesLabelOn (m : Pairing F) (S : Set F) (p : F → C) :=
  ∀ x ∈ S, p (m.mate x) = p x

def WebColors (w e : List F) {x : Web a b} (s : x.Coloring C) (c : F → C) :=
  leftBoundary s = w.map c ∧ rightBoundary s = e.map c

structure RealizesMatching (m : Pairing F) (w e : List F) (x : Web a b) : Prop where
  thin : CircleFree x
  colors (p : F → Bool) :
    (∃ s : x.BinaryColoring, WebColors w e s p) ↔ PreservesLabelOn m {i | i ∈ w ++ e} p

variable {m : Pairing F} {w e : List F} {x : Web a b}

theorem RealizesMatching.lengths (r : RealizesMatching m w e x) :
    w.length = a.size ∧ e.length = b.size := by
  obtain ⟨s, h, j⟩ := (r.colors fun _ => true).mpr (fun _ _ => rfl)
  exact ⟨by simpa [leftBoundary_length] using congrArg List.length h.symm,
    by simpa [rightBoundary_length] using congrArg List.length j.symm⟩

theorem exists_boundaryColoring {l : List F} (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (xs : List C) (len : l.length = xs.length) :
    ∃ c : F → C, xs = l.map c := by
  have h i : l.idxOf i < xs.length :=
    len ▸ List.idxOf_lt_length_iff.mpr (all i)
  refine ⟨fun i => xs[l.idxOf i]'(h i), List.ext_getElem (by simp [len]) fun i h1 h2 => ?_⟩
  rw [List.getElem_map]
  simp [nd.idxOf_getElem]

theorem exists_twoBoundaryColoring (nd : (w++e).Nodup) (all : ∀ i, i ∈ w++e)
    (xs ys : List C) (hw : w.length = xs.length) (he : e.length = ys.length) :
    ∃ c : F → C, xs = w.map c ∧ ys = e.map c := by
  obtain ⟨c, h⟩ := exists_boundaryColoring nd all (xs++ys) (by simp [hw, he])
  rw [List.map_append] at h
  exact ⟨c, List.append_inj h (by simp [hw])⟩

theorem RealizesMatching.exists_boundaryColoring (r : RealizesMatching m w e x) (nd : (w++e).Nodup)
    (all : ∀ i, i ∈ w++e) (s : x.Coloring C) : ∃ c, WebColors w e s c :=
  exists_twoBoundaryColoring nd all _ _
    (by rw [r.lengths.1, leftBoundary_length]) (by rw [r.lengths.2, rightBoundary_length])

theorem RealizesMatching.exists_webIso {y : Web a b} (rx : RealizesMatching m w e x)
    (ry : RealizesMatching m w e y)
    (nd : (w++e).Nodup) (all : ∀ i, i ∈ w++e) : Nonempty (WebIso x y) := by
  refine ⟨circleFreeWebIso rx.thin ry.thin fun s => ?_⟩
  obtain ⟨c, h⟩ := rx.exists_boundaryColoring nd all s
  obtain ⟨t, k⟩ := (ry.colors c).mpr ((rx.colors c).mp ⟨s, h⟩)
  exact ⟨t, (aligned_iff ..).mpr ⟨h.1.trans k.1.symm, h.2.trans k.2.symm⟩⟩

def SeparatesPairs (m : Pairing F) (c : F → C) :=
  ∀ i j, c j = c i ↔ j = i ∨ j = m.mate i

def Planar (m : Pairing F) (w e : List F) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (c : F → C),
    SeparatesPairs m c ∧ BoundaryConstraint (w.map c) (e.map c) ∧
      PreservesAlternation SymmetricGroupThree (w.map c) (e.map c)

lemma SeparatesPairs.colors {c : F → C} (ic : SeparatesPairs m c)
    (stable : MapsTo m.mate {i | i ∈ w++e} {i | i ∈ w++e})
    {s : x.Coloring C} (ps : UniversalColoring s) (foot : WebColors w e s c) (p : F → Bool) :
    (∃ u : x.BinaryColoring, WebColors w e u p) ↔ PreservesLabelOn m {i | i ∈ w ++ e} p := by
  have iff (f : C → Bool) :
      WebColors w e (s.recolor f) p ↔ ∀ i ∈ w++e, f (c i) = p i := by
    simp [WebColors, leftBoundary_colorMap, rightBoundary_colorMap, foot.1, foot.2,
        List.map_inj_left, or_imp, forall_and]
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨f, rfl⟩ := (ps Bool).2 u
    intro i hi
    rw [← (iff _).mp h _ (stable hi), ← (iff _).mp h _ hi, (ic _ _).mpr (.inr rfl)]
  intro hp
  let f := fun col => decide (∃ i, c i = col ∧ p i = true)
  refine ⟨_, (iff f).mpr fun i hi => Bool.eq_iff_iff.mpr ?_⟩
  dsimp only [f]
  rw [ decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨i, rfl, h⟩⟩
  rintro ⟨j, h, g⟩
  rcases (ic i j).mp h with rfl|rfl
  · exact g
  exact (hp i hi).symm.trans g

private lemma inh {y : Web a b} (h : ExtendsColors x y) {p : F → Bool}
    (g : ∃ s : x.BinaryColoring, WebColors w e s p) : ∃ s : y.BinaryColoring, WebColors w e s p := by
  obtain ⟨s, h₁, h₂⟩ := g
  obtain ⟨t, ht⟩ := h s
  rw [aligned_iff] at ht
  exact ⟨t, ht.1.symm.trans h₁, ht.2.symm.trans h₂⟩

theorem Planar.realizesMatching (h : Planar m w e)
    (stable : MapsTo m.mate {i | i ∈ w++e} {i | i ∈ w++e})
    (hw : w.length = a.size) (he : e.length = b.size) (ok : a.charge = b.charge) :
    ∃ x : Web a b, RealizesMatching m w e x := by
  obtain ⟨C, t, c, hc, k, p⟩ := h
  obtain ⟨z, s, g, j, l, _⟩ := k.web p (by simpa) (by simpa) ok 1
  refine ⟨_, z.underlyingMatching.circleFree, fun q => ?_⟩
  rw [← hc.colors stable g ⟨j, l⟩]
  exact ⟨inh (extendsColors_iff.mpr z.underlyingMatching.root_web),
      inh (extendsColors_iff.mpr z.underlyingMatching.root_web.symm)⟩

theorem find_profile [Fintype C] {c : F → C} {s : x.Coloring C} (ps : UniversalColoring s)
    (foot : WebColors w e s c) (nd : (w++e).Nodup) (all : ∀ i, i ∈ w++e) :
    ∃ m, SeparatesPairs m c := by
  have pairs (i : F) : ∃ j, j ≠ i ∧ ∀ k, c k = c i ↔ k = i ∨ k = j := by
    let f := fun t => if t = c i then (1 : ℤ) else 0
    let T := {j ∈ (w++e).toFinset | c j = c i}
    have mem j : j ∈ T ↔ c j = c i :=
      Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.mpr (all j)))
    have pos : 0 < T.card := Finset.card_pos.mpr ⟨i, (mem i).mpr rfl⟩
    have count : weightSum f (leftBoundary s) + weightSum f (rightBoundary s) = T.card := by
      rw [foot.1, foot.2, ← weightSum_append, ← List.map_append, weightSum, List.map_map,
          ← List.sum_toFinset _ nd]
      exact Finset.sum_boole (fun j => c j = c i) _
    have ub := ps.boundaryConstraint.twice f (by intro; dsimp only [f]; split <;> simp)
    rw [count, show ∑ t, f t = 1 by simp [f]] at ub
    rw [balancedCount] at count
    obtain ⟨j, k, h, hT⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases (mem i).mpr rfl with rfl|rfl
    · exact ⟨_, h.symm, fun v => (mem v).symm⟩
    · exact ⟨_, h, fun v => (mem v).symm.trans or_comm⟩
  choose f g h using pairs
  have inv : Involutive f := fun i =>
    (((h (f i) i).mp ((h i _).mpr (.inr rfl)).symm).resolve_left (g i).symm).symm
  exact ⟨⟨f, inv, g⟩, h⟩

theorem present (nd : (w++e).Nodup) (all : ∀ i, i ∈ w++e)
    (hw : w.length = a.size) (he : e.length = b.size) (hx : CircleFree x) :
    ∃ m, Planar m w e ∧ RealizesMatching m w e x := by
  obtain ⟨C, t, s, ps⟩ := exists_universalColoring x.diagram
  obtain ⟨c, foot⟩ : ∃ c : F → C, WebColors w e s c :=
    exists_twoBoundaryColoring nd all _ _ (by rw [leftBoundary_length, hw]) (by rw [rightBoundary_length, he])
  obtain ⟨m, hm⟩ := find_profile ps foot nd all
  refine ⟨m, ⟨_, t, c, hm, ?_⟩, hx, hm.colors (fun _ _ => all _) ps foot⟩
  rw [←foot.1, ←foot.2]
  exact ⟨ps.boundaryConstraint, preservesAlternation_planar x.planar s⟩

structure Clip (S : Set F) (w W : List F) where
  pre : List F
  post : List F
  eqn : W = pre ++ w ++ post
  inside : ∀ i ∈ w, i ∈ S
  outside : ∀ i ∈ pre++post, i ∉ S

namespace Clip
variable {S : Set F} {W E : List F} {G : Type} [Group G]
variable (u : Clip S w W) (v : Clip S e E)

lemma mass_le (u : Clip S w W) (c : F → C) (p : C → ℤ) (hp : ∀ t, 0 ≤ p t) :
    weightSum p (w.map c) ≤ weightSum p (W.map c) := by
  have non (l : List F) : 0 ≤ weightSum p (l.map c) :=
    List.sum_nonneg fun t ht => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht; apply hp
  rw [u.eqn, List.map_append, List.map_append, weightSum_append, weightSum_append]
  exact le_trans (le_add_of_nonneg_left (non _)) (le_add_of_nonneg_right (non _))

private lemma vanishes (l : List F) (f : F → G) (d : Bool)
    (h : ∀ i ∈ l, f i = 1) : alternatingProd d (l.map f) = 1 := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, alternatingProd, h x (.head ..), ih]
    · simp
    · exact fun i hi => h i (.tail _ hi)

lemma cut (u : Clip S w W) (c : F → C) (f g : C → G)
    (inS : ∀ i ∈ S, g (c i) = f (c i)) (outS : ∀ i ∉ S, g (c i) = 1) :
    alternatingProd (decide (u.pre.length % 2 = 0)) ((W.map c).map g) =
      alternatingProd true ((w.map c).map f) := by
  obtain ⟨p, q, rfl, inP, outP⟩ := u
  rw [List.map_map, List.map_map, List.map_append, List.map_append,
    alternatingProd_append, alternatingProd_append, vanishes p, vanishes q, one_mul, mul_one,
    List.length_map]
  · rw [(List.map_inj_left (l := w) (f := g ∘ c) (g := f ∘ c)).mpr
      (fun i hi => inS i (inP i hi))]
    congr 1
    dsimp
    split <;> simp_all only [decide_true, decide_false, Bool.not_false]
  · exact fun i hi => outS i (outP i (List.mem_append.mpr (.inr hi)))
  · exact fun i hi => outS i (outP i (List.mem_append.mpr (.inl hi)))

lemma restrict {c : F → C} (ic : SeparatesPairs m c)
    (stable : MapsTo m.mate S S) (parity : u.pre.length % 2 = v.pre.length % 2)
    (t : PreservesAlternation G (W.map c) (E.map c)) : PreservesAlternation G (w.map c)
      (e.map c) := by
  intro f
  let g := fun col => if col ∈ c '' S then f col else 1
  have inside i (h : i ∈ S) : g (c i) = f (c i) := ite_eq_left (mem_image_of_mem _ h)
  have outside i (h : i ∉ S) : g (c i) = 1 := by
    refine ite_eq_right ?_
    rintro ⟨j, hj, hc⟩
    rcases (ic j i).mp hc.symm with rfl|rfl
    · exact h hj
    · exact h (stable hj)
  rw [← u.cut c f g inside outside, ← v.cut c f g inside outside, parity]
  exact t.any _ _

end Clip

theorem Planar.clip {S : Set F} {W E : List F} (h : Planar m W E)
    (u : Clip S w W) (v : Clip S e E) (stable : MapsTo m.mate S S)
    (parity : u.pre.length % 2 = v.pre.length % 2) : Planar m w e := by
  obtain ⟨C, t, c, ic, k, p⟩ := h
  exact ⟨_, t, c, ic, ⟨u.restrict v ic stable parity k.tally, fun f hf =>
    (add_le_add (u.mass_le c f hf) (v.mass_le c f hf)).trans (k.twice f hf)⟩,
    u.restrict v ic stable parity p⟩

/-! ## Reading loop counts -/

structure CompleteOrder (w e : List F) : Prop where
  nodup : (w++e).Nodup
  all : ∀ i, i ∈ w++e

lemma CompleteOrder.fixed (h : CompleteOrder w e) (m : Pairing F) (p : F → C) :
    PreservesLabelOn m {i | i ∈ w++e} p ↔ Fixed m p :=
  ⟨fun f i => f i (h.all i), fun f i _ => f i⟩

lemma CompleteOrder.split (h : CompleteOrder w e) (m : Pairing F) (p : F → C) :
    Fixed m p ↔ PreservesLabelOn m {i | i ∈ w} p ∧ PreservesLabelOn m {i | i ∈ e} p := by
  rw [← h.fixed]
  simp [PreservesLabelOn, or_imp, forall_and]

lemma CompleteOrder.unique (h : CompleteOrder w e) {s : x.Coloring C} {f g : F → C}
    (l : WebColors w e s f) (r : WebColors w e s g) : f = g := by
  funext i
  rcases List.mem_append.mp (h.all i) with k|k
  · exact List.map_inj_left.mp (l.1.symm.trans r.1) i k
  exact List.map_inj_left.mp (l.2.symm.trans r.2) i k

lemma RealizesMatching.unique {f : F → Bool} {s t : x.BinaryColoring} (h : RealizesMatching m w e x)
    (l : WebColors w e s f) (r : WebColors w e t f) : s = t :=
  h.thin ((aligned_iff ..).mpr ⟨l.1.trans r.1.symm, l.2.trans r.2.symm⟩)

namespace RealizesMatching
open Skein.Lee Skein.Lee.Complexes Skein.Lee.Complexes.Matching
variable {n : Pairing F} {c d : BoundaryDegree} {y z : Web c d}

abbrev CompatiblePair (y z : Web c d) := y.diagram.CompatiblePair z.diagram Bool

private lemma edges (p : RealizesMatching.CompatiblePair y z) :
    leftBoundary p.source = leftBoundary p.target ∧ rightBoundary p.source =
      rightBoundary p.target :=
  (aligned_iff ..).mp ⟨p.left_eq, p.right_eq⟩

private lemma extd {p q : RealizesMatching.CompatiblePair y z} (i : p.source = q.source)
    (j : p.target = q.target) :
    p = q := by
  cases p; cases q; cases i; cases j; rfl

private lemma wrap (s : y.BinaryColoring) (t : z.BinaryColoring) (l : leftBoundary s = leftBoundary t)
    (r : rightBoundary s = rightBoundary t) :
    ∃ p : RealizesMatching.CompatiblePair y z, p.source = s ∧ p.target = t :=
  let h := (aligned_iff ..).mpr ⟨l, r⟩
  ⟨⟨s, t, h.1, h.2⟩, rfl, rfl⟩

abbrev count (y z : Web c d) := MinDegree.circleCount (S := webModel c d) y z

variable [Finite F]

private lemma measure (rx : RealizesMatching m w e x) (roll : CompleteOrder w e)
    (ex : RealizesMatching.CompatiblePair y z → x.BinaryColoring)
    (lift : ∀ f s, WebColors w e s f → Fixed n f → ∃ p, ex p = s)
    (bits : ∀ p f, WebColors w e (ex p) f → Fixed n f)
    (uniq : ∀ p q f, WebColors w e (ex p) f → WebColors w e (ex q) f → p = q) :
    count y z = Nat.card (Loops m n) := by
  choose paint hp using fun p => rx.exists_boundaryColoring roll.nodup roll.all (ex p)
  let g (p) : {f : F → Bool // Fixed m f ∧ Fixed n f} :=
    ⟨paint p, (roll.fixed ..).mp ((rx.colors _).mp ⟨_, hp p⟩), bits p _ (hp p)⟩
  have hg : Bijective g := by
    constructor
    · intro p q h
      have : paint p = paint q := congrArg Subtype.val h
      exact uniq p q _ (hp p) (this.symm ▸ hp q)
    rintro ⟨f, h₁, h₂⟩
    obtain ⟨s, hs⟩ := (rx.colors f).mpr ((roll.fixed ..).mpr h₁)
    obtain ⟨p, rfl⟩ := lift _ _ hs h₂
    exact ⟨p, Subtype.ext (roll.unique (hp p) hs)⟩
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact MinDegree.circleCount_via (Loops.palette.trans (Equiv.ofBijective g hg).symm)

theorem letter {x' : Web a b} (rx : RealizesMatching m w e x) (ry : RealizesMatching n w e x')
    (roll : CompleteOrder w e) : count x x' = Nat.card (Loops m n) := by
  have other (p : RealizesMatching.CompatiblePair x x') (f) (i : WebColors w e p.source f) :
      WebColors w e p.target f :=
    ⟨(edges p).1.symm.trans i.1, (edges p).2.symm.trans i.2⟩
  apply rx.measure roll (fun p => p.source)
  · intro f s i h
    obtain ⟨t, j⟩ := (ry.colors _).mpr ((roll.fixed ..).mpr h)
    obtain ⟨p, k, _⟩ := wrap s t (i.1.trans j.1.symm) (i.2.trans j.2.symm)
    exact ⟨p, k⟩
  · exact fun p f i => (roll.fixed ..).mp ((ry.colors _).mp ⟨_, other p f i⟩)
  exact fun _ _ _ i j => extd (rx.unique i j) (ry.unique (other _ _ i) (other _ _ j))

theorem west {u : Web c a} {v : Web c b}
    (rx : RealizesMatching m w e x) (ru : RealizesMatching n [] w u)
      (rv : RealizesMatching n [] e v)
    (roll : CompleteOrder w e) : count (u.stack x) v = Nat.card (Loops m n) := by
  have inner (p : RealizesMatching.CompatiblePair (u.stack x) v) (f)
      (i : WebColors w e (rightColors p.source) f) :
      WebColors [] w (leftColors p.source) f := by
    refine ⟨?_, (seam _).trans i.1⟩
    simpa [List.length_eq_zero_iff] using (leftBoundary_length (leftColors p.source)).trans
      ru.lengths.1.symm
  have outer (p : RealizesMatching.CompatiblePair (u.stack x) v) (f)
      (i : WebColors w e (rightColors p.source) f) :
      WebColors [] e p.target f :=
    ⟨(edges p).1.symm.trans ((leftBoundary_stack _).trans (inner p f i).1),
     (edges p).2.symm.trans ((rightBoundary_stack _).trans i.2)⟩
  apply rx.measure roll (fun p => rightColors p.source) (n := n)
  · intro f s i h
    obtain ⟨hu, hv⟩ := (roll.split _ _).mp h
    obtain ⟨t, j⟩ := (ru.colors _).mpr hu
    obtain ⟨r, k⟩ := (rv.colors _).mpr hv
    have align := j.2.trans i.1.symm
    obtain ⟨p, g, _⟩ := wrap (glueColors t s align) r
      (by rw [leftBoundary_stack, leftColors_glueColors, j.1, k.1])
      (by rw [rightBoundary_stack, rightColors_glueColors, i.2, k.2])
    exact ⟨p, by rw [g, rightColors_glueColors]⟩
  · exact fun p f i => (roll.split ..).mpr ⟨(ru.colors _).mp ⟨_, inner p f i⟩,
      (rv.colors _).mp ⟨_, outer p f i⟩⟩
  exact fun _ _ _ i j => extd
    (stack_ext (ru.unique (inner _ _ i) (inner _ _ j)) (rx.unique i j))
    (rv.unique (outer _ _ i) (outer _ _ j))

theorem east {u : Web a c} {v : Web b c}
    (rx : RealizesMatching m w e x) (ru : RealizesMatching n w [] u)
      (rv : RealizesMatching n e [] v)
    (roll : CompleteOrder w e) : count u (x.stack v) = Nat.card (Loops m n) := by
  have inner (p : RealizesMatching.CompatiblePair u (x.stack v)) (f)
      (i : WebColors w e (leftColors p.target) f) :
      WebColors e [] (rightColors p.target) f := by
    refine ⟨(seam _).symm.trans i.2, ?_⟩
    simpa [List.length_eq_zero_iff] using (rightBoundary_length (rightColors p.target)).trans
      rv.lengths.2.symm
  have outer (p : RealizesMatching.CompatiblePair u (x.stack v)) (f)
      (i : WebColors w e (leftColors p.target) f) :
      WebColors w [] p.source f :=
    ⟨(edges p).1.trans ((leftBoundary_stack _).trans i.1),
     (edges p).2.trans ((rightBoundary_stack _).trans (inner p f i).2)⟩
  have halves (f : F → Bool) :
      Fixed n f ↔ (∃ s : u.BinaryColoring, WebColors w [] s f) ∧ ∃ t : v.BinaryColoring, WebColors e [] t f := by
    rw [ru.colors, rv.colors, roll.split, List.append_nil, List.append_nil]
  apply rx.measure roll (fun p => leftColors p.target) (n := n)
  · intro f s i h
    obtain ⟨⟨r, k⟩, t, j⟩ := (halves _).mp h
    have align := i.2.trans j.1.symm
    obtain ⟨p, _, g⟩ := wrap r (glueColors s t align)
      (by rw [leftBoundary_stack, leftColors_glueColors, i.1, k.1])
      (by rw [rightBoundary_stack, rightColors_glueColors, j.2, k.2])
    exact ⟨p, by rw [g, leftColors_glueColors]⟩
  · exact fun p f i => (halves f).mpr ⟨⟨_, outer p f i⟩, _, inner p f i⟩
  exact fun _ _ _ i j => extd
    (ru.unique (outer _ _ i) (outer _ _ j))
    (stack_ext (rx.unique i j) (rv.unique (inner _ _ i) (inner _ _ j)))

end RealizesMatching

lemma leastWebDegree_eq (x y : Web a b) :
    2 * MinDegree.leastWebDegree x y = a.size + (b.size : ℤ) - 2 * RealizesMatching.count x y := by
  change 2 * ((Fintype.card (BoundaryEnds a b) : ℤ) - RealizesMatching.count x y) = _
  have h := Fintype.card_congr (BoundaryOrder.order a b)
  rw [Fintype.card_sum, ← Fintype.card_congr x.underlyingMatching.arc, Fintype.card_fin] at h
  omega

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
