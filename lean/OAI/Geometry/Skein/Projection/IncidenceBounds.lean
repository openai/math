import OAI.Geometry.Skein.Projection.CurveDiagram

/-!
Estimate the codimension of singular fibers and coincidences of projected branches in a family of
framed curves.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module
variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

structure FiberFamily (X J Θ : Type) where
  link : J→Θ→FramedCurve
  pos : J→ℝ
  tag : J→TransversePlane→X
  valid : J→Θ→Prop

namespace FiberFamily
variable {X : Type} (u : FiberFamily X J Θ)

abbrev fiber (j : J) (θ : Θ) := (u.link j θ).fiber (u.pos j)

abbrev conormal (j : J) (θ : Θ) (p : TransversePlane) := (u.link j θ).conormal (u.pos j, p)

abbrev singletonTag (j : J) (p : TransversePlane) : Finset X := {u.tag j p}

abbrev atₛ (j : J) (θ : Θ) (p : TransversePlane) (x : Finset X) :=
 u.valid j θ ∧ p ∈ u.fiber j θ ∧ x = u.singletonTag j p

def incidence : Incidence X (J×TransversePlane) Θ := fun z θ => u.atₛ z.1 θ z.2

def tangentX : Incidence X (J×TransversePlane) Θ := fun z θ x =>
 u.incidence z θ x ∧ vx (u.conormal z.1 θ z.2) = 0

def degenerate : Incidence X (J×TransversePlane) Θ := fun z θ x =>
 u.incidence z θ x ∧ u.conormal z.1 θ z.2 e₂ = 0 ∧ u.conormal z.1 θ z.2 e₃ = 0

def badFold : Incidence X (J×TransversePlane) Θ := fun z θ x =>
 u.tangentX z θ x ∧ ¬(vy (u.conormal z.1 θ z.2) ≠ 0 ∧ (u.link z.1 θ).simpleFold (u.pos z.1, z.2))

def prescribedSlope : Incidence X ((J×TransversePlane)×ℝ) Θ := fun z θ x =>
 u.incidence z.1 θ x ∧ vx (u.conormal z.1.1 θ z.1.2) ≠ 0 ∧
    (u.link z.1.1 θ).slope (u.pos z.1.1, z.1.2) = z.2

structure IncidenceBounds (ν : X→Submodule ℝ Θ) : Prop where
  inj (j : J) (θ : Θ) (v : u.valid j θ) : Function.Injective (u.tag j)
  tags : CodimensionBound ν 2 u.incidence
  poles : CodimensionBound ν 3 u.tangentX
  degeneracy_bound : CodimensionBound ν 6 u.degenerate
  badFold_bound : CodimensionBound ν 4 u.badFold
  slope : CodimensionBound ν 3 u.prescribedSlope

/- Bounds for one ray. -/
variable {u} {ν : X→Submodule ℝ Θ}

variable (u) in
def equalHeightPair (r s : Incidence X (J×TransversePlane) Θ) : Incidence X J Θ :=
 ((r.along fun z : J×Space => (z.1, z.2.1, z.2.2.1)).both
   (s.along fun z : J×Space => (z.1, z.2.1, z.2.2.2))).proj

def tripleIncidence (u : FiberFamily X J Θ) : Incidence X J Θ :=
 (((u.incidence.along fun z : J×(TransversePlane×TransversePlane) => (z.1, z.2.1)).both
    (u.incidence.along fun z : J×(TransversePlane×TransversePlane) => (z.1, z.2.1.1, z.2.2.1))).both
    (u.incidence.along fun z : J×(TransversePlane×TransversePlane) => (z.1, z.2.1.1, z.2.2.2))).proj

def equalSlopePair (u : FiberFamily X J Θ) : Incidence X J Θ :=
 ((u.prescribedSlope.along fun z : J×(Space×ℝ) => ((z.1, z.2.1.1, z.2.1.2.1), z.2.2)).both
   (u.prescribedSlope.along fun z : J×(Space×ℝ) => ((z.1, z.2.1.1, z.2.1.2.2), z.2.2))).proj

def singular (u : FiberFamily X J Θ) :=
  u.tangentX.proj.alt (equalHeightPair u.incidence u.incidence)

def nongeneric (u:FiberFamily X J Θ) := (u.badFold.proj).alt <| (equalHeightPair u.tangentX u.incidence).alt <|
    u.tripleIncidence.alt (u.equalSlopePair.alt (u.singular.both u.singular))

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J]

lemma pair_bound {r s : Incidence X (J×TransversePlane) Θ} {i k l : ℕ}
    (h : CodimensionBound ν i r) (g : CodimensionBound ν k s) (a : l+3 ≤ i+k) :
    CodimensionBound ν l (equalHeightPair r s) :=
 ((h.along _ (by fun_prop)).both
   (g.along _ (by fun_prop))).proj (by simp [Space,TransversePlane,finrank_prod]; exact a)

namespace IncidenceBounds
variable (h : IncidenceBounds u ν)
include h
theorem singular_bound : CodimensionBound ν 1 u.singular :=
 (h.poles.proj (by simp [finrank_prod, TransversePlane])).alt (pair_bound h.tags h.tags le_rfl)

theorem nongeneric_bound : CodimensionBound ν 2 u.nongeneric :=
 (h.badFold_bound.proj (by simp [finrank_prod,TransversePlane])).alt <|
   (pair_bound h.poles h.tags le_rfl).alt <|
     (show CodimensionBound ν 2 u.tripleIncidence from (((h.tags.along _ (by fun_prop)).both
        (h.tags.along _ (by fun_prop))).both (h.tags.along _ (by fun_prop))).proj
          (by simp [TransversePlane,finrank_prod])).alt <|
       (show CodimensionBound ν 2 u.equalSlopePair from ((h.slope.along _ (by fun_prop)).both
          (h.slope.along _ (by fun_prop))).proj (by simp [TransversePlane,Space,finrank_prod])).alt <|
         h.singular_bound.both h.singular_bound

variable {j : J} {θ : Θ} (c : u.valid j θ)
include c
lemma apart {p q : TransversePlane} (d : p ≠ q) :
    Disjoint (u.singletonTag j p) (u.singletonTag j q) := by
   exact Finset.disjoint_singleton.mpr (fun e => d (h.inj j θ c e))

abbrev pairTags (u : FiberFamily X J Θ) (j : J) (p q : TransversePlane) :=
  u.singletonTag j p ∪ u.singletonTag j q

lemma singular_of_pair {p q : TransversePlane} (b : p ∈ u.fiber j θ) (a : q ∈ u.fiber j θ)
    (s : p.1 = q.1)
   (d : p ≠ q) : u.singular j θ (pairTags u j p q) := by
    right
    rcases q with ⟨r, z⟩
    change p.1 = r at s; subst r
    exact ⟨(p.1, p.2, z), _, _, ⟨c, b, rfl⟩, ⟨c, a, rfl⟩, apart h c d, rfl⟩

omit h [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup J] [NormedSpace ℝ J] in
lemma singular_of_tangent {p : TransversePlane} (a : p ∈ u.fiber j θ)
    (s : vx (u.conormal j θ p) = 0) :
     u.singular j θ (u.singletonTag j p) := .inl ⟨p, ⟨c, a, rfl⟩, s⟩

omit h c in
def Tagged (R : Incidence X J Θ) (u : FiberFamily X J Θ) (j : J) (θ : Θ) (n : ℕ) :=
  ∃w : Finset X, w.card ≤ n ∧ (w : Set X) ⊆ Set.range (u.tag j) ∧ R j θ w

section
omit h c [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup J] [NormedSpace ℝ J]
def Width (u : FiberFamily X J Θ) (j : J) (w : Finset X) (n : ℕ) :=
  w.card ≤ n ∧ (w : Set X) ⊆ Set.range (u.tag j)

lemma singleton_width (p : TransversePlane) : Width u j (u.singletonTag j p) 1 := by
  simp [Width, singletonTag]

lemma Width.add {w v : Finset X} {a b : ℕ} (k : Width u j w a) (l : Width u j v b) :
 Width u j (w∪v) (a+b) :=
 ⟨(Finset.card_union_le ..).trans (add_le_add k.1 l.1),
    by simp only [Finset.coe_union];exact union_subset k.2 l.2⟩

lemma exists_tagged {R : Incidence X J Θ} {w : Finset X} {n d : ℕ} (g : R j θ w)
 (k : Width u j w n) (s : n ≤ d) : Tagged R u j θ d :=
 ⟨_, k.1.trans s, k.2, g⟩

end

lemma regular_of_avoidance
 (m:¬Tagged u.singular u j θ 2) : (u.link j θ).transverse (u.pos j) ∧ (u.link j θ).separated
   (u.pos j) := by
 constructor
 · intro p b s
   exact m (exists_tagged (singular_of_tangent c b s) (singleton_width _) (by decide))
 intro p b q d r
 by_contra t; exact m (exists_tagged (singular_of_pair h c b d r t) ((singleton_width _).add (singleton_width _)) le_rfl)

lemma generic_of_avoidance
 (f:¬Tagged u.nongeneric u j θ 4) : (u.link j θ).GenericAt (u.pos j) := by
 have G : ∀ w n, Width u j w n → n ≤ 4 → ¬u.nongeneric j θ w :=
   fun _ _ b s d => f (exists_tagged d b s)
 have hold {p q : TransversePlane} (b : p ∈ u.fiber j θ) (s : vx (u.conormal j θ p) = 0)
     (d : q ∈ u.fiber j θ)
     (r : p ≠ q) : p.1 ≠ q.1 := by
    rintro e
    apply G _ _ ((singleton_width p).add (singleton_width q)) (by decide)
    right;left
    rcases q with ⟨a, x⟩;change p.1 = a at e; subst a
    exact ⟨(p.1, p.2, x), _, _, ⟨⟨c, b, rfl⟩, s⟩, ⟨c, d, rfl⟩, apart h c r, rfl⟩
 have lock {p q r : TransversePlane} (b : p ∈ u.fiber j θ) (s : q ∈ u.fiber j θ)
     (d : r ∈ u.fiber j θ)
     (e : p ≠ q) (t : r ≠ p) (v : r ≠ q)
     (a : p.1 = q.1) : r.1 ≠ p.1 := by
     rintro g
     apply G _ _ (((singleton_width p).add (singleton_width q)).add (singleton_width r)) (by decide)
     right;right;left
     rcases q with ⟨l, x⟩;rcases r with ⟨w, y⟩;change p.1 = l at a;change w = p.1 at g;subst l w
     exact ⟨(p, x, y), _, _, ⟨_, _, ⟨c, b, rfl⟩, ⟨c, s, rfl⟩, apart h c e, rfl⟩,
        ⟨c, d, rfl⟩, Finset.disjoint_union_left.mpr ⟨apart h c t.symm, apart h c v.symm⟩, rfl⟩

 constructor
 · intro p b s
   refine and_assoc.mp ⟨?_, ?_⟩
   · by_contra t; exact G _ _ (singleton_width _) (by decide) (Or.inl ⟨p, ⟨⟨c, b, rfl⟩, s⟩, t⟩)
   constructor
   · intro q d l m; apply G _ _ ((singleton_width p).add (singleton_width q)) (by decide)
     exact .inr (.inr (.inr (.inr ⟨_, _, singular_of_tangent c b s, singular_of_tangent c d m,
             apart h c (Ne.symm l), rfl⟩)))
   intro q d r a y
   by_contra z
   by_cases e : q = p
   · subst q;exact hold b s a z y
   by_cases l : r = p
   · subst r;exact hold b s d (Ne.symm z) y.symm
   apply G _ _ ((singleton_width p).add ((singleton_width q).add (singleton_width r))) (by decide)
   exact .inr (.inr (.inr (.inr ⟨_, _, singular_of_tangent c b s, singular_of_pair h c d a y z,
      Finset.disjoint_union_right.mpr ⟨apart h c (Ne.symm e), apart h c (Ne.symm l)⟩, rfl⟩)))
 · intro p q b d n e
   constructor
   · intro l
     apply G _ _ ((singleton_width p).add (singleton_width q)) (by decide)
     right;right;right;left
     have i := fun s => hold b s d n e
     have t := fun s => hold d s b n.symm e.symm
     rcases q with ⟨v, x⟩;change p.1 = v at e; subst v
     exact ⟨((p.1, p.2, x), _), _, _, ⟨⟨c, b, rfl⟩, i, rfl⟩, ⟨⟨c, d, rfl⟩, t, l.symm⟩, apart h c n,
         rfl⟩
   intro r s a v t w y i
   have g := lock b d s n a v e
   apply G _ _ (((singleton_width p).add (singleton_width q)).add ((singleton_width t).add
         (singleton_width r))) le_rfl
   exact .inr (.inr (.inr (.inr ⟨_, _, singular_of_pair h c b d e n, singular_of_pair h c w s i y,
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_left.mpr
         ⟨apart h c (by grind), apart h c (by grind)⟩,
         Finset.disjoint_union_left.mpr ⟨apart h c a.symm, apart h c v.symm⟩⟩, rfl⟩)))

end IncidenceBounds
end FiberFamily
end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

lemma exists_three_rationals (x : ℝ) {U : Set ℝ} (h : U∈𝓝 x) :
    ∃i j k : ℚ, (x < i ∧ (i : ℝ) ∈ U) ∧ (x < j ∧ (j : ℝ) ∈ U) ∧
      (x < k ∧ (k : ℝ) ∈ U) ∧ i < j ∧ j < k := by
 obtain ⟨a, b, g, s⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
 obtain ⟨i, t, v⟩ := exists_rat_btwn (g.2)
 obtain ⟨j, q, r⟩ := exists_rat_btwn v
 obtain ⟨k, l, p⟩ := exists_rat_btwn r
 exact ⟨i, j, k, ⟨t, s ⟨g.1.trans t, v⟩⟩, ⟨t.trans q, s ⟨(g.1.trans t).trans q, r⟩⟩,
   ⟨(t.trans q).trans l,s ⟨((g.1.trans t).trans q).trans l,p⟩⟩,by exact_mod_cast q,by exact_mod_cast l⟩

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

variable {X : Type} {ν : X→Submodule ℝ Θ}
namespace FiberFamily.IncidenceBounds

variable {u : FiberFamily X J Θ}

def HasDegeneracy (u : FiberFamily X J Θ) (θ : Θ) :=
  ∃j, u.valid j θ ∧
  ((∃w,u.degenerate.proj j θ w) ∨ ¬{p∈u.fiber j θ | vx (u.conormal j θ p)=0}.Countable)

theorem degeneracy_small (h:u.IncidenceBounds ν) (i:finrank ℝ J<4) : LowerDimensional {θ | HasDegeneracy u θ}:=by
 let r := u.tangentX.proj
 have t : CodimensionBound ν 1 r := h.poles.proj (by simp [TransversePlane, finrank_prod])
 have l :=
   (h.degeneracy_bound.proj (d' := 4) (by simp [TransversePlane, finrank_prod])).alt
     (((t.both t).both t).both t)
 apply (l.lowerDimensional i).mono
 rintro θ ⟨j,c,(⟨w,p,v⟩|m)⟩
 · exact ⟨j, _, .inl ⟨p, v⟩, v.1.2.2 ▸ (singleton_width _).1.trans (by decide)⟩
 let S:={p∈u.fiber j θ | vx (u.conormal j θ p)=0}
 have:Infinite S:= by have : ¬S.Finite:=fun e=>m e.countable; exact Set.infinite_coe_iff.mpr this
 let a := Infinite.natEmbedding S
 let y := fun i => u.singletonTag j (a i)
 have f (i) : r j θ (y i) := ⟨_, ⟨c, (a i).2.1, rfl⟩, (a i).2.2⟩
 have g {i k} (e : i ≠ k) : Disjoint (y i) (y k) :=
    h.apart c (fun v => e (a.injective (Subtype.ext v)))
 have w (i) : Width u j (y i) 1 := singleton_width _
 refine ⟨j, y 0∪y 1∪y 2∪y 3,
    .inr ⟨_, _, ⟨_, _, ⟨_, _, f 0, f 1, g (by decide), rfl⟩, f 2, ?_, rfl⟩, f 3, ?_, rfl⟩,
     ((((w 0).add (w 1)).add (w 2)).add (w 3)).1.trans (by decide)⟩
 all_goals simp only [Finset.disjoint_union_left]; aesop (add safe apply g)

def Nongeneric (u : FiberFamily X J Θ) (j : J) (θ : Θ) :=
  u.valid j θ ∧ ¬(u.link j θ).GenericAt (u.pos j)

theorem nongeneric_small (h : u.IncidenceBounds ν) (i : finrank ℝ J < 2) :
  LowerDimensional {θ|∃j, Nongeneric u j θ}:=by
 apply (h.nongeneric_bound.lowerDimensional i).mono
 rintro θ ⟨j, c, s⟩; obtain ⟨w, z, _, d⟩ :=
     by_contra (p := Tagged u.nongeneric u j θ 4) fun q => s (h.generic_of_avoidance c q)
 exact ⟨j, w, d, z.trans (by decide)⟩

end FiberFamily.IncidenceBounds

omit [FiniteDimensional ℝ Θ] in
lemma exceptional_set_small {Y : Type} (Q : Y→ℝ→Θ→Prop)
 (h:∀i j k:ℚ,i<j→j<k→ LowerDimensional {θ | ∃y,Q y i θ ∧ Q y j θ ∧ Q y k θ}) :
 LowerDimensional {θ|∃y x, ¬∃ᶠ v in 𝓝[>] x, ¬Q y v θ}:=by
 let S : Type := {p : ℚ×ℚ×ℚ//p.1 < p.2.1 ∧ p.2.1 < p.2.2}
 apply (LowerDimensional.all (fun s : S => h s.val.1 s.val.2.1 s.val.2.2 s.property.1
       s.property.2)).mono
 rintro θ ⟨y, x, c⟩
 rw [not_frequently] at c
 obtain ⟨i, j, k, v, w, z, l, n⟩ := exists_three_rationals x (eventually_nhdsWithin_iff.mp c)
 exact mem_iUnion.mpr ⟨⟨(i, j, k), l, n⟩, y, not_not.mp (v.2 v.1), not_not.mp (w.2 w.1),
     not_not.mp (z.2 z.1)⟩

namespace FiberFamily.IncidenceBounds

variable {u : FiberFamily X ((K×ℝ)×ℝ) Θ}

def FrequentlyGeneric (u : FiberFamily X ((K×ℝ)×ℝ) Θ) (θ : Θ) :=
  ∀k x, ∃ᶠ t in 𝓝[>] x,¬∃v, Nongeneric u ((k, t), v) θ

lemma tags_disjoint {w v : Finset X} {S T : Set X} (w' : (w : Set X) ⊆ S) (v' : (v : Set X) ⊆ T)
 (l : Disjoint S T) : Disjoint w v :=
 Finset.disjoint_left.mpr fun _ p q => Set.disjoint_left.mp l (w' p) (v' q)

theorem frequently_generic (h : u.IncidenceBounds ν) (l : finrank ℝ K < 2)
  (sep : ∀k x y a b, x < y→Disjoint (range (u.tag ((k, x), a))) (range (u.tag ((k, y), b)))) :
 LowerDimensional {θ|¬FrequentlyGeneric u θ}:=by
 refine (exceptional_set_small (fun k t θ => ∃v, Nongeneric u ((k, t), v) θ) ?_).mono fun θ e => by
    exact by_contra fun q => e (by
       intro z v; exact not_not.mp <| not_exists.mp (not_exists.mp q z) v)
 intro i j n d _
 have r := (h.nongeneric_bound.proj (d' := 1) (by simp))
 apply (((r.along (fun k => (k, (i : ℝ))) (by fun_prop)).both
     (r.along (fun k=>(k,(j:ℝ))) (by fun_prop))).lowerDimensional l).mono
 rintro θ ⟨k, ⟨a, c, w⟩, ⟨b, e, v⟩, _⟩
 obtain ⟨x, f, s, t⟩ : Tagged _ _ _ _ 4 := by_contra fun u => w (h.generic_of_avoidance c u)
 obtain ⟨y, g, p, q⟩ : Tagged _ _ _ _ 4 := by_contra fun u => v (h.generic_of_avoidance e u)
 exact ⟨k, _, ⟨_, _, ⟨_, t⟩, ⟨_, q⟩, tags_disjoint s p (sep _ _ _ _ _ (by exact_mod_cast d)), rfl⟩,
    (Finset.card_union_le ..).trans (add_le_add f g)⟩

variable {u : FiberFamily X (J×ℝ) Θ}

def Singular (u : FiberFamily X (J×ℝ) Θ) (z : J×ℝ) (θ : Θ) :=
  u.valid z θ ∧ ¬((u.link z θ).transverse (u.pos z) ∧ (u.link z θ).separated (u.pos z))

def FrequentlyRegular (u : FiberFamily X (J×ℝ) Θ) (θ : Θ) :=
  ∀j x, ∃ᶠ t in 𝓝[>] x, ¬ Singular u (j, t) θ

theorem frequently_regular (h : u.IncidenceBounds ν) (l : finrank ℝ J < 3)
    (sep : ∀j a b, a < b→Disjoint (range (u.tag (j, a))) (range (u.tag (j, b)))) :
 LowerDimensional {θ|¬FrequentlyRegular u θ}:=by
 refine (exceptional_set_small (fun k t θ => Singular u (k, t) θ) ?_).mono fun θ e => by
    exact by_contra fun q=>e (fun a w=> not_not.mp <|not_exists.mp (not_exists.mp q a) w)
 intro a b d v z
 have t (r : ℚ) := h.singular_bound.along (fun j => (j, (r : ℝ))) (by fun_prop)
 apply (((t a).both (t b) |>.both (t d)).lowerDimensional l).mono
 rintro θ ⟨j, ⟨c, d'⟩, ⟨e, f⟩, ⟨g, h'⟩⟩
 obtain ⟨x, i, p, P⟩ : Tagged _ _ _ _ 2 := by_contra fun n => d' (h.regular_of_avoidance c n)
 obtain ⟨y, k, q, Q⟩ : Tagged _ _ _ _ 2 := by_contra fun n => f (h.regular_of_avoidance e n)
 obtain ⟨w, m, r, R⟩ : Tagged _ _ _ _ 2 := by_contra fun n => h' (h.regular_of_avoidance g n)
 refine ⟨j, _, ⟨_, _, ⟨_, _, P, Q, tags_disjoint p q (sep _ _ _ (by exact_mod_cast v)), rfl⟩, R,
   Finset.disjoint_union_left.mpr
    ⟨tags_disjoint p r (sep _ _ _ (by exact_mod_cast (v.trans z))),
      tags_disjoint q r (sep _ _ _ (by exact_mod_cast z))⟩,rfl⟩,?_⟩
 have := Finset.card_union_le (x∪y) w
 have := Finset.card_union_le x y
 omega

end FiberFamily.IncidenceBounds

end GenericProjection

end

end OAI.Geometry.Skein.Projection
