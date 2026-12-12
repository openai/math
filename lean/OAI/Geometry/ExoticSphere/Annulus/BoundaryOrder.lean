import OAI.Geometry.ExoticSphere.Annulus.BoundaryMatchings
import OAI.Geometry.ExoticSphere.PageCuts.SeparatingDiagrams

/-!
Order the marked boundary points on each plate and recover colorings of the tangle from samples at
these points.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function Set PageCuts Skein
open Manifold.SupportedIsotopy (axes)
open scoped Classical

variable {L : EndpointPairings} {F : PortSurface} (p : EndpointRows L F) (a : SinglePortEmbedding F)

def sign : L.All → Bool
  | ⟨ν,x⟩ => L.bit ν x

def localY : L.All → ℝ
  | ⟨ν,x⟩ => (p.y ν x).val

def ordinate : L.All → ℝ
  | ⟨ν,x⟩ => (axes (a.plateMap.f (p.point ν x)).val).1

def rankIn (S : Set L.All) (y : L.All → ℝ) (x : L.All) :=
  {z ∈ S | z.1 = x.1 ∧ y z < y x}.ncard

def Checkered (y : L.All → ℝ) : Prop :=
  ∀ x : L.All, sign x = true ↔ Even (rankIn univ y x)

def block (i : F.Port) : Set L.All := {x | p.atPort x = i}

def num (S : Set L.All) (ν : Bool) := {x ∈ S | x.1 = ν}.ncard

lemma num_add (S : Set L.All) : num S false + num S true = S.ncard := by
  unfold num
  rw [← ncard_union_eq]
  · congr 1
    ext x
    cases h : x.1 <;> simp [h]
  · exact disjoint_left.mpr fun _ h k => Bool.false_ne_true (h.2.symm.trans k.2)

lemma num_leg (S : Set L.All) (ν : Bool) : num S ν = {x | (⟨ν,x⟩ : L.All) ∈ S}.ncard := by
  symm
  refine ncard_congr (fun x _ => ⟨ν, x⟩) (fun _ h => ⟨h, rfl⟩) ?_ ?_
  · exact fun _ _ _ _ h => by cases h; rfl
  · rintro ⟨_, x⟩ ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩

lemma even_region {m : Pairing L.All} {S : Set L.All} (h : MapsTo m.mate S S) : Even S.ncard := by
  have g : (∑ _x ∈ S.toFinite.toFinset, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun x _ => m.mate x)
      (fun _ _ => by decide) (fun x _ _ => m.free x)
      (fun _ hx => S.toFinite.mem_toFinset.mpr (h (S.toFinite.mem_toFinset.mp hx)))
      (fun x _ => m.invol x)
  rw [even_iff_two_dvd, ncard_eq_toFinset_card, ← ZMod.natCast_eq_zero_iff]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using g

def Balanced : Prop :=
  ∀ i, num (block p i) false % 2 = num (block p i) true % 2

lemma stable_of_fixed {m : Pairing L.All} (h : Fixed m p.atPort) (i) :
    MapsTo m.mate (block p i) (block p i) :=
  fun x g => (h x).trans g

lemma balanced_of_fixed {m : Pairing L.All} (h : Fixed m p.atPort) : Balanced p := by
  intro i
  have := Nat.even_iff.mp (even_region (stable_of_fixed p h i))
  rw [← num_add] at this
  omega

private lemma even_fibers {α β : Type} [Finite α] [Finite β] (f : α → β)
    (h : ∀ i, Even {x | f x = i}.ncard) (t : Set β) : Even (f ⁻¹' t).ncard := by
  refine Set.Finite.induction_on t t.toFinite (by simp) ?_
  intro i s k _ ih
  rw [show f ⁻¹' insert i s = {x | f x = i} ∪ f ⁻¹' s from rfl,
    ncard_union_eq]
  · exact (h i).add ih
  · exact disjoint_left.mpr (fun x (e : f x = i) g => k (e ▸ (g : f x ∈ s)))

lemma Balanced.parity {p : EndpointRows L F} (h : Balanced p) (t : Set F.Port) :
    num (p.atPort ⁻¹' t) false % 2 = num (p.atPort ⁻¹' t) true % 2 := by
  have e (i) : Even (block p i).ncard := by rw [Nat.even_iff,←num_add]; have := h i; omega
  have := Nat.even_iff.mp (even_fibers p.atPort e t)
  rw [←num_add] at this
  omega

def before (i : F.Port) : Set L.All :=
  p.atPort ⁻¹' {j | (a.interval j).hi ≤ (a.interval i).lo}

lemma ordinate_eq (x : L.All) :
    2 * ordinate p a x = (a.interval (p.atPort x)).f (localY p x) := by
  obtain ⟨ν, x⟩ := x
  simp only [ordinate, EndpointRows.point]
  have k : a.plateMap.f ((F.slot (p.port ν x)).f (p.y ν x, 0)) =
      Manifold.Collars.SquareCoordinates.toDisk.f ((Manifold.Collars.SquareCoordinates.scaleFirst (a.interval (p.port ν x))).f (p.y ν x, 0)) :=
    congrArg (fun j => j.f (p.y ν x, 0)) (a.viaPlate (p.port ν x))
  rw [k, Manifold.Collars.SquareCoordinates.toDisk_val]
  change 2 * (1/2 * _) = _
  rw [←mul_assoc]
  norm_num
  rfl

lemma ordinate_range (x : L.All) :
    2 * ordinate p a x ∈ Ioo (a.interval (p.atPort x)).lo (a.interval (p.atPort x)).hi := by
  rw [ordinate_eq, ← LittleDisks.Homothety.openBall_real, LittleDisks.Homothety.openBall_f]
  exact abs_lt.mpr (p.y x.1 x.2).2

lemma block_order {x z : L.All} (h : p.atPort z = p.atPort x) :
    ordinate p a z < ordinate p a x ↔ localY p z < localY p x := by
  rw [← mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
    ordinate_eq, ordinate_eq, h, (a.interval _).mono.lt_iff_lt]

lemma window_cases (i : F.Port) (x : L.All) :
    (x ∈ before p a i ∧ 2 * ordinate p a x < (a.interval i).lo ∧ x ∉ block p i) ∨
    (x ∉ before p a i ∧ x ∈ block p i ∧
      2 * ordinate p a x ∈ Ioo (a.interval i).lo (a.interval i).hi) ∨
    (x ∉ before p a i ∧ x ∉ block p i ∧ (a.interval i).hi < 2 * ordinate p a x) := by
  have hx := ordinate_range p a x
  by_cases h : p.atPort x = i
  · subst i
    exact .inr (.inl ⟨(a.interval _).lo_lt_hi.not_ge, rfl, hx⟩)
  have k := a.separated h
  dsimp only at k
  rw [LittleDisks.Homothety.openBall_real, LittleDisks.Homothety.openBall_real,
      Ioo_disjoint_Ioo] at k
  by_cases l : (a.interval (p.atPort x)).hi ≤ (a.interval i).lo
  · exact .inl ⟨l, hx.2.trans_le l, h⟩
  have d : (a.interval i).hi ≤ (a.interval (p.atPort x)).lo := by
    simp [l, (a.interval i).lo_lt_hi.not_ge, (a.interval (p.atPort x)).lo_lt_hi.not_ge] at k
    exact k
  exact .inr (.inr ⟨l, h, d.trans_lt hx.1⟩)

lemma order_iff (x z : L.All) :
    ordinate p a z < ordinate p a x ↔
    z ∈ before p a (p.atPort x) ∨ p.atPort z = p.atPort x ∧ localY p z < localY p x := by
  have hx := ordinate_range p a x
  rcases window_cases p a (p.atPort x) z with ⟨h,k,_⟩|⟨h,k,_⟩|⟨h,k,j⟩
  · exact iff_of_true (by linarith [hx.1]) (.inl h)
  · change p.atPort z = _ at k
    rw [block_order p a k, or_iff_right h, and_iff_right k]
  · exact iff_of_false (by linarith [hx.2]) (fun f => k (f.resolve_left h).1)

lemma rank_eq (i : F.Port) (x : L.All) (hx : p.atPort x = i) :
    rankIn univ (ordinate p a) x =
      num (before p a i) x.1 + rankIn (block p i) (localY p) x := by
  subst i
  unfold rankIn num
  rw [← ncard_union_eq]
  · congr 1
    ext z
    simp only [mem_ofPred, mem_union, mem_univ, true_and, order_iff, block]
    tauto
  · exact disjoint_left.mpr fun z h k =>
      (a.interval (p.atPort x)).lo_lt_hi.not_ge
        (by simpa only [before,mem_preimage,mem_ofPred,
          show p.atPort z = p.atPort x from k.1] using h.1)

lemma checkered (alt : p.Alternate) : Checkered (ordinate p a) := by
  rintro ⟨ν, x⟩
  rw [rank_eq p a (p.port ν x) _ rfl]
  have h : Even (num (before p a (p.port ν x)) ν) := by
    rw [num_leg]
    exact even_fibers (p.port ν) (alt.even ν) {j | (a.interval j).hi ≤ (a.interval (p.port ν x)).lo}
  rw [Nat.even_add]
  change L.bit ν x = true ↔ (Even (num _ ν) ↔ _)
  rw [alt.parity, iff_iff_eq]
  simp only [h, true_iff]
  congr 1
  unfold rankIn
  refine ncard_congr (fun z _ => ⟨ν, z⟩) (fun _ g => ⟨g.1, rfl, g.2⟩) ?_ ?_
  · intro _ _ _ _ e; cases e; rfl
  · rintro ⟨_, z⟩ ⟨h₁, e, h₂⟩
    cases e
    exact ⟨z, ⟨h₁, h₂⟩, rfl⟩

lemma Cross.ordinate {A B : SeparatingDiagram L} {c : DiagramEmbedding A B} (hc : c.Compatible)
    (b : SinglePortEmbedding B.cutSurface) :
    ordinate A.endpoints (c.port.seq b) = ordinate B.endpoints b := by
  ext ⟨ν, x⟩
  exact congrArg (fun t => (axes (b.plateMap.f t).val).1) (hc.foot ν x)

structure OrderedList (S : Set L.All) (y : L.All → ℝ) (ν : Bool) (w : List L.All) : Prop where
  mem (x) : x ∈ w ↔ x ∈ S ∧ x.1 = ν
  sorted : w.Pairwise (fun x z => y x < y z)

namespace OrderedList
variable {S : Set L.All} {y : L.All → ℝ} {ν : Bool} {w W : List L.All}

lemma nodup (h : OrderedList S y ν w) : w.Nodup :=
  h.sorted.imp fun k => ne_of_apply_ne y k.ne

lemma length (h : OrderedList S y ν w) : w.length = num S ν := by
  symm
  rw [num,show {x ∈ S | x.1 = ν} = (w.toFinset : Set L.All) by ext; simp [h.mem],
    ncard_coe_finset, w.toFinset_card_of_nodup h.nodup]

lemma length_full (h : OrderedList univ y ν w) : w.length = Nat.card (L.Leg ν) := by
  rw [h.length, num_leg]
  simp [Set.ncard_univ]

lemma rank (h : OrderedList S y ν w) (i : ℕ) (hi : i < w.length) :
    rankIn S y w[i] = i := by
  have val (j) (hj : j < w.length) : w[j] ∈ S ∧ w[j].1 = ν :=
    (h.mem _).mp (List.getElem_mem hj)
  have mono : StrictMono (fun j : Fin w.length => y w[j]) := List.pairwise_iff_get.mp h.sorted
  unfold rankIn
  rw [(val i hi).2]
  refine ncard_eq_of_bijective (fun j hj => w[j]'(hj.trans hi)) ?_ ?_ ?_
  · rintro x ⟨hx, k, l⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((h.mem _).mpr ⟨hx, k⟩)
    exact ⟨j, (mono.lt_iff_lt (a := ⟨j, hj⟩) (b := ⟨i, hi⟩)).mp l, rfl⟩
  · exact fun j hj => ⟨(val ..).1, (val ..).2,
      mono (show (⟨j, hj.trans hi⟩ : Fin _) < ⟨i, hi⟩ from hj)⟩
  · exact fun _ _ _ _ => h.nodup.getElem_inj_iff.mp

lemma unique (h : OrderedList S y ν w) (g : OrderedList S y ν W) : w = W := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ k l => (lt_asymm k l).elim)
    h.sorted g.sorted ?_
  rw [List.perm_ext_iff_of_nodup h.nodup g.nodup]
  simp [h.mem, g.mem]

lemma append_mem {e : List L.All} (h : OrderedList S y false w) (g : OrderedList S y true e) (x) :
    x ∈ w++e ↔ x ∈ S := by
  cases k : x.1 <;> simp [h.mem, g.mem, k]

lemma completeOrder {e : List L.All} (h : OrderedList univ y false w)
    (g : OrderedList univ y true e) :
    CompleteOrder w e where
  all x := (h.append_mem g x).mpr trivial
  nodup := List.nodup_append.mpr ⟨h.nodup, g.nodup, fun x hx z hz => ne_of_apply_ne Sigma.fst (by
    rw [((h.mem x).mp hx).2, ((g.mem z).mp hz).2]; decide)⟩

lemma filter (h : OrderedList univ y ν w) (T : Set L.All) :
    OrderedList T y ν (w.filter fun x => decide (x ∈ T)) where
  mem _ := by simp [h.mem, and_comm]
  sorted := h.sorted.filter _

lemma clip {i : F.Port} (h : OrderedList (block p i) (localY p) ν w)
    (g : OrderedList univ (ordinate p a) ν W) :
    ∃ u : Clip (block p i) w W, u.pre.length = num (before p a i) ν := by
  let pre := W.filter fun x => decide (x ∈ before p a i)
  let post := W.filter fun x => decide (x ∈ {z | (a.interval i).hi < 2 * ordinate p a z})
  have pr : OrderedList _ _ _ pre := g.filter _
  have po : OrderedList _ _ _ post := g.filter _
  have loc (x : L.All) (hx : x ∈ w) : p.atPort x = i := ((h.mem x).mp hx).1
  have sort : w.Pairwise (fun x z => ordinate p a x < ordinate p a z) :=
    h.sorted.imp_of_mem (fun {x z} hx hz =>
      (block_order _ _ ((loc x hx).trans (loc z hz).symm)).mpr)
  have lft (x : L.All) (hx : x ∈ pre) :
      2 * ordinate p a x < (a.interval i).lo := by
    have hi := ((pr.mem x).mp hx).1
    rcases window_cases p a i x with g|g|g
    · exact g.2.1
    all_goals exact (g.1 hi).elim
  have rgt (x : L.All) (hx : x ∈ post) :
      (a.interval i).hi < 2 * ordinate p a x := ((po.mem x).mp hx).1
  have mid (x : L.All) (hx : x ∈ w) :
      (a.interval i).lo < 2 * ordinate p a x ∧ 2 * ordinate p a x < (a.interval i).hi :=
    loc x hx ▸ ordinate_range p a x
  refine ⟨⟨pre, post, g.unique ⟨?_, ?_⟩, loc, ?_⟩, pr.length⟩
  · intro x
    simp only [List.mem_append, pr.mem, h.mem, po.mem, mem_ofPred, ← or_and_right]
    refine and_congr (iff_of_true ?_ trivial) .rfl
    rcases window_cases p a i x with k|k|k
    · exact .inl (.inl k.1)
    · exact .inl (.inr k.2.1)
    exact .inr k.2.2
  · refine List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨pr.sorted, sort, ?_⟩, po.sorted, ?_⟩
    · intro x hx z hz
      linarith [lft x hx, (mid z hz).1]
    · intro x hx z hz
      rcases List.mem_append.mp hx with l|l
      · linarith [lft x l, rgt z hz, (a.interval i).lo_lt_hi]
      · linarith [(mid x l).2, rgt z hz]
  · intro x hx e
    have h₀ := ordinate_range p a x
    rw [show p.atPort x = i from e] at h₀
    exact (List.mem_append.mp hx).elim
      (fun k => lt_asymm h₀.1 (lft x k))
      (fun k => lt_asymm h₀.2 (rgt x k))

end OrderedList

def phase (i : F.Port) := decide (Even (num (before p a i) false))

lemma alternating (chk : Checkered (ordinate p a)) (bal : Balanced p)
    {i : F.Port} {ν} {w} (h : OrderedList (block p i) (localY p) ν w)
    (j : ℕ) (hj : j < w.length) :
    sign w[j] = (if Even j then phase p a i else !(phase p a i)) := by
  apply Bool.eq_iff_iff.mpr
  have g := (h.mem _).mp (List.getElem_mem hj)
  rw [chk, rank_eq p a i _ g.1, g.2, h.rank, Nat.even_add]
  have e : num (before p a i) ν % 2 = num (before p a i) false % 2 := by
    cases ν
    · rfl
    exact (bal.parity _).symm
  by_cases k : j % 2 = 0 <;> simp [phase, Nat.even_iff, k, e]

theorem block_print {m : Pairing L.All} {w e W E} {i : F.Port}
    (print : Planar m W E) (stable : Fixed m p.atPort)
    (left : OrderedList univ (ordinate p a) false W)
    (right : OrderedList univ (ordinate p a) true E)
    (west : OrderedList (block p i) (localY p) false w)
    (east : OrderedList (block p i) (localY p) true e) :
    Planar m w e := by
  obtain ⟨u, k⟩ := west.clip p a left
  obtain ⟨v, l⟩ := east.clip p a right
  apply print.clip u v (stable_of_fixed p stable i)
  rw [k, l]
  exact (balanced_of_fixed p stable).parity _

/-! ## Generator labels and `PairingFamily` -/

abbrev PlanarMatching (w e : List L.All) :=
  {m // Planar m w e ∧ Fixed m p.atPort}

def baseChangeMapPair (L : EndpointPairings) (d : Bool) : Pairing L.All where
  mate := L.turn d
  invol := L.turn_involutive d
  free := by
    rintro ⟨ν, x⟩ h
    exact L.moves d ν x (by simpa [EndpointPairings.turn] using h)

lemma followPairings_baseChangeMap (L : EndpointPairings) (w : List Bool) (x : L.All) :
    followPairings (baseChangeMapPair L) w x = L.follow w x := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => exact ih _

variable (D : TwoSidedComparison)

def pairingFamily (w e : List D.pairings.All) :
    PairingFamily D.pairings.All (PlanarMatching D.target.endpoints w e) where
  Edge := D.target.cutSurface.Port
  coarse := D.target.endpoints.atPort
  Track := D.source.cutSurface.Port
  fine := D.source.endpoints.atPort
  tau := baseChangeMapPair D.pairings
  switch := D.switches
  follow := fun s => D.deterministic s _ _
  separate := fun h => D.itinerary _ _ (fun l => by simpa [followPairings_baseChangeMap] using h l)
  wires m := m.val
  localize m := m.property.2
  inj := Subtype.val_injective

lemma dst (x : D.pairings.All) :
    D.target.endpoints.atPort x = D.embed.port.dst (D.source.endpoints.atPort x) := by
  obtain ⟨ν, x⟩ := x
  by_contra ne
  have k := D.ok.foot ν x
  rw [EndpointRows.point, D.embed.port.eqn] at k
  exact disjoint_left.mp (D.target.cutSurface.sep ne) (mem_range_self _) ⟨_, k⟩

variable {w e : List D.pairings.All}

def stepUp (m : PlanarMatching D.source.endpoints w e) : PlanarMatching D.target.endpoints w e :=
  ⟨m.val, m.property.1, fun x => by rw [dst, dst, m.property.2 x]⟩

lemma stepInj : Injective (stepUp D (w := w) (e := e)) :=
  fun _ _ h => Subtype.ext (congrArg (fun m : PlanarMatching D.target.endpoints w e => m.val) h)

lemma safe_iff (m : PlanarMatching D.target.endpoints w e) :
    (pairingFamily D w e).Safe m ↔ ∃ n, stepUp D n = m :=
  ⟨fun h => ⟨⟨m.val, m.property.1, h⟩, rfl⟩, by rintro ⟨n, rfl⟩; exact n.property.2⟩

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Annulus.ParallelCores.PlanarLines
open Function Set _root_.Topology Filter
open scoped Classical

variable {F X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Sample (K : Set X) (S : Set F) (v : F → X) : Prop where
  mem : MapsTo v S K
  unique (c d : X → Bool) :
    ContinuousOn c K → ContinuousOn d K →
    EqOn (c ∘ v) (d ∘ v) S → EqOn c d K

structure Matches (K : Set X) (S : Set F) (v : F → X) (m : Pairing F) : Prop
    extends Sample K S v where
  colors (p : F → Bool) :
    (∃ c, ContinuousOn c K ∧ EqOn (c ∘ v) p S) ↔ PreservesLabelOn m S p

variable {K : Set Y} {S : Set F} {v : F → Y} {m : Pairing F}

lemma Matches.fixed (h : Matches K S v m) (c : Y → Bool) (hc : ContinuousOn c K) :
    PreservesLabelOn m S (c ∘ v) :=
  (h.colors _).mp ⟨c, hc, fun _ _ => rfl⟩

structure Paste (K : Set Y) (S : Set F) (v : F → Y)
    (f : I → X → Y) (U : I → Set X) (T : I → Set F) (w : I → F → X) : Prop where
  emb (i) : IsOpenEmbedding (f i)
  sep : Pairwise fun i j => Disjoint (range (f i)) (range (f j))
  pull (i) : (f i) ⁻¹' K = U i
  cover (y) : y ∈ K → ∃ i, y ∈ range (f i)
  feet (x) : x ∈ S ↔ ∃ i, x ∈ T i
  agrees (i) : EqOn (f i ∘ w i) v (T i)

namespace Paste

variable {f : I → X → Y} {U : I → Set X} {T : I → Set F} {w : I → F → X}
    (r : Paste K S v f U T w)

include r

lemma mem {i x} : f i x ∈ K ↔ x ∈ U i := by rw [←r.pull]; rfl

lemma extend (c : I → X → Bool) (hc : ∀ i, ContinuousOn (c i) (U i)) :
    ∃ d : Y → Bool, ContinuousOn d K ∧ ∀ i x, d (f i x) = c i x := by
  have j : Injective (fun p : I × X => f p.1 p.2) := by
    rintro ⟨i, x⟩ ⟨k, y⟩ (e : f i x = f k y)
    by_cases h : i = k
    · subst k; exact Prod.ext rfl ((r.emb i).injective e)
    exact False.elim (disjoint_left.mp (r.sep h) ⟨x, e⟩ ⟨y, rfl⟩)
  let d := Function.extend (fun p : I × X => f p.1 p.2) (fun p => c p.1 p.2) (fun _ => false)
  have e (i) : d ∘ f i = c i :=
    funext fun x => j.extend_apply (fun p => c p.1 p.2) (fun _ => false) (i, x)
  refine ⟨d, ?_, fun i => congrFun (e i)⟩
  intro y hy
  obtain ⟨i, x, rfl⟩ := r.cover y hy
  have n : map (f i) (𝓝[U i] x) = 𝓝[K] (f i x) := by
    rw [←r.pull, nhdsWithin, map_inf_principal_preimage, (r.emb i).map_nhds_eq]
    rfl
  have h : ContinuousOn (d ∘ f i) (U i) := (e i).symm ▸ hc i
  rw [ContinuousWithinAt, ← n, tendsto_map'_iff]
  exact h x (r.mem.mp hy)

lemma restr {d : Y → Bool} (hd : ContinuousOn d K) (i) :
    ContinuousOn (d ∘ f i) (U i) :=
  hd.comp (r.emb i).continuous.continuousOn (fun _ hx => r.mem.mpr hx)

lemma sample (h : ∀ i, Sample (U i) (T i) (w i)) : Sample K S v where
  mem x hx := by
    obtain ⟨i, k⟩ := (r.feet x).mp hx
    rw [←r.agrees i k]
    exact r.mem.mpr ((h i).mem k)
  unique c d hc hd e y hy := by
    obtain ⟨i, x, rfl⟩ := r.cover y hy
    refine (h i).unique _ _ (r.restr hc i) (r.restr hd i) ?_ (r.mem.mp hy)
    intro z hz
    change c ((f i ∘ w i) z) = d ((f i ∘ w i) z)
    rw [r.agrees i hz]
    exact e ((r.feet z).mpr ⟨i, hz⟩)

lemma matches_paste (h : ∀ i, Matches (U i) (T i) (w i) m) : Matches K S v m where
  toSample := r.sample fun i => (h i).toSample
  colors p := by
    constructor
    · rintro ⟨d, hd, e⟩ z hz
      obtain ⟨i, k⟩ := (r.feet z).mp hz
      refine ((h i).colors p).mp ⟨_, r.restr hd i, ?_⟩ z k
      intro x hx
      change d ((f i ∘ w i) x) = _
      rw [r.agrees i hx]
      exact e ((r.feet x).mpr ⟨i, hx⟩)
    intro hp
    choose c hc hw using fun i => ((h i).colors p).mpr (fun z k => hp z ((r.feet z).mpr ⟨i, k⟩))
    obtain ⟨d, hd, e⟩ := r.extend c hc
    refine ⟨d, hd, fun z hz => ?_⟩
    obtain ⟨i, k⟩ := (r.feet z).mp hz
    rw [comp_apply, ←r.agrees i k, comp_apply, e]
    exact hw i k

lemma ports {port : F → I} (memT : ∀ i, T i = {x | port x = i}) (h : Matches K S v m) :
    Fixed m port := by
  intro x
  obtain ⟨c, hc, k⟩ := r.extend (fun i _ => decide (i = port x)) fun i => continuousOn_const
  have marker (z) : z ∈ T (port z) := by rw [memT]; rfl
  have e := h.fixed c hc x ((r.feet x).mpr ⟨_, marker x⟩)
  rw [comp_apply, comp_apply, ←r.agrees _ (marker (m.mate x)), ←r.agrees _ (marker x),
    comp_apply, comp_apply, k, k] at e
  simpa using e

end Paste

lemma Paste.single {f : X → Y} (emb : IsOpenEmbedding f) {U w}
    (cover : f '' U = K) (agrees : EqOn (f ∘ w) v S) :
    Paste K S v (fun _ : Unit => f) (fun _ => U) (fun _ => S) (fun _ => w) where
  emb _ := emb
  sep := fun _ _ n => False.elim (n rfl)
  pull _ := by rw [←cover,preimage_image_eq _ emb.injective]
  cover y := by
    rw [←cover]
    rintro ⟨x, _, rfl⟩
    exact ⟨(), x, rfl⟩
  feet _ := by simp
  agrees _ := agrees

lemma Matches.push {U : Set X} {w : F → X} (h : Matches U S w m) {f : X → Y}
    (emb : IsOpenEmbedding f) (cover : f '' U = K) (agrees : EqOn (f ∘ w) v S) :
    Matches K S v m :=
  (Paste.single emb cover agrees).matches_paste (fun _ => h)

open Skein.SignedDisk.WebSector
variable {a b : BoundaryDegree} {w e : List F} {x : Web a b}

structure WebSampling (K : Set Y) (S : Set F) (v : F → Y) (w e : List F) (x : Web a b) where
  mem : MapsTo v S K
  list (i) : i ∈ w++e ↔ i ∈ S
  color : x.BinaryColoring → Y → Bool
  cont (s) : ContinuousOn (color s) K
  inj : ∀ {s t}, EqOn (color s) (color t) K → s = t
  onto (c : Y → Bool) : ContinuousOn c K → ∃ s, EqOn (color s) c K
  foot (s) : WebColors w e s (color s ∘ v)

namespace WebSampling

variable (g : WebSampling K S v w e x)
include g

lemma marked (s : x.BinaryColoring) (p : F → Bool) :
    WebColors w e s p ↔ EqOn (g.color s ∘ v) p S := by
  unfold WebColors
  rw [(g.foot s).1, (g.foot s).2]
  rw [List.map_inj_left, List.map_inj_left]
  change _ ↔ ∀ i, i ∈ S → _
  simp only [←g.list, List.mem_append, or_imp, forall_and]

lemma aligned (s t : x.BinaryColoring) :
    Skein.Lee.Complexes.Matching.SameEnds s t ↔ EqOn (g.color s ∘ v) (g.color t ∘ v) S := by
  rw [←g.marked, aligned_iff, (g.foot t).1, (g.foot t).2]
  rfl

lemma sample_iff : Sample K S v ↔ CircleFree x := by
  constructor
  · exact fun h _ _ f => g.inj (h.unique _ _ (g.cont _) (g.cont _) ((g.aligned ..).mp f))
  intro h
  refine ⟨g.mem, fun c d hc hd e => ?_⟩
  obtain ⟨s, hs⟩ := g.onto c hc
  obtain ⟨t, ht⟩ := g.onto d hd
  have : s = t := h ((g.aligned ..).mpr
    (fun _ k => (hs (g.mem k)).trans ((e k).trans (ht (g.mem k)).symm)))
  exact hs.symm.trans (this ▸ ht)

lemma extra (p : F → Bool) :
    (∃ c, ContinuousOn c K ∧ EqOn (c ∘ v) p S) ↔ ∃ s : x.BinaryColoring, WebColors w e s p := by
  constructor
  · rintro ⟨c, hc, e⟩
    obtain ⟨s, hs⟩ := g.onto c hc
    exact ⟨s, (g.marked ..).mpr (fun _ k => (hs (g.mem k)).trans (e k))⟩
  · rintro ⟨s, h⟩
    exact ⟨_, g.cont s, (g.marked ..).mp h⟩

lemma matches_iff : Matches K S v m ↔ RealizesMatching m w e x := by
  have union : {i | i ∈ w ++ e} = S := Set.ext g.list
  constructor
  · intro h
    exact ⟨g.sample_iff.mp h.toSample, fun p => by rw [←g.extra, h.colors, union]⟩
  intro h
  exact ⟨g.sample_iff.mpr h.thin, fun p => by rw [g.extra, h.colors, union]⟩

end WebSampling

structure RetractOnSupport (K : Set Y) (f : Y → X) (U : Set X)
    (h : ℝ → X → X) (t : ℝ) : Prop where
  emb : IsOpenEmbedding f
  up : MapsTo f K U
  edge : EqOn (h 1) id U
  reaches (s) : t ≤ s → s < 1 → MapsTo (h s) U (f '' K)
  cont (s) : Continuous (h s)
  path (z) : Continuous (fun s => h s z)
  lt : t < 1

namespace RetractOnSupport
variable {f : Y → X} {U : Set X} {h : ℝ → X → X} {t} (r : RetractOnSupport K f U h t)
include r

lemma small : f '' K ⊆ U := image_subset_iff.mpr r.up

lemma clip {V : Set X} (lo : f '' K ⊆ V) (hi : V ⊆ U) {c : X → Bool}
    (hc : ContinuousOn c V) (z : X) (hz : z ∈ V) : c (h t z) = c z := by
  have path' : MapsTo (fun s => h s z) (Icc t 1) V := by
    rintro s ⟨l, g⟩
    rcases g.eq_or_lt with rfl|k
    · simpa [r.edge (hi hz)]
    exact lo (r.reaches s l k (hi hz))
  calc
    _ = c (h 1 z) := isPreconnected_Icc.constant (hc.comp (r.path z).continuousOn path')
      ⟨le_rfl, r.lt.le⟩ ⟨r.lt.le, le_rfl⟩
    _ = _ := congrArg c (r.edge (hi hz))

lemma unique {c d : X → Bool} (hc : ContinuousOn c U) (hd : ContinuousOn d U)
    (e : EqOn (c ∘ f) (d ∘ f) K) : EqOn c d U := by
  intro z hz
  obtain ⟨y, hy, g⟩ := r.reaches _ le_rfl r.lt hz
  rw [← r.clip r.small .rfl hc z hz, ← r.clip r.small .rfl hd z hz, ←g]
  exact e hy

lemma onto (c : Y → Bool) (hc : ContinuousOn c K) :
    ∃ d, ContinuousOn d U ∧ EqOn (d ∘ f) c K := by
  let d := Function.extend f c (fun _ => false)
  have e : d ∘ f = c := funext (r.emb.injective.extend_apply c (fun _ => false))
  have hd : ContinuousOn d (f '' K) :=
    r.emb.isInducing.continuousOn_image_iff.mpr (by rw [e]; exact hc)
  refine ⟨_, hd.comp (r.cont t).continuousOn (r.reaches t le_rfl r.lt), fun y hy => ?_⟩
  exact (r.clip .rfl r.small hd _ (mem_image_of_mem _ hy)).trans (congrFun e y)

def pull {z : F → X} (g : WebSampling U S z w e x)
    (mark : EqOn (f ∘ v) ((h t) ∘ z) S) : WebSampling K S v w e x where
  mem i hi := by
    obtain ⟨y, hy, k⟩ := r.reaches _ le_rfl r.lt (g.mem hi)
    exact (r.emb.injective (k.trans (mark hi).symm)) ▸ hy
  list := g.list
  color s := g.color s ∘ f
  cont s := (g.cont s).comp r.emb.continuous.continuousOn r.up
  inj k := g.inj (r.unique (g.cont _) (g.cont _) k)
  onto c hc := by
    obtain ⟨d, hd, k⟩ := r.onto c hc
    obtain ⟨s, hs⟩ := g.onto d hd
    exact ⟨s, fun _ h => (hs (r.up h)).trans (k h)⟩
  foot s := (g.marked ..).mpr (fun _ k =>
    ((congrArg (g.color s) (mark k)).trans
      (r.clip r.small .rfl (g.cont s) _ (g.mem k))).symm)

end RetractOnSupport

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
