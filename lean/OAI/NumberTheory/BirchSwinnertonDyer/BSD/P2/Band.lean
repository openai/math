module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveEdge

/-!
# Width bands and grid gates

After appending marks on distinct new axes, the bounds from inertia or
from a forest with its assigned axes remain in force on the lower and
upper side with **unchanged thresholds**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

open scoped List
variable {C : Type*} [Category* C] [Abelian C]
variable {I P T : Type*} {W : Type}
variable [AddCommGroup T] [Preorder T]

section
variable [IsOrderedAddMonoid T]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]
variable (e : (I → P) →+o T) (R : ChDiagram T C)

def FreePoles : Prop :=
  ∀ (i : I) (p : Cut P), Move.Free e R [poleCut e i p] i

def Gate (i : I) (q : Cut T) : Prop :=
  ∃ p, q = poleCut e i p

def Toll (V : Set I) (b : I → W) (i : I) (q : Cut T) : Prop :=
  i ∈ V ∧ ∃ p, q = poleCut e i p ∧ b i ≤ mass p.val

abbrev Gates : List I → List (Cut T) → Prop :=
  List.Forall₂ (Gate e)

def LowerBand (ps : List (Cut T)) (vs : List I) (d : T) (V : Set I) (b : I → W) : Prop :=
  ∀ p : I → P, (∀ i ∈ vs, 0 ≤ mass (p i)) →
    ∀ U : List I, (U ++ vs).Nodup → (∀ i ∈ U, i ∈ V ∧ b i ≤ mass (p i)) →
    ((KSlot R ps).obj (d - e p)).IsGE U.length

def UpperBand (ps : List (Cut T)) (vs : List I) (d : T) (V : Set I) (b : I → W) : Prop :=
  ∀ p : I → P, (∀ i ∈ vs, 0 ≤ mass (p i)) →
    ∀ U : List I, (U ++ vs).Nodup → (∀ i ∈ U, i ∈ V ∧ b i ≤ mass (p i)) →
    ((KSlot R ps).obj (d + e p)).IsLE (Nat.card I - ((U ++ vs).length : ℤ))

end

lemma Toll.gate
    [IsOrderedAddMonoid T] [AddCommGroup P] [PartialOrder P]
    [AddCommGroup W] [PartialOrder W] [Mass P W]
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {V : Set I} {b : I → W} {i : I} {q : Cut T}
    (h : Toll e V b i q) : Gate e i q :=
  ⟨_,h.2.choose_spec.1⟩

lemma Gates.rooted
    [IsOrderedAddMonoid T] [AddCommGroup P] [PartialOrder P] [Finite I]
    {e : (I → P) →+o T} {qs : List (Cut T)} {ws : List I}
    {E : I → I → Cut T → Prop} (h : Gates e ws qs) (n : ws.Nodup) :
    Rooted (Gate e) E qs ws :=
  ⟨0,n,List.Forall₂.imp (fun _ _ => .mark) h⟩

lemma Gates.map
    [IsOrderedAddMonoid T] [AddCommGroup P] [PartialOrder P] [Finite I] {e : (I → P) →+o T}
    {J : Type*} (s : List J) (i : J → I) (p : J → Cut P) :
    Gates e (s.map i) (s.map (fun j => poleCut e (i j) (p j))) := by
  unfold Gates
  simpa using (show ∀ j ∈ s, Gate e (i j) (poleCut e (i j) (p j)) from fun _ _ => ⟨_,rfl⟩)

variable [IsOrderedAddMonoid T]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]

lemma Gate.free
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {R : ChDiagram T C} {i : I} {q : Cut T}
    (h : Gate e i q) (f : FreePoles e R) : Move.Free e R [q] i := by
  obtain ⟨_,rfl⟩ := h; exact f _ _

private lemma shifted
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {vs : List I} {V : Set I} {b : I → W} {i : I}
    {p : I → P}
    (hp : ∀ j ∈ i::vs, 0 ≤ mass (p j))
    {U : List I} (n : (U ++ i::vs).Nodup)
    (hU : ∀ j ∈ U, j ∈ V ∧ b j ≤ mass (p j))
    (hi : i ∈ V)
    (r : I → P) (hr : ∀ j, unitVec i (b i) j ≤ mass (r j)) :
    (∀ j ∈ vs, 0 ≤ mass ((p + r) j)) ∧
      ((U ++ [i]) ++ vs).Nodup ∧
      (∀ j ∈ U ++ [i], j ∈ V ∧ b j ≤ mass ((p + r) j)) := by
  refine ⟨fun j hj => ?_,by simpa,?_⟩
  · have hj' : j ≠ i := by
      rintro rfl; exact (List.nodup_cons.mp (List.nodup_append.mp n).2.1).1 hj
    rw [Pi.add_apply,map_add]
    exact add_nonneg (hp j (by simp [hj])) (by simpa [hj'] using hr j)
  · intro j hj
    rw [Pi.add_apply,map_add]
    rcases eq_or_ne j i with rfl|hne
    · exact ⟨hi,(by simpa using hr j : b j ≤ _).trans
        (le_add_of_nonneg_left (hp j List.mem_cons_self))⟩
    · obtain ⟨hv,hb⟩ := hU j (by simpa [hne] using hj)
      exact ⟨hv,hb.trans (le_add_of_nonneg_right (by simpa [hne] using hr j))⟩

lemma LowerBand.self
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {vs : List I}
    {d : T} {V : Set I} {b : I → W}
    (h : LowerBand e R ps vs d V b)
    {U : List I} (n : (U ++ vs).Nodup) (hb : ∀ i ∈ U, i ∈ V ∧ b i ≤ 0) :
    ((KSlot R ps).obj d).IsGE U.length := by
  simpa using h 0 (by simp) U n (by simpa)

lemma UpperBand.self
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {vs : List I}
    {d : T} {V : Set I} {b : I → W}
    (h : UpperBand e R ps vs d V b)
    {U : List I} (n : (U ++ vs).Nodup) (hb : ∀ i ∈ U, i ∈ V ∧ b i ≤ 0) :
    ((KSlot R ps).obj d).IsLE (Nat.card I - ((U ++ vs).length : ℤ)) := by
  simpa using h 0 (by simp) U n (by simpa)

lemma lowerBand_nil
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {R : ChDiagram T C} {d : T} {V : Set I} {b : I → W}
    (h : ∀ (p : I → P) (U : Set I), U ⊆ V → (∀ i ∈ U, b i ≤ mass (p i)) →
      (R.obj (d - e p)).IsGE U.ncard) :
    LowerBand e R [] [] d V b := by
  classical
  intro p _ U n hU
  rw [List.append_nil] at n
  have : (R.obj (d - e p)).IsGE U.length := by
    simpa only [Set.ncard_coe_finset,List.toFinset_card_of_nodup n] using h p U.toFinset
      (fun _ hi => (hU _ (by simpa using hi)).1) (fun _ hi => (hU _ (by simpa using hi)).2)
  exact CochainComplex.isGE_of_iso ((KSlot.nil R).symm.app _) _

lemma upperBand_nil
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {R : ChDiagram T C} {d : T} {V : Set I} {b : I → W}
    (h : ∀ (p : I → P) (U : Set I), U ⊆ V → (∀ i ∈ U, b i ≤ mass (p i)) →
      (R.obj (d + e p)).IsLE (Nat.card I - (U.ncard : ℤ))) :
    UpperBand e R [] [] d V b := by
  classical
  intro p _ U n hU
  rw [List.append_nil] at *
  have : (R.obj (d + e p)).IsLE (Nat.card I - (U.length : ℤ)) := by
    simpa only [Set.ncard_coe_finset,List.toFinset_card_of_nodup n] using h p U.toFinset
      (fun _ hi => (hU _ (by simpa using hi)).1) (fun _ hi => (hU _ (by simpa using hi)).2)
  exact CochainComplex.isLE_of_iso ((KSlot.nil R).symm.app _) _

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

namespace EventualInertia

theorem lowerBand
    [Finite I] {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {vs : List I}
    {M : I → Cut T → Prop} {E : I → I → Cut T → Prop}
    (h : EventualInertia e R) (a : Allows e R M E)
    (f : Rooted M E ps vs) (d : T) :
    ∃ b, LowerBand e R ps vs d Set.univ b := by
  classical
  obtain ⟨b,l⟩ := h.lower_rooted a f d
  refine ⟨b,fun p hp U n hU => ?_⟩
  simpa only [List.length_append,Nat.cast_add,add_sub_cancel_right,Set.ncard_coe_finset,List.toFinset_card_of_nodup n,f.length] using
    l p hp (U ++ vs).toFinset (fun i hi hv => (hU i (by simpa [hv] using hi)).2)

theorem upperBand
    [Finite I] {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {vs : List I}
    {M : I → Cut T → Prop} {E : I → I → Cut T → Prop}
    (h : EventualInertia e R) (a : Allows e R M E)
    (f : Rooted M E ps vs) (d : T) :
    ∃ b, UpperBand e R ps vs d Set.univ b := by
  classical
  obtain ⟨b,l⟩ := h.upper_rooted a f d
  refine ⟨b,fun p hp U n hU => ?_⟩
  simpa only [Set.ncard_coe_finset,List.toFinset_card_of_nodup n] using
    l p hp (U ++ vs).toFinset (fun i hi hv => (hU i (by simpa [hv] using hi)).2)

end EventualInertia

variable [Finite I]
variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps qs : List (Cut T)}
variable {vs ws : List I} {d : T} {V : Set I} {b : I → W} {i : I} {q : Cut T}

lemma FreePoles.allows (h : FreePoles e R) :
    Allows e R (Gate e) (fun _ _ _ => False) where
  mark g := (g.free h).gain
  edge _ g := g.elim

lemma Gates.clean (h : Gates e ws qs) (n : ws.Nodup)
    (ei : EventualInertia e R) (f : FreePoles e R) :
    Clean R qs :=
  ei.forest_clean f.allows (h.rooted n).forest

lemma LowerBand.cons (h : LowerBand e R ps vs d V b) (f : FreePoles e R)
    (hi : i ∈ V) (g : Gate e i q) :
    LowerBand e R (q::ps) (i::vs) d V b := by
  intro p hp U n hU
  obtain ⟨z,rfl⟩ := g
  apply ((f i z).mem List.mem_cons_self (b i)).lower
  intro r hr
  have h' (r : I → P) (hr : ∀ j, unitVec i (b i) j ≤ mass (r j)) :
      ((KSlot R ps).obj (d - e p - e r)).IsGE (U.length + 1 : ℤ) := by
    obtain ⟨l,m,w⟩ := shifted hp n hU hi r hr
    simpa [sub_sub] using h _ l _ m w
  let a := poleCut e i z
  have hc : Corners [a] (d - e p - e r)
      (fun x => ((KSlot R ps).obj x).IsGE (U.length + 1 : ℤ)) := by
    simp only [Corners.cons,Corners.nil]
    refine ⟨h' r hr,?_⟩
    change CochainComplex.IsGE ((KSlot R ps).obj (_ - e (unitVec i z.val))) _
    rw [sub_sub,← map_add]
    refine h' _ fun j => (hr j).trans ?_
    rw [Pi.add_apply,map_add,mass_unitVec]
    apply le_add_of_nonneg_right
    unfold unitVec
    split
    · exact map_nonneg _ z.property
    · exact le_rfl
  have := KSlot.lowerCorners hc
  simpa using CochainComplex.isGE_of_iso ((KSlot.append R [a] ps).symm.app
    (d - e p - e r)) (U.length + 1 - ([a].length : ℤ))

lemma UpperBand.cons (h : UpperBand e R ps vs d V b) (f : FreePoles e R)
    (hi : i ∈ V) (g : Gate e i q) :
    UpperBand e R (q::ps) (i::vs) d V b := by
  intro p hp U n hU
  obtain ⟨z,rfl⟩ := g
  apply ((f i z).mem List.mem_cons_self (b i + mass z.val)).upper
  intro r hr
  have h' (r : I → P) (hr : ∀ j, unitVec i (b i) j ≤ mass (r j)) :
      ((KSlot R ps).obj (d + e p + e r)).IsLE (Nat.card I - ((U ++ i::vs).length : ℤ)) := by
    obtain ⟨l,m,w⟩ := shifted hp n hU hi r hr
    simpa only [map_add,add_assoc,List.append_assoc,List.cons_append,List.nil_append] using h _ l _ m w
  let a := poleCut e i z
  have hc : Corners [a] (d + e p + e r)
      (fun x => ((KSlot R ps).obj x).IsLE (Nat.card I - ((U ++ i::vs).length : ℤ))) := by
    simp only [Corners.cons,Corners.nil]
    refine ⟨h' r (fun j => ?_),?_⟩
    · exact (Move.unitVec_mono i (le_add_of_nonneg_right (map_nonneg _ z.property)) j).trans (hr j)
    · change CochainComplex.IsLE ((KSlot R ps).obj (_ - e (unitVec i z.val))) _
      rw [add_sub_assoc,← map_sub]
      apply h' _; intro j
      rw [Pi.sub_apply,map_sub,mass_unitVec,le_sub_iff_add_le]
      apply le_trans _ (hr j)
      unfold unitVec
      split <;> simp
  have := KSlot.upperCorners hc
  exact CochainComplex.isLE_of_iso ((KSlot.append R [a] ps).symm.app _) _

lemma LowerBand.gates (h : LowerBand e R ps vs d V b) (f : FreePoles e R)
    (g : Gates e ws qs) (hv : ∀ i ∈ ws, i ∈ V) :
    LowerBand e R (qs++ps) (ws++vs) d V b := by
  induction g with
  | nil => exact h
  | cons g _ ih =>
    exact (ih (fun _ hi => hv _ (List.mem_cons_of_mem _ hi))).cons f
      (hv _ List.mem_cons_self) g

lemma UpperBand.gates (h : UpperBand e R ps vs d V b) (f : FreePoles e R)
    (g : Gates e ws qs) (hv : ∀ i ∈ ws, i ∈ V) :
    UpperBand e R (qs++ps) (ws++vs) d V b := by
  induction g with
  | nil => exact h
  | cons g _ ih =>
    exact (ih (fun _ hi => hv _ (List.mem_cons_of_mem _ hi))).cons f
      (hv _ List.mem_cons_self) g

namespace Gates

lemma lowerBand (g : Gates e ws qs) (f : FreePoles e R)
    (h : LowerBand e R [] [] d V b) (hv : ∀ i ∈ ws, i ∈ V) :
    LowerBand e R qs ws d V b := by simpa using h.gates f g hv

lemma upperBand (g : Gates e ws qs) (f : FreePoles e R)
    (h : UpperBand e R [] [] d V b) (hv : ∀ i ∈ ws, i ∈ V) :
    UpperBand e R qs ws d V b := by simpa using h.gates f g hv

lemma of_fn (ws : List I) (p : I → Cut P) :
    Gates e ws (ws.map (fun i => poleCut e i (p i))) := by
  simpa using map (e := e) ws id p

end Gates

lemma UpperBand.le_zero (h : UpperBand e R ps vs d V b)
    (n : vs.Nodup) (hb : ∀ i, i ∉ vs → i ∈ V ∧ b i ≤ 0) :
    ((KSlot R ps).obj d).IsLE 0 := by
  classical
  let := Fintype.ofFinite I
  let t := Finset.univ \ vs.toFinset
  have ht {i} (hi : i ∈ t.toList) : i ∉ vs := by simpa [t] using hi
  have hn : (t.toList ++ vs).Nodup := List.nodup_append.mpr
    ⟨t.nodup_toList,n,by rintro _ ha _ hb rfl; exact ht ha hb⟩
  have hl : (t.toList ++ vs).length = Nat.card I := by
    rw [← List.toFinset_card_of_nodup hn]
    simp [t,Finset.union_eq_left.mpr (Finset.subset_univ _),Nat.card_eq_fintype_card]
  simpa only [hl,sub_self] using h.self hn (fun i hi => hb i (ht hi))


variable {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
variable [SeamFlip S] [Apart S] [Nulls S] [Mass S W]
variable [IsOrderedAddMonoid P] [Apart P]
variable {lo hi : I → W} {R : ChDiagram (Twist I P S) C} {D : Twist I P S}

theorem Inertia.lowerBand (h : Inertia lo hi R) {a} (ha : D.seam.Fits V a) :
    LowerBand Twist.rectangleHom R [] [] D V (a + lo + D.width) :=
  lowerBand_nil (fun _ _ s => h.lower_threshold (ha.subset s) _)

theorem Inertia.upperBand (h : Inertia lo hi R) {a} (ha : D.seam.Fits V a) :
    UpperBand Twist.rectangleHom R [] [] D V (a + hi - D.width) :=
  upperBand_nil (fun _ _ s => h.upper_threshold (ha.subset s) _)

theorem Chinese.freePoles [PoleSite P] (h : Chinese R) :
    FreePoles Twist.rectangleHom R := by
  intro i p d
  obtain ⟨w,l,hw⟩ := exists_ge_ge d 0
  exact (h.mark_move List.mem_cons_self hw).weaken (Move.unitVec_mono i l)

theorem IsFrame.freePoles [PoleSite P] {G} (h : IsFrame lo hi G R) :
    FreePoles Twist.rectangleHom R :=
  h.cr.freePoles

theorem IsFrame.gate_le [PoleSite P] {G} (h : IsFrame lo hi G R)
    {ps : List (Cut (Twist I P S))} {a} (ha : D.seam.Fits Set.univ a)
    (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup)
    (hb : ∀ i, i ∉ vs → a i + hi i ≤ D.width i) :
    ((KSlot R ps).obj D).IsLE 0 :=
  (g.upperBand h.freePoles (h.toInertia.upperBand ha) (by simp)).le_zero n
    (fun i hn => ⟨Set.mem_univ _,sub_nonpos.mpr (hb i hn)⟩)

theorem IsFrame.gate_wide [PoleSite P] {G} (h : IsFrame lo hi G R)
    {ps : List (Cut (Twist I P S))} (hw : D.WideWith hi)
    (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup) :
    ((KSlot R ps).obj D).IsLE 0 :=
  h.gate_le hw g n (by simp)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
