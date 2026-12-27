module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Held
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat QSlot RefinesPole


section
variable {I J K : Type*} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J]
  [LinearOrder K]
variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
  [HasColimitsOfShape (Cut ℝ) D] [HasExactColimitsOfShape (Cut ℝ) D]
  [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]

local notation "T" => Twist I P Seam
local notation "U" => Twist J P Seam
local notation "V" => Twist K P Seam

variable {p q : Place ℚ} {X : Sh I (Twist I P Seam) C} {Y : Sh J (Twist J P Seam) D}
  {Z : Sh K (Twist K P Seam) E} {e : I ↪ K} {f : J ↪ K}
  {ps : List (Cut (Twist I P Seam))} {gs : List (Cut (Twist J P Seam))}

/-- A sheaf with full frame guards. -/
def Deck (X : Sh I T C) : Prop :=
  IsFrame 0 0 FrameRule (RΓ X) ∧ ∃ r : RayData I ℝ T, r.IsSheaf X

lemma pays_edges {I : Type*} [Finite I] [LinearOrder I]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P] :
    Pays (I := I) (P := P) FrameRule cEdges :=
  Pays.seam.mono (fun _ _ _ => id) (fun _ h => .of_edge h)

namespace Deck

lemma regular_forest (hx : Deck X) (h : Twist.EdgeForest cEdges ps) :
    Regular X ps :=
  hx.2.choose_spec.regular (hx.1.forest_clean pays_edges h)

lemma regular (hx : Deck X) (h : Held p ps) : Regular X ps :=
  hx.regular_forest h.forest

lemma concentrated (hx : Deck X) (h : Held p ps) (t : T) :
    Concentrated (QSlot X ps) t :=
  (hx.regular h).concentrated_iff.mpr (by
    simpa only [h.length, sub_self] using (hx.1.forest pays_edges h.forest).le t)

lemma regular_pair {I J K : Type*} [Finite I] [Finite J] [Finite K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {E : Type*} [Category* E] [Abelian E]
    [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]
    {p q : Place ℚ} {Z : Sh K (Twist K P Seam) E} {e : I ↪ K} {f : J ↪ K}
    {ps : List (Cut (Twist I P Seam))} {gs : List (Cut (Twist J P Seam))}
    (hz : Deck Z) (hp : Held p ps) (hg : Held q gs)
    (dis : Disjoint (Set.range e) (Set.range f)) :
    Regular Z (gs.map (Twist.extCut f) ++ ps.map (Twist.extCut e)) :=
  hz.regular_forest (hg.forest.join hp.forest (extForest ..) (extForest ..) dis.symm)

lemma killed_rule {I : Type*} [Finite I] [LinearOrder I]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C}
    {ps : List (Cut (Twist I P Seam))}
    (hx : Deck X) {a b g : Cut (Twist I P Seam)} (h : FrameRule a b g)
    (ha : Killed (QSlot X ps) a) (hb : Killed (QSlot X ps) b) :
    Killed (QSlot X ps) g :=
  (hx.1.killed_pair hx.2.choose_spec h).res (by simpa using And.intro ha hb)

private lemma rel_mem {A B : Type*} {R : A → B → Prop} {l m} (h : List.Forall₂ R l m)
    {a} (ha : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => simp at ha
  | cons r _ ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨_,hb,r⟩ := ih h; exact ⟨_, List.mem_cons_of_mem _ hb, r⟩

lemma killed_held_ext {I K : Type*} [Finite I] [Finite K] [LinearOrder I] [LinearOrder K]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {E : Type*} [Category* E] [Abelian E]
    [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]
    {p : Place ℚ} {Z : Sh K (Twist K P Seam) E}
    {ps : List (Cut (Twist I P Seam))}
    (hz : Deck Z) (hp : Held p ps) (e : I ↪ K)
    {us : List (Cut (Twist K P Seam))} (h : Restr Z (ps.map (Twist.extCut e)) us) (i : I) :
    ∃ w, Killed (QSlot Z us) (unaryCut (e i) (pinCut P p w)) := by
  obtain ⟨vs,⟨r,or⟩,m⟩ := hp
  induction i using (measure r).wf.induction with
  | h i ih =>
    obtain ⟨a,ha,x⟩ := rel_mem or.rel (m i)
    have k := h _ (List.mem_map_of_mem ha)
    cases x with
    | mark x =>
        obtain ⟨c,rfl,w,b⟩ := x
        rw [Twist.extCut_unary] at k
        exact ⟨w,k.mono ((Twist.unaryHom _).monotone' b)⟩
    | edge j lt x =>
        obtain ⟨s,c,rfl⟩ := x
        have ne : e j ≠ e i := e.injective.ne (ne_of_apply_ne _ lt.ne)
        rw [Twist.extCut_seam, ← seamCut_rev] at k
        obtain ⟨w,hj⟩ := ih j lt
        obtain ⟨_,cost⟩ := exists_costPin P _ (.of_edge c.rev) p w
        exact ⟨_,hz.killed_rule (.costPin ne cost) k hj⟩

lemma unit_iff {I : Type*} [Finite I] [LinearOrder I]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C}
    {ps : List (Cut (Twist I P Seam))}
    (hx : Deck X) (hr : Regular X ps) (d : Cut (Twist I P Seam)) :
    UnitCut (QSlot X ps) d ↔ SlotAcyclic (RΓ X) (d :: ps) :=
  UnitCut.iff_inc.trans (hx.2.choose_spec.iso_qslot_iff hr)

lemma unit_apart (hx : Deck X) {i : I} {a b : Cut P} (h : apart a.val b.val)
    (hb : Killed (QSlot X ps) (unaryCut i b)) :
    UnitCut (QSlot X ps) (unaryCut i a) := by
  have forest : Twist.EdgeForest (P := P) cEdges [unaryCut i b] :=
    Forest.mark (i := i) ⟨_,rfl⟩
  exact ((hx.unit_iff (hx.regular_forest forest) _).mpr (hx.1.cr i h)).res
    (by simpa [Restr])

lemma unit_isolated (hx : Deck X) {i j : I} (hne : i ≠ j) {a b : Cut P}
    (h : Isolated (S := Seam) FrameRule i j a b)
    (ha : Killed (QSlot X ps) (unaryCut i a))
    (hb : Killed (QSlot X ps) (unaryCut j b)) (s : Cut Seam) :
    UnitCut (QSlot X ps) (seamCut i j s) := by
  have forest : Twist.EdgeForest (P := P) cEdges [unaryCut i a,unaryCut j b] :=
    ⟨[i,j], (Rooted.mark ⟨_,rfl⟩).cons_mark ⟨_,rfl⟩ (by simp [hne])⟩
  exact ((hx.unit_iff (hx.regular_forest forest) _).mpr
    (hx.1.isolated h (by simp) (by simp) s)).res (by simpa [Restr] using And.intro ha hb)

lemma unit_invariant (hx : Deck X) (d : Cut T)
    (hp : ∀ i, d.val.pole i ≠ 0 →
      ∃ a : Cut P, Killed (QSlot X ps) (unaryCut i a) ∧ apart (d.val.pole i) a.val)
    (hs : ∀ i j, i ≠ j → d.val.seam i j ≠ 0 →
      ∃ a b : Cut P, Killed (QSlot X ps) (unaryCut i a) ∧
        Killed (QSlot X ps) (unaryCut j b) ∧ Isolated (S := Seam) FrameRule i j a b) :
    UnitCut (QSlot X ps) d := by
  apply Twist.cut_of_components _ (.zero _) (fun _ _ => UnitCut.add)
  · intro i
    by_cases hi : d.val.pole i = 0
    · rw [show unaryCut (S := Seam) i ⟨d.val.pole i,d.2.1 i⟩ = 0 from
        Subtype.ext (by simp [hi])]
      exact .zero _
    obtain ⟨_,m,x⟩ := hp i hi
    exact hx.unit_apart x m
  · intro i j n
    by_cases hij : d.val.seam i j = 0
    · rw [show seamCut (P := P) i j ⟨d.val.seam i j,d.2.2 i j⟩ = 0 from
        Subtype.ext (by simp [hij])]
      exact .zero _
    obtain ⟨_,_,m,m',x⟩ := hs i j n hij
    exact hx.unit_isolated n x m m' _

lemma unit_between (hz : Deck Z) (hp : Held p ps) (hg : Held q gs) (pq : p ≠ q)
    (cover : ∀ k, k ∈ Set.range e ∨ k ∈ Set.range f)
    (d : Cut V) (he : d.val.restrict e = 0) (hf : d.val.restrict f = 0) :
    UnitCut (QSlot Z (gs.map (Twist.extCut f) ++ ps.map (Twist.extCut e))) d := by
  have left := hz.killed_held_ext hp e (killed_of_subset _
    (List.subset_append_right (gs.map (Twist.extCut f)) _))
  have right := hz.killed_held_ext hg f (killed_of_subset _
    (List.subset_append_left _ (ps.map (Twist.extCut e))))
  apply hz.unit_invariant
  · intro i hi
    rcases cover i with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact (hi (congrArg (fun z => z.pole k) he)).elim
    · exact (hi (congrArg (fun z => z.pole k) hf)).elim
  · intro i j ne h
    rcases cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases cover j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact (h (congrArg (fun z => z.seam i j) he)).elim
    · obtain ⟨w,a⟩ := left i
      obtain ⟨z,b⟩ := right j
      exact ⟨_,_,a,b,Isolated.places ne pq w z⟩
    · obtain ⟨w,a⟩ := right i
      obtain ⟨z,b⟩ := left j
      exact ⟨_,_,a,b,Isolated.places ne pq.symm w z⟩
    · exact (h (congrArg (fun z => z.seam i j) hf)).elim

lemma iso_slide (hz : Deck Z) (hp : Held p ps) (hg : Held q gs) (pq : p ≠ q)
    (cover : ∀ k, k ∈ Set.range e ∨ k ∈ Set.range f)
    {x y : V} (he : y.restrict e = x.restrict e) (hf : y.restrict f = x.restrict f)
    (a : x ⟶ y) :
    IsIso ((Γ (QSlot Z (gs.map (Twist.extCut f) ++ ps.map (Twist.extCut e)))).map a) :=
  ((hz.unit_between hp hg pq cover ⟨y-x, sub_nonneg.mpr (leOfHom a)⟩
    (by simp [he]) (by simp [hf])).map (sections K E)).map_iso a (add_sub_cancel ..)

end Deck

end

variable {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J]
  [LinearOrder K]
variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
  [HasColimitsOfShape (Cut ℝ) D] [HasExactColimitsOfShape (Cut ℝ) D]
  [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]

local notation "T" => Twist I P Seam
local notation "U" => Twist J P Seam
local notation "V" => Twist K P Seam

variable {p q : Place ℚ} {X : Sh I (Twist I P Seam) C} {Y : Sh J (Twist J P Seam) D}
  {Z : Sh K (Twist K P Seam) E} {e : I ↪ K} {f : J ↪ K}
  {ps : List (Cut (Twist I P Seam))} {gs : List (Cut (Twist J P Seam))}

namespace Deck

/-- Detect at any twist by pins on disjoint axes. -/
lemma detect {I J K : Type} [Finite I] [Finite J] [Finite K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {E : Type*} [Category* E] [Abelian E]
    [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]
    {Z : Sh K (Twist K P Seam) E} {e : I ↪ K} {f : J ↪ K}
    {ps : List (Cut (Twist I P Seam))}
    (hz : Deck Z) (hp : Twist.EdgeForest cEdges ps) (q : Place ℚ)
    (dis : Disjoint (Set.range e) (Set.range f))
    (v : Twist K P Seam) :
    ∃ gs : List (Cut (Twist J P Seam)), Pinned q gs ∧
      Mono ((Γmap (res Z _ _ (append Z (ps.map (Twist.extCut e))
        (gs.map (Twist.extCut f))))).app v) := by
  obtain ⟨is,r⟩ := hp
  obtain ⟨b,l⟩ := hz.1.eventual.lowerBand (hz.1.allows pays_edges)
    (r.map (extForest _ e)) v
  let := Fintype.ofFinite J
  let js := (Finset.univ : Finset J).toList
  let c (j) := pinCut P q ⟨max (b (f j)) 0, le_max_right ..⟩
  let gs : List (Cut (Twist J P Seam)) := js.map (fun j => unaryCut j (c j))
  have hjs : js.Nodup := Finset.nodup_toList _
  have hgs : Pinned q gs := ⟨js,c,hjs,by simp [js],rfl,fun _ => ⟨_, le_rfl⟩⟩
  have t : List.Forall₂ (Toll Twist.rectangleHom Set.univ b)
      (js.map f) (gs.map (Twist.extCut f)) := by
    simp [gs]
    intro j _
    refine ⟨trivial,c j,rfl,?_⟩
    simp [c]
  have rg : Twist.EdgeRooted cEdges gs js :=
    Rooted.marks _ hjs (fun _ _ => ⟨_,rfl⟩)
  have a := rg.join r (extForest ..) (extForest ..) dis.symm
  exact ⟨gs,hgs,l.detect_all hz.1.freePoles t a.nodup (hz.regular_forest a.forest)⟩

end Deck

lemma Deck.canClear (hx : Deck X) (hy : Deck Y) (hz : Deck Z)
    (dis : Disjoint (Set.range e) (Set.range f))
    (cover : ∀ k, k ∈ Set.range e ∨ k ∈ Set.range f)
    (r : P) (p : Place ℚ) :
    CanClear (Twist.joinMap r e f) X Y Z (Held p) := by
  obtain ⟨q, pq⟩ : ∃ q, p ≠ q := by
    cases p with
    | finite _ => exact ⟨.infinite (Classical.ofNonempty), by simp⟩
    | infinite _ => exact ⟨.finite (ratPlace default), by simp⟩
  intro ps qs us vs hp hq cp cq
  rw [Twist.joinMap_cut₁] at cp cq
  subst us vs
  refine ⟨hx.regular hp,hx.regular hq,?_⟩
  intro d g hg v
  obtain ⟨gs,pin,m⟩ := hz.detect hq.forest q dis (v + g.val)
  have hgs := pin.held
  let t := v.restrict e
  let u := v.restrict f
  refine ⟨gs, gs.map (Twist.extCut f), hy.regular hgs, rfl,
    hz.regular_pair hp hgs dis, hz.regular_pair hq hgs dis,
    m,t,u,hy.concentrated hgs u,?_⟩
  let τ : TMap₂ T U V := Twist.joinMap r e f
  have add : τ (t + d.val) u = τ t u + g.val := by
    rw [hg]
    exact (τ.right u).add t d.val
  have he : (τ t u).restrict e = v.restrict e := Twist.restrict_joinMap₁ r dis t u
  have hf : (τ t u).restrict f = v.restrict f := Twist.restrict_joinMap₂ r dis t u
  obtain ⟨w,vw,rw,we,wf⟩ := Twist.common_upper_restrict dis he.symm hf.symm
  have rw' : τ (t+d.val) u ≤ w + g.val := add ▸ add_le_add_left rw _
  refine ⟨w,w+g.val,le_add_of_nonneg_right g.2,vw,add_le_add_left vw _,rw,rw',?_,?_,?_⟩
  · apply +allowSynthFailures IsIso.mono_of_iso
    apply hz.iso_slide hq hgs pq cover
    · rw [Twist.restrict_add,Twist.restrict_add,we]
    · rw [Twist.restrict_add,Twist.restrict_add,wf]
  · exact hz.iso_slide hp hgs pq cover (we.trans he.symm) (wf.trans hf.symm) _
  · apply hz.iso_slide hq hgs pq cover
    · rw [add,Twist.restrict_add,Twist.restrict_add,we,he]
    · rw [add,Twist.restrict_add,Twist.restrict_add,wf,hf]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
