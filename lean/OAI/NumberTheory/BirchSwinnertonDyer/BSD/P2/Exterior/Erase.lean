module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stat.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Blocks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical

/-!
# Cohomology with a cold half

Inertia and critical-set vanishing, and the balanced comparison
for changing parts away from the cold side.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P2.Exterior
open _root_.CategoryTheory CategoryTheory Limits SharedCat Synthetic
open scoped Classical

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type}

/-- Pick seams according to a symmetric rule. -/
def select (r : I → I → Prop) (sym : ∀ {i j}, r i j → r j i) (p q : Row I) : Row I where
  atPair i j := if r i j then p i j else q i j
  diagonal := by simp
  symm := by
    intro i j
    by_cases h : r i j
    · simp [h,sym h]
    · simp [h,mt sym h]

lemma select_eq (r : I → I → Prop) (sym : ∀ {i j}, r i j → r j i) (p q : Row I) (i j) :
    select r sym p q i j = if r i j then p i j else q i j := rfl

variable [Fintype I] {C : Type*} [Category* C] [Abelian C] [Length C]
  {S : ChDiagram (T I) (Ind C)} {c : ℝ} (a : Stat S c)

/-- Same cohomology up to object isomorphism. -/
def Same (d e : T I) : Prop :=
  ∀ k, Nonempty ((a.H k).obj d ≅ (a.H k).obj e)

abbrev Cold (s : Finset I) (d : T I) := d.Balanced Finset.univ s

variable {d e f : T I} {s : Finset I}

lemma Cold.half (h : Cold s d) : Half s := by simpa [Half] using h.card

lemma cold (hs : Half s) (w : ∀ i ∈ s, d.width i = 0) (n : d.seam.NullOn s) :
    Cold s d := ⟨Finset.subset_univ _, by simpa [Half] using hs, w,n⟩

variable {a} in
lemma Same.trans (h : Same a d e) (k : Same a e f) : Same a d f :=
  fun i => ⟨(h i).some ≪≫ (k i).some⟩

variable {a} in
lemma Same.symm (h : Same a d e) : Same a e d :=
  fun i => ⟨(h i).some.symm⟩

lemma same_down (h : Cold s d) (p : ∀ i ∈ s, d.pole i = e.pole i)
    (q : ∀ i ∈ s, d.seam i = e.seam i) (l : e ≤ d) :
    Same a e d := by
  let b : Cut (T I) := ⟨d-e,sub_nonneg.mpr l⟩
  have t := faithful_indLen.quasiIso_one a.worksOn
    (a.agrees.balanced h b fun i hi => ⟨Finset.mem_univ _, fun his => by
      simp [b,Twist.support,p i his,q i his] at hi⟩)
  rw [show e = d-b.val from (sub_sub_cancel ..).symm]
  exact fun k => ⟨Ind.yoneda.preimageIso (a.atIso _ _ ≪≫
    isoOfQuasiIsoAt (S.map (homOfLE (sub_le_self _ b.2))) k ≪≫ (a.atIso _ _).symm)⟩

lemma same (h : Cold s d) (p : ∀ i ∈ s, d.pole i = e.pole i)
    (q : ∀ i ∈ s, d.seam i = e.seam i) :
    Same a d e := by
  obtain ⟨b,db,eb⟩ := exists_ge_ge d.seam e.seam
  let f : T I := ⟨d.pole ⊔ e.pole, select (fun i j => i ∈ s ∨ j ∈ s) Or.symm d.seam b⟩
  have df : d ≤ f := ⟨le_sup_left, fun i j => by
    simp only [f,select_eq]; split
    · exact le_rfl
    · exact db i j⟩
  have ef : e ≤ f := ⟨le_sup_right, fun i j => by
    simp only [f,select_eq]; split
    · rename_i h
      rcases h with hi|hj
      · rw [q i hi]
      · rw [← d.seam.symm,q j hj,e.seam.symm]
    · exact eb i j⟩
  have p' i (hi : i ∈ s) : f.pole i = d.pole i := by simp [f,p i hi]
  have q' i (hi : i ∈ s) : f.seam i = d.seam i := by funext j; simp [f,select_eq,hi]
  have hf : Cold s f := cold h.half
    (fun i hi => by simpa [Twist.width,p' i hi,SeamTuple.offset,q' i hi] using h.width i hi)
    (fun i hi => by rw [q' i hi]; exact h.null i hi)
  exact (same_down a hf p' q' df).trans (same_down a hf
    (fun i hi => (p' i hi).trans (p i hi))
    (fun i hi => (q' i hi).trans (q i hi)) ef).symm

lemma Cold.independent (h : Cold s d) : Independent s d.graph :=
  fun i hi j hj adj => adj (h.null i hi j hj)

include a in
/-- Concentration by the two inertia tests. -/
lemma middle (h : Cold s d) {k : ℤ} (ne : k ≠ s.card) :
    IsZero ((S.obj d).homology k) := by
  rcases lt_or_gt_of_ne ne with l|l
  · have : (-d).BigOn s 0 := .of_null
      (fun i hi j hj => by simpa using h.null i hi j hj)
      (fun i hi => by simp [h.width i hi])
    have := a.frame.lower this
    exact CochainComplex.isZero_of_isGE _ ((s : Set I).ncard : ℤ) _ (by simpa)
  · have : d.BigOn s 0 := .of_null h.null (fun i hi => by simp [h.width i hi])
    have := a.frame.upper this
    have nh := h.half
    exact CochainComplex.isZero_of_isLE _ ((Nat.card I:ℤ)-(s : Set I).ncard) _ (by
      simp only [Nat.card_eq_fintype_card,Set.ncard_coe_finset]
      unfold Half at nh; omega)

include a

lemma critical [DecidableEq I] (w : ∀ i ∈ s, d.width i = 0) (n : d.seam.NullOn s)
    {u v : Finset I} (hu : u ⊆ s) (hv : v ⊆ sᶜ) (lt : v.card < u.card)
    (edge : ∀ i ∈ u, ∀ j ∈ sᶜ, d.graph.Adj i j → j ∈ v) :
    (S.obj d).Acyclic := by
  refine a.frame.toInertia.critical_zero a.frame.cr (U := u) (V := v)
    (Set.disjoint_left.mpr (fun _ hi hj => (Finset.mem_compl.mp (hv hj)) (hu hi)))
    (by simpa) (fun i hi => w i (hu hi)) ?_
  intro i hi j hj
  by_cases t : j ∈ s
  · exact n i (hu hi) j t
  · exact not_not.mp (fun adj => hj (edge i hi j (Finset.mem_compl.mpr t) adj))

lemma acyclic (h : Cold s d) (bad : ¬ Nonempty (PM d.graph)) :
    (S.obj d).Acyclic :=
  let ⟨_,hu,_,hv,lt,n⟩ := h.half.deficient bad
  critical a h.width h.null hu hv lt n

end BSD.P2.Exterior
end

/-!
# Comparing D with the block sum

Erase off the cold side, reducing both to a bipartite situation.
Erase nonnull interblock seams using Hall obstructions.
Erase null interblock seams using independent choices of sides.
Then change unary poles.
-/

noncomputable section

namespace BSD.P2.Exterior
open _root_.CategoryTheory CategoryTheory SharedCat Synthetic
open scoped Classical

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type} [Fintype I] {C : Type*} [Category* C] [Abelian C] [Length C]
  {S : ChDiagram (T I) (Ind C)} {c : ℝ} (a : Stat S c)
  {s : Finset I} {d e : T I}

lemma cold_iff (s : Finset I) (d : T I) :
    Cold s d ↔ Half s ∧ (∀ i ∈ s, d.width i = 0) ∧ Independent s d.graph :=
  ⟨fun h => ⟨h.half,h.width,h.independent⟩,
    fun ⟨h,z,n⟩ => cold h z (fun i hi j hj => not_not.mp (n i hi j hj))⟩

structure Frozen (s : Finset I) (d : T I) : Prop where
  half : Half s
  zero : ∀ i, d.width i = 0
  across (i j) : d.graph.Adj i j → (i ∈ s ↔ j ∉ s)

lemma Frozen.cold (h : Frozen s d) {u : Finset I} (hu : Half u) (n : Independent u d.graph) :
    Cold u d :=
  (cold_iff ..).mpr ⟨hu,fun i _ => h.zero i,n⟩

lemma poles (h : Frozen s d) (h' : Frozen s e) (eq : d.seam = e.seam) :
    Same a d e := by
  let f : T I := ⟨fun i => if i ∈ s then d.pole i else e.pole i, d.seam⟩
  have l : Cold s d := h.cold h.half
    (fun i hi j hj adj => ((h.across i j adj).mp hi) hj)
  have r : Cold sᶜ e := h'.cold h'.half.compl
    (fun i hi j hj adj => (Finset.mem_compl.mp hi)
      ((h'.across i j adj).mpr (Finset.mem_compl.mp hj)))
  exact (same a (e := f) l (by simp +contextual [f]) (by simp [f])).trans
    (same a (e := f) r (by simp +contextual [f]) (by simp [f,eq])).symm

/-- Change seams and set affected axes to width zero. -/
lemma change_off (h : Cold s d) (p : Row I) (edit : I → Prop)
    (ok : ∀ i ∈ s, ¬ edit i)
    (safe : ∀ i, ¬ edit i → d.width i = 0 ∧ d.seam i = p i) :
    ∃ e, Same a d e ∧ e.seam = p ∧ (∀ i, e.width i = 0) := by
  let e : T I := ⟨fun i => if edit i then (-p.offset i) • Pole.H else d.pole i,p⟩
  refine ⟨e,same a h (fun i hi => by simp [e,ok i hi])
    (fun i hi => (safe i (ok i hi)).2),rfl, fun i => ?_⟩
  by_cases hi : edit i
  · simp [Twist.width,e,hi]
  · simpa [Twist.width,e,hi,SeamTuple.offset,(safe i hi).2] using (safe i hi).1

omit [Fintype I] in
lemma smaller_graph (thin : ∀ i j, e.seam i j = d.seam i j ∨ e.seam i j = 0) :
    e.graph ≤ d.graph := by
  intro i j adj
  change e.seam i j ∉ nulls Seam at adj
  rcases thin i j with q|q
  · rwa [q] at adj
  · simp [q] at adj

lemma freeze (h : Cold s d) :
    ∃ e, Same a d e ∧ Frozen s e ∧ e.graph ≤ d.graph ∧
      ∀ i j, e.seam i j = if i ∈ s ∨ j ∈ s then d.seam i j else 0 := by
  let p := select (fun i j => i ∈ s ∨ j ∈ s) Or.symm d.seam 0
  obtain ⟨e,iso,eq,z⟩ := change_off a h p (· ∉ s)
    (fun _ hi => not_not.mpr hi) (fun i hi =>
      ⟨h.width i (not_not.mp hi),by funext j; simp [p,select_eq,not_not.mp hi]⟩)
  have seams i j : e.seam i j = if i ∈ s ∨ j ∈ s then d.seam i j else 0 := by
    simp [eq,p,select_eq]
  have le : e.graph ≤ d.graph := smaller_graph (fun i j => by rw [seams]; split <;> simp)
  refine ⟨e,iso,⟨h.half,z,fun i j adj => ⟨fun hi hj => ?_,fun hj => ?_⟩⟩, le, seams⟩
  · exact h.independent i hi j hj (le adj)
  · by_contra hi
    exact adj (by simp [seams,hi,hj])

variable {ι : Type} {J : ι → Type} (g : (Σ b, J b) ≃ I)

/-- All perfect matchings are internal. -/
@[expose] public def Keeps (G : SimpleGraph I) : Prop :=
  ∀ p : PM G, ∀ i, block g (p.mate i) = block g i

omit [Fintype I] in
lemma keeps_of_le {G G' : SimpleGraph I} (le : G ≤ G') (k : Keeps g G') : Keeps g G :=
  fun p => k ⟨p.mate,p.twice,fun i => le (p.adj i)⟩

def cross (d : T I) : Finset (I × I) :=
  Finset.univ.filter fun (i,j) => block g i ≠ block g j ∧ d.seam i j ≠ 0

@[simp] lemma mem_cross (d : T I) (i j) :
    (i,j) ∈ cross g d ↔ block g i ≠ block g j ∧ d.seam i j ≠ 0 := by simp [cross]

variable [Fintype ι] [∀ b, Fintype (J b)]

lemma avoided (h : Frozen s d) (hb : ∀ b, Half (active s (leg g b)))
    (k : Keeps g d.graph) (ne : (cross g d).Nonempty) :
    ∃ i j, (i,j) ∈ cross g d ∧ ∃ u, Cold u d ∧ i ∉ u ∧ j ∉ u := by
  -- Take a crossing *edge* if there is one.
  by_cases ex : ∃ i ∈ s, ∃ j, d.graph.Adj i j ∧ block g i ≠ block g j
  · obtain ⟨i,hi,j,adj,b⟩ := ex
    obtain ⟨u,half,x,y,n⟩ := h.half.avoid hi ((h.across i j adj).mp hi) adj (fun p eq =>
      b ((k p i).symm.trans (congrArg _ eq)))
    refine ⟨i,j,(mem_cross ..).mpr ⟨b, fun z => adj (by simp [z])⟩,u,h.cold half ?_,x,y⟩
    intro l hl m hm edge
    by_cases t : l ∈ s
    · exact n l hl t m hm ((h.across l m edge).mp t) edge
    · exact n m hm ((h.across m l edge.symm).mpr t) l hl t edge.symm
  -- Each block can contribute either side now.
  push Not at ex
  have inner l m (edge : d.graph.Adj l m) : block g l = block g m := by
    by_cases t : l ∈ s
    · exact ex l t m edge
    · exact (ex m ((h.across m l edge.symm).mpr t) l edge.symm).symm
  obtain ⟨⟨i,j⟩,pair⟩ := ne
  let r (b : ι) := if b = block g i then i ∉ s else j ∉ s
  refine ⟨i,j,pair, pick g s r, h.cold (half_pick g hb r) ?_,?_,?_⟩
  · intro l hl m hm edge
    rw [mem_pick] at hl hm
    rw [inner _ _ edge] at hl
    exact iff_not_self (hm.trans (hl.symm.trans (h.across l m edge)))
  · simp [r]
  · simp [r, ((mem_cross ..).mp pair).1.symm]

lemma thaw (h : Frozen s d) (he : Frozen s e) (hb : ∀ b, Half (active s (leg g b)))
    (k : Keeps g d.graph)
    (tr : ∀ l m, e.seam l m = if block g l = block g m then d.seam l m else 0) :
    Same a d e := by
  induction cs : cross g d using Finset.strongInductionOn generalizing d with
  | _ c₁ ih =>
  by_cases hn : (cross g d).Nonempty
  swap
  · apply poles a h he
    apply SeamTuple.ext
    funext l m
    rw [tr]
    split
    · rfl
    · rename_i b
      by_contra z
      exact hn ⟨_,(mem_cross ..).mpr ⟨b,z⟩⟩
  obtain ⟨i,j,ij,u,hu,x,y⟩ := avoided g h hb k hn
  let p := select (fun l m => l = i ∧ m = j ∨ m = i ∧ l = j) Or.symm 0 d.seam
  obtain ⟨f,iso,t,z⟩ := change_off a hu p (fun l => l = i ∨ l = j)
    (by rintro l hl (rfl|rfl); exact x hl; exact y hl)
    (fun l n => ⟨h.zero l,by
      push Not at n
      funext m
      simp [p,select_eq,n.1,n.2]⟩)
  have seams l m :
      f.seam l m = if l = i ∧ m = j ∨ m = i ∧ l = j then 0 else d.seam l m := by
    simp [t,p,select_eq]
  have le : f.graph ≤ d.graph := smaller_graph (fun l m => by rw [seams]; split <;> simp)

  refine iso.trans (ih (cross g f) ?_ ⟨h.half,z,fun l m a => h.across l m (le a)⟩
    (keeps_of_le g le k) ?_ rfl)
  · rw [← cs]
    constructor
    · rintro ⟨l,m⟩
      rw [mem_cross,mem_cross,seams]
      split
      · simp
      · exact id
    · intro l
      have := l ij
      simp [seams] at this
  · intro l m
    rw [tr]
    split
    · rename_i b
      have out := ((mem_cross ..).mp ij).1
      rw [seams, _root_.ite_eq_right]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact out b
      · exact out b.symm
    · rfl

public lemma cleared (h : Cold s d) (he : Cold s e) (hb : ∀ b, Half (active s (leg g b)))
    (k : Keeps g d.graph)
    (tr : ∀ i j, e.seam i j = if block g i = block g j then d.seam i j else 0) :
    Same a d e := by
  obtain ⟨d',i,h₁,l,t₁⟩ := freeze a h
  obtain ⟨e',j,h₂,-,t₂⟩ := freeze a he
  refine i.trans ((thaw a g h₁ h₂ hb (keeps_of_le g l k) ?_).trans j.symm)
  intro x y
  rw [t₁,t₂,tr]
  split_ifs <;> rfl

end BSD.P2.Exterior

end
end OAI.NumberTheory.BirchSwinnertonDyer
