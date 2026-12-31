module

public import OAI.NumberTheory.Langlands.GLPairs
public import OAI.NumberTheory.Langlands.BZ.ProductList
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.SmRep.ExactOp.ExactOpLength

/-!
# Fusion and box product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}

section Helpers

variable {α β : Type*}

/-- Reduce additive identities to singletons. -/
@[elab_as_elim]
lemma msInduction {p : Multiset α → Prop} (m : Multiset α)
    (zero : p 0) (add : ∀ m n, p m → p n → p (m+n)) (single : ∀ x, p {x}) : p m := by
  induction m using Multiset.induction_on with
  | empty => exact zero
  | @cons x m ih => simpa using add {x} m (single x) ih

lemma msBind_mono {m n : Multiset α} (h : m ≤ n) (f : α → Multiset β) :
    m.bind f ≤ n.bind f := by
  obtain ⟨_,rfl⟩ := exists_add_of_le h
  rw [Multiset.add_bind]
  exact le_self_add

lemma msBind_id (m : Multiset α) : (m.bind fun x => {x}) = m := by
  induction m using Multiset.induction_on <;> simp_all

end Helpers

lemma mem_fusion {m n : Multiset (Irr K)} {x : Irr K} :
    x ∈ fusion m n ↔ ∃ y ∈ m, ∃ z ∈ n, x ∈ y.cross z := by simp [fusion]

lemma mem_box {m n : Multiset (Irr K × Irr K)} {p : Irr K × Irr K} :
    p ∈ box m n ↔ ∃ x ∈ m, ∃ y ∈ n, p.1 ∈ x.1.cross y.1 ∧ p.2 ∈ x.2.cross y.2 := by simp [box]

lemma mem_coprod {m : Multiset (Irr K)} {p : Irr K × Irr K} :
    p ∈ coprod m ↔ ∃ x ∈ m, p ∈ x.cuts := Multiset.mem_bind

section

variable (m m' n n' : Multiset (Irr K))

@[simp] lemma zero_fusion : fusion 0 n = 0 := by simp [fusion]
@[simp] lemma fusion_zero : fusion m 0 = 0 := by simp [fusion]

lemma add_fusion : fusion (m+m') n = fusion m n + fusion m' n := by simp [fusion]
lemma fusion_add : fusion m (n+n') = fusion m n + fusion m n' := by simp [fusion]

lemma fusion_mono {m m' n n' : Multiset (Irr K)} (h : m ≤ m') (k : n ≤ n') :
    fusion m n ≤ fusion m' n' := by
  obtain ⟨_,rfl⟩ := exists_add_of_le h
  obtain ⟨_,rfl⟩ := exists_add_of_le k
  rw [add_fusion, fusion_add]
  exact le_self_add.trans le_self_add

lemma fusion_singleton (x y : Irr K) :
    fusion {x} {y} = x.cross y := by simp [fusion]

lemma fusion_comm [HopfTheory K] : fusion m n = fusion n m := by
  unfold fusion
  rw [Multiset.bind_bind m n]
  simp only [Irr.cross_comm]

end

section

variable (m m' n n' : Multiset (Irr K × Irr K))

@[simp] lemma zero_box : box 0 n = 0 := by simp [box]
@[simp] lemma box_zero : box m 0 = 0 := by simp [box]

lemma add_box : box (m+m') n = box m n + box m' n := by simp [box]
lemma box_add : box m (n+n') = box m n + box m n' := by simp [box]

lemma box_mono {m m' n n' : Multiset (Irr K × Irr K)} (h : m ≤ m') (k : n ≤ n') :
    box m n ≤ box m' n' := by
  obtain ⟨_,rfl⟩ := exists_add_of_le h
  obtain ⟨_,rfl⟩ := exists_add_of_le k
  rw [add_box, box_add]
  exact le_self_add.trans le_self_add

lemma box_singleton (x y : Irr K × Irr K) :
    box {x} {y} = (x.1.cross y.1) ×ˢ (x.2.cross y.2) := by simp [box]

lemma box_comm [HopfTheory K] : box m n = box n m := by
  unfold box
  rw [Multiset.bind_bind m n]
  simp only [Irr.cross_comm]

end

@[simp] lemma coprod_zero : coprod (K := K) 0 = 0 := by simp [coprod]

lemma coprod_add (m n : Multiset (Irr K)) : coprod (m+n) = coprod m + coprod n := by
  simp [coprod]

lemma coprod_mono {m n : Multiset (Irr K)} (h : m ≤ n) : coprod m ≤ coprod n :=
  msBind_mono h Irr.cuts

@[simp] lemma coprod_singleton (x : Irr K) : coprod {x} = x.cuts := by simp [coprod]

lemma coprod_fusion [HopfTheory K] (m n : Multiset (Irr K)) :
    coprod (fusion m n) = box (coprod m) (coprod n) := by
  induction m using msInduction with
  | zero => simp
  | add _ _ ih ih' => simp only [add_fusion, coprod_add, ih, ih', add_box]
  | single x =>
    induction n using msInduction with
    | zero => simp
    | add _ _ ih ih' => simp only [fusion_add, coprod_add, ih, ih', box_add]
    | single y =>
      rw [fusion_singleton, coprod_singleton, coprod_singleton, Irr.coprod_cross]

lemma constituents_ind [PairTheory K] (h : a+b=n)
    {σ : SmRep (MGL a K × MGL b K)} (hσ : σ.FiniteLength) (hi : (ind a b h σ).FiniteLength) :
    constituents (ind a b h σ) = (pairs σ).bind fun p => p.1.cross p.2 := by
  subst n
  rw [constituents, (exactOp_ind rfl).factors hσ hi, Multiset.map_bind, pairs, Multiset.bind_map]
  exact Multiset.bind_congr fun x _ =>
    constituents_congr ((exactOp_ind rfl).iso (isIso_pairOf x.irred))

variable {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

lemma constituents_prodAt_of_finite (h : a+b=n)
    (hp : π.FiniteLength) (ht : τ.FiniteLength) (hpt : (prodAt h π τ).FiniteLength) :
    constituents (prodAt h π τ) = fusion (constituents π) (constituents τ) := by
  subst n
  rw [constituents, SmRep.ExactOp.factors₂ (exactOp_prodAt_right rfl)
    (exactOp_prodAt_left rfl) hp ht hpt]
  simp only [fusion, constituents, Multiset.map_bind, Multiset.bind_map]
  rfl

lemma constituents_prodAt [LengthTheory K] (h : a+b=n)
    (hp : π.FiniteLength) (ht : τ.FiniteLength) :
    constituents (prodAt h π τ) = fusion (constituents π) (constituents τ) :=
  constituents_prodAt_of_finite h hp ht (finiteLength_prodAt h hp ht)

lemma constituents_prod [LengthTheory K] (hp : π.FiniteLength) (ht : τ.FiniteLength) :
    constituents (prod π τ) = fusion (constituents π) (constituents τ) :=
  constituents_prodAt rfl hp ht

namespace Irr

@[simp] lemma cross_one (x : Irr K) : x.cross 1 = {x} := by
  rw [cross, (prod_one_right _).constituents_eq, constituents_rep]

@[simp] lemma one_cross (x : Irr K) : (1 : Irr K).cross x = {x} := by
  rw [cross, (prod_one_left _).constituents_eq, constituents_rep]

lemma rank_cross {x y z : Irr K} (hz : z ∈ x.cross y) : z.rank = x.rank + y.rank :=
  (occurs_of_mem_constituents hz).rank

variable [LengthTheory K]

lemma mem_cross {x y z : Irr K} : z ∈ x.cross y ↔ z.Occurs (prod x.rep y.rep) :=
  mem_constituents (finiteLength_prod x.irred.finiteLength y.irred.finiteLength)

lemma cross_assoc [LowerAssociation K] (x y z : Irr K) :
    fusion (x.cross y) {z} = fusion {x} (y.cross z) := by
  have hx := x.irred.finiteLength
  have hy := y.irred.finiteLength
  have hz := z.irred.finiteLength
  rw [cross, cross, ← constituents_rep z, ← constituents_rep x,
    ← constituents_prod (finiteLength_prod hx hy) hz,
    ← constituents_prod hx (finiteLength_prod hy hz)]
  exact (prod_assoc ..).constituents_eq

end Irr

@[simp] lemma fusion_one (m : Multiset (Irr K)) : fusion m {1} = m := by
  simp [fusion, msBind_id]

@[simp] lemma one_fusion (m : Multiset (Irr K)) : fusion {1} m = m := by
  rw [fusion, Multiset.singleton_bind, funext (Irr.one_cross (K := K)), msBind_id]

@[simp] lemma box_one (m : Multiset (Irr K × Irr K)) : box m {(1,1)} = m := by
  simp [box, msBind_id]

@[simp] lemma one_box (m : Multiset (Irr K × Irr K)) : box {(1,1)} m = m := by
  simp [box, msBind_id]

lemma fusion_assoc [LengthTheory K] [LowerAssociation K] (m n k : Multiset (Irr K)) :
    fusion (fusion m n) k = fusion m (fusion n k) := by
  induction m using msInduction with
  | zero => simp
  | add _ _ ih ih' => simp only [add_fusion, ih, ih']
  | single x =>
    induction n using msInduction with
    | zero => simp
    | add _ _ ih ih' => simp only [fusion_add, add_fusion, ih, ih']
    | single y =>
      induction k using msInduction with
      | zero => simp
      | add _ _ ih ih' => simp only [fusion_add, ih, ih']
      | single z => rw [fusion_singleton, fusion_singleton, Irr.cross_assoc]

section Packet

variable {x y : Irr K} {l : List (Irr K)}

private lemma induce_nil_iso : HIso (induce []) (1 : Irr K).rep :=
  .of_isIso Irr.rep_one.symm

@[simp] lemma packet_nil : packet ([] : List (Irr K)) = {1} :=
  induce_nil_iso.constituents_eq.trans (Irr.constituents_rep _)

@[simp] lemma packet_singleton (x : Irr K) : packet [x] = {x} :=
  (induce_singleton x).constituents_eq.trans x.constituents_rep

@[simp] lemma packet_pair (x y : Irr K) : packet [x,y] = x.cross y :=
  (induce_pair x y).constituents_eq

lemma rank_packet (h : x ∈ packet l) : x.rank = totalRank l :=
  (occurs_of_mem_constituents h).rank

namespace Irr

lemma Lies.embeds (h : x.Lies l) : x.Embeds (induce l) := h
lemma Lies.rank (h : x.Lies l) : x.rank = totalRank l := h.embeds.rank

@[simp] lemma lies_nil : x.Lies [] ↔ x = 1 := by
  rw [Lies, induce_nil_iso.embeds_iff, embeds_rep_iff]

@[simp] lemma lies_singleton : x.Lies [y] ↔ x = y := by
  rw [Lies, (induce_singleton y).embeds_iff, embeds_rep_iff]

lemma lies_pair {z : Irr K} : x.Lies [y,z] ↔ x.Embeds (prod y.rep z.rep) :=
  (induce_pair y z).embeds_iff _

lemma lies_of_packet_eq (h : packet l = {x}) : x.Lies l :=
  ((HIso.iff_constituents x).mpr h).embeds

lemma lies_append [LowerAssociation K] {l' : List (Irr K)} :
    x.Lies (l ++ l') ↔ x.Embeds (prod (induce l) (induce l')) :=
  (induce_append l l').embeds_iff _

lemma Lies.append [LowerAssociation K] {z : Irr K} {l' : List (Irr K)}
    (hx : x.Lies [y,z]) (hy : y.Lies l) (hz : z.Lies l') : x.Lies (l ++ l') :=
  lies_append.mpr ((lies_pair.mp hx).htrans (HEmbeds.prod hy hz))

lemma Lies.cons {z : Irr K} (hx : x.Lies [y,z]) (hz : z.Lies l) : x.Lies (y :: l) :=
  (lies_pair.mp hx).htrans (HEmbeds.prod (.refl _) hz)

end Irr

section

variable [LengthTheory K]

lemma mem_packet : x ∈ packet l ↔ x.Occurs (induce l) :=
  mem_constituents (finiteLength_induce l)

lemma packet_cons (x : Irr K) (l : List (Irr K)) :
    packet (x :: l) = fusion {x} (packet l) := by
  rw [← x.constituents_rep]
  exact constituents_prod x.irred.finiteLength (finiteLength_induce _)

lemma packet_append [LowerAssociation K] (l l' : List (Irr K)) :
    packet (l ++ l') = fusion (packet l) (packet l') :=
  (induce_append l l').constituents_eq.trans <|
    constituents_prod (finiteLength_induce l) (finiteLength_induce l')

lemma mem_packet_cons : x ∈ packet (y :: l) ↔ ∃ z ∈ packet l, x ∈ y.cross z := by
  simp [packet_cons, mem_fusion]

lemma mem_packet_append [LowerAssociation K] {l' : List (Irr K)} :
    x ∈ packet (l ++ l') ↔ ∃ y ∈ packet l, ∃ z ∈ packet l', x ∈ y.cross z := by
  rw [packet_append, mem_fusion]

lemma Irr.exists_lies (l : List (Irr K)) : ∃ x : Irr K, x.Lies l :=
  Irr.exists_embeds (finiteLength_induce l) (nontrivial_induce l)

lemma Irr.Lies.mem (h : x.Lies l) : x ∈ packet l := mem_packet.mpr h.embeds.occurs

lemma exists_mem_packet (l : List (Irr K)) : ∃ x, x ∈ packet l := by
  obtain ⟨x,h⟩ := Irr.exists_lies l
  exact ⟨x,h.mem⟩

lemma Irr.exists_mem_cross (x y : Irr K) : ∃ z, z ∈ x.cross y := by
  rw [← packet_pair]
  exact exists_mem_packet _

end

lemma packet_perm [HopfTheory K] {l' : List (Irr K)} (h : l.Perm l') :
    packet l = packet l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [packet_cons, packet_cons, ih]
  | swap x y l =>
    simp only [packet_cons, ← fusion_assoc]
    rw [fusion_comm {x} {y}]
  | trans _ _ ih ih' => exact ih.trans ih'

end Packet

end OAI.NumberTheory.Langlands.BZ
