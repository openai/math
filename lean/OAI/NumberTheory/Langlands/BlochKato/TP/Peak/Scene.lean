module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import OAI.NumberTheory.Langlands.Tensor.Full

/-! # Tap pressures: charts

Pressure uses the cost of a scored table with entries the coefficients
of products of tapped polynomials. Different charts of such products
give identical cost. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

abbrev Mono (R : Type) := R →₀ ℕ
abbrev Offer (ι : Type) := Spot ι × ℝ

structure Market (ι A Ω : Type) [Ring A] [Algebra ℚ A] where
  x : Ω
  p : Price Ω ℚ
  loc : Spot ι → Ω
  rates : Rates x (loc (.mark 0)) p A
  scale : Spot ι → ℝ
  pos : ∀ s, 0 ≤ scale s
  rent : ℝ
  rent_nn : 0 ≤ rent

abbrev Bag (ι A R : Type) [Ring A] := Multiset (Entry ι A R)

variable {b c : Bag ι A R}

def InScene (S : Scene ι A R) (b : Bag ι A R) := ∀ t ∈ b, t ∈ S

def Reads (b : Bag ι A R) (f : Signal A R) : Prop :=
  ∃ l : List (Entry ι A R), (l : Bag ι A R) = b ∧ (l.map Prod.fst).prod = f

section
variable {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

theorem InScene.mono (h : InScene S b) (k : S ⊆ T) : InScene T b :=
  fun t ht => k (h t ht)

theorem InScene.add (h : InScene S b) (k : InScene S c) : InScene S (b + c) :=
  fun t ht => (Multiset.mem_add.mp ht).elim (h t) (k t)

theorem InScene.replicate (h : t ∈ S) (n : ℕ) : InScene S (.replicate n t) :=
  fun _ hm => (Multiset.mem_replicate.mp hm).2.symm ▸ h

theorem InScene.zero : InScene S 0 := by simp [InScene]

theorem Reads.prod (h : Reads b f) (k : Reads c g) : Reads (b + c) (f * g) := by
  obtain ⟨l,rfl,rfl⟩ := h
  obtain ⟨m,rfl,rfl⟩ := k
  exact ⟨l ++ m, rfl, by simp⟩

theorem Reads.one : Reads (0 : Bag ι A R) 1 := ⟨[],rfl,rfl⟩

theorem Reads.pow (t : Entry ι A R) (n : ℕ) : Reads (.replicate n t) (t.1 ^ n) :=
  ⟨List.replicate n t, rfl, by simp⟩

theorem Reads.unique (h : Reads b f) (k : Reads b g) (hs : Legal S) (hb : InScene S b) :
    f = g := by
  obtain ⟨l,rfl,rfl⟩ := h
  obtain ⟨m,e,rfl⟩ := k
  apply ((Multiset.coe_eq_coe.mp e.symm).map _).prod_eq'
  rw [List.pairwise_map]
  exact List.pairwise_of_forall_mem_list fun t ht u hu =>
    hs.commute _ (hb t ht) _ (hb u hu)

end

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

def weight (d : Offer ι) : ℝ := w.scale d.1 * d.2
def leg (d : Offer ι) : Table Ω ℕ :=
  .single (w.loc d.1) (fun n => n * w.weight d)
def total (b : Bag ι A R) : ℝ := (b.map (fun t => w.weight t.2)).sum

@[simp] theorem total_add : w.total (b+c) = w.total b + w.total c := by simp [total]

@[simp] theorem total_zero : w.total (R := R) 0 = 0 := by simp [total]

@[simp] theorem total_rep (t : Entry ι A R) (n) :
    w.total (.replicate n t) = n * w.weight t.2 := by simp [total]

/-- Family of bag products mapped locally. -/
structure Frame (S : Scene ι A R) (F : Table Ω I) (u : I → Signal A R)
    (b : I → Bag ι A R) : Prop where
  mem : ∀ i, InScene S (b i)
  reads : ∀ i, Reads (b i) (u i)
  score : ∀ i, F.s i = w.total (b i)
  letter (i j) (t : Entry ι A R) : F.fmt.eqAt (w.loc t.2.1) i j →
    (b i).count t = (b j).count t

def Chart (S : Scene ι A R) (F : Table Ω I) (u : I → Signal A R) : Prop :=
  ∃ b, w.Frame S F u b ∧ ∀ c, InScene S c → c ∈ Set.range b

def row : Table Ω (Mono R) :=
  .single w.x (fun k => -w.rent * Finsupp.degree k)

def cost (F : Table Ω I) (u : I → Signal A R) :=
  w.rates.cost (F.prod w.row) (fun z => (u z.1).coeff z.2)

/-- Scene pressure (defined also for infinite scenes). -/
def P (S : Scene ι A R) :=
  ⨆ (I : Type) (F : Table Ω I) (u : I → Signal A R) (b) (_ : w.Frame S F u b), w.cost F u

theorem upper {d : EReal} (h : ∀ {I} {F : Table Ω I} {u b}, w.Frame S F u b →
    w.cost F u ≤ d) : w.P S ≤ d :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le h

variable {w} {F : Table Ω I} {u : I → Signal A R} {bs : I → Bag ι A R}
  {G : Table Ω J} {v : J → Signal A R} {cs : J → Bag ι A R}

theorem Frame.mono (h : w.Frame S F u bs) (k : S ⊆ T) : w.Frame T F u bs :=
  { h with mem i := (h.mem i).mono k }

theorem Frame.lower (h : w.Frame S F u bs) : w.cost F u ≤ w.P S :=
  le_iSup_of_le I (le_iSup_of_le F (le_iSup_of_le u (le_iSup_of_le bs (le_iSup_of_le h le_rfl))))

theorem mono (w : Market ι A Ω) (k : S ⊆ T) : w.P S ≤ w.P T :=
  w.upper fun h => (h.mono k).lower

theorem Chart.lower (h : w.Chart S F u) : w.cost F u ≤ w.P S :=
  h.choose_spec.1.lower

/-- Any other frame lifts locally. -/
theorem Chart.eq (h : w.Chart S F u) (hs : Legal S) : w.P S = w.cost F u := by
  refine le_antisymm (w.upper ?_) h.lower
  obtain ⟨bs,h,sur⟩ := h
  have : Nonempty I := ⟨(sur _ .zero).choose⟩
  intro J G v cs g
  choose l hl using fun j => sur _ (g.mem j)
  choose r hr using fun z => G.fmt.surjective_key z
  choose e he using fun j => F.full.surjective_code id Function.injective_id
    (fun z => F.fmt.key z (l (r z (G.fmt.key z j))))
  have eq j z : F.fmt.key z (e j) = F.fmt.key z (l (r z (G.fmt.key z j))) :=
    congrFun (he j) z
  have link j : bs (e j) = cs j := by
    apply Multiset.ext.mpr
    intro t
    rw [h.letter _ _ t ((F.fmt.key_eq ..).mp (eq j _)),hl]
    exact g.letter _ _ t ((G.fmt.key_eq ..).mp (hr ..))
  apply w.rates.copy (Prod.map e id)
  · intro z j k jk
    refine ⟨(F.fmt.key_eq ..).mp ?_,jk.2⟩
    change F.fmt.key z (e j.1) = F.fmt.key z (e k.1)
    rw [eq,eq,(G.fmt.key_eq ..).mpr jk.1]
  · intro j
    have s : G.s j.1 = F.s (e j.1) := by rw [g.score,h.score,link]
    exact add_le_add s.le le_rfl
  · intro j
    rw [(g.reads j.1).unique (link j.1 ▸ h.reads (e j.1)) hs (g.mem _)]
    rfl

theorem Frame.prod (h : w.Frame S F u bs) (k : w.Frame S G v cs) :
    w.Frame S (F.prod G) (fun z => u z.1 * v z.2) (fun z => bs z.1 + cs z.2) where
  mem _ := (h.mem _).add (k.mem _)
  reads _ := (h.reads _).prod (k.reads _)
  score z := by rw [total_add,← h.score,← k.score]
  letter _ _ t eq := by
    rw [Multiset.count_add,Multiset.count_add,h.letter _ _ t eq.1,k.letter _ _ t eq.2]

theorem Chart.union (h : w.Chart S F u) (k : w.Chart T G v) :
    w.Chart (S ∪ T) (F.prod G) (fun z => u z.1 * v z.2) := by
  obtain ⟨bs,h,sur⟩ := h
  obtain ⟨cs,k,sur'⟩ := k
  refine ⟨_,(h.mono Set.subset_union_left).prod (k.mono Set.subset_union_right),?_⟩
  intro c hc
  obtain ⟨i,hi⟩ := sur (c.filter (· ∈ S)) (fun _ ht => (Multiset.mem_filter.mp ht).2)
  obtain ⟨j,hj⟩ := sur' (c.filter (· ∉ S)) (fun t ht =>
    (hc _ (Multiset.mem_filter.mp ht).1).resolve_left (Multiset.mem_filter.mp ht).2)
  exact ⟨⟨i,j⟩, show bs i + cs j = c by rw [hi,hj]; exact Multiset.filter_add_not _ c⟩

variable (w)

theorem blank : w.Chart (R := R) ∅ (.single w.x (fun _ : Unit => 0)) (fun _ => 1) := by
  exact ⟨fun _ => 0, ⟨fun _ => .zero, fun _ => .one, fun _ => w.total_zero.symm,
    fun _ _ _ _ => rfl⟩,fun _ hc => ⟨(),(Multiset.eq_zero_of_forall_notMem hc).symm⟩⟩

theorem singleton (t : Entry ι A R) :
    w.Chart {t} (w.leg t.2) (fun n => t.1 ^ n) := by
  refine ⟨_, ⟨fun n => .replicate (Set.mem_singleton t) n, .pow t,
    fun n => (w.total_rep ..).symm, ?_⟩, fun _ hc => ⟨_,(Multiset.eq_replicate_card.mpr hc).symm⟩⟩
  intro n m a h
  rcases eq_or_ne a t with rfl|ne
  · rw [(Format.single_eqAt ..).mp h rfl]
  · simp [Multiset.count_replicate, Ne.symm ne]

variable {w}

theorem Chart.insert (h : w.Chart S F u) (t : Entry ι A R) :
    w.Chart (insert t S) (F.prod (w.leg t.2)) (fun z => u z.1 * t.1 ^ z.2) := by
  rw [← Set.union_singleton]
  exact h.union (w.singleton t)

theorem chart (w : Market ι A Ω) (hs : S.Finite) :
    ∃ I, ∃ F : Table Ω I, ∃ u, w.Chart S F u := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,_,_,w.blank⟩
  | @insert t _ _ _ ih =>
    obtain ⟨_,_,_,h⟩ := ih
    exact ⟨_,_,_,h.insert t⟩

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
