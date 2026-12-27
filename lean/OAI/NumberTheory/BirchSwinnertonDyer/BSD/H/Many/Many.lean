module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Rank.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Paths

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Many

open Flat MeasureTheory Bose
open scoped Classical RealInnerProductSpace

variable {I R E : Type}

lemma has_smul {p : TF E ℚ} {t : ℝ} {ρ : R → Pair E}
    {m} {z : Signal R ℚ Unit} {a : Pair E} (hv : p.Triv)
    (hz : Has p t ρ 1 m z a) (c : ℚ) : Has p t ρ 1 m (c • z) a := by
  let y : Signal R ℚ Unit := Signal.C (fun _ => c)
  have hy : Has p t ρ 1 m y (a.1,0) :=
    Has.held (fun _ _ _ => rfl) (by
      rw [hv]; intro; simp only [LogVal.trivial]; split <;> simp)
  have e : c • z = y * z := by ext u : 1; exact Algebra.smul_def c (z u)
  rw [e]
  refine Has.via (s':=[(y,a.1,0),(z,a)]) (fun s g => ?_) ?_
  · nth_rw 1 [show a = (a.1,0+a.2) by simp]
    exact price_mul_impl _ _ _ _ (g (by simp)) (g (by simp))
  · simpa using And.intro hy hz

variable [Fintype R]

def form : (R → ℚ) →ₗ[ℚ] Signal R ℚ Unit where
  toFun v := ∑ r, v r • Signal.X r
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by simp [mul_smul, Finset.smul_sum]

lemma form_single (r : R) : form (Pi.single r 1) = Signal.X r := by
  simp [form, Pi.single_apply, ite_smul]

abbrev Board (R E : Type) := Finset ((R → ℚ) × Pair E)

def tapsOf (s : Board R E) : Bose E R ℚ Unit :=
  s.toList.map (fun i => (form i.1,i.2))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bulk (s : Board R E) (a : ℝ) (q : E) :=
  Rank.bulk s Prod.fst (fun i => i.2.eval q) a

def Proper (s : Board R E) (a : ℝ) : Prop :=
  ∀ i ∈ s, i.2.2 < a

lemma read {p : TF E ℚ} (hv : p.Triv) (s : Board R E) (t a : ℝ)
    (v : R → ℚ) (b : Pair E) (q : E) :
    form v ∈ AddSubgroup.closure
      {x | ∃ y ∈ ((0,a) :: s.toList.map Prod.snd),
        Has p t (fun _ => (0,a)) 1 (tapsOf s) x y ∧
        b.eval q - (bulk (insert (v,b) s) a q - bulk s a q) ≤ Pair.eval y q} := by
  let l := b.eval q - (bulk (insert (v,b) s) a q - bulk s a q)
  rcases le_or_gt l a with h|h
  · refine AddSubgroup.subset_closure ⟨_,List.mem_cons_self,?_,by simpa [Pair.eval,l] using h⟩
    exact Has.sum fun r _ => has_smul hv (Has.row r) (v r)
  have e := Rank.read s Prod.fst (fun i => i.2.eval q) a (v,b) h rfl
  let G := AddSubgroup.closure
    {x | ∃ y ∈ ((0,a) :: s.toList.map Prod.snd),
      Has p t (fun _ => (0,a)) 1 (tapsOf s) x y ∧ l ≤ Pair.eval y q}
  suffices ∀ c : ℚ, form (c • v) ∈ G by simpa only [one_smul] using this 1
  refine Submodule.span_induction (p:=fun u _ => ∀ c : ℚ, form (c • u) ∈ G)
    ?_ ?_ ?_ ?_ e
  · rintro _ ⟨i,⟨hi,hle⟩,rfl⟩ c
    rw [map_smul]
    refine AddSubgroup.subset_closure ⟨i.2,?_,has_smul hv (Has.mem ?_) c,hle⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,by simpa, rfl⟩)
    · exact List.mem_map.mpr ⟨i, by simpa, rfl⟩
  · simp
  · intro _ _ _ _ hx hy c
    rw [smul_add, map_add]
    exact G.add_mem (hx _) (hy _)
  · intro _ _ _ hx c
    rw [smul_smul]; apply hx

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def error (p : TF E ℚ) (t a : ℝ) (s : Board R E) : EReal :=
  fee p t (fun _ => (0,a)) (tapsOf s) - ↑(∫ q, bulk s a q ∂nu t)

variable {p : TF E ℚ} {t a : ℝ} {s s' : Board R E}

omit [Fintype R] in
lemma Proper.integrable (hs : Proper s a) (t : ℝ) : Integrable (bulk s a) (nu t) := by
  refine Rank.integrable s Prod.fst a (g:=fun q i => i.2.eval q) fun i hi => ?_
  let c : Clause E := ⟨(0,a),[i.2]⟩
  have hc : c.Proper := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact .inl (hs i hi)
  have e : c.gap = fun q => max (i.2.eval q - a) 0 := by
    funext q
    refine eq_of_forall_ge_iff fun x => ?_
    rw [Clause.gap,sub_le_iff_le_add,c.profile_le]
    simp [c,Pair.eval,and_comm]
  exact e ▸ hc.integrable_gap t

variable [Nontrivial E] (hp : p.Realizes) (hv : p.Triv) (ht : 0 < t)

omit [Fintype R] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma Proper.subset (hs : Proper s a) (h : s' ⊆ s) : Proper s' a := fun i hi => hs i (h hi)

include hp hv ht

lemma error_insert (i) (h : Proper (insert i s) a) :
    error p t a (insert i s) ≤ error p t a s := by
  have hs := h.subset (Finset.subset_insert ..)
  unfold error
  rw [EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, add_assoc,
    add_comm (-_), ← EReal.coe_neg, ← EReal.coe_add, ←sub_eq_add_neg,
    ←integral_sub (h.integrable t) (hs.integrable t)]
  apply le_trans (val_mono p t (fun _ => (0,a)) 1
    (s':=(form i.1,i.2)::tapsOf s) ?_)
  · refine via_menu hp ht isometry_id (a:=i.2) ((0,a) :: s.toList.map Prod.snd)
      ((h.integrable t).sub (hs.integrable t)) (Filter.Eventually.of_forall fun q => ⟨?_,?_⟩)
    · exact sub_nonneg.mpr (Rank.le_bulk_insert s Prod.fst (fun i => i.2.eval q) a i)
    · exact read hv s t a i.1 i.2 q
  · intro x hx
    obtain ⟨j,g,rfl⟩ := List.mem_map.mp hx
    rcases Finset.mem_insert.mp (Finset.mem_toList.mp g) with rfl|hj
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,by simpa,rfl⟩)

lemma error_anti (hs : Proper s a) (h : s' ⊆ s) :
    error p t a s ≤ error p t a s' := by
  obtain ⟨d,rfl⟩ : ∃ d, s = d ∪ s' := ⟨s,(Finset.union_eq_left.mpr h).symm⟩
  clear h
  induction d using Finset.induction_on with
  | empty => simp
  | insert i d _ ih =>
    rw [Finset.insert_union] at hs ⊢
    exact (error_insert hp hv ht i hs).trans (ih (hs.subset (Finset.subset_insert ..)))

lemma error_nonneg (hs : Proper s a) : 0 ≤ error p t a s := by
  let c : Clause E := ⟨(0,a),s.toList.map Prod.snd⟩
  have hc : c.Proper := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact .inl (hs i (by simpa using hi))
  let basis := Finset.univ.image fun r : R => Pi.single r (1:ℚ)
  let d := s ∪ basis ×ˢ c.tail.toFinset
  have loc : ∀ i ∈ d, i.2 ∈ c.tail := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact List.mem_map.mpr ⟨i, by simpa,rfl⟩
    simpa using (Finset.mem_product.mp hi).2
  have hd : Proper d a := by
    intro i hi
    obtain ⟨j,hj,e⟩ := List.mem_map.mp (loc i hi)
    rw [←e]; exact hs j (by simpa using hj)
  refine le_trans ?_ (error_anti hp hv ht hd Finset.subset_union_left)
  rw [error, EReal.sub_nonneg (by simp) (by simp)]
  have bound (q) : bulk d a q ≤ (Fintype.card R:ℝ) * c.gap q := by
    rw [show Fintype.card R = Module.finrank ℚ (R → ℚ) by simp]
    apply Rank.bulk_le _ _ _ _ (Clause.gap_nonneg _)
    intro i hi
    rw [Clause.gap, show c.head.eval q = a by simp [c,Pair.eval]]
    exact sub_le_sub_right ((c.le_profile ..).mpr
      ⟨_,List.mem_cons_of_mem _ (loc i hi),le_rfl⟩) _
  refine (EReal.coe_le_coe (integral_mono (hd.integrable t)
    ((hc.integrable_gap t).const_mul _) bound)).trans ?_
  have star := stars_indep p t (fun _ : R => c.head) 1 (s:= ([] : Bose E R ℚ Unit)) _
    id Function.injective_id (by simp) (Finset.nodup_toList Finset.univ) (fun _ => c.tail)
  have nil : val p t (fun _ : R => c.head) 1 ([] : Bose E R ℚ Unit) = 0 := fee_nil ..
  simp only [nil,id_eq,hc.formula hp ht,List.append_nil,zero_add,List.map_const',
    List.sum_replicate, Finset.length_toList, Finset.card_univ] at star
  rw [integral_const_mul, ← nsmul_eq_mul, EReal.coe_nsmul, ←star]
  refine val_mono _ _ _ _ fun x hx => ?_
  obtain ⟨r,_,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  let i : (R → ℚ) × Pair E := (Pi.single r 1,y)
  have hi : i ∈ d := Finset.mem_union_right _ (Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨r,by simp,rfl⟩,List.mem_toFinset.mpr hy⟩)
  exact List.mem_map.mpr ⟨i, by simpa, by simp [i, form_single]⟩

lemma price (hs : Proper s a) :
    fee p t (fun _ => (0,a)) (tapsOf s) = ↑(∫ q, bulk s a q ∂nu t) := by
  have hz : error p t a s = 0 := by
    refine le_antisymm ((error_anti hp hv ht hs (Finset.empty_subset _)).trans ?_)
      (error_nonneg hp hv ht hs)
    simp [error,tapsOf,fee_nil,bulk,Rank.bulk_empty]
  unfold error at hz
  rw [←zero_add (↑(∫ q, bulk s a q ∂nu t) : EReal), ←hz, EReal.sub_add_cancel]

theorem formula
    (l : Finset I) (v : I → R → ℚ) (b : I → Pair E) (hb : ∀ i ∈ l, (b i).2 < a) :
    let f (q : E) := Rank.bulk l v (fun i => (b i).eval q) a
    let L := (taps t (fun i : l => b i)).prod (rows t (fun _ : R => (0,a)))
    Integrable f (nu t) ∧
      p.price L (entry (fun i => form (v i)) ()) = ↑(∫ q, f q ∂nu t) := by
  intro f L
  let s := l.image fun i => (v i,b i)
  have hs : Proper s a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hb i hi
  have : f = bulk s a := by
    funext q
    rw [bulk,Rank.bulk_image]
  rw [this]
  refine ⟨hs.integrable t,?_⟩
  rw [←price hp hv ht hs]
  let tap (i : l) := (form (v i),b i)
  trans fee p t (fun _ => (0,a)) (Finset.univ.toList.map tap)
  · rw [fee_eq, fac_all, family, Factor.price_of]
    simp [L,tap,finsum_eq_sum_of_fintype]
  refine val_congr _ _ _ _ fun x => ?_
  simp [tapsOf,tap,s]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Many
