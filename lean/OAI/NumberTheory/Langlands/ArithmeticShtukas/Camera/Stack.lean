module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Planar
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack.PackPrice
public import OAI.NumberTheory.Langlands.Price.Rank

/-!
# Direct sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

open Preadditive

section

variable {T : TriCat.{0}} (Q : Price T) (p : ℝ) {A B C : T}

/-- Compare two arrow ranks by the obstruction on a fiber. -/
lemma priceGap (a : A ⟶ B) (b : A ⟶ C) (e : ℝ)
    (h : ∀ (Z : T) (u : Z ⟶ A), u ≫ a = 0 → Q.rk p (u ≫ b) ≤ e) :
    Q.rk p b ≤ Q.rk p a + e := by
  obtain ⟨_,u,t⟩ := T.fiber a
  linarith [Q.rk_add p t, Q.rk_le_comp_add p u b, h _ u t.comp]

lemma rank_sum_le {ι : Type} (s : Finset ι) (a : ι → (A ⟶ B)) :
    Q.rk p (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Q.rk p (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    refine priceGap Q p (a i) _ _ fun _ u hu => ?_
    rw [comp_add, hu, zero_add]
    exact (Q.rk_comp_le_right ..).trans ih

end

variable {J : Type} [Fintype J]

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


lemma incoming_pack {V : X.Act} (q : Pack V J)
    (exactS : TriCat.Exact E.S) {s : Finset (E.S ⟶ E.S)} {η : ℝ}
    (h : ∀ j, Incoming E f (q.obj j) s η) :
    Incoming E f V s (∑ _ : J, η) := by
  intro T g test
  nth_rw 1 [← Category.id_comp g, ← (q.map exactS).total]
  rw [sum_comp]
  refine (rank_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Category.assoc]
  refine ((Y.P I).rk_comp_le_right ..).trans (h j T _ fun m hm => ?_)
  change _ ≫ _ ≫ E.S.map (q.incl j) ≫ g = 0
  rw [← m.naturality_assoc, ← E.β.naturality_assoc, test _ hm, comp_zero]

/-- Reactivate along a cell projection (=the only use of Local here). -/
lemma clause_natural (loc : F.Local)
    {V V' : X.Act} (p : Cooled G X V) (p' : Cooled G X V')
    (σ : h.Index) (r : V ⟶ V') :
    ∃ a : Mor (F.A σ ⟨_,p⟩) (F.A σ ⟨_,p'⟩),
      ∀ m, clause F p σ m ≫ (h.act σ).map (E.S.map r) =
        (P.op.map a (aid F.B)).unheart ≫ clause F p' σ m := by
  obtain ⟨a, e⟩ := loc σ ⟨_,p⟩ ⟨_,p'⟩ ((lens G X 0).map r)
  refine ⟨a, fun m => ?_⟩
  unfold clause
  erw [Category.assoc, ← Functor.map_comp, Category.assoc, ← m.naturality,
      ← E.β.naturality_assoc r, Functor.map_comp, Functor.comp_map,
      ← Category.assoc, e, Category.assoc]


def Rack.stack {T : Ac.{0}} {B : T} (W : J → Rack B) : Rack B where
  J := Σ j, (W j).J
  D i := (W i.1).D i.2
  via i := (W i.1).via i.2

lemma Rack.rank_stack {B : Heart Y f} (W : J → Rack B) :
    (stack W).rank = ∑ j, (W j).rank :=
  Fintype.sum_sigma' (fun j d => (Y.P I).sine f ((W j).D d))

lemma zeroFirst {L R T : Ac.{0}} (P : BiAF L R T) {A C : L} {B D : R} (g : Mor B D) :
    P.map (0 : Mor A C) g = 0 := by
  have h := P.add_map (0 : Mor A C) 0 g; rw [add_zero] at h; exact (left_eq_add.mp h)

lemma hears_pack {V : X.Act} (q : Pack V J) (exactS : TriCat.Exact E.S)
    (loc : F.Local) {σ : h.Index} (exactσ : TriCat.Exact (h.act σ))
    (p : Cooled G X V) {p' : ∀ j, Cooled G X (q.obj j)}
    {tests : (E.S ⟶ E.S) → Prop}
    {W : J → Rack F.B} {η : ℝ} {c : J → ℝ}
    (all : ∀ j, Hears F (W j) (p' j) σ tests η (c j)) :
    Hears F (Rack.stack W) p σ tests (∑ _ : J, η) (∑ j, c j) := by
  classical
  choose K Kfin C l bound hh using all
  choose a ae using fun j => clause_natural loc p (p' j) σ (q.proj j)
  let v j := (P.op.map (a j) (aid F.B)).unheart
  refine ⟨Σ j, K j, inferInstance, fun i => C i.1 i.2,
    fun m ⟨j,i⟩ (k : Σ j, (W j).J) =>
      if h : k.1 = j then a j ≫ₐ l j m i (h ▸ k.2) else 0,
    ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => bound j
  intro ι _ m hm Z g A B
  let r := (q.map exactS).map exactσ
  let g' j k := g k ≫ v j
  have e₁ j : A ≫ r.proj j = ∑ k, g' j k ≫ clause F (p' j) σ (m k) := by
    unfold A
    rw [sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Category.assoc]
    exact (congrArg (g k ≫ ·) (ae j (m k))).trans (Category.assoc ..).symm
  have e₂ j (i : K j) (d : (W j).J) :
      B ⟨j,i⟩ ⟨j,d⟩ = ∑ k, g' j k ≫ (P.op.map (l j (m k) i d) ((W j).via d)).unheart := by
    unfold B
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dite_true]
    have t := P.op.map_seq (a j) (l j (m k) i d) (aid _) ((W j).via d)
    rw [Mor.aid_seq] at t
    unfold g'
    rw [Category.assoc]
    exact congrArg (g k ≫ ·) (congrArg Mor.unheart t)
  constructor
  · rintro z ⟨j,i⟩ ⟨j',d⟩
    by_cases h : j' = j
    · subst j'
      rw [e₂]
      exact (hh j ι m hm Z (g' j)).1 (by rw [← e₁, z, zero_comp]; rfl) i d
    unfold B
    simp [h, zeroFirst]
  · intro z
    rw [← Category.comp_id A, ← r.total, comp_sum]
    refine (rank_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Category.assoc, e₁]
    exact ((Y.P I).rk_comp_le_left ..).trans ((hh j ι m hm Z (g' j)).2 fun i d => (e₂ j i d).symm.trans (z _ _))


lemma Hears.mono {V : X.Act} {p : Cooled G X V} {W : Rack F.B} {σ : h.Index}
    {tests : (E.S ⟶ E.S) → Prop} {η η' c c' : ℝ} (hp : Hears F W p σ tests η c)
    (he : η ≤ η') (hc : c ≤ c') : Hears F W p σ tests η' c' := by
  obtain ⟨K,k,C,l,c,b⟩ := hp
  refine ⟨K,k,C,l,c.trans hc, fun ι _ m hm Z g => ?_⟩
  exact ⟨(b ι m hm Z g).1, fun z => ((b ι m hm Z g).2 z).trans he⟩

lemma finer (J : Type) [Fintype J] {η : ℝ} (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ (∑ _ : J, ε) ≤ η := by
  refine ⟨η / (Fintype.card J + 1), by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

lemma incoming_mono {V : X.Act} {s t : Finset (E.S ⟶ E.S)} {η ε : ℝ}
    (h : Incoming E f V s ε) (st : s ⊆ t) (e : ε ≤ η) :
    Incoming E f V t η :=
  fun T g q => (h T g fun _ m => q _ (st m)).trans e

variable {masks : Set (E.S ⟶ E.S)} {tags : ℕ → Tags E.S} {n : ℕ → ℕ}

lemma incoming_uniform {V : J → X.Act} (read : ∀ j, Readable F masks tags n (V j))
    (η : ℝ) (hp : 0 < η) :
    ∃ s : Finset (E.S ⟶ E.S), (s : Set _) ⊆ masks ∧ ∀ j, Incoming E f (V j) s η := by
  classical
  choose s sub inc using fun j => (read j).incoming η hp
  refine ⟨Finset.univ.biUnion s, ?_, fun j => incoming_mono (inc j) ?_ le_rfl⟩
  · intro m h
    obtain ⟨j,-,hm⟩ := Finset.mem_biUnion.mp h
    exact sub j hm
  · exact fun _ h => Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩

lemma readable_pack {V : X.Act} (q : Pack V J)
    (exactΓ : TriCat.Exact (lens G X 0)) (exactS : TriCat.Exact E.S)
    (loc : F.Local) (exactσ : ∀ σ, TriCat.Exact (h.act σ))
    (read : ∀ j, Readable F masks tags n (q.obj j)) :
    Readable F masks tags n V where
  cooled := ((q.map exactΓ).icc ..).mpr fun j => (read j).cooled
  heart :=
    ⟨((q.map exactS).high ..).mpr fun j => (read j).heart.1,
      ((q.map exactS).low ..).mpr fun j => (read j).heart.2⟩
  incoming η hp := by
    obtain ⟨ε,hp,h⟩ := finer J hp
    obtain ⟨s,sub,inc⟩ := incoming_uniform read ε hp
    exact ⟨s,sub,incoming_mono (incoming_pack q exactS inc) (by rfl) h⟩

  hears s sub d η hp := by
    obtain ⟨ε,hp,h⟩ := finer J hp
    choose c good using fun j => (read j).hears s sub ((Fintype.card J + 1) * d) ε hp
    refine ⟨∑ j, c j, ?_⟩
    filter_upwards [eventually_all.mpr good] with t ht
    choose W card rank hears using ht
    refine ⟨Rack.stack W, ?_, ?_, fun σ =>
      (hears_pack q exactS loc (exactσ σ) _ (fun j => hears j σ)).mono h le_rfl⟩
    · change d * Fintype.card (Σ j, (W j).J) ≤ _
      rw [Fintype.card_sigma]
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (Fintype.card J))
      rw [← mul_assoc, Finset.mul_sum]
      refine (Finset.sum_le_sum (fun j _ => card j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      gcongr
      exact Nat.le_succ _
    · rw [Rack.rank_stack]
      exact Finset.sum_le_sum (fun j _ => rank j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
