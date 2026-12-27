module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Combine

/-!
# Detecting decompositions by Betti

A family of pure maps, not necessarily of the same bidegree,
exhibits a direct sum decomposition if it does so on total Betti cohomology.

Main names: `M.PB`, `M.pb`, `M.pb_dual`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

variable {I : Type*} [Fintype I]
variable {X X' Z : Obj} {Y Y' : I → Obj}

/-- A biproduct presentation with projections `p` and inclusions `q`. -/
structure PB (p : ∀ i, M X (Y i)) (q : ∀ i, M (Y i) X) : Prop where
  diag : ∀ i, q i ≫ᵐ p i = id (Y i)
  off : ∀ ⦃i j⦄, i ≠ j → q i ≫ᵐ p j = 0
  total : ∑ i, p i ≫ᵐ q i = id X

namespace PB

variable {p : ∀ i, M X (Y i)} {q : ∀ i, M (Y i) X} (d : PB p q)
include d

lemma sum_left (f : M X Z) : ∑ i, p i ≫ᵐ q i ≫ᵐ f = f := by
  simp_rw [← assoc]
  rw [← sum_comp,d.total,id_comp]

lemma sum_right (f : M Z X) : ∑ i, f ≫ᵐ p i ≫ᵐ q i = f := by
  rw [← comp_sum,d.total,comp_id]

lemma ext {f g : M X Z} (h : ∀ i, q i ≫ᵐ f = q i ≫ᵐ g) : f = g := by
  rw [← d.sum_left f, ← d.sum_left g]
  simp_rw [h]


lemma coext {f g : M Z X} (h : ∀ i, f ≫ᵐ p i = g ≫ᵐ p i) : f = g := by
  rw [← d.sum_right f, ← d.sum_right g]
  simp_rw [← assoc,h]

lemma desc (f : ∀ i, M (Y i) Z) (j) : q j ≫ᵐ (∑ i, p i ≫ᵐ f i) = f j := by
  rw [comp_sum, Finset.sum_eq_single j]
  · rw [after (d.diag j), id_comp]
  · intro i _ hij
    rw [after (d.off hij.symm), zero_comp]
  · simp

lemma lift (f : ∀ i, M Z (Y i)) (j) : (∑ i, f i ≫ᵐ q i) ≫ᵐ p j = f j := by
  rw [sum_comp, Finset.sum_eq_single j]
  · rw [assoc,d.diag,comp_id]
  · intro i _ hij
    rw [assoc,d.off hij,comp_zero]
  · simp

lemma epi (i) : (p i).Epi := epi_of_split _ (d.diag i)

lemma mono (i) : (q i).Mono := mono_of_split _ (d.diag i)

lemma natural {p' : ∀ i, M X' (Y' i)} {q' : ∀ i, M (Y' i) X'}
    (d' : PB p' q') (f : M X X') (g : ∀ i, M (Y i) (Y' i))
    (h : ∀ i, f ≫ᵐ p' i = p i ≫ᵐ g i) (i) :
    q i ≫ᵐ f = g i ≫ᵐ q' i := by
  apply d'.coext
  intro j
  rw [assoc,assoc,h,← assoc]
  by_cases hij : i=j
  · subst j; rw [d.diag,d'.diag,id_comp,comp_id]
  · rw [d.off hij,d'.off hij,zero_comp,comp_zero]

lemma change (u : M X' X) (v : M X X') (hu : u ≫ᵐ v = id X') (hv : v ≫ᵐ u = id X) :
    PB (fun i => u ≫ᵐ p i) (fun i => q i ≫ᵐ v) where
  diag i := by rw [assoc,after hv,id_comp,d.diag]
  off _ _ h := by rw [assoc,after hv,id_comp,d.off h]
  total := by
    simp only [assoc,← comp_sum]
    rw [d.sum_left,hu]

lemma pull_sum_proj (x : ∀ i, (Y i).BQ) (j) :
    (q j).pull (∑ i, (p i).pull (x i)) = x j := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [← pull_comp,d.diag,pull_id]
  · intro i _ hij
    rw [← pull_comp,d.off hij.symm,pull_zero]
    rfl
  · simp

lemma pull_sum_incl (x : X.BQ) : ∑ i, (p i).pull ((q i).pull x) = x := by
  have h := congrArg (fun f : M X X => f.pull x) d.total
  simpa [pull_sum,LinearMap.sum_apply] using h

open Function

lemma pull_bijective : Bijective (fun x : ∀ i, (Y i).BQ => ∑ i, (p i).pull (x i)) := by
  constructor
  · intro a b h
    funext i
    rw [← d.pull_sum_proj a,← d.pull_sum_proj b]
    exact congrArg _ h
  · exact fun x => ⟨_,d.pull_sum_incl x⟩

lemma pull_bijective' : Bijective (fun x i => (q i).pull x) := by
  constructor
  · intro a b h
    rw [← d.pull_sum_incl a,← d.pull_sum_incl b]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun h i)
  · exact fun x => ⟨_,funext (d.pull_sum_proj x)⟩

end PB

private lemma bin (L R : Obj) :
    ∃ W, ∃ (l : M L W) (r : M R W) (a : M W L) (b : M W R),
      l.Pure 0 0 ∧ r.Pure 0 0 ∧ a.Pure 0 0 ∧ b.Pure 0 0 ∧
      l ≫ᵐ a = id L ∧ r ≫ᵐ b = id R ∧ l ≫ᵐ b = 0 ∧ r ≫ᵐ a = 0 ∧
      a ≫ᵐ l + b ≫ᵐ r = id W := by
  refine ⟨L.plus R,(L.inl R).m,(L.inr R).m,(L.plusFst R).m,(L.plusSnd R).m,
    Dia.Hom.pure_m _, Dia.Hom.pure_m _, Dia.Hom.pure_m _, Dia.Hom.pure_m _,
    ?_,?_,?_,?_,?_⟩
  · rw [← Dia.Hom.m_post]; simp
  · rw [← Dia.Hom.m_post]; simp
  · rw [← Dia.Hom.m_post]; simp
  · rw [← Dia.Hom.m_post]; simp
  · simpa using congrArg Dia.Hom.m (L.plus_total R)

private lemma null : ∃ W, id W = 0 := by
  let W : Obj := Dia.discrete (.many Empty Empty.elim) Empty.elim
  have h : W.id = 0 := by
    apply Dia.Hom.ext
    funext i
    exact Empty.elim i
  exact ⟨W,by simpa using congrArg Dia.Hom.m h⟩

open Function

lemma exists_pb (Y : I → Obj) (a b : I → ℤ) (hb : ∀ i, 0 ≤ b i) :
    ∃ X, ∃ (p : ∀ i, M X (Y i)) (q : ∀ i, M (Y i) X), PB p q ∧
      (∀ i, (p i).Pure (a i) (b i)) ∧ (∀ i, (q i).Pure (-a i) (-b i)) := by
  classical

  suffices h : ∀ s : Finset I,
      ∃ X, ∃ (p : ∀ i, M X (Y i)) (q : ∀ i, M (Y i) X),
        (∀ i ∈ s, q i ≫ᵐ p i = id _) ∧
        (∀ i j, i ≠ j → q i ≫ᵐ p j = 0) ∧
        ∑ i ∈ s, p i ≫ᵐ q i = id X ∧
        (∀ i, (p i).Pure (a i) (b i)) ∧ (∀ i, (q i).Pure (-a i) (-b i)) by
    obtain ⟨X,p,q,d,o,t,pq⟩ := h .univ
    exact ⟨X,p,q,⟨fun i => d i (Finset.mem_univ _),fun i j => o i j,t⟩,pq⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X,h⟩ := null
    exact ⟨X,fun _ => 0,fun _ => 0,by simp,by simp,by simp [h],
      fun _ => .zero,fun _ => .zero⟩
  | @insert i s hi ih =>
    obtain ⟨L,p,q,d,o,t,hp,hq⟩ := ih
    obtain ⟨R,f,hf,iso⟩ := exists_pad (Y i) (a i) (b i) (hb i)
    obtain ⟨W,l,r,A,B,hl,hr,hA,hB,lla,rrb,lrb,rla,T⟩ := bin L R
    let p' : ∀ j, M W (Y j) := update (fun j => A ≫ᵐ p j) i (B ≫ᵐ f)
    let q' : ∀ j, M (Y j) W := update (fun j => q j ≫ᵐ l) i (f.inv ≫ᵐ r)
    have pi : p' i = _ := update_self ..
    have qi : q' i = _ := update_self ..
    have pn {j} (hj : j ≠ i) : p' j = _ := update_of_ne hj _ _
    have qn {j} (hj : j ≠ i) : q' j = _ := update_of_ne hj _ _
    refine ⟨W,p',q',?_,?_,?_,?_,?_⟩
    · intro j hj
      obtain rfl | hj := Finset.mem_insert.mp hj
      · rw [pi,qi,assoc,after rrb,id_comp,iso.inv_hom]
      · have hj' : j ≠ i := by rintro rfl; contradiction
        rw [pn hj',qn hj',assoc,after lla,id_comp,d j hj]
    · intro j k hjk
      by_cases hj : j = i
      · subst j
        rw [qi,pn hjk.symm,assoc, after rla, zero_comp, comp_zero]
      by_cases hk : k = i
      · subst k
        rw [qn hj,pi,assoc, after lrb, zero_comp, comp_zero]
      rw [qn hj,pn hk,assoc,after lla,id_comp,o _ _ hjk]
    · rw [Finset.sum_insert hi, pi,qi,assoc,iso.cancel_hom_inv,add_comm]
      have sum : ∑ j ∈ s, p' j ≫ᵐ q' j = A ≫ᵐ (∑ j ∈ s, p j ≫ᵐ q j) ≫ᵐ l := by
        rw [sum_comp,comp_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≠ i := by rintro rfl; contradiction
        rw [pn hj',qn hj',assoc,assoc]
      rw [sum,t,id_comp,T]

    · intro j
      by_cases hj : j = i
      · subst j
        rw [pi]
        exact (hB.comp hf).rez (zero_add _)
      rw [pn hj]
      exact (hA.comp (hp j)).rez (zero_add _)
    · intro j
      by_cases hj : j = i
      · subst j
        rw [qi]
        exact (hf.inv.comp hr).rez (add_zero _)
      rw [qn hj]
      exact ((hq j).comp hl).rez (add_zero _)

/-- Projection family test for a decomposition. -/
theorem pb (p : ∀ i, M X (Y i)) (a b : I → ℤ)
    (hp : ∀ i, (p i).Pure (a i) (b i))
    (h : Bijective (fun x : ∀ i, (Y i).BQ => ∑ i, (p i).pull (x i))) :
    ∃ q : ∀ i, M (Y i) X, PB p q ∧ ∀ i, (q i).Pure (-a i) (-b i) := by
  obtain ⟨m,k⟩ := (Set.finite_range b).bddBelow
  obtain ⟨W,p',q',d,hp',hq'⟩ := exists_pb Y a (fun i => b i - m)
    (fun i => sub_nonneg.mpr (k (Set.mem_range_self i)))
  let u := ∑ i, p i ≫ᵐ q' i
  have hu : u.Pure 0 m := Deg.sum (fun i _ =>
    (pure_comp (hp i) (hq' i)).rez (Prod.ext (add_neg_cancel _) (by dsimp; omega)))
  have pu (i) : u ≫ᵐ p' i = p i := d.lift _ _
  have iso : u.IsIso := by
    apply hu.isIso
    rw [← d.pull_bijective.of_comp_iff]
    convert h using 1
    funext x
    simp [← pull_comp,pu]
  refine ⟨fun i => q' i ≫ᵐ u.inv,?_,fun i =>
    (pure_comp (hq' i) hu.inv).rez (Prod.ext (by simp) (by dsimp; omega))⟩
  have eq : (fun i => u ≫ᵐ p' i) = p := funext pu
  exact eq ▸ d.change u u.inv iso.hom_inv iso.inv_hom

/-- Inclusion family test for a decomposition. -/
theorem pb_dual (q : ∀ i, M (Y i) X) (a b : I → ℤ)
    (hq : ∀ i, (q i).Pure (a i) (b i))
    (h : Bijective (fun x i => (q i).pull x)) :
    ∃ p : ∀ i, M X (Y i), PB p q ∧ ∀ i, (p i).Pure (-a i) (-b i) := by
  obtain ⟨m,k⟩ := (Set.finite_range b).bddAbove
  obtain ⟨W,p',q',d,hp',hq'⟩ := exists_pb Y (fun i => -a i) (fun i => m - b i)
    (fun i => sub_nonneg.mpr (k (Set.mem_range_self i)))
  let u := ∑ i, p' i ≫ᵐ q i
  have hu : u.Pure 0 m := Deg.sum (fun i _ =>
    (pure_comp (hp' i) (hq i)).rez (Prod.ext (neg_add_cancel _) (sub_add_cancel ..)))
  have pu (i) : q' i ≫ᵐ u = q i := d.desc _ _
  have iso : u.IsIso := by
    apply hu.isIso
    rw [← d.pull_bijective'.of_comp_iff']
    convert h using 1
    funext x i
    simp [← pull_comp,pu]
  refine ⟨fun i => u.inv ≫ᵐ p' i,?_,fun i =>
    (pure_comp hu.inv (hp' i)).rez (Prod.ext (by simp) (by dsimp; omega))⟩
  have eq : (fun i => q' i ≫ᵐ u) = q := funext pu
  exact eq ▸ d.change u.inv u iso.inv_hom iso.hom_inv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
