module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip

/-!
# Symmetric monoidal coherence

For words in distinct labels and any two orders, there is exactly one
`Route` arrow. Namely `weave`.

Proof: uniqueness on single-label-supported families is obvious, all
routes being identities there. Bootstrap to pointwise tensor products of
such families. By the interchange identities for `unzipWord`, every route on
a tensor-product family intertwines a product of routes on the two factors.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι : Type*}
variable {X Y : ι → C.Ob} {l k : List ι} {f g : C.Arr}

namespace Route

theorem on (h : Route X l k f) : f :ₒ l.ten X ⟶ k.ten X := by
  induction h <;> wt

theorem iso (h : Route X l k f) : f.Iso := by
  induction h with
  | id | swap | mul => wt
  | comp h g _ _ =>
    have := h.on
    have := g.on
    wt

theorem perm (h : Route X l k f) : l.Perm k := by
  induction h with
  | id => exact .refl _
  | swap => exact List.perm_append_comm
  | mul _ _ h g => exact h.append g
  | comp _ _ h g => exact g.trans h

theorem cons (h : Route X l k f) (i : ι) :
    Route X (i :: l) (i :: k) ((X i).id * f) := by
  simpa using (Route.id [i]).mul h

theorem exists_of_perm (X : ι → C.Ob) (h : l.Perm k) : ∃ f, Route X l k f := by
  induction h with
  | nil => exact ⟨_, .id []⟩
  | cons i _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_, r.cons i⟩
  | swap i j l => exact ⟨_, .mul (.swap [j] [i]) (.id l)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_,r⟩ := ih₁
    obtain ⟨_,s⟩ := ih₂
    exact ⟨_, s.comp r⟩

theorem congr (h : Route X l k f) (e : ∀ i ∈ l, X i = Y i) :
    Route Y l k f := by
  induction h with
  | id => rw [List.ten_congr e]; exact .id _
  | swap =>
    rw [List.forall_mem_append] at e
    rw [List.ten_congr e.1, List.ten_congr e.2]
    exact .swap ..
  | mul _ _ h g =>
    rw [List.forall_mem_append] at e
    exact .mul (h e.1) (g e.2)
  | comp _ r h g =>
    exact .comp (h fun _ hi => e _ (r.perm.mem_iff.mpr hi)) (g e)

theorem unzip (h : Route (fun i => X i * Y i) l k f) :
    ∃ a b, Route X l k a ∧ Route Y l k b ∧
      unzipWord k X Y ⊚ f = a*b ⊚ unzipWord l X Y := by
  induction h with
  | id =>
    refine ⟨_, _, .id _, .id _, ?_⟩
    rwₒ [← id_mul, id_comp, comp_id]

  | swap l k =>
    refine ⟨_, _, .swap .., .swap .., ?_⟩
    rw [unzipWord_append, unzipWord_append, comp_assoc,
      ← swap_nat_on (unzipWord_on ..) (unzipWord_on ..),
      ← comp_assoc, interchange_swap_rows, comp_assoc]
  | mul r s h g =>
    obtain ⟨a,b,ra,rb,e⟩ := h
    obtain ⟨c,d,rc,rd,e'⟩ := g
    refine ⟨_, _, ra.mul rc, rb.mul rd, ?_⟩
    have := r.on
    have := s.on
    have := ra.on
    have := rb.on
    have := rc.on
    have := rd.on
    rwₒ [unzipWord_append, unzipWord_append, comp_assoc, ← comp_mul_comp,
      e, e', comp_mul_comp, ← comp_assoc, interchange_nat_on ra.on rb.on rc.on rd.on,
      comp_assoc]
  | comp _ _ h g =>
    obtain ⟨a,b,ra,rb,e⟩ := h
    obtain ⟨c,d,rc,rd,e'⟩ := g
    refine ⟨_, _, ra.comp rc, rb.comp rd, ?_⟩
    have := ra.on
    have := rb.on
    have := rc.on
    have := rd.on
    rwₒ [← comp_assoc, e, comp_assoc, e', ← comp_assoc, ← comp_mul_comp]

private theorem apart_aux (W : C.Ob) (a : ∀ i ∈ l, (X i).Apart W) :
    (l.ten X).Apart W := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at a
    rw [List.ten_cons]
    exact a.1.mul_left (ih a.2)

theorem eq_id_of_apart (h : Route X l k f)
    (a : l.Pairwise fun i j => (X i).Apart (X j)) :
    f = (l.ten X).id := by
  induction h with
  | id => rfl
  | swap l k =>
    rw [List.ten_append]
    have c := (List.pairwise_append.mp a).2.2
    apply Apart.swap
    exact apart_aux _ fun i hi => (apart_aux _ fun j hj => (c i hi j hj).symm).symm
  | mul _ _ h g =>
    obtain ⟨b,c,_⟩ := List.pairwise_append.mp a
    rw [List.ten_append, h b, g c, id_mul]
  | comp _ r h g =>
    rw [h (a.perm r.perm Apart.symm), id_comp r.on.tgt, g a]

private theorem eq_of_apart (h : Route X l k f) (r : Route X l k g) (nd : l.Nodup)
    (a : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → (X i).Apart (X j)) :
    f = g := by
  have p : l.Pairwise fun i j => (X i).Apart (X j) :=
    nd.imp_of_mem fun hi hj => a _ hi _ hj
  rw [h.eq_id_of_apart p, r.eq_id_of_apart p]

theorem unique (r : Route X l k f) (t : Route X l k g) (nd : l.Nodup) :
    f = g := by
  classical
  suffices ∀ s : Finset ι, (∀ i ∈ l, i ∉ s → X i = 1) → f = g from
    this l.toFinset (fun i hi h => False.elim (h (List.mem_toFinset.mpr hi)))
  intro s
  induction s using Finset.induction_on generalizing X f g with
  | empty =>
    intro H
    apply eq_of_apart r t nd
    intro i hi _ _ _
    rw [H i hi (by simp)]
    apply one_apart
  | insert x s _ ih =>
    intro H
    let Y (i : ι) := if i = x then 1 else X i
    let Z (i : ι) := if i = x then X i else 1
    have e : X = fun i => Y i * Z i := by funext i; unfold Y Z; split <;> simp
    rw [e] at r t
    obtain ⟨a,b,ra,rb,rf⟩ := r.unzip
    obtain ⟨c,d,rc,rd,tg⟩ := t.unzip
    have hac : a = c := by
      apply ih ra rc
      intro i hi hn
      unfold Y
      split
      · rfl
      · rename_i h
        exact H i hi (by simpa [h] using hn)
    have hbd : b = d := by
      apply eq_of_apart rb rd nd
      intro i _ j _ ne
      unfold Z
      by_cases h : i = x
      · subst i
        simp [Ne.symm ne]
      · simp [h]
    have := r.on
    have := t.on
    apply (iso_unzipWord k Y Z).mono.cancel (by wt) (by wt)
    rw [rf, tg, hac, hbd]

end Route

theorem route_weave (X : ι → C.Ob) (p : l.Perm k) (nd : l.Nodup) :
    Route X l k (weave X l k) := by
  apply pick_spec
  obtain ⟨a,r⟩ := Route.exists_of_perm X p
  exact ⟨a, ⟨r.on, r⟩, fun _ h => h.2.unique r nd⟩

theorem Route.weave_eq (r : Route X l k f) (nd : l.Nodup) :
    weave X l k = f := (route_weave X r.perm nd).unique r nd

variable (X)

theorem iso_weave (p : l.Perm k) (nd : l.Nodup) : (weave X l k).Iso :=
  (route_weave X p nd).iso

theorem weave_self (nd : l.Nodup) : weave X l l = (l.ten X).id :=
  (Route.id l).weave_eq nd

theorem weave_comp {m : List ι} (q : k.Perm m) (p : l.Perm k) (nd : l.Nodup) :
    weave X k m ⊚ weave X l k = weave X l m :=
  (((route_weave X q (p.nodup nd)).comp (route_weave X p nd)).weave_eq nd).symm

theorem inv_weave (p : l.Perm k) (nd : l.Nodup) : (weave X l k).inv = weave X k l :=
  (iso_weave X p nd).inv_eq_of_right (by wt) (by
    rw [weave_comp X p p.symm (p.nodup nd), weave_self X (p.nodup nd), tgt_weave])

theorem weave_swap (nd : (l ++ k).Nodup) :
    weave X (l ++ k) (k ++ l) = (l.ten X).swap (k.ten X) :=
  (Route.swap l k).weave_eq nd

theorem weave_append {l' k' : List ι} (p : l.Perm l') (q : k.Perm k') (nd : (l ++ k).Nodup) :
    weave X (l ++ k) (l' ++ k') = weave X l l' * weave X k k' := by
  have h := List.nodup_append'.mp nd
  exact ((route_weave X p h.1).mul (route_weave X q h.2.1)).weave_eq nd

theorem weave_of_apart (p : l.Perm k) (nd : l.Nodup)
    (a : l.Pairwise fun i j => (X i).Apart (X j)) :
    weave X l k = (l.ten X).id :=
  (route_weave X p nd).eq_id_of_apart a

theorem unzipWord_weave (Y : ι → C.Ob) (p : l.Perm k) (nd : l.Nodup) :
    unzipWord k X Y ⊚ weave (fun i => X i * Y i) l k =
      weave X l k * weave Y l k ⊚ unzipWord l X Y := by
  obtain ⟨a,b,ra,rb,e⟩ := (route_weave (fun i => X i * Y i) p nd).unzip
  rw [e, ra.weave_eq nd, rb.weave_eq nd]

variable {X}

theorem weave_congr (p : l.Perm k) (nd : l.Nodup) (h : ∀ i ∈ l, X i = Y i) :
    weave X l k = weave Y l k :=
  (((route_weave X p nd).congr h).weave_eq nd).symm

variable {κ : Type*} {Z : κ → C.Ob}

theorem Route.substitute (r : Route X l k f) (m : ι → List κ)
    (hx : ∀ i ∈ l, X i = (m i).ten Z) :
    Route Z (l.flatMap m) (k.flatMap m) f := by
  have g := r.congr hx
  clear r hx
  induction g with
  | id => rw [← List.ten_flatMap]; exact .id _
  | swap =>
    rw [List.flatMap_append, List.flatMap_append, ← List.ten_flatMap, ← List.ten_flatMap]
    exact .swap ..
  | mul _ _ h g => rw [List.flatMap_append, List.flatMap_append]; exact h.mul g
  | comp _ _ h g => exact h.comp g

theorem Route.flatMap {m : ι → List κ} (r : Route (fun i => (m i).ten Z) l k f) :
    Route Z (l.flatMap m) (k.flatMap m) f :=
  r.substitute m (fun _ _ => rfl)

theorem Route.rename (r : Route X l k f) (e : ι → κ)
    (hx : ∀ i ∈ l, X i = Z (e i)) :
    Route Z (l.map e) (k.map e) f := by
  have h (w : List ι) : w.flatMap (fun i => [e i]) = w.map e := by
    induction w <;> simp_all only [List.flatMap_nil, List.map_nil, List.flatMap_cons,
      List.map_cons, List.cons_append, List.nil_append]
  simpa only [h] using r.substitute (Z := Z) (fun i => [e i]) (by simpa using hx)

theorem Route.map {e : ι → κ} (r : Route (fun i => Z (e i)) l k f) :
    Route Z (l.map e) (k.map e) f :=
  r.rename e (fun _ _ => rfl)

/-- Stack routes in parallel. -/
theorem Route.list_ten {m n : ι → List κ} {a : ι → C.Arr}
    (h : ∀ i ∈ l, Route Z (m i) (n i) (a i)) :
    Route Z (l.flatMap m) (l.flatMap n) (l.ten a) := by
  induction l with
  | nil => simpa [id_one] using Route.id (X := Z) []
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.flatMap_cons, List.ten_cons]
    exact h.1.mul (ih h.2)

theorem Route.ten {s : Finset ι} {m n : ι → List κ} {a : ι → C.Arr}
    (h : ∀ i ∈ s, Route Z (m i) (n i) (a i)) :
    Route Z (s.toList.flatMap m) (s.toList.flatMap n) (s.ten a) :=
  Route.list_ten (by simpa using h)

theorem Route.inv (r : Route X l k f) : Route X k l f.inv := by
  induction r with
  | id l =>
    have h : (l.ten X).id.inv = (l.ten X).id :=
      (iso_id _).inv_eq_of_right (by wt) (by rwₒ [id_comp, tgt_id])
    rw [h]
    exact .id _
  | swap => rw [inv_swap]; exact .swap ..
  | mul r t h g => rw [r.iso.inv_mul t.iso]; exact h.mul g
  | comp r t h g =>
    rw [inv_comp_eq r.iso t.iso (t.on.tgt.trans r.on.src.symm)]
    exact g.comp h

theorem Route.nat (r : Route X l k f) {a : ι → C.Arr} (ha : ∀ i ∈ l, a i :ₒ X i ⟶ Y i) :
    ∃ b, Route Y l k b ∧ k.ten a ⊚ f = b ⊚ l.ten a := by
  induction r with
  | id =>
    refine ⟨_, .id _, ?_⟩
    rw [comp_id (list_ten_on ha).src, id_comp (list_ten_on ha).tgt]
  | swap =>
    rw [List.forall_mem_append] at ha
    refine ⟨_, .swap .., ?_⟩
    rw [List.ten_append, List.ten_append,
      swap_nat_on (list_ten_on ha.1) (list_ten_on ha.2)]
  | comp _ t h g =>
    obtain ⟨_,rb,e⟩ := h (fun i hi => ha i (t.perm.mem_iff.mpr hi))
    obtain ⟨_,rc,w⟩ := g ha
    exact ⟨_, rb.comp rc, by rw [← comp_assoc, e, comp_assoc, w, comp_assoc]⟩

  | mul r t h g =>
    rw [List.forall_mem_append] at ha
    obtain ⟨_,rb,e⟩ := h ha.1
    obtain ⟨_,rc,w⟩ := g ha.2
    refine ⟨_, rb.mul rc, ?_⟩
    rw [List.ten_append, List.ten_append, ← comp_mul_comp, e, w, comp_mul_comp]
    · exact (list_ten_on ha.1).tgt.trans rb.on.src.symm
    · exact (list_ten_on ha.2).tgt.trans rc.on.src.symm
    · exact r.on.tgt.trans
        (list_ten_on (fun i hi => ha.1 i (r.perm.mem_iff.mpr hi))).src.symm
    · exact t.on.tgt.trans
        (list_ten_on (fun i hi => ha.2 i (t.perm.mem_iff.mpr hi))).src.symm

theorem weave_nat_on {a : ι → C.Arr} (p : l.Perm k) (nd : l.Nodup)
    (ha : ∀ i ∈ l, a i :ₒ X i ⟶ Y i) :
    weave Y l k ⊚ l.ten a = k.ten a ⊚ weave X l k := by
  obtain ⟨_,rb,e⟩ := (route_weave X p nd).nat ha
  rw [e, rb.weave_eq nd]

theorem weave_nat (a : ι → C.Arr) (p : l.Perm k) (nd : l.Nodup) :
    weave (fun i => (a i).tgt) l k ⊚ l.ten a =
      k.ten a ⊚ weave (fun i => (a i).src) l k :=
  weave_nat_on p nd (fun _ _ => ⟨rfl, rfl⟩)

open Cut
variable [C.Rectangle] {U : ι → C.Cut}

theorem Route.map_ten (r : Route X l k f) (hu : ∀ i ∈ l, U i ≤ (X i).full) :
    f.map (l.ten U) = k.ten U := by
  induction r with
  | id => rw [map_id, inf_of_le_left (list_ten_le_full hu)]
  | swap =>
    rw [List.forall_mem_append] at hu
    rw [List.ten_append, List.ten_append,
      map_swap_mul (list_ten_le_full hu.1) (list_ten_le_full hu.2)]
  | mul r t h g =>
    rw [List.forall_mem_append] at hu
    rw [List.ten_append, List.ten_append, map_mul_cut, h hu.1, g hu.2]
    · rw [r.on.src]; exact list_ten_le_full hu.1
    · rw [t.on.src]; exact list_ten_le_full hu.2
  | comp _ t h g =>
    rw [map_comp, g hu, h (fun i hi => hu i (t.perm.mem_iff.mpr hi))]

theorem map_weave (p : l.Perm k) (nd : l.Nodup) (hu : ∀ i ∈ l, U i ≤ (X i).full) :
    (weave X l k).map (l.ten U) = k.ten U :=
  (route_weave X p nd).map_ten hu

theorem comap_weave (p : l.Perm k) (nd : l.Nodup) (hu : ∀ i ∈ l, U i ≤ (X i).full) :
    (weave X l k).comap (k.ten U) = l.ten U := by
  rw [← map_weave p nd hu, (iso_weave X p nd).mono.comap_map]
  rw [src_weave]
  exact list_ten_le_full hu

end OAI.NumberTheory.BSD.RADCOM.Sheet
