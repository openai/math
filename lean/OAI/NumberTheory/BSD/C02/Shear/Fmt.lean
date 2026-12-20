module

public import OAI.NumberTheory.BSD.C02.Format
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Format operations on embeddings, matches, and local matrices

`Emb` allows embedding one format into another by relabeling/padding,
preserving all views and scores exactly.
`Match` and `MatchLE` express congruence only on supports of tensors via
a span: common labels agree in views, coefficients, scores (or inequality).
Both are stable under products (including `pi`).

`IsLocal` means a matrix factorizes over sites. Closure under composition
requires the intermediate format be a box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Format

open ExtendedRiemannHypothesis (View)

theorem sum_mul_slot {S : Type} {F G : Format S} {A : Type*} [AddCommMonoid A]
    (f : (F * G) → A) : (∑ x, f x) = ∑ x : F, ∑ y : G, f (x,y) :=
  Fintype.sum_prod_type _

theorem prod_mul_slot {S : Type} {F G : Format S} {A : Type*} [CommMonoid A]
    (f : (F * G) → A) : (∏ x, f x) = ∏ x : F, ∏ y : G, f (x,y) :=
  Fintype.prod_prod_type _

variable {S S' : Type} {F F' G G' H : Format S}
  {I : Type} [Fintype I]

/-! ## Embeddings -/

variable {e : F → G} {e' : F' → G'}

theorem Emb.map (h : F.Emb G e) (p : S → S') :
    (F.map p).Emb (G.map p) e :=
  ⟨fun _ _ _ => by simp only [rel_map, h.rel], h.score⟩

theorem Emb.shift (h : F.Emb G e) (b : ℝ) :
    (F.shift b).Emb (G.shift b) e :=
  ⟨h.rel, fun x => congrArg (· + b) (h.score x)⟩

theorem Emb.dual (h : F.Emb G e) : F.dual.Emb G.dual e :=
  ⟨h.rel, fun x => congrArg (- ·) (h.score x)⟩

theorem Emb.prod (h : F.Emb G e) (h' : F'.Emb G' e') :
    (F * F').Emb (G * G') (Prod.map e e') :=
  ⟨fun _ _ _ => and_congr (h.rel ..) (h'.rel ..),
    fun x => congrArg₂ (· + ·) (h.score x.1) (h'.score x.2)⟩

theorem Emb.prodCongr {e : F ≃ G} {e' : F' ≃ G'}
    (h : F.Emb G e) (h' : F'.Emb G' e') :
    (F * F').Emb (G * G') (e.prodCongr e') :=
  h.prod h'

theorem Emb.pi [DecidableEq I] {F G : I → Format S} {e : ∀ i, F i → G i}
    (h : ∀ i, (F i).Emb (G i) (e i)) :
    (pi F).Emb (pi G) (fun x i => e i (x i)) :=
  ⟨fun s x y => forall_congr' fun i => (h i).rel s (x i) (y i),
    fun x => Finset.sum_congr rfl fun i _ => (h i).score (x i)⟩

theorem Emb.piCongr [DecidableEq I] {F G : I → Format S} {e : ∀ i, F i ≃ G i}
    (h : ∀ i, (F i).Emb (G i) (e i)) :
    (Format.pi F).Emb (Format.pi G) (Equiv.piCongrRight e) :=
  Emb.pi h

theorem emb_refl (F : Format S) : F.Emb F (Equiv.refl F) := Emb.refl _

theorem emb_comm (F G : Format S) :
    (F * G).Emb (G * F) (Equiv.prodComm F G) :=
  ⟨fun _ _ _ => and_comm, fun _ => add_comm ..⟩

theorem emb_assoc (F G H : Format S) :
    (F * G * H).Emb (F * (G * H)) (Equiv.prodAssoc F G H) :=
  ⟨fun _ _ _ => and_assoc.symm, fun _ => (add_assoc ..).symm⟩

theorem emb_oneMul (F : Format S) :
    (1 * F).Emb F (Equiv.punitProd F) :=
  ⟨fun _ _ _ => iff_of_eq (true_and _).symm, fun _ => (zero_add _).symm⟩

theorem emb_mulOne (F : Format S) :
    (F * 1).Emb F (Equiv.prodPUnit F) :=
  ⟨fun _ _ _ => iff_of_eq (and_true _).symm, fun _ => (add_zero _).symm⟩

theorem emb_cross (F F' G G' : Format S) :
    (F * F' * (G * G')).Emb (F * G * (F' * G')) (Equiv.prodProdProdComm F F' G G') :=
  ⟨fun _ _ _ => and_and_and_comm, fun _ => add_add_add_comm ..⟩

theorem emb_piSplitAt [DecidableEq I] (F : I → Format S) (a : I) :
    (pi F).Emb (F a * pi (fun i : { i // i ≠ a } => F i))
      (Equiv.piSplitAt a (fun i => F i)) := by
  refine ⟨?_, fun x => (Fintype.sum_eq_add_sum_subtype_ne
    (fun i => (F i).score (x i)) a).symm⟩
  intro s x y
  refine ⟨fun h i => ?_, fun h => ⟨h a, fun i => h i⟩⟩
  by_cases he : i = a
  · subst i; exact h.1
  exact h.2 ⟨i,he⟩

theorem emb_piProd [DecidableEq I] (F G : I → Format S) :
    (pi (fun i => F i * G i)).Emb (pi F * pi G)
      (Equiv.arrowProdEquivProdArrow I (fun i => F i) (fun i => G i)) :=
  ⟨fun _ _ _ => forall_and.symm, fun _ => Finset.sum_add_distrib.symm⟩

/-! ## Matches -/

section

variable {r : ℝ → ℝ → Prop}
variable {A : Type*} [Zero A] {t : F → A} {u : G → A}

theorem Corresponds.zero (r : ℝ → ℝ → Prop) (F G : Format S) :
    Corresponds r F G (0 : F → A) 0 :=
  ⟨Empty, Empty.elim, Empty.elim, fun _ i => i.elim, fun _ h => (h rfl).elim,
    fun _ h => (h rfl).elim, fun i => i.elim, fun i => i.elim⟩

theorem Corresponds.eq_zero_iff (h : Corresponds r F G t u) : t = 0 ↔ u = 0 := by
  obtain ⟨Z,x,y,-,ht,hu,-,he⟩ := h
  constructor
  · rintro rfl
    funext a
    by_contra ha
    obtain ⟨i,rfl⟩ := hu a ha
    exact ha (he i).symm
  · rintro rfl
    funext a
    by_contra ha
    obtain ⟨i,rfl⟩ := ht a ha
    exact ha (he i)

theorem Corresponds.map (h : Corresponds r F G t u) (p : S → S') :
    Corresponds r (F.map p) (G.map p) t u := by
  obtain ⟨Z,x,y,e,ht,hu,b,he⟩ := h
  exact ⟨Z,x,y,fun _ _ _ => by simp only [rel_map,e], ht,hu,b,he⟩

theorem Match.shift (h : F.Match G t u) (a : ℝ) :
    (F.shift a).Match (G.shift a) t u := by
  obtain ⟨Z,x,y,e,ht,hu,b,he⟩ := h
  exact ⟨Z,x,y,e,ht,hu,fun i => congrArg (· + a) (b i),he⟩

theorem MatchLE.shift (h : F.MatchLE G t u) {a b : ℝ} (le : a ≤ b) :
    (F.shift a).MatchLE (G.shift b) t u := by
  obtain ⟨Z,x,y,e,ht,hu,bnd,he⟩ := h
  exact ⟨Z,x,y,e,ht,hu,fun i => add_le_add (bnd i) le,he⟩

theorem Corresponds.of_inj (e : F → G)
    (rel : ∀ s x y, t x ≠ 0 → t y ≠ 0 → (G.rel s (e x) (e y) ↔ F.rel s x y))
    (score : ∀ x, t x ≠ 0 → r (F.score x) (G.score (e x)))
    (ht : ∀ x, u (e x) = t x) (hu : ∀ y, u y ≠ 0 → y ∈ Set.range e) :
    Corresponds r F G t u := by
  refine ⟨{x // t x ≠ 0}, Subtype.val, fun x => e x,
    fun s x y => (rel s _ _ x.2 y.2).symm, fun x h => ⟨⟨x,h⟩,rfl⟩, ?_,
    fun x => score x x.2, fun x => (ht x).symm⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hu y hy
  rw [ht] at hy
  exact ⟨⟨x,hy⟩,rfl⟩

theorem MatchLE.of_equiv (e : F ≃ G)
    (rel : ∀ s x y, G.rel s (e x) (e y) ↔ F.rel s x y)
    (score : ∀ x, t x ≠ 0 → F.score x ≤ G.score (e x))
    (ht : ∀ x, u (e x) = t x) :
    F.MatchLE G t u :=
  Corresponds.of_inj e (fun s x y _ _ => rel s x y) score ht (fun y _ => e.surjective y)

variable {B D : Type*} [Zero B] [Zero D] {t' : F' → B} {u' : G' → B}

theorem Corresponds.prod (h : Corresponds r F G t u) (h' : Corresponds r F' G' t' u')
    (hr : ∀ {x y x' y'}, r x y → r x' y' → r (x+x') (y+y'))
    (f : A → B → D) (l : ∀ b, f 0 b = 0) (rgt : ∀ a, f a 0 = 0) :
    Corresponds r (F * F') (G * G')
      (fun x => f (t x.1) (t' x.2)) (fun x => f (u x.1) (u' x.2)) := by
  obtain ⟨Z,x,y,e,ht,hu,b,he⟩ := h
  obtain ⟨Z',x',y',e',ht',hu',b',he'⟩ := h'
  have hn {a : A} {c : B} (h : f a c ≠ 0) : a ≠ 0 ∧ c ≠ 0 :=
    ⟨by rintro rfl; exact h (l _), by rintro rfl; exact h (rgt _)⟩
  refine ⟨Z × Z', Prod.map x x', Prod.map y y', fun _ _ _ => and_congr (e ..) (e' ..), ?_,?_,
    fun _ => hr (b _) (b' _), fun _ => congrArg₂ f (he _) (he' _)⟩
  · rintro ⟨i,j⟩ h
    obtain ⟨a,rfl⟩ := ht i (hn h).1
    obtain ⟨a',rfl⟩ := ht' j (hn h).2
    exact ⟨(a,a'),rfl⟩
  · rintro ⟨i,j⟩ h
    obtain ⟨a,rfl⟩ := hu i (hn h).1
    obtain ⟨a',rfl⟩ := hu' j (hn h).2
    exact ⟨(a,a'),rfl⟩

theorem Match.prod (h : F.Match G t u) (h' : F'.Match G' t' u')
    (f : A → B → D) (l : ∀ b, f 0 b = 0) (r : ∀ a, f a 0 = 0) :
    (F * F').Match (G * G') (fun x => f (t x.1) (t' x.2)) (fun x => f (u x.1) (u' x.2)) :=
  Corresponds.prod h h' (congrArg₂ _) f l r

theorem MatchLE.prod (h : F.MatchLE G t u) (h' : F'.MatchLE G' t' u')
    (f : A → B → D) (l : ∀ b, f 0 b = 0) (r : ∀ a, f a 0 = 0) :
    (F * F').MatchLE (G * G') (fun x => f (t x.1) (t' x.2)) (fun x => f (u x.1) (u' x.2)) :=
  Corresponds.prod h h' add_le_add f l r

theorem Corresponds.attach (h : Corresponds r F G t u)
    (hr : ∀ {x y} z, r x y → r (x+z) (y+z))
    (H : Format S) (f : A → H → D) (hf : ∀ z, f 0 z = 0) :
    Corresponds r (F * H) (G * H) (fun x => f (t x.1) x.2) (fun x => f (u x.1) x.2) := by
  obtain ⟨Z,x,y,e,ht,hu,b,he⟩ := h
  have hn {a : A} {z : H} (h : f a z ≠ 0) : a ≠ 0 := by rintro rfl; exact h (hf z)
  refine ⟨Z × H, Prod.map x id, Prod.map y id, fun _ _ _ => and_congr (e ..) Iff.rfl, ?_,?_,
    fun _ => hr _ (b _), fun _ => congrArg₂ f (he _) rfl⟩
  · rintro ⟨a,z⟩ h
    obtain ⟨i,rfl⟩ := ht a (hn h)
    exact ⟨(i,z),rfl⟩
  · rintro ⟨a,z⟩ h
    obtain ⟨i,rfl⟩ := hu a (hn h)
    exact ⟨(i,z),rfl⟩

theorem Match.attach (h : F.Match G t u)
    (H : Format S) (f : A → H → D) (hf : ∀ z, f 0 z = 0) :
    (F * H).Match (G * H) (fun x => f (t x.1) x.2) (fun x => f (u x.1) x.2) :=
  Corresponds.attach h (fun z => congrArg (· + z)) H f hf

theorem MatchLE.attach (h : F.MatchLE G t u)
    (H : Format S) (f : A → H → D) (hf : ∀ z, f 0 z = 0) :
    (F * H).MatchLE (G * H) (fun x => f (t x.1) x.2) (fun x => f (u x.1) x.2) :=
  Corresponds.attach h (fun _ h => add_le_add h le_rfl) H f hf

end

section

variable [DecidableEq I] {F G : I → Format S}
  {A : I → Type*} [∀ i, Zero (A i)] {D : Type*} [Zero D]
  {t : ∀ i, F i → A i} {u : ∀ i, G i → A i}

theorem Corresponds.pi {r : ℝ → ℝ → Prop}
    (h : ∀ i, Corresponds r (F i) (G i) (t i) (u i))
    (hr : ∀ {x y : I → ℝ}, (∀ i, r (x i) (y i)) → r (∑ i, x i) (∑ i, y i))
    (f : (∀ i, A i) → D) (hf : ∀ a i, a i = 0 → f a = 0) :
    Corresponds r (pi F) (pi G)
      (fun x => f fun i => t i (x i)) (fun x => f fun i => u i (x i)) := by
  choose Z x y e ht hu b he using h
  refine ⟨(∀ i, Z i), fun z i => x i (z i), fun z i => y i (z i),
    fun s z w => forall_congr' fun i => e i s (z i) (w i), ?_,?_,
    fun z => hr fun i => b i (z i), fun z => congrArg f (funext fun i => he i (z i))⟩
  · intro a ha
    choose z hz using fun i => ht i (a i) fun h0 => ha (hf _ i h0)
    exact ⟨z, funext hz⟩
  · intro a ha
    choose z hz using fun i => hu i (a i) fun h0 => ha (hf _ i h0)
    exact ⟨z, funext hz⟩

theorem Match.pi (h : ∀ i, (F i).Match (G i) (t i) (u i))
    (f : (∀ i, A i) → D) (hf : ∀ a i, a i = 0 → f a = 0) :
    (pi F).Match (pi G) (fun x => f fun i => t i (x i)) (fun x => f fun i => u i (x i)) :=
  Corresponds.pi h (fun h => Finset.sum_congr rfl fun i _ => h i) f hf

theorem MatchLE.pi (h : ∀ i, (F i).MatchLE (G i) (t i) (u i))
    (f : (∀ i, A i) → D) (hf : ∀ a i, a i = 0 → f a = 0) :
    (pi F).MatchLE (pi G) (fun x => f fun i => t i (x i)) (fun x => f fun i => u i (x i)) :=
  Corresponds.pi h (fun h => Finset.sum_le_sum fun i _ => h i) f hf

end

/-! ## Local matrices -/

open scoped Kronecker

variable {K : Type}

section
variable [CommMonoid K] {M : Matrix G F K} {N : Matrix G' F' K}

theorem IsLocal.transpose (h : F.IsLocal G M) :
    G.IsLocal F M.transpose :=
  h.pull (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)

theorem IsLocal.kronecker (h : F.IsLocal G M) (k : F'.IsLocal G' N) :
    (F * F').IsLocal (G * G') (M ⊗ₖ N) :=
  (h.tmul k).pull (W := ((G * G') * (F * F')).view)
    (f := fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    (fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩)

theorem IsLocal.submatrix (h : F.IsLocal G M) {a : G' → G} {b : F' → F}
    (ha : G'.Emb G a) (hb : F'.Emb F b) :
    F'.IsLocal G' (M.submatrix a b) :=
  h.pull (f := Prod.map a b) (fun _ _ _ h => ((ha.prod hb).rel ..).mpr h)

theorem IsLocal.map_sites (h : F.IsLocal G M) (p : S → S') :
    (F.map p).IsLocal (G.map p) M :=
  (h.map p).mono (fun _ _ _ h s e => ⟨h.1 s e,h.2 s e⟩)

theorem isLocal_const (F G : Format S) (k : K) :
    F.IsLocal G (Matrix.of fun _ _ => k) :=
  View.pure_const _ k

theorem isLocal_site (s : S)
    (h : ∀ y x y' x', G.rel s y y' → F.rel s x x' → M y x = M y' x') :
    F.IsLocal G M :=
  View.Has.pure (s := s) (fun _ _ e => h _ _ _ _ e.1 e.2)

theorem isLocal_atom (s : S) (A B : Slot) (f g) (M : Matrix B A K) :
    (atom s A f).IsLocal (atom s B g) M :=
  isLocal_site s (fun _ _ _ _ h k =>
    congrArg₂ (fun y x => M y x) (h rfl) (k rfl))

end

section

variable [CommSemiring K]

theorem Emb.isLocal_incl [DecidableEq G] (h : F.Emb G e) :
    F.IsLocal G (Matrix.of fun y x => if y = e x then (1 : K) else 0) :=
  View.pure_eq (f := Prod.fst) (g := fun i => e i.2) G.sep
    (fun _ _ _ h => h.1) (fun _ _ _ k => (h.rel ..).mpr k.2)

theorem isLocal_zero : F.IsLocal G (0 : Matrix G F K) :=
  isLocal_const _ _ 0

theorem isLocal_one [DecidableEq F] : F.IsLocal F (1 : Matrix F F K) :=
  View.Pure.congr (Emb.refl F).isLocal_incl
    (fun _ => Matrix.one_apply.symm)

open Transcendence.Tensor (Layout) in
/-- Summing (contracting with ones) along a boxed factor preserves purity. -/
theorem pure_sum (k : G.IsBox) {T : (F * G) → K}
    (h : (F * G).view.Pure T) :
    F.view.Pure (fun x => ∑ y, T (x,y)) := by
  have i := F.emb_embed.prod (Emb.refl G)
  obtain ⟨U,hU,eU⟩ := View.Pure.exists_extend (f := Prod.map F.embed id)
    (W := (F.expand * G).view) (h.mono (fun _ _ _ k => (i.rel ..).mp k))
  have hs : F.expand.view.Pure (fun x => ∑ y, U (x,y)) :=
    Layout.Pure.contract (L := F.isBox_expand.layout) (M := k.layout) hU
  exact (hs.pull (W := F.view) (f := F.embed)
    (fun _ _ _ k => (F.rel_embed ..).mpr k)).congr
      (fun x => Finset.sum_congr rfl fun y _ => eU (x,y))

theorem IsLocal.mul {M : Matrix H G K} {N : Matrix G F K}
    (h : G.IsLocal H M) (k : F.IsLocal G N) (hb : G.IsBox) :
    F.IsLocal H (M * N) :=
  (pure_sum (F := H * F) hb ((h.tmul k).pull (W := (H * F * G).view)
    (f := fun x => ((x.1.1,x.2), (x.2,x.1.2)))
    (fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.2,e.1.2⟩⟩)))

end

end OAI.NumberTheory.BSD.C02.Format
