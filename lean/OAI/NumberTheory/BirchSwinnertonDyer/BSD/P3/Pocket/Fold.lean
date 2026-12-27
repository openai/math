module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lens

/-!
# Pocket: filtrations of diagrams

`Ribbon.fold`: given already a diagram on the quotients, descend
to quotients detected by shorter ribbons (so representing the
actual prior readings). Read off that we have successive extensions
(`Layered`). This predicate doesn't need to retain even the given
order; in the proof we build it in order with the specified prior-zero
kernels as diagrams. `Matches` gives the associated graded, i.e.
the pieces glued with exactly the specified maps;
`matches_of_hits` proves this from a comparison on representatives.

`Ribbon.paired`: when filtering a cell *and* its overlap by
a shared ribbon, the relative cell is filtered by the complementary
tests. We prove this by restricting even on representatives,
imposing zero overlap readings (`onto_blank` for strictness).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C]

namespace Hits

variable {W : Type*} [AddCommGroup W] [Module (R C) W]
  {K Q : C} {ι : K ⟶ Q} {π : W →ₗ[R C] El Q} {ok : Submodule (R C) W}

lemma restrict (h : Hits ι π (· ∈ ok)) :
    ∃ p : ok →ₗ[R C] El K, Function.Surjective p ∧ ∀ x, ap ι (p x) = π x := by
  have := h.mono
  obtain ⟨p,hp⟩ : ∃ p : ok →ₗ[R C] El K, ∀ x, ap ι (p x) = π x :=
    lift_el (injective_ap ι) (π.comp ok.subtype) fun x => h.in_piece _ x.prop
  refine ⟨p, fun y => ?_,hp⟩
  obtain ⟨x,hx,e⟩ := h.onto y
  exact ⟨⟨x,hx⟩, injective_ap ι ((hp _).trans e)⟩

private lemma iso (h : Hits ι π (· ∈ ok))
    {K' Q' : C} {ι' : K' ⟶ Q'} {π' : W →ₗ[R C] El Q'}
    (h' : Hits ι' π' (· ∈ ok)) (eq : ∀ x ∈ ok, π x = 0 ↔ π' x = 0) :
    ∃ e : K ≅ K', ∀ x ∈ ok, ∀ y, ap ι y = π x → ap ι' (ap e.hom y) = π' x := by
  have := h.mono
  have := h'.mono
  obtain ⟨p,sp,hp⟩ := restrict h
  obtain ⟨p',sp',hp'⟩ := restrict h'
  have iff (x : ok) : p x = 0 ↔ p' x = 0 := by
    rw [← ap_eq_zero ι, ← ap_eq_zero ι' (p' x),hp,hp']
    exact eq x x.prop
  obtain ⟨e,he⟩ := descend_el sp p' (fun x => (iff x).mp)
  obtain ⟨f,hf⟩ := descend_el sp' p (fun x => (iff x).mpr)
  have ef : e ≫ f = 𝟙 K := ap_ext (sp.forall.mpr (by simp [he,hf]))
  have fe : f ≫ e = 𝟙 K' := ap_ext (sp'.forall.mpr (by simp [he,hf]))
  refine ⟨⟨e,f,ef,fe⟩, fun x hx y hy => ?_⟩
  change ap ι' (ap e y) = _
  rw [show y = p ⟨x,hx⟩ from injective_ap ι (hy.trans (hp ⟨x,hx⟩).symm), he,hp']

end Hits

variable {I : Type*} [Category* I] {W : I → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (R C) (W i)]

/-- Diagram `F` with prescribed components and maps on the live region,
extended by zero. -/
def Matches (F : I ⥤ C) (live : I → Prop) (K : I → C)
    (g : ∀ {i j}, (i ⟶ j) → (K i ⟶ K j)) : Prop :=
  (∀ i, ¬live i → IsZero (F.obj i)) ∧
  ∃ e : ∀ i, live i → (F.obj i ≅ K i),
    ∀ {i j} (f : i ⟶ j) hi hj, F.map f ≫ (e j hj).hom = (e i hi).hom ≫ g f

omit [Abelian C] in
lemma Matches.iso {F G : I ⥤ C} (h : Matches F (fun _ => True) G.obj G.map) :
    Nonempty (F ≅ G) := by
  obtain ⟨-,e,he⟩ := h
  exact ⟨NatIso.ofComponents (fun i => e i trivial) (fun f => he f ..)⟩

section

variable {F D : I ⥤ C} {ι : F ⟶ D}
  {π : ∀ i, W i →ₗ[R C] El (D.obj i)}
  {ok : ∀ i, Submodule (R C) (W i)}

/-- Identify a diagram by reading its elements from representatives and
comparing with a test. -/
lemma matches_of_hits
    (t : ∀ i, Tooth C (W i)) (g : ∀ {i j}, (i ⟶ j) → ((t i).K ⟶ (t j).K))
    (h : ∀ i, Hits (ι.app i) (π i) (· ∈ ok i))
    (h' : ∀ i, (t i).live → (t i).Hits (· ∈ ok i))
    (eq : ∀ i x, x ∈ ok i → (π i x = 0 ↔ ((t i).live → (t i).peek x = 0)))
    (move : ∀ {i j} (f : i ⟶ j), (t i).live → (t j).live → ¬IsZero (t i).K →
      ∀ x ∈ ok i, ∃ x' ∈ ok j, ap (D.map f) (π i x) = π j x' ∧
        ∀ y, ap (t i).ι y = (t i).peek x → ap (t j).ι (ap (g f) y) = (t j).peek x') :
    Matches F (fun i => (t i).live) (fun i => (t i).K) g := by
  constructor
  · intro i hi
    have := (h i).mono
    rw [FM.isZero_iff]
    intro z
    obtain ⟨x,hx,hz⟩ := (h i).onto z
    rw [← ap_eq_zero (ι.app i), ← hz]
    exact (eq i x hx).mpr fun l => (hi l).elim
  choose e he using fun i l => Hits.iso (h i) (h' i l) fun x hx => by simpa [l] using eq i x hx
  refine ⟨e, ?_⟩
  intro i j f hi hj
  by_cases hz : IsZero (t i).K
  · exact (hz.of_iso (e i hi)).eq_of_src ..
  apply ap_ext
  intro y
  obtain ⟨x,hx,hy⟩ := (h i).onto y
  obtain ⟨x',hx',m₁,m₂⟩ := move f hi hj hz x hx
  have hy' : ap (ι.app j) (ap (F.map f) y) = π j x' := by
    rw [← ap_comp,ι.naturality,ap_comp,← hy,m₁]
  have := (h' j hj).mono
  apply injective_ap (t j).ι
  rw [ap_comp,ap_comp,he _ _ x' hx' _ hy',m₂ _ (he _ _ x hx y hy.symm)]

end

lemma Hits.of_ses {U : Type*} [AddCommGroup U] [Module (R C) U]
    {K X Y : C} {ι : K ⟶ X} {q : X ⟶ Y} (e : IsSES ι q)
    {π : U →ₗ[R C] El X} (hπ : Function.Surjective π)
    {ok : U → Prop} (hok : ∀ x, ap q (π x) = 0 ↔ ok x) :
    Hits ι π ok where
  mono := e.mono
  in_piece x hx := (e.el _).mp ((hok x).mpr hx)
  onto y := by
    obtain ⟨x,hx⟩ := hπ (ap ι y)
    exact ⟨x,(hok _).mp (by rw [hx, ← ap_comp, e.zero, ap_zero]),hx⟩

private lemma quot_diag {D : I ⥤ C} {π : ∀ i, W i →ₗ[R C] El (D.obj i)}
    (hπ : ∀ i, Function.Surjective (π i))
    (ok : ∀ i, W i → Prop)
    (rep : ∀ i, ∃ L : Lens C (W i), ∀ x, L.read x = 0 ↔ ok i x)
    (kills : ∀ i x, π i x = 0 → ok i x)
    (move : ∀ {i j} (f : i ⟶ j) x, ok i x → ∃ x',
      ap (D.map f) (π i x) = π j x' ∧ ok j x') :
    ∃ (G : I ⥤ C) (q : D ⟶ G), Epi q ∧ ∀ i x, ap (q.app i) (π i x) = 0 ↔ ok i x := by
  choose L hL using rep
  choose u hu using fun i => descend_el (hπ i) (L i).read fun x hx =>
    (hL i x).mpr (kills i x hx)
  have epi i : Epi (u i) := by
    rw [FM.epi_iff_surjective]
    intro y
    obtain ⟨x,rfl⟩ := (L i).onto y
    exact ⟨_,hu i x⟩
  have e i x : ap (u i) (π i x) = 0 ↔ ok i x := by rw [hu,hL]
  have lifts {i j} (f : i ⟶ j) :
      ∃ g : (L i).obj ⟶ (L j).obj, u i ≫ g = D.map f ≫ u j := by
    obtain ⟨g,hg⟩ := descend_el (surjective_ap (u i)) (ap (D.map f ≫ u j)) fun y hy => by
      obtain ⟨x,rfl⟩ := hπ i y
      obtain ⟨x',hx,hx'⟩ := move f x ((e i x).mp hy)
      rw [ap_comp,hx]
      exact (e j x').mpr hx'
    exact ⟨g,ap_ext (fun y => by rw [ap_comp,hg])⟩
  choose g hg using @lifts
  let G : I ⥤ C := {
    obj i := (L i).obj
    map := g
    map_id i := by rw [← cancel_epi (u i),hg,D.map_id,Category.id_comp,Category.comp_id]
    map_comp {i j k} _ _ := by
      rw [← cancel_epi (u i),hg,← Category.assoc (u i),hg,Category.assoc,hg,
        D.map_comp,Category.assoc]
  }
  let q : D ⟶ G := ⟨u, fun _ _ f => (hg f).symm⟩
  exact ⟨G,q,(NatTrans.epi_iff_epi_app q).mpr epi,e⟩

/-- Induction through a filtration where each piece satisfies its
specification. -/
def Layered {κ : Type*} [DecidableEq κ] (spec : κ → (I ⥤ C) → Prop)
    (s : Finset κ) (D : I ⥤ C) : Prop :=
  ∀ P : Finset κ → (I ⥤ C) → Prop,
    (∀ Z, IsZero Z → P ∅ Z) →
    (∀ a ∈ s, ∀ (t : Finset κ), a ∉ t → ∀ (F B G : I ⥤ C) (u : F ⟶ B) (q : B ⟶ G),
      IsSES u q → P t G → spec a F → P (insert a t) B) →
    P s D

namespace Ribbon

/-- Specifications by the pieces and their maps. -/
def Spec {κ : Type*} (r : ∀ i, Ribbon C (W i) κ)
    (g : ∀ {i j}, (i ⟶ j) → ∀ a, (((r i).tooth a).K ⟶ ((r j).tooth a).K))
    (a : κ) (F : I ⥤ C) : Prop :=
  Matches F (fun i => ((r i).tooth a).live) (fun i => ((r i).tooth a).K) (fun f => g f a)

variable {κ : Type*} [LinearOrder κ]

/-- A diagram presented by associated-graded tests is built by successive
extensions, one per key, each matching the prescribed pieces.
No functoriality required at the level of representatives. -/
theorem fold (r : ∀ i, Ribbon C (W i) κ) (s : Finset κ)
    (lift : ∀ {i j}, (i ⟶ j) → W i → W j)
    (g : ∀ {i j}, (i ⟶ j) → ∀ a, (((r i).tooth a).K ⟶ ((r j).tooth a).K))
    (hr : ∀ i, (r i).Ready s)
    (hg : ∀ {i j} (f : i ⟶ j), (r i).Rises s (r j) (lift f) (g f))
    {D : I ⥤ C} (π : ∀ i, W i →ₗ[R C] El (D.obj i))
    (hπ : ∀ i, Function.Surjective (π i))
    (test : ∀ i x, π i x = 0 ↔ (r i).Blank s x)
    (nat : ∀ {i j} (f : i ⟶ j) x, ap (D.map f) (π i x) = π j (lift f x)) :
    Layered (Spec r g) s D := by
  intro P zero step
  induction s using Finset.induction_on_max generalizing D with
  | empty =>
    apply zero
    rw [Functor.isZero_iff]
    intro i
    rw [FM.isZero_iff]
    exact (hπ i).forall.mpr fun x => (test i x).mpr (by simp [Blank])
  | insert a s h ih =>
    have hr' i := (hr i).init h
    have hg' {i j} (f : i ⟶ j) := (hg f).init h
    obtain ⟨G,q,eq,hq⟩ := quot_diag hπ (fun i => (r i).Blank s) (fun i => (hr' i).lens)
      (fun i x hx => (blank_insert.mp ((test i x).mp hx)).1)
      (fun f x hx => ⟨_,nat f x,(hg' f).blank hx⟩)
    have e := IsSES.kernel q
    let p i := (ap (q.app i)).comp (π i)
    refine step a (Finset.mem_insert_self ..) s (fun ha => lt_irrefl _ (h a ha)) _ _ _ _ _ e ?_ ?_
    · exact ih hr' hg' p (fun i => (surjective_ap (q.app i)).comp (hπ i)) hq
        (fun f x => by simp only [p,LinearMap.comp_apply,← ap_comp,← q.naturality]; rw [ap_comp,nat])
        (fun b hb => step b (Finset.mem_insert_of_mem hb))
    · let ok i := LinearMap.ker (p i)
      have ok_iff i x : x ∈ ok i ↔ (r i).Blank s x := hq i x
      apply matches_of_hits (ι := kernel.ι q) (π := π) (ok := ok) (fun i => (r i).tooth a)
      · exact fun i => Hits.of_ses (e.app i) (hπ i) fun _ => Iff.rfl
      · intro i
        rw [show (· ∈ ok i) = (r i).Blank s from funext fun x => propext (ok_iff i x)]
        exact (hr i).last h
      · intro i x hx
        rw [test,blank_insert,and_iff_right ((ok_iff i x).mp hx)]
      · intro i j f hi hj _ x hx
        have hx := (ok_iff i _).mp hx
        exact ⟨_,(ok_iff j _).mpr ((hg' f).blank hx),nat f x,((hg f).last h hj).act hi x hx⟩

end Ribbon
end BSD.P3.Pocket

/-!
## Pocket: relative filtration
-/

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C]
  {W W' : Type*} [AddCommGroup W] [Module (R C) W]
  [AddCommGroup W'] [Module (R C) W']

namespace Ribbon

variable {κ : Type*} {r : Ribbon C W κ}
  {M : Submodule (R C) W} {s t : Finset κ}

/-- Restrict all tests to an input submodule. -/
def restrict (r : Ribbon C W κ) (M : Submodule (R C) W) : Ribbon C M κ :=
  ⟨fun a => { r.tooth a with peek := (r.tooth a).peek.comp M.subtype }⟩

lemma restrict_blank (hM : ∀ x, x ∈ M → r.Blank t x)
    [DecidableEq κ] (x : M) :
    (r.restrict M).Blank (s \ t) x ↔ r.Blank s x := by
  constructor
  · intro h a ha
    by_cases hat : a ∈ t
    · exact hM _ x.prop a hat
    · exact h a (Finset.mem_sdiff.mpr ⟨ha,hat⟩)
  · exact fun h a ha => h a (Finset.mem_sdiff.mp ha).1

variable [LinearOrder κ]

lemma restrict_prior (hM : ∀ x, x ∈ M → r.Blank t x) (a : κ) (x : M) :
    (r.restrict M).Prior (s \ t) a x ↔ r.Prior s a x := by
  constructor
  · intro h b hb lt
    by_cases hbt : b ∈ t
    · exact hM _ x.prop b hbt
    · exact h b (Finset.mem_sdiff.mpr ⟨hb,hbt⟩) lt
  · exact fun h b hb => h b (Finset.mem_sdiff.mp hb).1

private lemma onto_blank (hs : r.Ready s) (ht : r.Ready t) (sub : t ⊆ s)
    {a : κ} (ha : a ∈ s) (avoid : a ∉ t) (la : (r.tooth a).live)
    (y : El (r.tooth a).K) :
    ∃ x, r.Blank t x ∧ r.Prior s a x ∧ (r.tooth a).peek x = ap (r.tooth a).ι y := by
  induction t using Finset.induction_on_max with
  | empty =>
    obtain ⟨x,hx,e⟩ := (hs a ha la).onto y
    exact ⟨x,by simp [Blank],hx,e⟩
  | insert b t h ih =>
    have sub' : t ⊆ s := (Finset.subset_insert ..).trans sub
    have hb : b ∈ s := sub (Finset.mem_insert_self ..)
    rw [Finset.mem_insert,not_or] at avoid
    obtain ⟨x,hx,p,e⟩ := ih (ht.init h) sub' avoid.2
    by_cases l : (r.tooth b).live
    case neg => exact ⟨x,blank_insert.mpr ⟨hx,by simp [l]⟩,p,e⟩
    rcases lt_or_gt_of_ne avoid.1 with lt | lt
    · obtain ⟨z,hz⟩ := (ht.last h l).in_piece x hx
      obtain ⟨x',q,f⟩ := (hs b hb l).onto z
      refine ⟨x - x',blank_insert.mpr ⟨?_,?_⟩,?_,?_⟩
      · intro c hc lc
        rw [map_sub,hx c hc lc,q c (sub' hc) (h c hc) lc,sub_self]
      · intro _
        rw [map_sub,f,hz,sub_self]
      · intro c hc le lc
        rw [map_sub,p c hc le lc,q c hc (le.trans lt) lc,sub_self]
      · rw [map_sub,q a ha lt la,sub_zero,e]
    · exact ⟨x,blank_insert.mpr ⟨hx,p b hb lt⟩,p,e⟩

lemma Ready.restrict (hs : r.Ready s) (ht : r.Ready t) (sub : t ⊆ s)
    (hM : ∀ x, x ∈ M ↔ r.Blank t x) :
    (r.restrict M).Ready (s \ t) := by
  intro a ha la
  obtain ⟨ha,avoid⟩ := Finset.mem_sdiff.mp ha
  have eq (x : M) : (r.restrict M).Prior (s \ t) a x ↔ r.Prior s a x :=
    restrict_prior (fun x => (hM x).mp) a x
  have h := hs a ha la
  refine ⟨h.mono,fun x p => h.in_piece _ ((eq x).mp p),fun y => ?_⟩
  obtain ⟨x,hx,p,e⟩ := onto_blank hs ht sub ha avoid la y
  exact ⟨⟨x,(hM x).mpr hx⟩,(eq _).mpr p,e⟩

lemma Rises.restrict {r' : Ribbon C W' κ} {M' : Submodule (R C) W'}
    {f : W → W'} {g : ∀ a, (r.tooth a).K ⟶ (r'.tooth a).K}
    (h : r.Rises s r' f g) (hM : ∀ x, x ∈ M → r.Blank t x)
    (hf : ∀ x ∈ M, f x ∈ M') :
    (r.restrict M).Rises (s \ t) (r'.restrict M') (fun x => ⟨_,hf _ x.prop⟩) g := by
  intro a ha la
  have h := h a (Finset.mem_sdiff.mp ha).1 la
  exact ⟨fun l x p => h.skip l _ ((restrict_prior hM a x).mp p),
    fun l x p => h.act l _ ((restrict_prior hM a x).mp p)⟩

variable {I : Type*} [Category* I] {U : I → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module (R C) (U i)]

/-- If a ribbon has a subset of labels also giving a prescribed filtration,
the remainder is exactly the filtration for the relative kernel. -/
theorem paired (r : ∀ i, Ribbon C (U i) κ) (s : Bool → Finset κ) (sub : s true ⊆ s false)
    (lift : ∀ {i j}, (i ⟶ j) → U i → U j)
    (g : ∀ {i j}, (i ⟶ j) → ∀ a, (((r i).tooth a).K ⟶ ((r j).tooth a).K))
    (hr : ∀ i o, (r i).Ready (s o))
    (hg : ∀ {i j} (f : i ⟶ j) o, (r i).Rises (s o) (r j) (lift f) (g f))
    {L : I ⥤ C} (X : Bool → I ⥤ C)
    {ι : L ⟶ X false} {q : X false ⟶ X true} (e : IsSES ι q)
    (π : ∀ o i, U i →ₗ[R C] El ((X o).obj i))
    (hπ : ∀ o i, Function.Surjective (π o i))
    (test : ∀ o i x, π o i x = 0 ↔ (r i).Blank (s o) x)
    (nat : ∀ o {i j} (f : i ⟶ j) x, ap ((X o).map f) (π o i x) = π o j (lift f x))
    (fac : ∀ i x, ap (q.app i) (π false i x) = π true i x) :
    (∀ o, Layered (Spec r g) (s o) (X o)) ∧ Layered (Spec r g) (s false \ s true) L := by
  refine ⟨fun _ => fold r _ lift g (fun i => hr i _) (fun f => hg f _) (π _) (hπ _) (test _) (nat _), ?_⟩
  let ok i := LinearMap.ker (π true i)
  have blank i : ∀ x ∈ ok i, (r i).Blank (s true) x := fun x => (test _ _ _).mp
  have mv {i j} (f : i ⟶ j) : ∀ x ∈ ok i, lift f x ∈ ok j := fun x hx =>
    (test _ _ _).mpr ((hg f true).blank (blank i x hx))
  choose p hp fac' using fun i =>
    (Hits.of_ses (e.app i) (hπ false i) (ok := (· ∈ ok i)) fun x => by rw [fac]; rfl).restrict
  refine fold (fun i => (r i).restrict (ok i)) _ (fun f x => ⟨_, mv f _ x.prop⟩) g
    (fun i => (hr i _).restrict (hr i _) sub (test _ _))
    (fun f => (hg f false).restrict (blank _) (mv f))
    p hp ?_ ?_
  · intro i x
    have := (e.app i).mono
    rw [restrict_blank (blank i), ← ap_eq_zero (ι.app i), fac', test]
  · intro i j f x
    have := (e.app j).mono
    apply injective_ap (ι.app j)
    rw [← ap_comp, ι.naturality, ap_comp, fac', fac', nat]

end Ribbon
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
