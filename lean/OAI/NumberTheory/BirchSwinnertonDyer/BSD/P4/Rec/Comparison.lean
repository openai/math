module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Repair
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Functor.OfSequence


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Abelian C]

open _root_.HomologicalComplex HomologicalComplex SharedCat Opposite

lemma quasi_proj {I : Type*} [Category* I] [IsCofiltered I]
    [HasLimitsOfShape I C] [HasExactLimitsOfShape I C]
    {F : I ⥤ CochainComplex C ℤ} {t : Cone F}
    (ht : IsLimit t) (k : I) (i : ℤ)
    (h : ∀ j (f : j ⟶ k), QuasiIsoAt (F.map f) i) :
    QuasiIsoAt (t.π.app k) i := by
  have := HomologyLimit.preserves_of_exact (C := C) (c := ComplexShape.up ℤ) (J := I) i
  have e : (F ⋙ homologyFunctor C _ i).IsEventuallyConstantTo k :=
    fun j f => (quasiIsoAt_iff_isIso_homologyMap ..).mp (h j f)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact e.isIso_π_of_isLimit (isLimitOfPreserves _ ht)

section
variable [HasLimitsOfShape ℕᵒᵖ C] [HasExactLimitsOfShape ℕᵒᵖ C]

lemma quasi_seq {F : ℕᵒᵖ ⥤ CochainComplex C ℤ} {t : Cone F}
    (ht : IsLimit t) (k : ℕᵒᵖ)
    (h : ∀ n, QuasiIso (F.map (homOfLE (Nat.le_succ n)).op)) :
    QuasiIso (t.π.app k) := by
  suffices hall : ∀ n m (e : n ≤ m), QuasiIso (F.map (homOfLE e).op) from
    ⟨fun i => quasi_proj ht k i fun _ f =>
      (hall _ _ (leOfHom f.unop)).quasiIsoAt i⟩
  intro n m e
  induction m,e using Nat.le_induction with
  | base => simp; infer_instance
  | succ m e ih =>

    have := h m
    rw [show (homOfLE (Nat.le.step e)).op =
      (homOfLE (Nat.le_succ m)).op ≫ (homOfLE e).op by rfl, F.map_comp]
    infer_instance

lemma quasi_nat {F G : ℕᵒᵖ ⥤ CochainComplex C ℤ} (u : F ⟶ G)
    (hF : ∀ n, QuasiIso (F.map (homOfLE (Nat.le_succ n)).op))
    (hG : ∀ n, QuasiIso (G.map (homOfLE (Nat.le_succ n)).op))
    (mono : ∀ n, Mono (u.app n))
    (fac : ∀ (t : Cone G) n, ∃ x, x ≫ u.app n = t.π.app n) (k) :
    QuasiIso (u.app k) := by
  choose x hx using fac (limit.cone G)
  let s : Cone F := Cone.mk _ ⟨x, fun i j f => by
    rw [← cancel_mono (u.app j), assoc, hx, assoc, u.naturality, reassoc_of% hx]
    exact (limit.cone G).π.naturality f⟩
  let push (t : Cone F) := (Cone.postcompose u).obj t
  let hs : IsLimit s := {
    lift t := limit.lift G (push t)
    fac t j := by
      change limit.lift _ _ ≫ x j = _
      erw [← cancel_mono (u.app j),assoc,hx]
      exact limit.lift_π (push t) j
    uniq t m h := by
      apply limit.hom_ext
      intro j
      erw [limit.lift_π]
      exact (m ≫= (hx j).symm).trans ((assoc ..).symm.trans (h j =≫ _))
  }
  have := quasi_seq hs k hF
  have : QuasiIso (s.π.app k ≫ u.app k) := by
    rw [hx]
    exact quasi_seq (limit.isLimit _) k hG
  exact quasiIso_of_comp_left (s.π.app k) _

lemma quasi_endo {K Y : CochainComplex C ℤ} (u : K ⟶ Y) (f : K ⟶ K) (g : Y ⟶ Y)
    (hf : QuasiIso f) (hg : QuasiIso g)
    (comm : f ≫ u = u ≫ g)
    (mono : ∀ i, Mono (u.f i))
    (lift : ∀ i (W : C) (y : ℕ → (W ⟶ Y.X i)), (∀ n, y (n+1) ≫ g.f i = y n) →
      ∀ n, ∃ x, x ≫ u.f i = y n) :
    QuasiIso u := by
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => f)
  let G := Functor.ofOpSequence (X := fun _ => Y) (fun _ => g)
  let v : F ⟶ G := NatTrans.ofOpSequence (fun _ => u) fun n => by
    simpa [F,G] using! comm
  refine quasi_nat v (fun _ => by simpa [F] using! hf) (fun _ => by simpa [G] using! hg)
    (fun _ => ?_) ?_ (op 0)
  · change Mono u
    exact ⟨fun x y e => by
      ext i
      rw [← cancel_mono (u.f i)]
      exact congrArg (·.f i) e⟩
  intro t n
  let y (m : ℕ) : t.pt ⟶ Y := t.π.app (op m)
  have rel (m) : y (m+1) ≫ g = y m := by
    simpa [y,G] using! t.w (homOfLE (Nat.le_succ m)).op
  choose x h using fun i => lift i _ (fun m => (y m).f i)
    (fun m => congrArg (·.f i) (rel m)) n.unop
  refine ⟨⟨x,?_⟩, by ext i; exact h i⟩
  intro i j _
  change x i ≫ K.d i j = t.pt.d i j ≫ x j
  rw [← cancel_mono (u.f j),assoc,assoc,← u.comm,reassoc_of% h,(y _).comm,h]

end

lemma quasi_homotopy {X : CochainComplex C ℤ} {x : X ⟶ X}
    (h : Homotopy (𝟙 _) x) : QuasiIso x := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ← h.homologyMap_eq i, homologyMap_id]
  infer_instance

namespace Deck
variable {r : Radii} {X K : CochainComplex C ℤ} (D : Deck r X K)

/-- Iteration raises frequency. -/
def Boost (x : D.Y ⟶ D.Y) : Prop :=
  ∀ i (a : ℝ) (W : C) (t : W ⟶ D.Y.X i),
    (D.s i).From a (t ≫ (D.high i).ι) →
    (D.s i).From (a+8) (t ≫ x.f i ≫ (D.high i).ι)

lemma Boost.lift {D : Deck r X K} {x : D.Y ⟶ D.Y} (h : D.Boost x)
    (i) (W : C) (t : ℕ → (W ⟶ D.Y.X i)) (ht : ∀ n, t (n+1) ≫ x.f i = t n)
    (n) :
    ∃ y, y ≫ D.ins i = t n := by
  have raises (k : ℕ) : ∀ m, (D.s i).From (r.ν + k) (t m ≫ (D.high i).ι) := by
    induction k with
    | zero => simpa using fun m => (D.ι_from i).pre (t m)
    | succ k ih =>
      intro m
      rw [← ht m, assoc,Nat.cast_succ,← add_assoc]
      exact (h i _ W _ (ih _)).mono (by linarith)

  have inv (a) : (D.s i).From a (t n ≫ (D.high i).ι) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (a-r.ν)
    exact (raises k n).mono (by linarith)
  obtain ⟨y,hy⟩ := (D.s i).germ.universal _ inv
  exact ⟨y, by rw [← cancel_mono (D.high i).ι,assoc,D.ins_ι,hy]⟩

/-- Compare by taking limits under iteration on both complexes.
Both limit projections are quasi-isomorphisms (exact tower limits);
by the positive gain on the high complex its limit lands in the germ.
-/
lemma include_quasi [HasLimitsOfShape ℕᵒᵖ C] [HasExactLimitsOfShape ℕᵒᵖ C]
    {y : K ⟶ K} {x : D.Y ⟶ D.Y} (hy : Homotopy (𝟙 _) y) (hx : Homotopy (𝟙 _) x)
    (comm : y ≫ D.includeK = D.includeK ≫ x)
    (boost : D.Boost x) :
    QuasiIso D.includeK :=
  quasi_endo _ y x (quasi_homotopy hy) (quasi_homotopy hx) comm
    (fun i => inferInstanceAs (Mono (D.ins i))) boost.lift

end Deck

section
variable {X Y : CochainComplex C ℤ}

lemma homology_congr {f g : X ⟶ Y} {i} (h : f.f i = g.f i) :
    homologyMap f i = homologyMap g i := by
  have e : cyclesMap f i = cyclesMap g i := by
    rw [← cancel_mono (Y.iCycles i),cyclesMap_i,cyclesMap_i,h]
  rw [← cancel_epi (X.homologyπ i), homologyπ_naturality, homologyπ_naturality,e]

lemma homology_identity {f : X ⟶ X} {i} (h : f.f i = 𝟙 _) :
    homologyMap f i = 𝟙 _ :=
  (homology_congr (g := 𝟙 _) h).trans (homologyMap_id ..)

lemma homology_retr {f : X ⟶ Y} {g : Y ⟶ X} {i}
    (h : f.f i ≫ g.f i = 𝟙 _) :
    homologyMap f i ≫ homologyMap g i = 𝟙 _ := by
  rw [← homologyMap_comp]; exact homology_identity h

namespace Collapse
variable {H : Head C} (P : Collapse X H)

lemma quasi_v {i} (hi : i ≠ 0) : QuasiIsoAt P.v i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨homologyMap P.j i, ?_, homology_retr (P.retr i hi)⟩
  rw [← homologyMap_comp, ← P.h.homologyMap_eq, homologyMap_id]

lemma quasi_j {i} (hi : i ≠ 0) : QuasiIsoAt P.j i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨homologyMap P.v i, homology_retr (P.retr i hi), ?_⟩
  rw [← homologyMap_comp, ← P.h.homologyMap_eq, homologyMap_id]

lemma compare (Q : Collapse Y H) (f : X ⟶ Y)
    (one : P.j.f 1 ≫ f.f 1 = Q.j.f 1) {i} (hi : i ≠ 0) :
    QuasiIsoAt f i := by
  have e : P.j ≫ f = Q.j := by
    ext k
    by_cases h : k = 0
    · subst k; exact Q.zero.eq_of_tgt ..
    by_cases h' : k = 1
    · subst k; exact one
    exact (H.sparse k h h').eq_of_src ..
  have := P.quasi_j hi
  have : QuasiIsoAt (P.j ≫ f) i := e.symm ▸ Q.quasi_j hi
  exact quasiIsoAt_of_comp_left P.j f i

end Collapse
end

section
variable {A B C' D F G : CochainComplex C ℤ}
  {f : A ⟶ B} {g : B ⟶ C'} {f' : D ⟶ F} {g' : F ⟶ G}
  {s : ComplexLES f g} {t : ComplexLES f' g'}
  {a : A ⟶ D} {b : B ⟶ F} {c : C' ⟶ G}

/-- Middle comparison in positive degrees when the degree-zero padding
lifts. -/
lemma quasi_ladder (l : s.ComplexLadder t a b c)
    (ha : ∀ i, 0 < i → QuasiIsoAt a i)
    (hc : ∀ i, 0 < i → QuasiIsoAt c i)
    (pad : Epi (homologyMap g' 0)) (i) (hi : 0 < i) :
    QuasiIsoAt b i := by
  have u := ha i hi
  have v := hc i hi
  have := ha (i+1) (by omega)
  by_cases h : i = 1
  · subst i
    rw [quasiIsoAt_iff_isIso_homologyMap]

    have := l.epi₂ 1 inferInstance inferInstance inferInstance
    have : Mono (homologyMap b 1) := (s.exact₂ 1).four_mono'
      (t.exact₁ 0) (zero_comp ..) (𝟙 _) _ _ _
      (by rw [(t.exact₃ 0).epi_iff.mp pad, zero_comp,comp_zero])
      (l.comm₁ 1) (l.comm₂ 1) inferInstance (inferInstanceAs (Mono (homologyMap a (1:ℤ)))) inferInstance
    exact isIso_of_mono_of_epi _
  exact l.quasiIsoAt₂ i (hc _ (by omega)) inferInstance inferInstance inferInstance

end

namespace Deck.Optic.Repair
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
  {Cpt L G A : CochainComplex C ℤ} {P : D.Optic Cpt}
  {H : Head C} (R : P.Repair L H)


lemma ses : IsSES R.put R.get := by
  refine .of_f fun i => ?_
  let s := R.sum i
  let split : (ShortComplex.mk _ _ s.inr_fst).Splitting :=
    ⟨s.snd, s.inl, s.inr_snd, s.inl_fst, (add_comm ..).trans s.total⟩
  exact split.shortExact.ses

lemma pad : Epi (homologyMap R.get 0) := by
  let v : H.cx ⟶ R.cx :=
    CochainComplex.ofHom (fun i => if i = 0 then (R.sum i).inl else 0) (by
      intro i
      rw [Head.d,zero_comp]
      split
      · rw [R.cx_d, inl_diff, R.cross_zero (by omega), zero_comp]
      · exact zero_comp ..)
  have e : v.f 0 ≫ R.get.f 0 = 𝟙 _ := (R.sum 0).inl_fst
  exact epi_of_epi_fac (homology_retr e)

lemma quasi_patch (g : G ⟶ Cpt) (k : G ⟶ K) (p : Cpt ⟶ A) (v : A ⟶ L)
    (ex : IsSES g p) (link : P.Links g k) (low : R.low = p ≫ v)
    (germ : ∀ i, 0 < i → QuasiIsoAt k i)
    (prism : ∀ i, 0 < i → QuasiIsoAt v i)
    (high : QuasiIso D.includeK) (i) (hi : 0 < i) :
    QuasiIsoAt R.patch i := by
  have z : g ≫ R.low = 0 := by rw [low, reassoc_of% ex.zero, zero_comp]
  have l := ex.ladder R.ses (k ≫ D.includeK) R.patch (v ≫ R.col.v)
    (by rw [assoc, R.patch_germ link z]) (by rw [patch_get,low,assoc])

  refine quasi_ladder l (fun n h => ?_) (fun n h => ?_) R.pad i hi
  · have := germ n h
    infer_instance
  · have := prism n h
    have := R.col.quasi_v h.ne'
    infer_instance

end Deck.Optic.Repair
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
