module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Verse.Stanza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.Graph.Verse

open P3.Vol P3.Paired Probe SharedCat Fold

/-! ### Length by tails

If short complexes Xᵢ split off from a short complex Y (with
mutually orthogonal splittings) and account for all of the length
of its middle term, they also account for all length of its homology.
-/

section
open ShortComplex

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
variable (L : Len C ℝ)
variable {I : Type}

private lemma tail {X : I → D} {Y : D}
    (a : ∀ i, X i ⟶ Y) (b : ∀ i, Y ⟶ X i)
    (same : ∀ i, a i ≫ b i = 𝟙 _)
    (diff : ∀ i j, i ≠ j → a i ≫ b j = 0)
    (s : Finset I) :
    ∃ T : D, ∀ (F : D ⥤ C) [F.Additive],
      ‖(∑ i ∈ s, L (F.obj (X i))) - L (F.obj Y)‖ = L (F.obj T) := by
  let U : s → D := fun i => X i
  let f : ⨁ U ⟶ Y := biproduct.desc fun i => a i
  let r : Y ⟶ ⨁ U := biproduct.lift fun i => b i
  have fr : f ≫ r = 𝟙 _ := by
    refine biproduct.hom_ext _ _ (fun j => biproduct.hom_ext' _ _ (fun i => ?_))
    simp only [f, r, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : i = j
    · subst j; rw [same, biproduct.ι_π_self]
    · rw [diff _ _ (fun e => h (Subtype.ext e)), biproduct.ι_π_ne _ h]
  let split := Splitting.ofExactOfRetraction _ (exact_cokernel f) r fr
    (inferInstanceAs (Epi (cokernel.π f)))
  refine ⟨cokernel f, fun F _ => ?_⟩
  have h : L (F.obj Y) = L (F.obj (⨁ U)) + L (F.obj (cokernel f)) :=
    L.len_shortExact (split.map F).shortExact
  rw [L.len_iso (F.mapBiproduct U), L.len_biproduct] at h
  have hs : ∑ i, L ((F.obj ∘ U) i) = ∑ i ∈ s, L (F.obj (X i)) :=
    s.sum_attach (fun i => L (F.obj (X i)))
  rw [norm_sub_rev, h, hs, add_sub_cancel_left, Real.norm_of_nonneg (L.len_nonneg _)]

private lemma length_homology_le (S : ShortComplex C) :
    L S.homology ≤ L S.X₂ :=
  (L.len_le_of_epi S.homologyπ).trans (L.len_le_of_mono S.iCycles)

private lemma sum_homology {X : I → ShortComplex C} {Y : ShortComplex C}
    (a : ∀ i, X i ⟶ Y) (b : ∀ i, Y ⟶ X i)
    (same : ∀ i, a i ≫ b i = 𝟙 _)
    (diff : ∀ i j, i ≠ j → a i ≫ b j = 0)
    (terms : HasSum (fun i => L (X i).X₂) (L Y.X₂)) :
    HasSum (fun i => L (X i).homology) (L Y.homology) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero] at terms ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds terms
    (fun _ => norm_nonneg _) (fun s => ?_)
  obtain ⟨T, h⟩ := tail L a b same diff s
  let : (π₂ : _ ⥤ C).Additive := ⟨by intros; rfl⟩
  exact (h (homologyFunctor C)).le.trans ((length_homology_le L T).trans (h π₂).ge)

end

variable {P : Probe.{u}} [P.Saturated]
variable {J U : Lat P} (v : Verse J U)

/-! ### Dimensions of terms -/

private lemma dim_iso {A B : Lat P} (e : A ≅ B) : A.dim = B.dim :=
  QForm.rank.len_iso ((Lat.toQFunctor P).mapIso e)

private lemma dim_bin {A B : Lat P} (s : BinSum A B) : s.pt.dim = A.dim + B.dim :=
  (QForm.rank.len_iso ((s.image (Lat.toQFunctor P)).iso (.std _ _))).trans
    (QForm.rank.len_biprod _ _)

private lemma dim_roll (i : ZMod 2) :
    HasSum (fun n : Slice i => (v.x.R n).dim) (v.slim.rolls i).dim := by
  have hx := v.slim.goodBox.single i
  rw [show (v.slim.rolls i) = Lat.box _ hx from rfl, Lat.dim_box]
  exact hx.sum_dim.hasSum

private lemma dim_slots (i : ZMod 2) :
    HasSum (fun n : Slice i => (v.s n).pt.dim) v.B.dim := by
  have h : v.B.dim = (v.slim.rolls (i - 1)).dim + (v.slim.rolls i).dim :=
    dim_bin (v.t i)
  rw [h]
  exact (((Offset.pred.slice i).hasSum_iff.mpr (v.dim_roll _)).add
    (v.dim_roll i)).congr_fun (fun n => dim_bin (v.s n))

/-- The dimensions of both terms of the cyclic complex are the sums
of those of the line, by parity. -/
lemma dim_total : ∀ i : ZMod 2,
    HasSum (fun n : Slice i => (v.line n).dim) (v.total i).dim := by
  refine bothSlots ?_ ?_
  · have hd : (v.total 0).dim - v.B.dim = (v.line 0).dim - (v.s 0).pt.dim := by
      have he : (v.total 0).dim = v.T.dim + U.dim := dim_bin v.couple'.bin
      have hb : v.B.dim = v.T.dim + J.dim := dim_bin v.couple.bin
      rw [he, hb, ← dim_iso v.seat, add_sub_add_left_eq_sub]
      rfl
    let k : Slice 0 := ⟨0,rfl⟩
    have d : HasSum (fun n : Slice 0 => (v.line n).dim - (v.s n).pt.dim)
        ((v.total 0).dim - v.B.dim) := by
      rw [hd]
      refine hasSum_single k (fun n h => sub_eq_zero.mpr ?_)
      exact dim_iso (v.away (fun e => h (Subtype.ext e)))
    simpa using d.add (v.dim_slots 0)
  · exact (v.dim_slots 1).congr_fun (fun n => dim_iso (v.away (odd_ne n.2)))

/-! ### Rank comparison and fullness at each place -/

/-- The rank of cohomology in parity i+1 is the sum of ranks
in degrees n+1 as n ranges through integers of parity i. -/
theorem rank_total (i : ZMod 2) :
    HasSum (fun n : Slice i => QForm.rank ((v.lineSC n).map (Lat.toQFunctor P)).homology)
      (QForm.rank ((v.totalSC i).map (Lat.toQFunctor P)).homology) := by
  let G := (Lat.toQFunctor P).mapShortComplex
  refine sum_homology QForm.rank (X := fun n : Slice i => G.obj (v.lineSC n))
    (Y := G.obj (v.totalSC i)) (fun n => G.map (v.sing i n))
    (fun n => G.map (v.readBack i n)) ?_ ?_ ?_
  · intro n
    rw [← G.map_comp, read_same, G.map_id]
  · intro m n h
    rw [← G.map_comp, read_diff _ _ _ _ h]
    ext1 <;> exact (Lat.toQFunctor P).map_zero _ _
  · change HasSum (fun n : Slice i => (v.line (n.val+1)).dim) (v.total (i+1)).dim
    have h := (Offset.suc.slice i).hasSum_iff.mpr (v.dim_total (i+1))
    exact h

private lemma zero_test {I : Type} {x : I → ℝ} {y : ℝ}
    (h : HasSum x y) (nn : ∀ i, 0 ≤ x i) : y = 0 ↔ ∀ i, x i = 0 :=
  ⟨fun he i => ((le_hasSum h i (fun j _ => nn j)).trans_eq he).antisymm (nn i),
    fun he => h.unique (hasSum_zero.congr_fun he)⟩

variable (r : Place ℚ)

private lemma exact_realize_iff (S : ShortComplex (Lat P)) :
    (S.map (Lat.realizeFunctor P r)).Exact ↔
    QForm.rank (S.map (Lat.toQFunctor P)).homology = 0 := by
  let T := S.map (Lat.toQFunctor P)
  let F := QForm.realizeFunctor P r
  have e : S.map (Lat.realizeFunctor P r) ≅ T.map F :=
    ShortComplex.isoMk (.refl _) (.refl _) (.refl _)
      (by erw [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact Lat.realizeMap_toQ r S.f)
      (by erw [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact Lat.realizeMap_toQ r S.g)
  rw [ShortComplex.exact_iff_of_iso e, ShortComplex.exact_iff_isZero_homology,
    QForm.rank_eq_zero_realize _ r]
  exact ⟨fun h => h.of_iso (T.mapHomologyIso F).symm, fun h => h.of_iso (T.mapHomologyIso F)⟩

theorem plays_realize_iff :
    v.Plays (Lat.realizeFunctor P r) ↔ v.Rings (Lat.realizeFunctor P r) := by
  apply v.plays_iff_rings_of_slices
  intro i
  simp only [exact_realize_iff]
  exact zero_test (v.rank_total i) (fun _ => QForm.rank.len_nonneg _)

/-- With a frame, the reply is acyclic iff the cyclic augmentation is. -/
lemma reply_acyclic_iff {C : Type*} [Category C] [Abelian C]
    (F : Lat P ⥤ C) [F.Additive] (f : F.obj U ≅ F.obj J) :
    (v.send F f).reply.complex.Acyclic ↔ v.Plays F := by
  let Y := (v.send F f).reply
  let K := Y.complex' (v.desk F)
  let e := Y.changeSums (std _) (v.desk F)
  have h : (v.send F f).reply.complex.Acyclic ↔ K.Acyclic :=
    ⟨fun h i => (h i).of_iso e, fun h i => (h i).of_iso e.symm⟩
  rw [h, ← v.total_exact_iff]
  have kd (i : ZMod 2) : K.d i (i+1) = v.echoBack F f i :=
    (Y.complex'_d _ _).trans (v.sent_reply F f i)
  let iso : ∀ i, F.obj (v.total i) ≅ K.X i := bothSlots (v.close F f) (.refl _)
  have comm : ∀ i, (iso i).hom ≫ K.d i (i+1) = F.map (v.totalD i) ≫ (iso (i+1)).hom := by
    refine bothSlots ?_ ?_
    · rw [kd]
      exact (v.close_echo F f).trans (Category.comp_id _).symm
    · rw [kd]
      exact (Category.id_comp _).trans (v.e_close F f).symm
  have cmp (i) : ((v.totalSC i).map F).Exact ↔ K.ExactAt (i+1) := by
    rw [K.exactAt_iff' i _ (i+1+1) (by simp) (by simp)]
    exact ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (iso i) (iso (i+1)) (iso (i+1+1)) (comm _) (comm _))
  simp_rw [cmp]
  exact ⟨fun g i => g _, fun g i => by simpa using g (i-1)⟩

variable (f : U.realize r ≅ J.realize r)

/-- Equivalence of folded and unfolded acyclicity after any one realization. -/
theorem returned_iff_heard :
    (v.send (Lat.realizeFunctor P r) f).Returned ↔ (v.send (Lat.realizeFunctor P r) f).Heard := by
  rw [Telex.Returned, Telex.Heard, reply_acyclic_iff, send_acyclic_iff, plays_realize_iff]

end BSD.P4.Graph.Verse

end OAI.NumberTheory.BirchSwinnertonDyer
