module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Absolute exactness at a term of a cochain complex

Core definitions used in testing amplitude and universal vanishing. We also prove
reflection results by degreewise arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  (K : CochainComplex C ℤ) (n : ℤ)

/-- Absolute exactness at n (with weak homotopy witnesses). -/
def AbsoluteExactAt : Prop :=
  AbsExact (K.d (n-1) n) (K.d n (n+1))

/-- Homotopy equivalent to a complex strictly supported on s. -/
def Amplitude (s : Set ℤ) : Prop :=
  ∃ L : CochainComplex C ℤ, (∀ i ∉ s, IsZero (L.X i)) ∧ Nonempty (HomotopyEquiv K L)

variable {K} {L M : CochainComplex C ℤ}

/-- Weak homotopy vanishing of a cochain map at n. -/
def WeakNullAt (f : K ⟶ L) (n : ℤ) : Prop :=
  WeakNull (f.f n) (K.d n (n+1)) (L.d (n-1) n)

section Homology

variable (f : K ⟶ L) [K.HasHomology n] [L.HasHomology n]

@[reassoc]
lemma homology_sandwich :
    K.homologyπ n ≫ homologyMap f n ≫ L.homologyι n =
      K.iCycles n ≫ f.f n ≫ L.pOpcycles n := by
  rw [homologyπ_naturality_assoc, homology_π_ι, cyclesMap_i_assoc]

lemma homologyMap_zero_iff :
    homologyMap f n = 0 ↔ K.iCycles n ≫ f.f n ≫ L.pOpcycles n = 0 := by
  rw [← homology_sandwich, ← cancel_mono (L.homologyι n),
    ← cancel_epi (K.homologyπ n),zero_comp,comp_zero]

end Homology

variable {n}

namespace WeakNullAt

variable {f g : K ⟶ L}

lemma zero : WeakNullAt (0 : K ⟶ L) n := WeakNull.zero

lemma add (h : WeakNullAt f n) (k : WeakNullAt g n) : WeakNullAt (f+g) n := WeakNull.add h k

lemma neg (h : WeakNullAt f n) : WeakNullAt (-f) n := WeakNull.neg h

lemma pre (h : WeakNullAt f n) (g : M ⟶ K) : WeakNullAt (g ≫ f) n :=
  WeakNull.pre h _ _ (g.comm _ _)

lemma post (h : WeakNullAt f n) (g : L ⟶ M) : WeakNullAt (f ≫ g) n :=
  WeakNull.post h _ _ (g.comm _ _).symm

lemma map (h : WeakNullAt f n) [Preadditive D] (F : C ⥤ D) [F.Additive] :
    WeakNullAt ((F.mapHomologicalComplex _).map f) n :=
  WeakNull.map h F

lemma of_f_zero (h : f.f n = 0) : WeakNullAt f n := by
  unfold WeakNullAt
  rw [h]; exact .zero

lemma of_homotopy (h : Homotopy f g) (n) : WeakNullAt (f-g) n := by
  refine ⟨h.hom n (n-1), h.hom (n+1) n, ?_⟩
  change f.f n - g.f n = _
  rw [h.comm, add_sub_cancel_right, dNext_eq _ (show n+1 = n+1 from rfl),
    prevD_eq _ (show n-1+1=n by lia), add_comm]

lemma homotopy (h : WeakNullAt f n) (e : Homotopy f g) : WeakNullAt g n := by
  simpa using (of_homotopy e.symm n).add h

lemma homologyMap_eq_zero [K.HasHomology n] [L.HasHomology n]
    (h : WeakNullAt f n) : homologyMap f n = 0 := by
  rw [homologyMap_zero_iff]
  exact WeakNull.sandwich h _ _ (K.iCycles_d ..) (L.d_pOpcycles ..)

lemma id_iff : WeakNullAt (𝟙 K) n ↔ AbsoluteExactAt K n :=
  ⟨fun h => ⟨d_comp_d .., h⟩, fun h => h.weak⟩

end WeakNullAt

namespace AbsoluteExactAt

lemma mk (a : K.X n ⟶ K.X (n-1)) (b : K.X (n+1) ⟶ K.X n)
    (w : 𝟙 _ = a ≫ K.d (n-1) n + K.d n (n+1) ≫ b) : AbsoluteExactAt K n :=
  ⟨d_comp_d .., a,b,w⟩

lemma weakNullAt (h : AbsoluteExactAt K n) : WeakNullAt (𝟙 K) n := h.weak

lemma absExact (h : AbsoluteExactAt K n) (i j)
    (hi : i+1=n := by lia) (hj : n+1=j := by lia) : AbsExact (K.d i n) (K.d n j) := by
  rw [show i=n-1 by lia,← hj]; exact h

lemma of_isZero (h : IsZero (K.X n)) : AbsoluteExactAt K n := .mk 0 0 (h.eq_of_src _ _)

lemma map (h : AbsoluteExactAt K n) [Preadditive D] (F : C ⥤ D) [F.Additive] :
    AbsoluteExactAt ((F.mapHomologicalComplex _).obj K) n :=
  AbsExact.map h F

lemma of_map [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Faithful] (hF : ReflectsGInv F)
    (h : AbsoluteExactAt ((F.mapHomologicalComplex _).obj K) n) :
    AbsoluteExactAt K n :=
  AbsExact.of_map F hF h

lemma exactAt [K.HasHomology n] (h : AbsoluteExactAt K n) : K.ExactAt n := by
  rw [K.exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero,← homologyMap_id]
  exact h.weakNullAt.homologyMap_eq_zero

lemma of_homotopy_retract (h : AbsoluteExactAt L n) (i : K ⟶ L) (p : L ⟶ K)
    (w : Homotopy (i ≫ p) (𝟙 K)) : AbsoluteExactAt K n := by
  refine WeakNullAt.id_iff.mp (WeakNullAt.homotopy ?_ w)
  simpa using (h.weakNullAt.pre i).post p

lemma of_equiv (e : HomotopyEquiv K L) (h : AbsoluteExactAt L n) : AbsoluteExactAt K n :=
  h.of_homotopy_retract _ _ e.homotopyHomInvId

end AbsoluteExactAt

namespace Amplitude

variable {s t : Set ℤ}

lemma of_isZero (h : ∀ i ∉ s, IsZero (K.X i)) : Amplitude K s := ⟨K,h,⟨.refl K⟩⟩

lemma mono (h : Amplitude K s) (hst : s ⊆ t) : Amplitude K t := by
  obtain ⟨L,h,e⟩ := h
  exact ⟨L,fun i hi => h i (mt (@hst i) hi),e⟩

lemma of_equiv (e : HomotopyEquiv K L) (h : Amplitude L s) : Amplitude K s := by
  obtain ⟨M,h,⟨e'⟩⟩ := h
  exact ⟨M,h,⟨e.trans e'⟩⟩

lemma absoluteExactAt (h : Amplitude K s) (hn : n ∉ s) : AbsoluteExactAt K n := by
  obtain ⟨L,h,⟨e⟩⟩ := h
  exact .of_equiv e (.of_isZero (h _ hn))

lemma exactAt [K.HasHomology n] (h : Amplitude K s) (hn : n ∉ s) : K.ExactAt n :=
  (h.absoluteExactAt hn).exactAt

lemma map (h : Amplitude K s) [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Amplitude ((F.mapHomologicalComplex _).obj K) s := by
  obtain ⟨L,h,⟨e⟩⟩ := h
  exact ⟨(F.mapHomologicalComplex _).obj L, fun i hi => F.map_isZero (h i hi),
    ⟨F.mapHomotopyEquiv e⟩⟩

end Amplitude


section

variable {X Y Z W : C}

lemma AbsCokernel.absExact_iff {f : X ⟶ Y} {p : Y ⟶ W} (h : AbsCokernel f p)
    (i : W ⟶ Z) :
    AbsExact f (p ≫ i) ↔ IsSplitMono i := by
  constructor
  · intro k
    obtain ⟨q,hq⟩ := k.desc p h.zero
    have := h.epi
    exact .mk' ⟨q,by rw [← cancel_epi p,← Category.assoc,hq,Category.comp_id]⟩
  · intro _
    obtain ⟨a,b,w⟩ := h.weak
    exact ⟨by rw [← Category.assoc,h.zero,zero_comp],a,retraction i ≫ b,by simpa⟩

lemma AbsKernel.absExact_iff {i : W ⟶ Y} {g : Y ⟶ Z} (h : AbsKernel i g)
    (p : X ⟶ W) :
    AbsExact (p ≫ i) g ↔ IsSplitEpi p := by
  constructor
  · intro k
    obtain ⟨j,hj⟩ := k.lift i h.zero
    have := h.mono
    exact .mk' ⟨j,by rw [← cancel_mono i,Category.assoc,hj,Category.id_comp]⟩
  · intro _
    obtain ⟨a,b,w⟩ := h.weak
    exact ⟨by rw [Category.assoc,h.zero,comp_zero],a ≫ section_ p,b,by simpa⟩

end

namespace AbsoluteExactAt

variable [IsIdempotentComplete C]

/-- To show absolute exactness in a given degree of a bounded below complex, it's
enough to check split injectivity up to there, after trimming boundaries. -/
lemma of_below (hb : ∃ a, ∀ i < a, IsZero (K.X i))
    (h : ∀ j ≤ n, ∀ {W} (p : K.X j ⟶ W) (i : W ⟶ K.X (j+1)),
      AbsCokernel (K.d (j-1) j) p → p ≫ i = K.d j (j+1) → IsSplitMono i) :
    AbsoluteExactAt K n := by
  obtain ⟨a,ha⟩ := hb
  let m := min n (a-1)
  suffices ∀ k ≥ m, k ≤ n → AbsoluteExactAt K k from this n (min_le_left ..) le_rfl
  intro k hk
  induction k, hk using Int.leInduction with
  | base => exact fun _ => of_isZero (ha m (by dsimp [m]; omega))
  | succ j _ ih =>
    intro hj
    let f := K.d (j+1-1) (j+1)
    have hf : HasGInv f := by
      unfold f
      rw [add_sub_cancel_right]
      exact (ih (by omega)).hasGInv_right
    have := hf.hasCokernel
    have hp := hf.cokernel
    obtain ⟨i,hi⟩ := hp.desc (K.d (j+1) (j+1+1)) (K.d_comp_d ..)
    unfold AbsoluteExactAt
    rw [← hi]
    exact (hp.absExact_iff i).mpr (h _ hj _ i hp hi)

lemma of_above (hb : ∃ a, ∀ i > a, IsZero (K.X i))
    (h : ∀ j ≥ n, ∀ {W} (p : K.X (j-1) ⟶ W) (i : W ⟶ K.X j),
      AbsKernel i (K.d j (j+1)) → p ≫ i = K.d (j-1) j → IsSplitEpi p) :
    AbsoluteExactAt K n := by
  obtain ⟨a,ha⟩ := hb
  let m := max n (a+1)
  suffices ∀ k ≤ m, n ≤ k → AbsoluteExactAt K k from this n (le_max_left ..) le_rfl
  intro k hk
  induction k, hk using Int.leInductionDown with
  | base => exact fun _ => of_isZero (ha m (by dsimp [m]; omega))
  | pred j _ ih =>
    intro hj
    let g := K.d (j-1) (j-1+1)
    have hg : HasGInv g := by
      unfold g
      rw [sub_add_cancel]
      exact (ih (by omega)).hasGInv_left
    have := hg.hasKernel
    have hi := hg.kernel
    obtain ⟨p,hp⟩ := hi.lift (K.d (j-1-1) (j-1)) (K.d_comp_d ..)
    unfold AbsoluteExactAt
    rw [← hp]
    exact (hi.absExact_iff p).mpr (h _ hj p _ hi hp)

variable [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma of_map_below
    (hF : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsSplitMono (F.map f) → IsSplitMono f)
    (hb : ∃ a, ∀ i < a, IsZero (K.X i))
    (h : ∀ j ≤ n, AbsoluteExactAt ((F.mapHomologicalComplex _).obj K) j) :
    AbsoluteExactAt K n := by
  refine of_below hb (fun j hj _ p i hp hi =>
    hF i (((hp.map F).absExact_iff _).mp ?_))
  rw [← F.map_comp,hi]
  exact h j hj

lemma of_map_above
    (hF : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsSplitEpi (F.map f) → IsSplitEpi f)
    (hb : ∃ a, ∀ i > a, IsZero (K.X i))
    (h : ∀ j ≥ n, AbsoluteExactAt ((F.mapHomologicalComplex _).obj K) j) :
    AbsoluteExactAt K n := by
  refine of_above hb (fun j hj _ p i hi hp =>
    hF p (((hi.map F).absExact_iff _).mp ?_))
  rw [← F.map_comp,hp]
  exact h j hj

end AbsoluteExactAt

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
