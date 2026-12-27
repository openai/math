module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Act.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology

/-!
# Cycles and boundaries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open SharedCat.FM
variable {C : Type*} [Category* C] [Abelian C]

section

/-! An elementary description of cohomology -/

variable (K : CochainComplex C ℤ) (j : ℤ)

theorem iso_homology
    (h : imageSubobject (K.d (j-1) j) ≤ kernelSubobject (K.d j (j+1))) :
    let B := imageSubobject (K.d (j-1) j)
    let Z := kernelSubobject (K.d j (j+1))
    ∃ e : B.grade Z ≅ K.homology j, ∀ z,
      IsClass K j (ap Z.arrow z) (ap (B.gradeπ Z ≫ e.hom) z) := by
  intro B Z
  let i := K.liftCycles Z.arrow (j+1) (by simp) (kernelSubobject_arrow_comp _)
  let p := i ≫ K.homologyπ j
  have hp (z) : IsClass K j (ap Z.arrow z) (ap p z) := by
    have a := isClass_iCycles K j (ap i z)
    rw [←ap_comp, K.liftCycles_i, ←ap_comp] at a
    exact a
  have ses : IsSES (Subobject.ofLE _ _ h) p := by
    refine ⟨?_, inferInstance, ?_⟩
    · rw [pair_iff, Subobject.image_ofLE, FM.ext_iff]; intro z
      rw [mem_kernelSubobject, mem_pull, mem_imageSubobject,
        (hp z).zero_iff, isBoundary_iff K (j-1) j (by simp)]
    · rw [FM.epi_iff_surjective]; intro y
      obtain ⟨x,hx⟩ := exists_repr K j y
      have hz : x ∈ Z :=
        (mem_kernelSubobject ..).2 ((isCycle_iff _ _ _ (by simp) _).1 hx.isCycle)
      obtain ⟨z,rfl⟩ := mem_iff.1 hz
      exact ⟨z,(hp z).unique hx⟩
  let t := (Subobject.gradeSC_shortExact h).ses.isCokernel
  let e : B.grade Z ≅ K.homology j := t.coconePointUniqueUpToIso ses.isCokernel
  refine ⟨e, ?_⟩
  rw [show B.gradeπ Z ≫ e.hom = p from
    t.comp_coconePointUniqueUpToIso_hom ses.isCokernel .one]
  exact hp

end

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {X Y : C}

/-- The two tests, boundary and cycle. -/
inductive BZ where
  | bd | cyc

namespace Series

variable (S : Series σ) (b : Block I)

/-- Term-index type. -/
abbrev index (j : ℤ) : Type := (S.K b).X j

/-- Number of entries. -/
def n (j : ℤ) : ℕ := Fintype.card (S.index b j)

theorem n_below {j : ℤ} (h : j < S.lo b) : S.n b j = 0 := by
  have : IsEmpty (S.index b j) := S.below b j h
  exact Fintype.card_eq_zero

/-- Term. -/
abbrev term (X : C) (j : ℤ) := arr X (S.index b j)

/-- Row structure on each term. -/
abbrev row (X : C) (j : ℤ) := std X (S.index b j)

variable (A : Act σ X)

abbrev step (j : ℤ) : Act σ (S.term b X j) := A.pow _

def d (j k : ℤ) : S.term b X j ⟶ S.term b X k :=
  A.eval ((S.K b).d j k)

def bd (j : ℤ) : Subobject (S.term b X j) := imageSubobject (S.d b A (j-1) j)
def cyc (j : ℤ) : Subobject (S.term b X j) := kernelSubobject (S.d b A j (j+1))

def probe (j : ℤ) : BZ → Subobject (S.term b X j)
  | .bd => S.bd b A j
  | .cyc => S.cyc b A j

/-- The associated subquotient (cycles/boundaries when evaluated on a valid block). -/
abbrev piece (j : ℤ) := (S.bd b A j).grade (S.cyc b A j)

/-- Residual action on cohomology. -/
abbrev co (j : ℤ) : Act σ (S.piece b A j) := (S.step b A j).grade (S.bd b A j) (S.cyc b A j)


abbrev onBd (j : ℤ) := (S.step b A j).sub (S.bd b A j)
abbrev onCyc (j : ℤ) := (S.step b A j).sub (S.cyc b A j)


theorem bd_next (j) : S.bd b A (j+1) = imageSubobject (S.d b A j (j+1)) :=
  congrArg (fun i => imageSubobject (S.d b A i (j+1))) (add_sub_cancel_right j 1)

variable {A b} {s : Set I}

theorem d_d (h : A.Valid b.s) (i j k) : S.d b A i j ≫ S.d b A j k = 0 := by
  rw [d,d, ←h.eval_comp, (S.K b).d_comp_d, h.eval_zero]

theorem bd_le (h : A.Valid b.s) (j) : S.bd b A j ≤ S.cyc b A j := by
  rw [bd, cyc, FM.le_iff]
  simp only [mem_imageSubobject, mem_kernelSubobject]
  rintro _ ⟨x,rfl⟩
  rw [←ap_comp, S.d_d h, ap_zero]

theorem piece_iso (h : A.Valid b.s) (j) :
    Nonempty (S.piece b A j ≅ (S.H b j).obj h.obj) :=
  (iso_homology ((S.eval b).obj h.obj) j (S.bd_le h j)).nonempty

theorem valid_step (h : A.Valid s) (b j) : (S.step b A j).Valid s := h.pow _

section

variable (h : A.Valid (b.s ∪ s)) (hd : Disjoint b.s s)
include h hd

theorem eqv_d (j k) : (S.step b A j).Eqv (S.step b A k) s (S.d b A j k) :=
  h.eval b.countable hd _

theorem inv_bd (j) : (S.step b A j).Inv s (S.bd b A j) :=
  (S.eqv_d h hd _ _).image

theorem inv_cyc (j) : (S.step b A j).Inv s (S.cyc b A j) :=
  (S.eqv_d h hd _ _).kernel

theorem inv_probe (j z) : (S.step b A j).Inv s (S.probe b A j z) := by
  cases z
  · exact S.inv_bd h hd j
  · exact S.inv_cyc h hd j

theorem valid_co (j) : (S.co b A j).Valid s :=
  (S.valid_step (h.mono Set.subset_union_right) _ _).grade (S.inv_bd h hd j) (S.inv_cyc h hd j)

end

section
variable (h : A.Valid b.s)
include h

theorem eqv_d₀ (j k) : (S.step b A j).Eqv (S.step b A k) ∅ (S.d b A j k) :=
  h.eval_empty b.countable _

theorem inv_bd₀ (j) : (S.step b A j).Inv ∅ (S.bd b A j) :=
  (S.eqv_d₀ h _ _).image

theorem inv_cyc₀ (j) : (S.step b A j).Inv ∅ (S.cyc b A j) :=
  (S.eqv_d₀ h _ _).kernel

theorem inv_probe₀ (j z) : (S.step b A j).Inv ∅ (S.probe b A j z) :=
  S.inv_probe (by simpa using h) (by simp) j z

theorem valid_co₀ (j) : (S.co b A j).Valid ∅ :=
  S.valid_co (by simpa using h) (by simp) j

theorem short_co (j) :
    Act.Short (S.onBd b A j) (S.onCyc b A j) (S.co b A j) :=
  (S.inv_bd₀ h j).short_grade (S.inv_cyc₀ h j) (S.bd_le h j)

theorem short_next (j) :
    Act.Short (S.onCyc b A j) (S.step b A j) (S.onBd b A (j+1)) := by
  rw [onBd, bd_next]
  let f := S.d b A j (j+1)
  have e := S.eqv_d₀ h j (j+1)
  refine .of (g := factorThruImageSubobject f) (S.inv_cyc₀ h j).arrow ?_
    ⟨?_, inferInstance, inferInstance⟩
  · apply e.image.arrow.cancel_right; simpa [f]
  · rw [pair_iff, Subobject.image_arrow,
      ← kernelSubobject_comp_mono _ (imageSubobject f).arrow]
    simp [cyc,f]

end

variable {B : Act σ Y} {T : Subobject X}

theorem push_cyc (h : A.Inv b.s T) (j) :
    (S.cyc b (A.sub T) j).push (amap _ T.arrow) =
      (S.row b X j).cut T ⊓ S.cyc b A j :=
  h.push_kernel_arrow _

theorem push_bd_quot (h : A.Inv b.s T) (j) :
    (S.bd b A j).push (amap _ T.proj) = S.bd b (A.quot T) j :=
  h.proj.push_image_of_epi _

theorem probe_array {ι : Type} [Fintype ι] {r : Rows ι X Y}
    (h : r.Aligns A B b.s) (j z) :
    S.probe b A j z = (r.cols (S.index b j)).cut (S.probe b B j z) := by
  cases z
  · exact (h.eval ((S.K b).d (j-1) j)).image
  · exact (h.eval ((S.K b).d j (j+1))).kernel

/-! ## Independence of the block -/

private theorem transfer_fresh [S.Bond C] (h : A.Valid b.s) (j) :
    ∀ᶠ c in fresh I, Nonempty (S.piece b A j ≅ S.piece c A j) := by
  filter_upwards [h.more, fresh_avoid b.countable] with c hc hd
  obtain ⟨i⟩ := S.piece_iso h j
  obtain ⟨k⟩ := S.piece_iso (b := c) (hc.mono Set.subset_union_right) j
  exact ⟨i ≪≫ (Bond.relate b c hd j).some.app hc.obj ≪≫ k.symm⟩

open Classical in
/-- Representative of cohomology (for tail actions). -/
def coh (A : Act σ X) (j : ℤ) : C :=
  if h : ∃ b : Block I, A.Valid b.s then S.piece h.choose A j else X

variable [Uncountable I] [S.Bond C]

theorem coh_piece (h : A.Valid b.s) (j) : Nonempty (S.coh A j ≅ S.piece b A j) := by
  have ex : ∃ b : Block I, A.Valid b.s := ⟨_,h⟩
  obtain ⟨_,⟨i⟩,⟨k⟩⟩ := ((S.transfer_fresh ex.choose_spec j).and (S.transfer_fresh h j)).exists
  rw [coh, _root_.dite_eq_left ex]
  exact ⟨i ≪≫ k.symm⟩

/-- Evaluate cohomology at a specific block. -/
def cohIso (h : A.Valid b.s) (j) : S.coh A j ≅ (S.H b j).obj h.obj :=
  (S.coh_piece h j).some ≪≫ (S.piece_iso h j).some

def cohFull (W : RObj R C) (b j) : S.coh (Act.full σ W) j ≅ S.hw W b j :=
  S.cohIso (Act.valid_full _ _ b.s) j

end Series

namespace Series

variable (S : Series σ)

instance (b) : (S.eval (C := C) b).Additive where
  map_add := by
    intro V W f g
    ext j
    change amap _ (f.hom + g.hom) = amap _ f.hom + amap _ g.hom
    exact Functor.map_add ..

instance (b j) : (S.H (C := C) b j).Additive := by unfold H; infer_instance

variable [Uncountable I] [S.Bond C] {A : Act σ X} {B : Act σ Y}

theorem coh_iso (a : A.Valid ∅) {i : X ≅ Y} (h : A.Eqv B ∅ i.hom) (j) :
    Nonempty (S.coh A j ≅ S.coh B j) := by
  obtain ⟨b, a',h'⟩ := (a.often.and h.often).exists
  let t := h'.valid_tgt a'
  let e : a'.obj ≅ t.obj := RObj.isoMk i (fun x => h'.here x.property)
  exact ⟨S.cohIso a' j ≪≫ (S.H b j).mapIso e ≪≫ (S.cohIso t j).symm⟩

theorem coh_rows (a : A.Valid ∅) (t : B.Valid ∅) {ι : Type} [Fintype ι]
    {r : Rows ι X Y} (h : r.Aligns A B ∅) (j) :
    Nonempty (S.coh A j ≅ arr (S.coh B j) ι) := by
  obtain ⟨b, a',t',h'⟩ := (a.often.and (t.often.and h.often)).exists
  let r' := (h'.lift a' t').fmap (S.H b j)
  exact ⟨S.cohIso a' j ≪≫ r'.iso (std ..) ≪≫
    (Tray.of ι).mapIso (S.cohIso t' j).symm⟩

private theorem iso_biprod {D : Type*} [Category* D] [Preadditive D] (F : D ⥤ C)
    [F.Additive] {U V W : D} (i : U ⟶ W) (j : V ⟶ W) (p : W ⟶ U) (q : W ⟶ V)
    (ip : i ≫ p = 𝟙 _) (iq : i ≫ q = 0) (jp : j ≫ p = 0) (jq : j ≫ q = 𝟙 _)
    (tot : p ≫ i + q ≫ j = 𝟙 _) : Nonempty (F.obj W ≅ F.obj U ⊞ F.obj V) := by
  refine ⟨⟨biprod.lift (F.map p) (F.map q), biprod.desc (F.map i) (F.map j), ?_, ?_⟩⟩
  · rw [biprod.lift_desc, ←F.map_comp, ←F.map_comp, ←F.map_add, tot, F.map_id]
  · ext <;> simp [←F.map_comp, ip, iq, jp, jq]

theorem coh_plus (a : A.Valid ∅) (t : B.Valid ∅) (j) :
    Nonempty (S.coh (A.plus B) j ≅ S.coh A j ⊞ S.coh B j) := by
  obtain ⟨b, a',t'⟩ := (a.often.and t.often).exists
  have w := a'.plus t'
  refine ⟨S.cohIso w j ≪≫ ?_ ≪≫
    biprod.mapIso (S.cohIso a' j).symm (S.cohIso t' j).symm⟩
  apply Classical.choice
  apply iso_biprod (S.H b j) ((A.inl ..).hom a' w) ((A.inr ..).hom t' w)
    ((A.fst ..).hom w a') ((A.snd ..).hom w t') <;> apply RObj.hom_ext
  · exact biprod.inl_fst
  · exact biprod.inl_snd
  · exact biprod.inr_fst
  · exact biprod.inr_snd
  · exact biprod.total

end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
