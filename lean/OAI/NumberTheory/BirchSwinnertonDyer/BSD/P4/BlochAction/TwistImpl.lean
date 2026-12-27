module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.RealizationTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction

open _root_.CategoryTheory CategoryTheory Limits Relative BSD.P3.Paired BSD.Common
open scoped TensorProduct

/-!
## Retract linear algebra in a linear category

Given a block of Tate copies and a matrix projector factored
through smaller coordinate space, construct the retract maps.
-/

section block

variable {D : Type*} [Category* D] [Preadditive D]

structure Block (m : Type) [Fintype m] [DecidableEq m] (T H : D) where
  ι : m → (H ⟶ T)
  π : m → (T ⟶ H)
  ιπ (j k) : ι j ≫ π k = if j = k then 𝟙 _ else 0
  total : ∑ j, π j ≫ ι j = 𝟙 _

variable {m : Type} [Fintype m] [DecidableEq m] {T H : D}

namespace Block

variable (w : Block m T H)

lemma exists_comp_desc [HasBiproduct (fun _ : m => H)]
    {G : D} (u : T ⟶ G) (σ : m → (H ⟶ G)) (h : ∀ j, w.ι j ≫ u = σ j) :
    ∃ e : T ≅ (⨁ fun _ : m => H), e.hom ≫ biproduct.desc σ = u := by
  let b : Bicone (fun _ : m => H) :=
    ⟨T,w.π,w.ι,fun j k => by rw [w.ιπ]; split <;> simp [*]⟩
  refine ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal b w.total), ?_⟩
  rw [← Iso.eq_inv_comp]
  apply biproduct.hom_ext'; intro j
  rw [biproduct.ι_desc, biproduct.uniqueUpToIso_inv, biproduct.ι_desc_assoc]
  exact (h j).symm

lemma ext {X : D} {f g : T ⟶ X} (h : ∀ j, w.ι j ≫ f = w.ι j ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← w.total]
  simp_rw [Preadditive.sum_comp, Category.assoc, h]

variable [Linear ℂ D]
variable {n : Type}
variable (L : Matrix m n ℂ) (R : Matrix n m ℂ)

def inc (j : n) : H ⟶ T :=
  ∑ k, L k j • w.ι k

def proj (j : n) : T ⟶ H :=
  ∑ k, R j k • w.π k

lemma ι_proj (j : m) (k : n) :
    w.ι j ≫ w.proj R k = R k j • 𝟙 _ := by
  simp [proj, Preadditive.comp_sum, Linear.comp_smul, w.ιπ]

lemma inc_proj [DecidableEq n] (h : R * L = 1) (j k : n) :
    w.inc L j ≫ w.proj R k = if j = k then 𝟙 _ else 0 := by
  simp_rw [inc, Preadditive.sum_comp, Linear.smul_comp, w.ι_proj,
    ← mul_smul, mul_comm (L _ _), ← Finset.sum_smul, ← Matrix.mul_apply]
  simp [h, Matrix.one_apply, eq_comm]

variable [Fintype n]

def t : T ⟶ T :=
  ∑ j, w.proj R j ≫ w.inc L j

lemma sq [DecidableEq n] (h : R * L = 1) :
    w.t L R ≫ w.t L R = w.t L R := by
  have e (j) : w.inc L j ≫ w.t L R = w.inc L j := by
    simp_rw [t, Preadditive.comp_sum, ← Category.assoc, w.inc_proj L R h]
    simp [ite_comp]
  conv_lhs => lhs; unfold t
  simp_rw [Preadditive.sum_comp, Category.assoc, e]
  rfl

lemma ι_t (j : m) :
    w.ι j ≫ w.t L R = ∑ k, (L * R) k j • w.ι k := by
  simp_rw [t, Preadditive.comp_sum, ← Category.assoc, w.ι_proj,
    Linear.smul_comp, Category.id_comp, inc, Finset.smul_sum,
    Matrix.mul_apply, Finset.sum_smul, mul_comm (L _ _), mul_smul]
  exact Finset.sum_comm

lemma comm {G : D} (u : T ⟶ G) (g : G ⟶ G)
    (h : ∀ j, (w.ι j ≫ u) ≫ g = ∑ k, (L * R) k j • (w.ι k ≫ u)) :
    w.t L R ≫ u = u ≫ g := by
  refine w.ext fun j => ?_
  rw [← Category.assoc, w.ι_t, ← Category.assoc, h]
  simp_rw [Preadditive.sum_comp, Linear.smul_comp]

end Block
end block

variable {S : Set Nat.Primes}

abbrev M := GS.Gm ℚ
abbrev T (A : AV ℚ) := GS.splitTorus ℚ (Fin A.rank)

public theorem gm_entry (S) : Entry S (GS.Gm ℚ).primary :=
  fun p _ => (Coeff.GoodAt.tate p).of_iso GS.Gm.cofIso

public lemma tor_entry (S) (n : ℕ) : Entry S (GS.splitTorus ℚ (Fin n)).primary :=
  fun p _ => (Coeff.GoodAt.trivial (.fin n) p).twist.of_iso (GS.splitTorus.cofIso _)

public lemma designated (A : AV ℚ) [A.BlochSetup] :
    Coeff.Designated A.inclG.cof A.projG.cof where
  split := ⟨A.smoothExact_G.cofSplitting⟩
  tag := .inl ⟨BSD.Common.GS.cof_low _, BSD.Common.GS.cof_low _, BSD.Common.GS.cof_low _⟩
  weights := Or.inr ((Coeff.DRWeights.trivial (.fin A.rank)).twist.of_iso
    (GS.splitTorus.cofIso _))

section transport

variable {D : Type*} [Category* D] [Preadditive D]
  (F : Entries S ⥤ D) [F.Additive]

section

variable {Y Z W : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV] [W.IsSplitSemiAV]

def send (hy : Entry S Y.primary) (hz : Entry S Z.primary) :
    (Y ⟶ Z) →+ (F.obj (present Y hy) ⟶ F.obj (present Z hz)) :=
  F.mapAddHom.comp (entryMap hy hz)

lemma send_eq (hy : Entry S Y.primary) (hz : Entry S Z.primary) (f : Y ⟶ Z) :
    send F hy hz f = F.map (entryMap hy hz f) := rfl

lemma send_id (hy : Entry S Y.primary) :
    send F hy hy (𝟙 _) = 𝟙 _ := by
  rw [send_eq, entryMap_id, F.map_id]

lemma send_comp (hy : Entry S Y.primary) (hz : Entry S Z.primary) (hw : Entry S W.primary)
    (f : Y ⟶ Z) (g : Z ⟶ W) :
    send F hy hz f ≫ send F hz hw g = send F hy hw (f ≫ g) := by
  rw [send_eq, send_eq, send_eq, ← F.map_comp, ← entryMap_comp]

lemma proj_tmul [Linear ℂ D] (hy : Entry S Y.primary) (z : ℂ) (f : End Y) :
    entryProj F hy (z ⊗ₜ f) = z • send F hy hy (forgetEnd f) :=
  entryProj_tmul ..

end

variable (A : AV ℚ) [A.BlochSetup]

def block (hm : Entry S M.primary) (ht : Entry S (T A).primary) :
    Block (Fin A.rank) (F.obj (present _ ht)) (F.obj (present _ hm)) where
  ι j := send F hm ht (GS.piι (fun _ => M) j)
  π j := send F ht hm (GS.piπ (fun _ => M) j)
  ιπ j k := by
    rw [send_comp]
    split
    · subst k
      rw [GS.piι_π_same, send_id]
    · rw [GS.piι_π_ne _ ‹_›, map_zero]
  total := by
    simp_rw [send_comp]
    rw [← map_sum, GS.pi_total, send_id]

lemma block_ι (hm : Entry S M.primary) (ht : Entry S (T A).primary) (hg : Entry S A.G.primary)
    (j : Fin A.rank) :
    (block F A hm ht).ι j ≫ send F ht hg A.inclG = send F hm hg (A.torG j) :=
  send_comp ..

public theorem tor_split [HasFiniteBiproducts D]
    (hg : Entry S A.G.primary) (hm : Entry S (GS.Gm ℚ).primary)
    (ht : Entry S (GS.splitTorus ℚ (Fin A.rank)).primary) :
    ∃ e : F.obj (present _ ht) ≅ (⨁ fun _ : Fin A.rank => F.obj (present _ hm)),
      e.hom ≫ (biproduct.desc fun j =>
        F.map (entryMap hm hg (A.torG j))) = F.map (entryMap ht hg A.inclG) :=
  (block F A hm ht).exists_comp_desc _ _ (block_ι F A hm ht hg)

variable [Linear ℂ D]

lemma clean {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) (z : ℂ) :
    (z / A.Gcore.d) • A.Gcore.d • v = z • v := by
  have hd : (A.Gcore.d : ℂ) ≠ 0 := by exact_mod_cast A.Gcore.d_pos.ne'
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul, div_mul_cancel₀ _ hd]

lemma tor_column (hg : Entry S A.G.primary) (hm : Entry S M.primary)
    (b : ℂ ⊗[ℤ] End A.toGS) (j) :
    send F hm hg (A.torG j) ≫ entryProj F hg (A.Gact b) =
      ∑ k, A.Gcore.matrix b k j • send F hm hg (A.torG k) := by
  induction b with
  | add _ _ hx hy =>
    rw [map_add, map_add, Preadditive.comp_add, hx, hy, map_add]
    simp_rw [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  | tmul z f =>
    rw [AV.Gact, A.Gcore.act_tmul, proj_tmul, Linear.comp_smul,
      send_comp, A.Gcore.tor, map_nsmul, clean, map_sum, A.Gcore.matrix_tmul]
    simp [Finset.smul_sum, mul_smul, Int.cast_smul_eq_zsmul]

lemma through (hg : Entry S A.G.primary) (ha : Entry S A.toGS.primary)
    (b : ℂ ⊗[ℤ] End A.toGS) :
    entryProj F hg (A.Gact b) ≫ send F hg ha A.projG =
      send F hg ha A.projG ≫ entryProj F ha b := by
  induction b with
  | add _ _ hx hy =>
    rw [map_add, map_add, Preadditive.add_comp, hx, hy, map_add, Preadditive.comp_add]
  | tmul z f =>
    rw [AV.Gact, A.Gcore.act_tmul, proj_tmul, proj_tmul, Linear.smul_comp,
      Linear.comp_smul, send_comp, send_comp, A.Gcore.proj, map_nsmul, clean]

end transport

lemma factor (A : AV ℚ) [A.BlochSetup] {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b) :
    ∃ (L : Matrix (Fin A.rank) (Fin (A.projRank b)) ℂ)
      (R : Matrix (Fin (A.projRank b)) (Fin A.rank) ℂ),
      L * R = A.Gcore.matrix b ∧ R * L = 1 :=
  coordinate_factor A.Gcore.coords (hb.map (A.ptAction ℂ (algebraMap ℚ ℚ)))

open SharedCat OpenPort
open scoped ENNReal
universe v

variable {C D : Type*} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [Category* D] [Abelian D]

lemma decompose {E : Type*} [Category* E] [Preadditive E]
    {T G A M : E} {t : T ⟶ T} {g : G ⟶ G} {a : A ⟶ A}
    (ht₂ : t ≫ t = t) (hg₂ : g ≫ g = g) (ha₂ : a ≫ a = a)
    {u : T ⟶ G} {v : G ⟶ A} (hu : t ≫ u = u ≫ g) (hv : g ≫ v = v ≫ a)
    {n : ℕ} (σ : Fin n → (M ⟶ T)) (π : Fin n → (T ⟶ M))
    (hσ : ∀ j k, σ j ≫ π k = if j = k then 𝟙 _ else 0)
    (hπ : ∑ j, π j ≫ σ j = t)
    {K : ℤ → E ⥤ D} [∀ i, (K i).Additive]
    {L : Len D ℝ≥0∞} {x y z : ℝ} (w : CarriesLES K u v)
    (hg : HasEuler L (fun i => (K i).map g) x)
    (ha : HasEuler L (fun i => (K i).map a) y)
    (hm : HasEuler L (fun i => 𝟙 ((K i).obj M)) z) :
    x = y + (n : ℝ) * z := by
  have ht : HasEuler L (fun i => (K i).map t) ((n : ℝ) * z) := by
    refine hm.multiple n (fun i j => (K i).map (σ j)) (fun i j => (K i).map (π j))
      (fun i j k => ?_) (fun i => ?_)
    · rw [← Functor.map_comp, hσ]
      split <;> simp
    · rw [← hπ, Functor.map_sum]
      simp
  rw [add_comm]
  obtain ⟨s,hs⟩ := w
  refine ht.les hg ha (fun i => ?_) (fun i => ?_) (fun i => ?_) s (hs t g a hu hv)
  · rw [← Functor.map_comp, ht₂]
  · rw [← Functor.map_comp, hg₂]
  · rw [← Functor.map_comp, ha₂]

lemma move {F : Entries S ⥤ Pair C ℤ} [F.Additive] {H : C ⥤ D} [H.Additive]
    {E : Type} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    (r : Yard F H E) {Y : GS ℚ} [Y.IsSplitSemiAV] (hy : Entry S Y.primary)
    (b : ℂ ⊗[ℤ] End Y) {L : Len D ℝ≥0∞} {x}
    (h : Tracks H L (entryProj F hy b) x) :
    HasEuler L (fun i => (r.get i).map (entryProj r.send hy b)) x := by
  refine HasEuler.iso h (fun i => r.iso i _) fun i => ?_
  clear h
  induction b with
  | add _ _ h k =>
    rw [map_add, map_add, Functor.map_add, Functor.map_add, Preadditive.add_comp, h, k,
      Preadditive.comp_add]
  | tmul => rw [entryProj_tmul, entryProj_tmul]; exact r.natural ..

public theorem twist
    (A : AV ℚ) [A.BlochSetup] (F : Entries S ⥤ Pair C ℤ) [F.Additive]
    (hg : Entry S A.G.primary)
    (ha : Entry S A.toGS.primary)
    (hm : Entry S (GS.Gm ℚ).primary)
    {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b)
    {H : C ⥤ D} [H.Additive] (w : OpenPort.Halyard F H)
    {L : SharedCat.Len D ℝ≥0∞} {x y z : ℝ}
    (hx : Tracks H L (entryProj F hg (A.Gact b)) x)
    (hy : Tracks H L (entryProj F ha b) y)
    (hz : Tracks H L (𝟙 (F.obj (present _ hm))) z) :
    x = y + (A.projRank b : ℝ) * z := by
  let ht := tor_entry S A.rank
  obtain ⟨L',R,l,k⟩ := factor A hb
  obtain ⟨E,_,_,_,⟨r⟩⟩ := w
  let b₀ := block r.send A hm ht
  refine decompose (b₀.sq L' R k)
    (entryProj_sq r.send hg (hb.map A.Gact)) (entryProj_sq r.send ha hb)
    ?_ (through r.send A hg ha b)
    (b₀.inc L') (b₀.proj R) (b₀.inc_proj L' R k) rfl
    (r.carry (entryMap ht hg A.inclG) (entryMap hg ha A.projG) (designated A))
    (move r hg _ hx) (move r ha _ hy) ?_
  · change _ ≫ send r.send ht hg A.inclG = send r.send ht hg A.inclG ≫ _
    refine b₀.comm L' R _ _ fun j => ?_
    unfold b₀
    simp_rw [block_ι, l]
    exact tor_column r.send A hg hm b j
  · refine HasEuler.iso hz (fun i => r.iso i _) (fun i => ?_)
    erw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction
