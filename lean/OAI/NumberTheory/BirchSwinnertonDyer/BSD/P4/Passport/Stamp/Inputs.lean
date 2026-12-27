module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level

/-! # Stamping a single edge: inputs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Columns Interp Common P2 Filter
open scoped Topology

/-- A pair of wings over common source data. Wing `false` is the left wing
(the start of the edge), `true` the right wing (the end). -/
structure Span where
  s : Stand
  wing : Bool → Fork s

variable {ι : Shape}

namespace Span

variable (S : Span)

abbrev Row (m : ℕ+) (w i : Bool) :=
  ((S.wing w).blades.table (.first i)).Index m

abbrev ok {m : ℕ+} {w i : Bool} (k : S.Row m w i) :=
  (S.wing w).blades.ok i k.base

abbrev table (t : Trial) (w i : Bool) :=
  ((S.wing w).blades.table (.first i)).table S.s.S t.N t.w

/-- Locality criterion: each eligible left row has an eligible right
collision buddy of the same stamp in **each** table. -/
def Double {A : Type*} (t : Trial) (γ : ArchSector)
    (f : ∀ w i, S.Row t.N w i → A) : Prop :=
  ∀ i j k, S.ok k → ∃ l, S.ok l ∧
    f false i k = f true j l ∧
    (S.table t false i).Collides (sector.symm γ).1.abs k
      ((S.table t true j).pt l) ((S.table t true j).dep l) t.h

lemma Double.map {S : Span} {t : Trial} {γ : ArchSector} {A B : Type*}
    {f : ∀ w i, S.Row t.N w i → A} (h : S.Double t γ f)
    (g : A → B) : S.Double t γ (fun w i k => g (f w i k)) := by
  intro i j k hk
  obtain ⟨l, hl, e, h⟩ := h i j k hk
  exact ⟨l, hl, congrArg g e, h⟩

end Span

variable {S : Span} {t : Trial} {F : Height ι}

abbrev Strip (S : Span) (F : Height ι) (m : ℕ+) :=
  ∀ w i, S.Row m w i → F.Frame

/-- Reference labelings. Only tested at eligible rows (fill in the
others arbitrarily). -/
structure Manual (S : Span) (F : Height ι) (t : Trial) where
  ref (m : ℕ+) (h : (m : ℕ) ∣ t.N) : Strip S F m

abbrev Manual.lower (M : Manual S F t) (m : ℕ+) (h : (m : ℕ) ∣ t.N) :
    Strip S F t.N :=
  fun w i k => M.ref m h w i (DivTable.Index.down h k)

/-- Successively refined labeling of all rows, including ineligible ones.
The target labels are the eventual values. -/
structure Seal (S : Span) (F : Height ι) (t : Trial) where
  run : ℕ → Strip S F t.N
  top : Strip S F t.N
  done : ∀ᶠ q in atTop, run q = top

namespace Seal

variable (s : Seal S F t)

abbrev Local (γ : ArchSector) := S.Double t γ s.top

def stride (q : ℕ) : Strip S F t.N :=
  fun w i k => s.run (q+1) w i k * (s.run q w i k)⁻¹

def Small (C : ℝ) (q : ℕ) {m : ℕ+} (L : Strip S F m) : Prop :=
  ∀ w i k a b, |((L w i k).mat a b : ℝ)| ≤ Real.exp (C*((q:ℝ)+1))

/-- Uniform bounds and localization for the successive increments. -/
structure Clear (C : ℝ) (γ : ArchSector) : Prop where
  fwd (q) : Small C q (s.run q)
  rev (q) : Small C q (fun w i k => (s.run q w i k)⁻¹)
  step (q) : Small C q (s.stride q)
  coupled (q) (p : F.Frame → Prop) (i j) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (S.table t false i).Coupled (S.table t true j) (sector.symm γ).1.abs
      {k | p (s.stride q false i k)} {l | p (s.stride q true j l)}
      d c (C*(1+(d+c)/t.w)/4^q)

/-- Compatibility of sector and reference labels. -/
def Inks (M : Manual S F t) (m : ℕ+) (h : (m : ℕ) ∣ t.N)
    (H H' : Matrix ι ι (ZMod m)) : Prop :=
  ∀ i j k l, S.ok k → S.ok l →
    H * ((s.top false i k)⁻¹ * s.top true j l).mat.castInt (ZMod m) =
      ((M.lower m h false i k)⁻¹ * M.lower m h true j l).mat.castInt (ZMod m) * H'

variable {C C' : ℝ}

lemma Small.mono {q : ℕ} {m : ℕ+} {L : Strip S F m} (h : Small C q L)
    (le : C ≤ C') : Small C' q L := by
  intro w i k a b
  apply (h ..).trans (Real.exp_le_exp.mpr _)
  gcongr

lemma Clear.mono {s : Seal S F t} {γ : ArchSector} (h : s.Clear C γ)
    (le : C ≤ C') : s.Clear C' γ where
  fwd q := (h.fwd q).mono le
  rev q := (h.rev q).mono le
  step q := (h.step q).mono le
  coupled q p i j d c hd hc := by
    -- Relax the coupling error.
    obtain ⟨K, nK, cK, e, abs, D, hD, f, hf, hDf, r, r', hr, hs⟩ :=
      h.coupled q p i j d c hd hc
    refine ⟨K, nK, cK, e, abs, D, hD, f, hf, hDf, r, r', hr.trans ?_, hs⟩
    have := t.real_pos
    gcongr

lemma inks_of_root (s : Seal S F t) (M : Manual S F t) (m : ℕ+) (h : (m : ℕ) ∣ t.N)
    (root : Matrix ι ι (ZMod m)) (G : Bool → Matrix ι ι (ZMod m))
    (hg : ∀ w i k, S.ok k →
      root * (s.top w i k).mat.castInt (ZMod m) =
        (M.lower m h w i k).mat.castInt (ZMod m) * G w) :
    s.Inks M m h (G false) (G true) := by
  intro i j k l hk hl
  have hG : G false =
      (M.lower m h false i k)⁻¹.mat.castInt (ZMod m) *
        (root * (s.top false i k).mat.castInt (ZMod m)) := by
    rw [hg _ _ _ hk, ← mul_assoc, ← Matrix.castInt_mul, Height.Frame.mat_inv_mul,
      Matrix.castInt_one, one_mul]
  rw [hG, mul_assoc, mul_assoc, ← Matrix.castInt_mul, ← Height.Frame.mat_mul,
    mul_inv_cancel_left, hg _ _ _ hl, ← mul_assoc, ← Matrix.castInt_mul,
    ← Height.Frame.mat_mul]

end Seal

/-- Uniform prices. -/
structure Charged (s : Stand) (C : ℝ) (B : Pole) : Prop where
  one : 1 ≤ C
  nonneg : 0 ≤ B
  arch (t : Trial) (y : PlaceOver arch) :
    s.fee t.N t.w y.lab ≤ t.α C y.lab
  global (t : Trial) (m : ℕ+) : s.fee m t.w ≤ t.β C B m

lemma Charged.mono {s : Stand} {C C' : ℝ} {B B' : Pole}
    (h : Charged s C B) (le : C ≤ C') (le' : B ≤ B') :
    Charged s C' B' where
  one := h.one.trans le
  nonneg := h.nonneg.trans le'
  arch t y := (h.arch t y).trans (t.α_mono le _)
  global t m := (h.global t m).trans (t.β_mono le le' _)

lemma exists_charged (s : Stand) :
    ∃ C ≥ 1, ∃ B ≥ 0, Charged s C B := by
  let r := constant s.M
  let d := 2 * (s.D : ℝ)
  have hr : 0 < r := constant_pos _
  let B := r • s.b
  have hB : 0 ≤ B := smul_nonneg hr.le s.nonneg
  obtain ⟨b, -, hb⟩ := B.exists_bound
  let C := max 1 (max b (r * d))
  have hC : 1 ≤ C := le_max_left ..
  have global (t : Trial) (m : ℕ+) : s.fee m t.w ≤ t.β C B m := by
    apply le_trans _ (t.β_mono ((le_max_right ..).trans (le_max_right ..) : r*d ≤ C) le_rfl _)
    change (r * (t.w : ℝ)) • (s.b + d • levy m) ≤ _
    rw [mul_comm, mul_smul, smul_add r, smul_smul]
    exact le_rfl
  refine ⟨C, hC, B, hB, hC, hB, ?_, global⟩
  intro t y
  apply (global t t.N _).trans
  rw [Trial.β_apply, Trial.α_apply, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((hb _).trans ((le_max_left ..).trans (le_max_right ..))))
    t.real_pos.le

lemma exists_charged_finite {I : Type*} [Finite I] (s : I → Stand) :
    ∃ C ≥ 1, ∃ B ≥ 0, ∀ i, Charged (s i) C B := by
  choose c hc b hb h using fun i => exists_charged (s i)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨1 ⊔ C, le_sup_left, 0 ⊔ B, le_sup_left, fun i => ?_⟩
  exact (h i).mono (le_sup_of_le_right (hC (Set.mem_range_self i)))
    (le_sup_of_le_right (hB (Set.mem_range_self i)))

/-! ## Sector stability

As in the Proxy construction, work with a fixed finite level of definition for
each table point's Taylor data. This time we transfer tests even if made
over arbitrary extension fields; precompose to rotate witnesses.
-/

namespace Seal
open Masks

private def Agree (S : Span) (t : Trial) (γ δ : ArchSector) : Prop :=
  ∀ w i (k : S.Row t.N w i) a b r c,
    let x := (S.s.S.pencil t.N).taylor ((S.table t w i).pt k) a b r c
    γ.emb x = δ.emb x

variable {γ δ : ArchSector}

private lemma Agree.symm (h : Agree S t γ δ) : Agree S t δ γ :=
  fun w i k a b r c => (h w i k a b r c).symm

private lemma agree_near (S : Span) (t : Trial) (γ : ArchSector) :
    ∀ᶠ δ in 𝓝 γ, Agree S t γ δ := by
  have := (S.s.S.isGeom t.N).radical.isArith
  refine eventually_all.mpr fun w => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  obtain ⟨E,hE⟩ := Pencil.IsArith.goodPoint ((S.table t w i).pt k)
  filter_upwards [(ArchSector.lc_restr E).eventually_eq γ] with δ h a b r c
  exact DFunLike.congr_fun h.symm ⟨_, hE.term c.val r.val⟩

section
variable {K : Type} [NormedField K]

private def rotate (e : Qbar →+* K) (γ δ : ArchSector) : Qbar →+* K :=
  e.comp ((γ.gal.symm.toAlgHom.comp δ.gal.toAlgHom).toRingHom)

private lemma spin (x : Qbar) : γ.emb (γ.gal.symm (δ.gal x)) = δ.emb x := by
  change qbarComplex (γ.gal _) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private lemma rotate_norm {e : Qbar →+* K}
    (h : ∀ x, ‖e x‖ = (sector.symm γ).1.abs x) (δ : ArchSector) (x) :
    ‖rotate e γ δ x‖ = (sector.symm δ).1.abs x := by
  change ‖e (γ.gal.symm (δ.gal x))‖ = _
  rw [h]
  change (ArchSector.toPlace γ).1.abs _ = (ArchSector.toPlace δ).1.abs _
  rw [ArchSector.toPlace_abs, ArchSector.toPlace_abs, spin]

private lemma Agree.jet (h : Agree S t γ δ) (e : Qbar →+* K)
    (n w i k) :
    JetZero _ (S.s.S.width t.N t.w) (rotate e γ δ) n ((S.table t w i).pt k) =
    JetZero _ (S.s.S.width t.N t.w) e n ((S.table t w i).pt k) := by
  have E (a b) :
      ((S.s.S.pencil t.N).taylor ((S.table t w i).pt k) a b).map (rotate e γ δ) =
      ((S.s.S.pencil t.N).taylor ((S.table t w i).pt k) a b).map e := by
    ext r c
    exact congrArg e (γ.emb.injective ((spin _).trans (h ..).symm))
  funext _ _
  unfold JetZero
  rw [E]

end

private lemma Agree.clear (h : Agree S t γ δ) {s : Seal S F t} {C : ℝ}
    (hs : s.Clear C γ) : s.Clear C δ := by
  refine ⟨hs.fwd, hs.rev, hs.step, fun q p i j d c hd hc => ?_⟩
  obtain ⟨K,nK,cK,e,he,z⟩ := hs.coupled q p i j d c hd hc
  refine ⟨K,nK,cK,rotate e γ δ, rotate_norm he δ, ?_⟩
  unfold Table.CoupledOver Table.Suppressed Table.SmallJet
  simp only [h.jet]
  exact z

private lemma Agree.locality (h : Agree S t γ δ) {s : Seal S F t}
    (hs : s.Local γ) : s.Local δ := by
  intro i j k hk
  obtain ⟨l,hl,eq,K,nK,cK,e,he,z⟩ := hs i j k hk
  refine ⟨l,hl,eq,K,nK,cK,rotate e γ δ,rotate_norm he δ, ?_⟩
  unfold Table.CollisionOver Table.SmallJet
  simp only [h.jet]
  exact z

lemma clear_lc (S : Span) (F : Height ι) (t : Trial) (C : ℝ) :
    IsLocallyConstant (fun γ (s : Seal S F t) => s.Clear C γ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
  filter_upwards [agree_near S t γ] with δ h
  exact funext fun s => propext ⟨h.symm.clear, h.clear⟩

lemma local_lc (S : Span) (F : Height ι) (t : Trial) :
    IsLocallyConstant (fun γ (s : Seal S F t) => s.Local γ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
  filter_upwards [agree_near S t γ] with δ h
  exact funext fun s => propext ⟨h.symm.locality, h.locality⟩

end Seal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp
