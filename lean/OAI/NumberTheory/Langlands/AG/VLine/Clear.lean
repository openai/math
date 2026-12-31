module
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

public import OAI.NumberTheory.Langlands.AG.Bears
public import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.Dense

/-! # Cleared coefficients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

namespace VLine

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {t : Parameter G} {A : CommAlgCat.{0} k} {x : X A}

def Clears (L : VLine t) (e : L.line.val.Frame x) (n : ℕ) (a : A) : Prop :=
  ∀ ⦃B⦄ (φ : A ⟶ B) ⦃y⦄ (h : X.map φ x = y) (hy : IsUnit (t.val y)),
    (e.map φ h).coeff (L.frame y hy).vec * t.val y ^ n = φ.hom a

lemma exists_clears (L : VLine t) (e : L.line.val.Frame x) : ∃ n a, L.Clears e n a := by
  let b := t.val x
  let f := toAway b
  let u := X.map f x
  have et : f.hom b = t.val u := t.map ..
  have hu : IsUnit (t.val u) := et ▸ isUnit_toAway b
  let d := e.map f rfl
  let c := d.coeff (L.frame u hu).vec
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj b (show Localization.Away b from c)
  change c * f.hom b ^ n = f.hom a at ha
  rw [et] at ha
  refine ⟨n, a, ?_⟩
  intro B φ y h hy
  obtain ⟨ψ, rfl⟩ := exists_liftAway b φ (by dsimp [b]; rwa [t.map, h])
  have he : X.map ψ u = y := (X.map_comp ..).symm.trans h
  have ed : d.map ψ he = e.map (_ ≫ ψ) h := e.map_map f ψ rfl he
  have eu : ψ.hom (t.val u) = t.val y := (t.map ..).trans (congrArg _ he)
  change _ = ψ.hom (f.hom a)
  rw [← ed, ← ha, map_mul, map_pow, eu, ← L.map ψ he hu hy, d.coeff_map]

variable {L : VLine t} {e : L.line.val.Frame x} {n : ℕ} {a : A}

lemma Clears.bears (hc : L.Clears e n a) (V : ValEnv k) (φ : A ⟶ V.R)
    {y} (h : X.map φ x = y) {r : ℝ} (ht : V.Bears (t.val y) r) :
    V.Bears (φ.hom a) (L.height V y ht.1 + n * r) := by
  let z := X.map V.ι y
  have he : X.map (φ ≫ V.ι) x = z := by rw [X.map_comp, h]
  have hz : IsUnit (t.val z) := t.unit V rfl ht.1
  let d := (e.map φ h).map V.ι rfl
  have eq : V.ι (φ.hom a) = d.coeff (L.frame z hz).vec * t.val z ^ n := by
    have ed : d = e.map (φ ≫ V.ι) he := e.map_map φ V.ι h rfl
    rw [ed]
    exact (hc _ he hz).symm
  have hd : d.coeff (L.frame z hz).vec ≠ 0 :=
    (IsUnit.of_mul_eq_one _ (d.coeff_mul_coeff (L.frame z hz))).ne_zero
  refine ⟨V.ι_eq_zero.not.mp (eq.symm ▸ mul_ne_zero hd (hz.pow n).ne_zero), ?_⟩
  rw [eq, V.val_mul hd (hz.pow n).ne_zero, L.height_eq V _ (e.map φ h) (y := z) rfl]
  refine congrArg (_ + ·) ?_
  rw [ValEnv.Calibrate.pow V hz.ne_zero, nsmul_eq_mul]
  exact congrArg _ ((congrArg _ (t.map V.ι y).symm).trans ht.2)

lemma Clears.ne (hc : L.Clears e n a) (h : ¬ IsNilpotent (t.val x)) : a ≠ 0 := by
  let b := t.val x
  let f := toAway b
  let y := X.map f x
  have hy : IsUnit (t.val y) := show IsUnit (t.val (X.map f x)) from by
    rw [← t.map]; exact isUnit_toAway _
  have hu : IsUnit (f.hom a) := by
    rw [← hc f rfl hy]
    exact (IsUnit.of_mul_eq_one _ ((e.map f rfl).coeff_mul_coeff (L.frame y hy))).mul (hy.pow _)
  have : Nontrivial (Localization.Away b) := by
    by_contra! he
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers b)
      (show algebraMap A (Localization.Away b) 1 = algebraMap A _ 0 from Subsingleton.elim ..)
    exact h ⟨n, by simpa using hn⟩
  have : Nontrivial (AwayAlg b) := this
  rintro rfl
  exact hu.ne_zero (map_zero _)

lemma Clears.cancel (hc : L.Clears e n a) (ha : t.val x ^ n ∣ a) :
    ∃ b, L.Clears e 0 b := by
  obtain ⟨b, rfl⟩ := ha
  refine ⟨b, fun B φ y h hy => ?_⟩
  apply (hy.pow n).mul_right_cancel
  have : φ.hom (t.val x) = t.val y := (t.map ..).trans (congrArg _ h)
  rw [pow_zero, mul_one, hc _ h hy, map_mul, map_pow, this, mul_comm]

private def Fit (L : VLine t) (x : X A) (m : L.line.sheaf.val.obj x) : Prop :=
  ∀ ⦃B⦄ (φ : A ⟶ B) ⦃y⦄ (h : X.map φ x = y) (hy : IsUnit (t.val y)),
    L.line.sheaf.val.map φ h m = (L.frame y hy).vec

private lemma Clears.fit (hc : L.Clears e 0 a) :
    L.Fit x (e.coeffL.symm a) := by
  intro B φ y h hy
  apply (e.map φ h).coeff_injective
  rw [e.coeff_map, show e.coeff (e.coeffL.symm a) = a from e.coeffL.apply_symm_apply _]
  exact (by simpa using hc φ h hy :
    _ = φ.hom a).symm

private def Here (L : VLine t) (x : X A) (m : L.line.sheaf.val.obj x) : Prop :=
  (∃ hx, m = (L.frame x hx).vec) ∨
  ∃ (B : CommAlgCat.{0} k) (y : X B), Etale (ofPoint y) ∧ ∃ m', L.Fit y m' ∧
    ∃ (φ : B ⟶ A) (h : X.map φ y = x), L.line.sheaf.val.map φ h m' = m

private lemma unique (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (x : X A) {m n} (hm : Here L x m) (hn' : Here L x n) : m = n := by
  rcases hm with ⟨h, rfl⟩ | ⟨B, y, hy, m, hm, φ, p, rfl⟩ <;>
    rcases hn' with ⟨h, rfl⟩ | ⟨C, z, hz, n, hn', ψ, q, rfl⟩
  · rfl
  · exact (hn' _ _ h).symm
  · exact hm _ _ h
  · subst x
    let f := pb.fst (ofPoint y) (ofPoint z) ≫ ofPoint y
    have hf : Etale f := (hz.pb_fst _).comp hy
    let M := L.line.val.pull f
    let s : M.sheaf.Sec := {
      eval w := L.line.sheaf.val.map w.val.1 rfl m
      naturality := by
        rintro _ _ u _ ρ rfl
        exact L.line.sheaf.val.map_map _ _ _ _ m }
    let s' : M.sheaf.Sec := {
      eval w := L.line.sheaf.val.map w.val.2 w.property.symm n
      naturality := by
        rintro _ _ u _ ρ rfl
        exact L.line.sheaf.val.map_map _ _ _ _ n }
    have ht : Dense (t.sec.pull f).zeroSetᶜ := by
      rw [t.sec.zeroSet_pull, ← Set.preimage_compl]
      exact hd.preimage (hf.smooth.flat.isOpenMap hf.smooth.locallyFinitePresentation)
    have eq : s = s' := Sec.ext_open M.isLine.isBundle (hn.etale hf).reduced _ ht
      (fun _ w h => (hm w.val.1 rfl h).trans (hn' w.val.2 w.property.symm h).symm)
    exact congrArg (·.eval ⟨(φ, ψ), q.symm⟩) eq

lemma effective_of_local (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (h : ∀ p : X.Pt, ∃ (A : CommAlgCat.{0} k) (x : X A), Etale (ofPoint x) ∧
      p ∈ Set.range (point x) ∧ ∃ e : L.line.val.Frame x, ∃ a, L.Clears e 0 a) :
    L.div.Effective := by
  refine Exists.elim (QC.exists_sec (Here L) ?_ (unique hn hd) ?_)
    (fun s he => VDiv.effective_div.mpr ⟨s, fun _ x hx => he x (Or.inl ⟨hx, rfl⟩)⟩)
  · rintro A B x _ φ rfl _ (⟨h, rfl⟩|⟨C, y, hy, m, hm, ψ, q, rfl⟩)
    · exact Or.inl ⟨(t.map φ x) ▸ h.map φ.hom, L.map ..⟩
    · exact Or.inr ⟨C, y, hy, m, hm, ψ ≫ φ, by rw [X.map_comp, q], (L.line.sheaf.val.map_map ..).symm⟩
  · choose D y hy cov e b hb using h
    have joint : FpqcJoint (fun i => ofPoint (y i)) :=
      .of_flat_lfp (fun i => (hy i).smooth.flat)
        (fun i => (hy i).smooth.locallyFinitePresentation)
        (fun i => ⟨i, (range_ptMap_ofPoint _).ge (cov i)⟩)
    intro A x
    exact (joint x).mono (by
      rintro B _ ⟨i, φ, q⟩
      exact ⟨_, Or.inr ⟨_, _, hy i, _, (hb i).fit, φ, q, rfl⟩⟩)

end VLine
end OAI.NumberTheory.Langlands.AG
