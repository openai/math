module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Effective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-! # Integral white matrices of global coefficient maps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common.Hodge Disk P3 _root_.MeasureTheory MeasureTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom)
open scoped _root_.Matrix Kronecker

variable {I J : Type} {p : Nat.Primes}

/-- Coefficient matrix in the meromorphic atlas is T. Used for unary words. -/
def Dew (p : Nat.Primes) (x y : Wrd I) (F : Matrix y.ι x.ι ℤ)
    (T : Matrix y.ι x.ι (Brume p)) : Prop :=
  ∀ q : Phase p, (T.map (eval q)).map (Mer.of p) =
    (y.atlas q Prod.snd).inv * F.castInt _ * (x.atlas q Prod.snd).val

def wash (p : Nat.Primes) (x y : Wrd I) (F : Matrix y.ι x.ι ℤ) :
    Matrix y.ι x.ι (Brume p) :=
  Classical.epsilon (Dew p x y F)

namespace Dew

variable {x y z : Wrd I} {F : Matrix y.ι x.ι ℤ} {T : Matrix y.ι x.ι (Brume p)}

lemma unique (h : Dew p x y F T) {T'} (h' : Dew p x y F T') : T = T' := by
  ext j k q
  exact Mer.of_injective p (congrArg (fun X => X j k) ((h q).trans (h' q).symm))

lemma reaxis (h : Dew p x y F T) (f : I → J) :
    Dew p (x.reaxis f) (y.reaxis f) F T := by
  intro q
  unfold WW.reaxis; rw [WW.atlas_map, WW.atlas_map]
  exact h q

lemma transpose (h : Dew p x y F T) :
    Dew p y.dual x.dual Fᵀ Tᵀ := by
  intro q
  rw [Matrix.castInt_transpose, WW.atlas_dual, WW.atlas_dual,
    MIso.inv_dual, MIso.val_dual, Matrix.mul_assoc,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← h]
  rfl

lemma mul {G : Matrix z.ι y.ι ℤ} {U : Matrix z.ι y.ι (Brume p)}
    (h : Dew p y z G U) (h' : Dew p x y F T) :
    Dew p x z (G*F) (U*T) := by
  intro q
  rw [Matrix.castInt_mul, Matrix.map_mul, Matrix.map_mul, h, h']
  simp only [Matrix.mul_assoc, MIso.val_inv_mul]

lemma uniform (p : Nat.Primes) (h : WW.Uniform x y F) :
    Dew p x y F (F.castInt _) := by
  intro q
  have : F.castInt (Mer p) * (x.atlas q Prod.snd).val =
      (y.atlas q Prod.snd).val * F.castInt _ :=
    h.act _
  rw [Matrix.mul_assoc, this, MIso.inv_val_mul]
  ext
  simp

private lemma eval_loc (n) (q : Phase p) :
    ((y.atlas q Prod.snd).inv * F.castInt (Mer p) * (x.atlas q Prod.snd).val).map
        (Mer.toWLoc p n) =
      ((y.phaseEt p n Prod.snd).inv * F.castInt (SimpleFunc (Phase p) (WLoc p n)) * (x.phaseEt p n Prod.snd).val).map
        (evalRingHom q) := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    ← MIso.inv_map, ← MIso.val_map, WW.atlas_toWLoc, WW.atlas_toWLoc,
    MIso.inv_map, MIso.val_map]
  have : (F.castInt _).map (Mer.toWLoc p n) =
      (F.castInt _).map (evalRingHom q) := by ext; simp
  rw [this]

lemma red_loc (h : Dew p x y F T) (n) :
    (T.map (red p n)).map (phasePeriod p n).incl =
      (y.phaseEt p n Prod.snd).inv * F.castInt (SimpleFunc (Phase p) (WLoc p n)) * (x.phaseEt p n Prod.snd).val := by
  ext j k q
  change WLoc.ι (red p n (T j k) q) = _
  rw [red_apply, WLoc.ι_map, ← Mer.toWLoc_of]
  have e := eval_loc (x := x) (y := y) (F := F) n q
  rw [← h] at e
  exact congrArg (fun X => X j k) e

lemma wash_of_descends (h : ∀ q : Phase p,
    ((y.atlas q Prod.snd).inv * F.castInt (Mer p) * (x.atlas q Prod.snd).val).Descends
      (Mer.of p)) :
    Dew p x y F (wash p x y F) := by
  choose f hf using h
  have hw (j k) : Wispy (fun q => f q j k) := by
    intro n
    let m := ((y.phaseEt p n Prod.snd).inv * F.castInt (SimpleFunc (Phase p) (WLoc p n)) * (x.phaseEt p n Prod.snd).val) j k
    refine ⟨m.map (Function.invFun WLoc.ι), fun q => ?_⟩
    have eq : m q = WLoc.ι (WInt.map p n (f q j k)) := by
      rw [WLoc.ι_map, ← Mer.toWLoc_of]
      have e := eval_loc (x := x) (y := y) (F := F) n q
      rw [← hf] at e
      exact congrArg (fun X => X j k) e.symm
    exact (congrArg (Function.invFun WLoc.ι) eq).trans
      (Function.leftInverse_invFun WLoc.ι_injective _)
  apply Classical.epsilon_spec
  refine ⟨.of fun j k => mk _ (hw j k), fun q => ?_⟩
  rw [← hf]
  ext j k
  simp

lemma wash_of_keeps (h : Keeps p x y F 0)
    (i : I) (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) :
    Dew p x y F (wash p x y F) := by
  refine wash_of_descends fun q => ?_
  simpa only [WW.maple_unary _ _ _ hx, WW.maple_unary _ _ _ hy] using
    Keeps.zero_fee_iff.mp h i q

end Dew

variable (p) (A B : Primary)

def beta (c : ℝ) (k : A.obj.ι) : Matrix A.obj.ι Unit (Brume p) :=
  wash p 1 (.ins (.plus A) () c) (Coord.col ℤ k)

def asc (c d : ℝ) : Matrix A.obj.ι A.obj.ι (Brume p) :=
  wash p (.ins (.plus A) () c) (.ins (.plus A) () d) 1

def geo (c : ℝ) (f : Coeff.GeoMap A.obj B.obj) : Matrix B.obj.ι A.obj.ι (Brume p) :=
  wash p (.ins (.plus A) () c) (.ins (.plus B) () c) f.matrix

lemma dew_beta (c : ℝ) (k : A.obj.ι) (i : I) :
    Dew p 1 (.ins (.plus A) i c) (Coord.col ℤ k) (beta p A c k) := by
  suffices h : Dew p 1 (.ins (.plus A) () c) (Coord.col ℤ k) (beta p A c k) from
    h.reaxis (fun _ => i)
  apply Dew.wash_of_keeps _ () (by simp) (by simp)
  exact Keeps.weights p (1 : WW Unit) (.atom (.plus A) ()) () c
    (Coeff.DRWeights.trivial _) A.height_spec _

lemma dew_asc {c d : ℝ} (h : c ≤ d) (i : I) :
    Dew p (.ins (.plus A) i c) (.ins (.plus A) i d) 1 (asc p A c d) :=
  (Dew.wash_of_keeps (Keeps.cutoff p (a := .plus A) (c := c) (d := d) () h)
    () (by simp) (by simp)).reaxis (fun _ => i)

lemma dew_geo (c : ℝ) (f : Coeff.GeoMap A.obj B.obj) (i : I) :
    Dew p (.ins (.plus A) i c) (.ins (.plus B) i c) f.matrix (geo p A B c f) :=
  (Dew.wash_of_keeps (Keeps.geo p (.atom (.plus A) ()) (.atom (.plus B) ()) () c f)
    () (WW.focused_axes_here ..) (WW.focused_axes_here ..)).reaxis (fun _ => i)

lemma asc_beta {c d : ℝ} (h : c ≤ d) (k : A.obj.ι) :
    asc p A c d * beta p A c k = beta p A d k :=
  ((dew_asc p A h ()).mul (dew_beta p A c k ())).unique (by
    rw [Matrix.one_mul]
    exact dew_beta p A d k ())

lemma asc_mul {c d e : ℝ} (h : c ≤ d) (h' : d ≤ e) :
    asc p A d e * asc p A c d = asc p A c e :=
  ((dew_asc p A h' ()).mul (dew_asc p A h ())).unique (by
    rw [Matrix.one_mul]
    exact dew_asc p A (h.trans h') ())


variable {p} (q : Phase p)

lemma eval_beta (c : ℝ) (k : A.obj.ι) :
    ((beta p A c k).map (eval q)).map (Mer.of p) =
      ((A.obj.localRep p).frame (freq p c q)).inv *
        (A.obj.act p q.rep.g⁻¹).map (algebraMap _ (Mer p)) *
        Coord.col (Mer p) k := by
  rw [dew_beta p A c k (), Coord.castInt_col,
    WW.atlas_one, MIso.val_one, Matrix.mul_one]
  rfl

lemma eval_asc {c d : ℝ} (h : c ≤ d) :
    ((asc p A c d).map (eval q)).map (Mer.of p) =
      ((A.obj.localRep p).frame (freq p d q)).inv *
        ((A.obj.localRep p).frame (freq p c q)).val := by
  rw [dew_asc p A h (), Matrix.castInt_one, Matrix.mul_one]
  exact WW.atlas_step (.atom (.plus A) ()) (fun _ => c) (fun _ => d) q

lemma eval_geo (c : ℝ) (f : Coeff.GeoMap A.obj B.obj) :
    ((geo p A B c f).map (eval q)).map (Mer.of p) =
      ((B.obj.localRep p).frame (freq p c q)).inv *
        (f.conj q.rep.g⁻¹).castInt (Mer p) *
        ((A.obj.localRep p).frame (freq p c q)).val := by
  have eq : (f.conj q.rep.g⁻¹).castInt (Mer p) =
      ((f.conj q.rep.g⁻¹).castInt ℤ_[p]).map (algebraMap _ (Mer p)) := by ext; simp
  rw [dew_geo p A B c f (), eq, f.castInt_conj, inv_inv]
  exact WW.atlas_transition (.atom (.plus A) ()) (.atom (.plus B) ())
    (fun _ => c) (fun _ => c) f.matrix q

private lemma tate_step_aux {i j : ℤ} (h : i ≤ j) :
    let X := Primary.tate.obj.localRep p
    ∃ u : (AInf p)ˣ,
      Mer.of p (AInf.xiProd p i j * u.val) = ((X.frame j).inv * (X.frame i).val) () () := by
  intro X
  have hw : X.DRWeights 1 1 := Coeff.DRWeights.tate.localRep p
  have hf := hw.isDR.isFrame
  obtain ⟨M,hM⟩ := (hf i).forward (hf j) h hw
  obtain ⟨N,hN⟩ := (hf i).backward (hf j) h hw
  rw [zpow_neg, zpow_one] at hM
  rw [zpow_one] at hN
  have eq : M * N = 1 := by
    apply Matrix.map_injective (Mer.of_injective p)
    dsimp only
    rw [Matrix.map_mul, hM, hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Units.inv_mul, one_smul, Matrix.mul_assoc, MIso.val_inv_mul,
        MIso.inv_val, Matrix.map_one] <;> simp
  have eq' : M () () * N () () = 1 := by
    let : Unique Primary.tate.obj.ι := inferInstanceAs (Unique Unit)
    simpa [Matrix.mul_apply] using! congrArg (fun z => z () ()) eq
  refine ⟨⟨_,_,eq',(mul_comm ..).trans eq'⟩, ?_⟩
  rw [map_mul, ← Mer.val_xiProdUnit]
  change _ * (M.map (Mer.of p) () ()) = _
  rw [hM, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]

lemma assoc_asc_tate (p : Nat.Primes) {c d : ℝ} (h : c ≤ d) :
    Associated (ofMist p ((Leg.band c d).xi p)) (asc p .tate c d () ()) := by
  let X := Primary.tate.obj.localRep p
  obtain ⟨f,hf⟩ := (freq p c).pointwise_choice₂ (B := ℤ) (C := (AInf p)ˣ)
    (fun i j u => Mer.of p (AInf.xiProd p i j * u.val) = ((X.frame j).inv * (X.frame i).val) () ())
    (freq p d) (fun q => tate_step_aux (freq_mono q h))
  let u : (Mist p)ˣ :=
    ⟨f.map (·.val), f.map (fun x => (x⁻¹).val), by ext; simp, by ext; simp⟩
  refine ⟨Units.map (ofMist p).toMonoidHom u, ?_⟩
  change _ * ofMist p u.val = _
  ext q
  rw [map_mul, eval_ofMist, eval_ofMist, Leg.xi_band q h]
  apply Mer.of_injective p
  exact (hf q).trans (congrArg (fun M => M () ()) (eval_asc .tate q h)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume
