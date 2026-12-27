module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Bin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaSense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Outlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaPage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.TestBeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadDenom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Clear

/-!
# Sending long columns

Given integer labels coded mod p^n by long sector labels, build columns
from a scalar bead:

* integral samples at every arch prefix; evaluating gives back the
  mixture action up to fast decay in prefix length (given pace bounds),
* low-cutoff pages at p, whose expansions agree with the samples
  mod p^n; whose restrictions are the bead columns of the integer
  labelled motions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log Hol P2 P5.Lie

def Prints {R : Realization} {X Y Z : Raw R.A} {p : Nat.Primes}
    (n : ℕ) (y : X.finite p ⟶ Y.finite p) (e : Y ⟶ Z) (t : X ⟶ Z) : Prop :=
  R.TestF p n (y ≫ e.finite p) ((R.trialF p n).map t)

variable {C : Context} (B : Bead C)

inductive Posts (V : Primary) (p : Nat.Primes) (τ n : ℕ) (b : Pole) :
    (V.obj.ι → B.Blend) → ((B.S τ).finite p ⟶ (B.L V τ).finite p) → Prop where
  | single (m : B.steadyRing) (admits : m.val.Admits b)
      (v : V.obj.ι → ℤ) (φ : V.obj.ι → Sec ℤ)
      (code : ∀ l, V.Codes p n v l (φ l)) :
      Posts V p τ n b (fun l => daub (φ l) m)
        ((B.enact m.val τ).toFinite p ≫ ∑ l, v l • B.beta V p l τ)
  | sum {α : Type} [Fintype α] {G : α → _} {Z : α → _}
      (post : ∀ i, Posts V p τ n b (G i) (Z i)) :
      Posts V p τ n b (fun l => ∑ i, G i l) (∑ i, Z i)

variable {B} {V : Primary} {p : Nat.Primes} {τ n : ℕ} {b : Pole}
  {G : V.obj.ι → B.Blend} {Z : (B.S τ).finite p ⟶ (B.L V τ).finite p}

namespace Rail

variable (r : B.Rail τ) {P Q : Width} {d : ℕ}

def start (P : Width) (j : ℕ) :=
  B.splitS P τ ≫ B.expandS P (r.height 0) j

def send (P : Width) (d : ℕ) (f : B.Blend) (j) : B.S τ ⟶ B.paneObj (r.height d) j :=
  r.start P j ≫ r.slip 0 d j f

lemma send_over (P d f j) :
    (r.send P d f j).over (C.R.palette.live B.support) := by
  refine Proj.Hom.over.comp (((B.bookS.shows_split _ _).over B.x).comp ?_) ?_ <;>
    refine Proj.Hom.overMono (C.R.live_of_mem (C.model.mem_pool B.x)) ?_
  · exact ((pane (r.height 0) j).read B.wire (totalPole P)).raw_over
  · exact ((pane (r.height 0) j).transport (pane (r.height d) j)
      (airmail (B.flow f))).raw_over

section Deliver

variable (hP : B.roofS ≤ P) (hQ : B.roofS ≤ Q) (hV : B.roof V ≤ Q)
  (ep : P infinity = r.height 0) (eq : Q infinity = r.height d) (fees : b ≤ fee P Q)

include ep eq in
lemma send_daub (m : B.steadyRing) (pay : B.Pays m.val P Q) (φ : Sec ℤ) :
    B.Skims (r.height d - r.height 0) (B.flow (daub φ m)) ∧
    ∀ j, r.send P d (daub φ m) j =
      (B.splitS P τ ≫ B.ride m.val P Q) ≫
        B.expandS Q (r.height d) j ≫ B.paneSector (r.height d) j φ := by
  have hm := B.pays_skims ep eq pay
  have e : B.flow (daub φ m) = B.tint φ * current m.val := by
    ext γ
    rw [flow_apply, daub_apply]
    rw [show ((φ γ • m).val) = φ γ • m.val by rfl,zsmul_eq_mul]
    rfl
  constructor
  · rw [e]
    simpa only [zero_add] using (B.skims_tint φ).mul hm
  · intro j
    rw [send,start,Category.assoc,slip,e,
      B.skim_mul (B.skims_tint_self (r.height d) φ) hm,
      ← Category.assoc (B.expandS ..), B.expand_skim ep eq pay, B.skim_tint]
    simp only [Category.assoc]

open Proj.Hom

include hP hQ hV ep eq fees

lemma delivers (post : B.Posts V p τ n b G Z) :
    (∀ l, B.Skims (r.height d - r.height 0) (B.flow (G l))) ∧
    ∃ y : (B.S τ).finite p ⟶ (B.sec V Q).finite p,
      y ≫ (B.restrict V Q τ).toFinite p = Z ∧
      ∀ j l, Prints n y (B.expand V l Q (r.height d) j) (r.send P d (G l) j) := by
  unfold Prints
  induction post with
  | single m adm v φ code =>
    let f := B.splitS P τ ≫ B.ride m.val P Q
    have pay := adm.mono fees
    have s l := r.send_daub ep eq m pay (φ l)
    refine ⟨fun l => (s l).1, f.finite p ≫ B.inkVec V hQ hV p v, ?_, ?_⟩
    · have rel i := B.ink_file V hQ hV p τ i (B.beta V p i τ)
        (fun k => (Day.mk (B := B) p k).test_beta V i τ)
      have e : B.enact m.val τ = f.rational ≫ B.restrictS Q τ := by
        unfold f rational
        rw [B.act_formula hP hQ r.small pay, Functor.map_comp,
          Category.assoc]
      rw [e, Category.assoc, toFinite_comp, rational_toFinite, Category.assoc]
      congr 1
      rw [inkVec, Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, rel]
    · intro j l
      rw [Category.assoc, (s l).2, Functor.map_comp]
      exact (Realization.TestF.finite C.R p n f).comp
        (B.ink_print V hQ hV p eq j n (code l))
  | sum _ ih =>
    choose y rel test using fun i => (ih i).2
    refine ⟨fun l => ?_, ∑ i, y i, ?_, ?_⟩
    · rw [map_sum]; exact .sum _ (fun i _ => (ih i).1 l)
    · rw [Preadditive.sum_comp]; simp only [rel]
    · intro j l
      rw [Preadditive.sum_comp, send, slip, map_sum,
        B.skim_sum _ (fun i _ => (ih i).1 l), Preadditive.comp_sum, Functor.map_sum]
      exact .sum fun i => test i j l

end Deliver

section Bounds

variable {I : Type*} {u : I → ℝ} {f : I → B.Blend}
variable (hP : B.roofS ≤ P) (ep : P infinity = r.height 0)
  (hf : (r.spine p).Pace u d f)

include ep

lemma start_tame (p : Nat.Primes) :
    (C.R.lie p).Tame pc (fun j => am (r.start P j)) :=
  (((B.nice_expandS ep runs_pc).am p).tmul
    ((fit_am p (B.splitS P τ)).tame pc)).congr fun _ => (am_comp ..).symm

lemma start_family (p : Nat.Primes) (u : I → ℝ) :
    (C.R.lie p).Tame (paced u) (fun x => am (r.start P x.2)) :=
  ((r.start_tame ep p).reindex Prod.snd).mono (by unfold paced; growth_bound)

lemma send_crop {g} (hs : B.Skims (r.height d - r.height 0) (B.flow g))
    {j k : ℕ} (le : j ≤ k) :
    r.send P d g k ≫ B.paneCrop (r.height d) k j = r.send P d g j := by
  rw [send, Category.assoc, slip, B.skim_crop hs le,
    ← Category.assoc, start, Category.assoc (B.splitS P τ), B.expandS_crop ep le]
  rfl


omit ep in
lemma send_add {g t}
    (hs : B.Skims (r.height d - r.height 0) (B.flow g))
    (ht : B.Skims (r.height d - r.height 0) (B.flow t))
    (P : Width) (j) :
    r.send P d (g+t) j = r.send P d g j + r.send P d t j := by
  unfold send slip
  rw [map_add, B.skim_add hs ht, Preadditive.comp_add]

include hf

lemma send_tame :
    (C.R.lie p).Tame (paced u) (fun x => am (r.send P d (f x.1) x.2)) :=
  ((hf.tame 0 d (by omega)).tmul (r.start_family ep p u)).congr
    fun _ => by rw [send,am_comp]; rfl

include hP in
lemma send_loss :
    (C.R.lie p).Decay (paced u) Prod.snd (fun x =>
      (r.spine p).mix (f x.1) -
        ((r.step d).v.E x.2).matrix * am (r.send P d (f x.1) x.2)) := by
  have show0 := (r.step 0).shows_pre p hP ep (B.splitS P τ)
  have e : rm (𝟙 (B.S τ).rational) = (r.spine p).mix 1 := by
    rw [r.mix_one, rm, Proj.Hom.toReal, CategoryTheory.Functor.map_id]; rfl
  rw [B.split_restrict hP r.small, e] at show0
  refine (hf.bounds (k := 0) (l := d) (x := fun _ j => am (r.start P j)) (by omega)
    (r.start_family ep p u) (fun _ => show0)).1.congr fun x => ?_
  rw [← map_mul, mul_one, send, am_comp]; rfl

end Bounds

end BSD.P4.Bead.Rail

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P5.Lie Proj.Hom Realization

variable {R : Realization} {p : Nat.Primes}

section

variable {n : ℕ} {X Y Z W : Raw R.A}
  {y : X.finite p ⟶ Y.finite p} {e e' : Y ⟶ Z} {t t' : X ⟶ Z}

lemma Prints.delta (h : Prints n y e t) :
    ((↑(p.val ^ n) : ℚ)⁻¹ • (t.finite p - y ≫ e.finite p)).over (R.fi p) := by
  apply (TestF.scaled_iff (n := n) _).mp
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀
    (by exact_mod_cast pow_ne_zero _ p.prop.ne_zero)]
  simpa only [sub_self] using (TestF.finite R p n t).sub h

lemma am_sub (f g : X ⟶ Y) : am (f-g) = am f - am g := by
  unfold am rm
  rw [rational_sub, toReal_sub]
  rfl

lemma am_sum {I : Type} [Fintype I] (f : I → (X ⟶ Y)) :
    am (∑ i, f i) = ∑ i, am (f i) :=
  map_sum (AddMonoidHom.mk' _ am_add) f _

end

variable {I : Type} {X Y Z : I → Raw R.A}

lemma clear_int (f : ∀ i, X i ⟶ Y i) (p : Nat.Primes) :
    (R.lie p).AClear (fun i => (f i).rational.matrix) :=
  Clear.of_entries fun i => (R.lie_AI p).mpr ⟨(f i).matrix, rfl⟩

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
