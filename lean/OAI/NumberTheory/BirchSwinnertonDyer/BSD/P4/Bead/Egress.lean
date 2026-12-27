module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail.Forward
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Outlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.BridgeGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Brief

/-!
# Egress at fixed fees

Lift short columns integrally to primary pages by splitting,
then to the bead by restriction. Coding + through-prefix spill match the
prescribed columns at p, up to negligible length modulo p^(n²)
(after fixed clearing).
Rounding the expansion defect gives an accurate comparison in the reals
too (exponentially accurate in the final arch duration, plus an error
from rounding; net ultra-small).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log Hol P5.Lie P2 Filter Proj.Hom

variable {C : Context} {B : Bead C} {V : Primary} {τ : ℕ} {p : Nat.Primes}
  {Q : Width} {h : ℝ}

abbrev serve (B : Bead C) (V : Primary) (τ : ℕ) (l : V.obj.ι) :
    (B.L V τ).real ⟶ (B.S τ).real :=
  (B.asc V τ).real ≫ B.psi V l τ

namespace Rail

private lemma over_sum {R : Type*} [Ring R] {S : Subring R} {A B : Raw R}
    {α : Type} [Fintype α] {f : α → (A ⟶ B)} (hf : ∀ i, (f i).over S) :
    Proj.Hom.over (∑ i, f i) S := by
  classical
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (hf _).add ih

private lemma page_concrete {s : Spec} {w : Wrd Unit} (A : Book C s w) (S : Scroll C) :
    (S.page A Q).IsConcrete :=
  (A.vp Q).license_pull (A.concrete Q) S.x S.stem.linLe.le

private lemma read_nice {s : Spec} (hv : eaves C s (plus V s.lo) ≤ Q)
    (he : Q infinity = h) (S : Scroll C) (r : S.Run) (l : V.obj.ι) :
    Nice S.b (fun i => (S.bead s i).expand V l Q h (r.j i)) := by
  have g := ((r.readPrimary s V l hv he).shows (page_concrete _ _) (r.paneVP_concrete h)).good
  refine g.congr fun i => ?_
  exact congrArg matrix (r.readPrimary_raw s V l hv he i)

private lemma expand_tame (hv : B.roof V ≤ Q) (he : Q infinity = h) (p : Nat.Primes) (l : V.obj.ι) :
    (C.R.lie p).Tame pc (fun j => am (B.expand V l Q h j)) := by
  let S : Scroll C := ⟨_,.basic pc,fun _ => B.x,Budget.light_basic _⟩
  let r : S.Run := ⟨id,(Budget.basic pc).v_lin⟩
  exact Nice.am p (read_nice (s := B.toSpec) (V := V) hv he S r l)

variable {I : Type} {n : I → ℕ}

private lemma finite_sum {R : P2.Realization} {X Y : Raw R.A}
    {L : Type} [Fintype L] (x : L → (X ⟶ Y)) (p : Nat.Primes) :
    Proj.Hom.finite (∑ j, x j) p = ∑ j, (x j).finite p := by
  unfold Proj.Hom.finite toFinite rational
  rw [Functor.map_sum, Functor.map_sum]

private lemma clear_restrict (p : Nat.Primes) :
    (C.R.lie p).AClear (fun _ : I => (B.restrict V Q τ).matrix) :=
  (C.R.lie_clearAQ p ((B.book V).shows_restrict Q τ).good).reindex (fun _ => B.x)

private lemma telescope {R : Type*} [Ring R] {a b c d e : Type}
    [Fintype b] [Fintype c] [Fintype d]
    (s : Matrix e c R) (r : Matrix c b R) (t : Matrix e d R)
    (u : Matrix d b R) (x : Matrix b a R) (v : Matrix d a R) :
    (s*r-t*u)*x + t*(u*x-v) = s*(r*x) - t*v := by
  rw [Matrix.sub_mul,Matrix.mul_sub, ← Matrix.mul_assoc t,sub_add_sub_cancel,
    Matrix.mul_assoc]

variable {e : B.Evaluation τ h}

private lemma primary_gap (good : e.Good) (hv : B.roof V ≤ Q) (he : Q infinity = h)
    (l) (n : I → ℕ) (p : Nat.Primes) :
    (C.R.lie p).Ultra n (fun i =>
      (B.serve V τ l).matrix * rm (B.restrict V Q τ) -
      (e.E (Hol.N (n i))).matrix * am (B.expand V l Q h (Hol.N (n i)))) := by
  have g := (good.primary V l Q hv he).fades (.const _) (.const _) p
  have hp : Bound.Poly (paced (fun i => n i)) (fun z => pc z.2) := by
    unfold paced; growth_bound
  exact ((g.reindex (Prod.snd (α := I))).mono hp).ultra_N (n := n)

variable (r : B.Rail τ)

private lemma fees {b : Pole} (pin : b.IsPin) (T : Width) (d : ℕ) :
    ∃ P Q : Width, ∃ k ≥ d, B.roofS ≤ P ∧ B.roofS ≤ Q ∧ T ≤ Q ∧
      P infinity = r.height 0 ∧ Q infinity = r.height k ∧ b ≤ fee P Q := by
  obtain ⟨P,hP,ep⟩ := (r.step 0).width
  let W := B.roofS ⊔ T ⊔ (P + b.baseMax)
  obtain ⟨n,hn⟩ := exists_nat_gt (W infinity - r.base)
  obtain ⟨Q,hQ,eq⟩ := width_at W (r.height (d+n)) (by
    rw [height,Nat.cast_add]; linarith [(d.cast_nonneg (α := ℝ))])
  obtain ⟨⟨hQ,ht⟩,hb⟩ := show (B.roofS ≤ Q ∧ T ≤ Q) ∧ P + b.baseMax ≤ Q by
    simpa only [W, sup_le_iff] using hQ
  refine ⟨P,Q,d+n,by omega,hP,hQ,ht,ep,eq, (Pole.le_uniform_baseMax pin).trans ?_⟩
  rw [fee,totalPole, ← Pole.uniform_sub,Pole.uniform_le]
  exact le_sub_iff_add_le'.mpr hb

structure Receipt (n : I → ℕ) (G : I → V.obj.ι → B.Blend)
    (Z : I → ((B.S τ).finite p ⟶ (B.L V τ).finite p))
    (x : I → ((B.S τ).rational ⟶ (B.L V τ).rational)) : Prop where
  support (i) : (x i).over (C.R.paletteAQ.live B.support)
  clear : (C.R.lie p).AClear (fun i => (x i).matrix)
  tame : (C.R.lie p).Tame (fun i => pc (n i)) (fun i => rm (x i))
  finite : (C.R.lie p).Brief n (fun i => ((x i).toFinite p).matrix - (Z i).matrix)
  real (l) : (C.R.lie p).Ultra n (fun i =>
    (B.serve V τ l).matrix * rm (x i) - (r.spine p).mix (G i l))

theorem egress {b : Pole} (pin : b.IsPin) {d : ℕ}
    {G : I → V.obj.ι → B.Blend} {Z : I → ((B.S τ).finite p ⟶ (B.L V τ).finite p)}
    {H : I → V.obj.ι → B.Blend}
    (post : ∀ i, B.Posts V p τ (n i ^ 2) b (H i) (Z i))
    (short : ∀ l, (r.spine p).Pace (fun i => pc (n i)) d (fun i => G i l))
    (sp : ∀ i l, r.Spill p (n i) d (bill C p (n i)) (G i l - H i l)) :
    ∃ x, r.Receipt n G Z x := by
  obtain ⟨P,Q,k,kd,hP,hQ,hV,ep,eq,pay⟩ := r.fees pin (B.roof V) d
  let h := r.height k
  let T i l := r.send P k (G i l)
  have long i := r.delivers hP hQ hV ep eq pay (post i)
  choose y rel prints using fun i => (long i).2
  have fresh l := (short l).up kd
  have tame l := r.send_tame ep (fresh l)
  let E l := B.expand V l Q h
  let N i := Hol.N (n i)
  have paid (m : I → ℕ) (hm : ∀ᶠ i in comap n atTop, m i ≤ N i) l :
      Blot p n (fun i => (T i l (m i)).finite p - y i ≫ (E l (m i)).finite p) := by
    exact fwd_blot ep kd (fun i => (long i).1 l) (fun i => sp i l) hm (fun i => prints i _ l)

  -- Retract at a fixed prefix; then restrict.
  obtain ⟨j,a,over,split⟩ := expand_split B V hV eq
  let f (i : I) := ∑ l, T i l j ≫ a l
  let u := fun i => pc (n i)
  have tf : (C.R.lie p).Tame u (fun i => am (f i)) := by
    simp only [f, am_sum, am_comp]
    exact Ops.Weight.sum_fixed fun l => ((fit_am p (a l)).tame u).tmul
      (((tame l).reindex (fun i => (i, j))).mono (.add (.abs (.refl _)) (.const u (pc j))))
  have pf : Blot p n (fun i => (f i).finite p - y i) := by
    have hj := paid (fun _ => j)
      (tendsto_comap.eventually (tendsto_N.eventually (eventually_ge_atTop j)))
    refine (Blot.sum fun l => (hj l).comp fun _ => a l).congr fun i => ?_
    have e : y i ≫ Proj.Hom.finite (∑ l, E l j ≫ a l) p = y i := by
      rw [show (∑ l, E l j ≫ a l) = 𝟙 _ from split, finite_id, Category.comp_id]
    conv_rhs => rhs; rw [← e]
    simp only [f, finite_sum, finite_comp, Preadditive.sub_comp, Category.assoc,
      Finset.sum_sub_distrib, Preadditive.comp_sum]
  let g := B.restrict V Q τ
  have clear := clear_restrict (B := B) (V := V) (Q := Q) (τ := τ) (I := I) p
  refine ⟨fun i => (f i).rational ≫ g, ?_, clear.mul (clear_int f p), ?_, ?_, ?_⟩
  · intro i
    have sf : (f i).over (C.R.palette.live B.support) :=
      over_sum fun l => (r.send_over P k (G i l) j).comp (over l)
    exact Proj.Hom.over.comp (fun l m => sf l m)
      (((B.book V).shows_restrict Q τ).over B.x)
  · exact (((fit_rm p g).tame u).tmul tf).congr fun _ => (rm_comp _ g).symm
  · have H : (C.R.lie p).Brief n (fun i =>
        (((f i).finite p - y i) ≫ (B.restrict V Q τ).toFinite p).matrix) :=
      clear.finite.mul_brief pf.brief
    simpa only [g, Preadditive.sub_comp, rel, toFinite_comp] using! H

  -- At full depth the expansion defect is ultra by rounding.
  intro l
  have cf := tf.cheap n (.refl _)
  have cheap := ((tame l).reindex (fun i => (i, N i))).cheap n
    (.add (.abs (.refl _)) (Ops.poly_pc_N _))
  let D i := f i ≫ B.expand V l Q h (Hol.N (n i)) - T i l (Hol.N (n i))
  have ud : (C.R.lie p).Ultra n (fun i => am (D i)) := by
    refine Blot.ultra (f := D) ?_ ?_
    · refine ((pf.comp fun i => E l (N i)).add
        (paid N (.of_forall fun _ => le_rfl) l).neg).congr fun i => ?_
      unfold D E N
      rw [finite_sub, finite_comp, Preadditive.sub_comp, neg_sub, sub_add_sub_cancel]
    · refine ((((expand_tame hV eq p l).cheap_N n).mul cf).sub cheap).eqn fun i => ?_
      unfold D; rw [am_sub,am_comp]

  -- Evaluate, paying also the tail and primary expansion errors.
  have hp : Bound.Poly (fun i => (n i : ℝ)) u := (Bound.Moderate.refl _).ell
  have loss := (r.send_loss hP ep ((fresh l).mono hp)).ultra_N
  have gap := primary_gap (r.step k).good hV eq l n p
  have et := ((r.step k).regular p).tame.cheap_N n
  refine (((gap.mul_heavy cf.heavy).add (et.heavy.mul_ultra ud)).sub loss).eqn fun i => ?_
  unfold D; rw [am_sub,am_comp,rm_comp]
  exact (congrArg (· - _) (telescope (B.serve V τ l).matrix (rm g)
    ((r.step k).v.E _).matrix (am (B.expand V l Q h _)) (am (f i))
    (am (T i l (Hol.N (n i)))))).trans (sub_sub_sub_cancel_right ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
