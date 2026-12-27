module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Locale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Square.Places
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Orthogonal splitting and length limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

namespace Sash

open _root_.CategoryTheory CategoryTheory H Local Tape Rx

section
variable {M : Type*} [Lattice M] [IsModularLattice M] {a b c : M}

/-- Distributivity for a split c. -/
lemma split_join (h : c ≤ c ⊓ a ⊔ c ⊓ b) : (a ⊔ c) ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ c := by
  have k : b ⊔ c ≤ b ⊔ c ⊓ a :=
    sup_le le_sup_left (h.trans (sup_le le_sup_right (inf_le_right.trans le_sup_left)))
  rw [sup_comm a c, sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right ((inf_le_inf le_rfl k).trans ?_)
  rw [← inf_sup_assoc_of_le _ inf_le_right]
  exact sup_le_sup le_rfl inf_le_left
end

universe u
variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {F : Level} {v : Place F} {w s : ℝ} {D P Q R : Rx}

/-- Orthogonal at a place. -/
structure Apart (v : Place F) (P Q : Rx) : Prop where
  left : P.Reg F
  right : Q.Reg F
  sep : P ⊓ Q = 0
  contact : P.localContact Q v = 0

namespace Apart

lemma symm (h : Apart v P Q) : Apart v Q P :=
  ⟨h.right,h.left,(inf_comm ..).trans h.sep,
    (localContact_comm h.left h.right h.sep v).symm.trans h.contact⟩

lemma zero (hp : P.Reg F) : Apart v 0 P :=
  ⟨.zero,hp,inf_eq_left.mpr hp.nonneg,zero_localContact ..⟩

lemma add (h : Apart v P Q) (k : Apart v R Q) : Apart v (P+R) Q := by
  have sep := Realm.Flux.apart_add h.sep k.sep
  exact ⟨h.left.add k.left,h.right,sep, by
    rw [localContact_add_left h.left k.left h.right sep,h.contact,k.contact,zero_add]⟩

lemma sum {ι} {S : Finset ι} {p : ι → Rx} (hq : Q.Reg F)
    (h : ∀ i ∈ S, Apart v (p i) Q) : Apart v (∑ i ∈ S, p i) Q := by
  classical
  induction S using Finset.induction with
  | empty => simpa using zero hq
  | insert i S n ih => simpa [n] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma split (h : Apart v P Q) (sq : Square F w D P Q) :
    Sub T v w D ≤ Sub T v w (D+P) ⊔ Sub T v w (D+Q) := by
  rw [Sub,Sub,Sub,← loc_sup]
  exact loc_le.mpr ⟨sq.full T, (sq.placeLen_eq T v).trans h.contact⟩

lemma paid (h : Apart v P Q) (sq : Square F w D P Q) :
    Paid T v w D P Q s :=
  (fall_le ..).trans (h.split T sq)

variable {T}

lemma paste (h : Apart v P R) (sq : Square F w D (P+R) Q)
    (p : Paid T v w D P Q s) (r : Paid T v w D R Q s) :
    Paid T v w D (P+R) Q s := by
  have wr : (D+Q+P+R).mu < w := by rw [add_assoc,add_right_comm]; exact sq.wide
  have pr : Square F w D P R :=
    ⟨sq.prior,h.left,h.right,h.sep, by rw [add_assoc]; exact sq.wide_left⟩
  rw [Paid,← add_assoc,← sub_meet T pr]
  refine (le_inf p r).trans (split_join ?_)
  rw [sub_meet T (sq.first h.left h.right).symm,
    sub_meet T (sq.smaller h.right sq.right (le_add_of_nonneg_left h.left.nonneg) le_rfl).symm]
  exact h.split T ⟨sq.prior.add sq.right,h.left,h.right,h.sep,wr⟩

lemma prior (hp : Apart v R P) (hq : Apart v R Q) (d : D.Reg F)
    (sq : Square F w (D+R) P Q) (p : Paid T v w D P Q s) :
    Paid T v w (D+R) P Q s := by
  have k : Square F w D (R+P) Q :=
    ⟨d,hp.left.add hp.right,hq.right,Realm.Flux.apart_add hq.sep sq.apart,
      by rw [← add_assoc]; exact sq.wide⟩
  have big := hp.paste k (hq.paid T (k.first hp.left hp.right)) p
  rw [Paid]
  refine (le_inf (fall_le ..) ((fall_mono _ (sub_drop T d hp.left)).trans big)).trans ?_
  rw [Sub,Sub,Sub,Sub,Sub,← loc_sup,← loc_sup,← loc_inf]
  exact loc_mono _ (k.sum_second T hp.left hp.right).le

end Apart

lemma reg_sum {ι} {S : Finset ι} {p : ι → Rx} (h : ∀ i ∈ S, (p i).Reg F) :
    (∑ i ∈ S, p i).Reg F := by
  classical
  induction S using Finset.induction with
  | empty => simpa using Reg.zero
  | insert i S n ih => simpa [n] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- An orthogonal decomposition at v. -/
structure Parts (v : Place F) (P : Rx) {ι} (S : Finset ι) (p : ι → Rx) : Prop where
  reg : ∀ i ∈ S, (p i).Reg F
  sum : ∑ i ∈ S, p i = P
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Apart v (p i) (p j)

variable {T}

namespace Parts

variable {ι} {S : Finset ι} {p : ι → Rx}

lemma le (hp : Parts v P S p) {i} (hi : i ∈ S) : p i ≤ P :=
  hp.sum ▸ Finset.single_le_sum (fun j hj => (hp.reg j hj).nonneg) hi

lemma sq (hp : Parts v P S p) (sq : Square F w D P Q) {i} (hi : i ∈ S) :
    Square F w D (p i) Q := sq.smaller (hp.reg i hi) sq.right (hp.le hi) le_rfl

lemma paste (hp : Parts v P S p) (sq : Square F w D P Q)
    (paid : ∀ i ∈ S, Paid T v w D (p i) Q s) :
    Paid T v w D P Q s := by
  classical
  induction S using Finset.induction generalizing P with
  | empty =>
    rw [← hp.sum,Finset.sum_empty]
    exact Paid.zero ..
  | insert i S n ih =>
    have small j (hj : j ∈ S) : j ∈ insert i S := by simp [hj]
    have here : i ∈ insert i S := by simp
    have a := (Apart.sum (hp.reg i here) (fun j (hj : j ∈ S) =>
      hp.apart j (small j hj) i here (fun e => n (e ▸ hj)))).symm
    rw [← hp.sum,Finset.sum_insert n] at sq ⊢
    refine a.paste sq (paid i here) (ih ⟨fun j hj => hp.reg j (small j hj),
      rfl,fun j hj k hk => hp.apart j (small j hj) k (small k hk)⟩
      (sq.smaller a.right sq.right (le_add_of_nonneg_left a.left.nonneg) le_rfl)
      (fun j hj => paid j (small j hj)))

lemma pairs {κ} {Y : Finset κ} {q : κ → Rx}
    (hp : Parts v P S p) (hq : Parts v Q Y q) (sq : Square F w D P Q)
    (paid : ∀ i ∈ S, ∀ j ∈ Y, Square F w D (p i) (q j) → Paid T v w D (p i) (q j) s) :
    Paid T v w D P Q s :=
  hp.paste sq fun i hi => (hq.paste (hp.sq sq hi).symm fun j hj =>
    (paid i hi j hj (hq.sq (hp.sq sq hi).symm hj).symm).symm).symm

end Parts

open _root_.MeasureTheory MeasureTheory Filter Topology

/-- Cutting from below exhausting the seam almost everywhere.
Use fixed pins. -/
structure Fills (F : Level) (P : Rx) (p : ℕ → Rx) : Prop where
  reg : ∀ i, (p i).Reg F
  le : ∀ i, p i ≤ P
  seam : ∀ᵐ x, Tendsto (fun i => (p i).seam.down F x) atTop (𝓝 (P.seam.down F x))
  pin : ∀ i, (p i).x = P.x

namespace Fills

variable {p q : ℕ → Rx}

lemma sq (hp : Fills F P p) (hq : Fills F Q q) (k : Square F w D P Q) (n) :
    Square F w D (p n) (q n) :=
  k.smaller (hp.reg n) (hq.reg n) (hp.le n) (hq.le n)

lemma ae_mul {S : F.Time → Prop} (h : ∀ᵐ x, S x) (v : Place F) :
    ∀ᵐ x, ∀ᵐ y ∂gamma F v, S (x*y) := by
  obtain ⟨t,ht,mt,ae⟩ := exists_measurable_superset_of_null h
  have out : ∀ᵐ x, x ∉ t := by simpa [ae_iff] using ae
  have good : ∀ᵐ x, ∀ᵐ y ∂gamma F v, x*y ∉ t := by
    apply (Measure.ae_ae_comm ?_).mpr
    · exact .of_forall fun y => (measurePreserving_mul_right volume y).quasiMeasurePreserving.ae out
    · exact mt.compl.preimage measurable_mul
  exact good.mono fun _ hx => hx.mono fun _ hy => by_contra fun n => hy (ht n)

lemma pinTerm_nonneg (k : Square F w D P Q) (v : Place F) (x) :
    0 ≤ P.pinTerm Q v x :=
  mul_nonneg (k.left.reg.nonneg _) (Pole.down_nonneg k.right.x _)

lemma pinTerm_bound (hp : Fills F P p) (hq : Fills F Q q)
    (k : Square F w D P Q) (n) (v : Place F) (x) :
    (p n).pinTerm (q n) v x ≤ P.pinTerm Q v x := by
  unfold pinTerm
  rw [hq.pin]
  exact mul_le_mul_of_nonneg_right ((hp.le n).1 _) (Pole.down_nonneg k.right.x _)

lemma product_nn (k : Square F w D P Q) (x y) :
    0 ≤ P.seam.down F x * Q.seam.down F y :=
  mul_nonneg (k.left.reg.nonneg _) (k.right.reg.nonneg _)

lemma integrand_nn (k : Square F w D P Q) (v : Place F) (x) :
    0 ≤ P.integrand Q v x :=
  mul_nonneg x.R_pos.le (add_nonneg (add_nonneg
    (integral_nonneg fun _ => product_nn k _ _) (pinTerm_nonneg k _ _))
    (pinTerm_nonneg k.symm _ _))

lemma length_lim (hp : Fills F P p) (hq : Fills F Q q)
    (k : Square F w D P Q) :
    Tendsto (fun n => T.placeLen w D (p n) (q n) v) atTop (𝓝 (T.placeLen w D P Q v)) := by
  simp_rw [fun n => (hp.sq hq k n).placeLen_eq T, k.placeLen_eq T, localContact]
  let ii := integrable_inner k.left k.right k.apart v
  let iim (n) := integrable_inner (hp.reg n) (hq.reg n) (hp.sq hq k n).apart v
  have le (n) (x y) :
      (p n).seam.down F x * (q n).seam.down F y ≤ P.seam.down F x * Q.seam.down F y :=
    mul_le_mul ((hp.le n).1 _) ((hq.le n).1 _) ((hq.reg n).reg.nonneg _) (k.left.reg.nonneg _)
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _
    (fun n => (integrable_integrand (hp.reg n) (hq.reg n) (hp.sq hq k n).apart v).1)
    (integrable_integrand k.left k.right k.apart v) ?_ ?_)
  · refine fun n => .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (integrand_nn (hp.sq hq k n) _ _)]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (integral_mono (iim n x) (ii x) (fun y => le ..))
      (hp.pinTerm_bound hq k n ..)) (hq.pinTerm_bound hp k.symm n ..)) x.R_pos.le
  filter_upwards [hp.seam,hq.seam,ae_mul hq.seam v] with x h g e
  simp only [integrand,pinTerm,hp.pin,hq.pin]
  refine Tendsto.const_mul _ ((Tendsto.add ?_ (h.mul_const _)).add (g.mul_const _))
  refine tendsto_integral_of_dominated_convergence _ (fun n => (iim n x).1) (ii x)
    (fun n => .of_forall fun y => ?_) (e.mono fun _ hy => h.mul hy)
  rw [Real.norm_of_nonneg (product_nn (hp.sq hq k n) ..)]
  exact le ..

/-- Length squeeze: if affordable after cutting at every stage,
still affordable at the limit. -/
lemma paid (hp : Fills F P p) (hq : Fills F Q q) (k : Square F w D P Q)
    (h : ∀ᶠ n in atTop, Square F w D (p n) (q n) → Paid T v w D (p n) (q n) s) :
    Paid T v w D P Q s := by
  rw [paid_red k]
  refine le_antisymm (le_of_tendsto (hp.length_lim hq k) (h.mono fun n hn => ?_))
    (Shift.redGap_le_localGap _ (k.full T) _)
  have kn := hp.sq hq k n
  exact ((paid_red kn).mp (hn kn)).le.trans
    (Depth.redGap_right _ _ (k.sum_anti T kn (hp.le n) (hq.le n)))

end Fills

section
omit [Shifts A] [H.Good A]

variable {B : A.C} {X Y : Subobject B} (u : Shift A)

lemma band (h : Incl u X Y) (t : ℝ) :
    X ≤ Y ⊔ (u t).down B := by
  have l := (u.redGap_le_localGap h.full t).trans_eq h.zero
  exact ((dgap_nonpos_iff (h.full.trans (liftCut_mono le_sup_left))).mp l).trans
    (sup_le_sup le_rfl (Depth.onSub_le_down ..))

lemma of_band (full : liftCut X ≤ liftCut Y) (yx : Y ≤ X) (sat : Saturated X)
    (h : ∀ t, 0 ≤ t → (u s).onSub X ≤ Y ⊔ (u t).down B) :
    Incl u ((u s).onSub X) Y := by
  refine ⟨by simpa, (u.localGap_annihilated full s).mpr (le_antisymm
    (le_of_tendsto (u.tendsto_localGap full) ?_) (u.redGap_le_localGap full s))⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine dgap_mono (full.trans (liftCut_mono le_sup_left)) le_rfl (sup_le le_sup_left ?_)
  rw [Depth.onSub_of_saturated (u t) _ sat]
  refine (le_inf (h t ht) (Depth.onSub_le ..)).trans ?_
  rw [sup_inf_assoc_of_le _ yx]

end

open Realm

def cut (T : Tape A) (v : Place F) (w t : ℝ) (D : Rx) :=
  T.lat w D ⊔ (A.shiftAt F v t).down (T.obj w)

omit [H.Good A] [T.Detection] in
lemma red_cut {t : ℝ} (ht : 0 ≤ t) :
    red T w (t • coin A F v) D = orig (cut T v w t D) := by
  rw [red,L,← orig_top,coin_slide _ ht,Depth.onSub_top,← orig_sup]; rfl

omit [H.Good A] [T.Detection] in
lemma near_cut {t g : ℝ} (ht : 0 ≤ t)
    (h : NearRed T w (t • coin A F v) P Q g) :
    DNear (cut T v w t P) (cut T v w t Q) g := by
  rw [NearRed,red_cut ht,red_cut ht,gle_orig,gle_orig] at h
  exact ⟨h.1,h.2⟩

omit [H.Good A] [T.Good] [T.Detection] in
lemma sum_cut (t : ℝ) :
    cut T v w t (D+P) ⊔ cut T v w t (D+Q) =
      T.sumKernel w D P Q ⊔ (A.shiftAt F v t).down (T.obj w) := by
  rw [cut,cut,sup_sup_sup_comm,sup_idem]; rfl

omit [H.Good A] [T.Detection] in
lemma Paid.cut_pay (h : Paid T v w D P Q s) (t : ℝ) :
    (A.shiftAt F v s).onSub (cut T v w t D) ≤ cut T v w t (D+P) ⊔ cut T v w t (D+Q) := by
  rw [Paid,Sub,Sub,Sub,fall_loc,← loc_sup,loc_le] at h
  rw [sum_cut,cut,Depth.onSub_sup]
  exact sup_le (band _ h t) ((Depth.onSub_le ..).trans le_sup_right)

lemma paid_of_near (k : Square F w D P Q)
    (approach : ∀ t : ℝ, 0 ≤ t → ∀ ε > 0, ∃ D' P' Q',
      NearRed T w (t • coin A F v) D D' ε ∧
      NearRed T w (t • coin A F v) (D+P) (D'+P') ε ∧
      NearRed T w (t • coin A F v) (D+Q) (D'+Q') ε ∧
      Paid T v w D' P' Q' s) :
    Paid T v w D P Q s := by
  rw [Paid,Sub,Sub,Sub,fall_loc,← loc_sup,loc_le]
  refine of_band _ (k.full T) (k.sum_le T) (T.saturated_lat w k.prior) fun t ht => ?_
  rw [← sumKernel,← sum_cut]
  refine le_of_gapLE_eps fun ε he => ?_
  obtain ⟨D',P',Q',d,p,q,a⟩ := approach t ht (ε/3) (by positivity)
  have d' := ((A.shiftAt F v s).gapLE_onSub_iff.mpr (near_cut ht d).fwd).mono
    (Depth.onSub_mono _ le_sup_left) (a.cut_pay t)
  exact (d'.trans ((near_cut ht p).bwd.sup (near_cut ht q).bwd)).weaken (by linarith)

end Sash

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
