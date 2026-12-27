module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Stripe


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup

section
variable [Finite I] [Abelian C] [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {P Q : Pole} {q : Seam}
variable {τ : ℝ} {r : Rig τ}

abbrev Cargo (V : Net (I → Pole) C) := ∀ B, Subobject (V.obj B)

namespace Cargo

def lift (Z : Cargo V) (g : B ≤ D) : Subobject (V.obj D) :=
  push (V.go g) (Z B)

def load (Z : Cargo V) (B) (i : I) (hp : 0 ≤ P) : Subobject (V.obj B) :=
  Z.lift (lower_le B i hp)

end Cargo

/-- Cost moving pole P with cargo Z. -/
def Rig.Moves (r : Rig τ) (o : I → ℝ) (c : ℝ) (Z : Cargo V)
    (i j : I) (hp : 0 ≤ P) (d : ℝ) : Prop :=
  ∀ (B), r.M + mass P ≤ wd o B i → r.M + mass P ≤ wd o B j →
    dirDist (Z.load B i hp) (pairKernel V B i j r.q ⊔ Z.load B j hp) ≤
      coeff o c B i j * (d * mass P)

/-- Vessel: axes i and j, decrements P and Q. -/
def vessel (V : Net (I → Pole) C) (B) (i j : I) (hp : 0 ≤ P) (hq : 0 ≤ Q) : Subobject (V.obj B) :=
  cut V B i hp ⊓ cut V B j hq

def Rig.fog (r : Rig τ) (V : Net (I → Pole) C) (x z : I) (B) : Subobject (V.obj B) :=
  ⨅ i, query V B x z (r.X i).nonneg (r.Z i).nonneg

end

namespace Cargo

theorem push_lift [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {B D E : I → Pole} (Z : Cargo V)
    (g : B ≤ D) (h : D ≤ E) :
    push (V.go h) (Z.lift g) = Z.lift (g.trans h) := by
  rw [lift,lift,← push_comp,V.go_go]

theorem lift_eq [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {B D E : I → Pole} (Z : Cargo V)
    {g : D ≤ B} {h : E ≤ B} (e : D = E) :
    Z.lift g = Z.lift h := by cases e; rfl

theorem load_eq [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {P Q : Pole} (Z : Cargo V)
    (B i) {hp : 0 ≤ P} {hq : 0 ≤ Q} (e : P = Q) :
    Z.load B i hp = Z.load B i hq := by cases e; rfl

theorem load_top [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {P : Pole}
    (V : Net (I → Pole) C) (B i) (hp : 0 ≤ P) :
    (⊤ : Cargo V).load B i hp = cut V B i hp :=
  push_top ..

theorem load_le [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {P : Pole} (Z : Cargo V)
    (B i) (hp : 0 ≤ P) :
    Z.load B i hp ≤ cut V B i hp :=
  push_le_image ..

end Cargo

namespace Rig.Moves

theorem cast [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ} {i j : I} {P Q : Pole}
    {τ : ℝ} {r : Rig τ} {Z : Cargo V} {d : ℝ} {hp : 0 ≤ P} {hq : 0 ≤ Q}
    (p : r.Moves o c Z i j hp d) (e : P = Q) :
    r.Moves o c Z i j hq d := by subst e; exact p

end Rig.Moves

theorem vessel_comm [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {P Q : Pole}
    (V : Net (I → Pole) C) (B i j) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    vessel V B i j hp hq = vessel V B j i hq hp :=
  inf_comm ..

theorem vessel_go [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {B D : I → Pole} {P Q : Pole}
    (V : Net (I → Pole) C) (g : B ≤ D) (i j) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    MapsTo (V.go g) (vessel V B i j hp hq) (vessel V D i j hp hq) :=
  (cut_go ..).inf (cut_go ..)

theorem BoxLaw.vessel_push [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {o : I → ℝ} {i j : I} {P Q : Pole}
    (m : BoxLaw o V) (B) (h : i ≠ j) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    push (V.go (lower_le B i hp)) (cut V _ j hq) = vessel V B i j hp hq := by
  have t : Trims (B j - lower B i P j) Q Q := by
    rw [lower_ne _ _ _ h.symm,sub_self]
    exact .zero hq
  rw [← m.pull_cut (lower_le B i hp) hq t,push_pull]
  rfl

lemma double_le [Finite I]
    {P Q : Pole}
    (B : I → Pole) (i j : I) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    lower (lower B i P) j Q ≤ B :=
  (lower_le _ j hq).trans (lower_le _ i hp)

namespace Rig

theorem fog_le [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {τ : ℝ} (r : Rig τ)
    (V : Net (I → Pole) C) (B x z i) :
    r.fog V x z B ≤ query V B x z (r.X i).nonneg (r.Z i).nonneg :=
  iInf_le _ i

theorem fog_go [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {B D : I → Pole} {τ : ℝ} (r : Rig τ)
    (V : Net (I → Pole) C) (x z) (g : B ≤ D) :
    MapsTo (V.go g) (r.fog V x z B) (r.fog V x z D) :=
  .iInf fun _ => query_go ..

theorem fog_avoids [Finite I] [Abelian C] [Length C] [Length.Complete C]
    {i : I} {τ : ℝ} (r : Rig τ) {x z : I}
    (V : Net (I → Pole) C) (B) (ix : i ≠ x) (iz : i ≠ z) :
    Avoids V B i (r.fog V x z B) :=
  .iInf fun _ => avoids_query V B ix iz _ _

end Rig

variable [Finite I] [Abelian C] [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {P Q : Pole} {q : Seam}
variable {τ : ℝ} {r : Rig τ}

namespace Cargo
variable (Z : Cargo V)

theorem load_zero (B i) : Z.load B i (le_refl 0) = Z B := by
  rw [load,Z.lift_eq (lower_zero B i) (h := le_rfl),lift,V.go_refl,push_id]

theorem push_lower (B i) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    push (V.go (lower_le B i hp)) (Z.load _ i hq) =
      Z.load B i (add_nonneg hp hq) := by
  rw [load,push_lift]
  exact Z.lift_eq (lower_lower ..)

theorem push_comm (B) (h : i ≠ j) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    push (V.go (lower_le B i hp)) (Z.load _ j hq) =
      push (V.go (lower_le B j hq)) (Z.load _ i hp) := by
  rw [load,load,push_lift,push_lift]
  exact Z.lift_eq (lower_comm _ _ h _ _)

end Cargo

variable {Z : Cargo V}

namespace Rig

namespace Moves
variable {d : ℝ} {hp : 0 ≤ P} {hq : 0 ≤ Q}

theorem zero : r.Moves o c Z i j (le_refl 0) d := by
  intro B _ _
  simp only [Z.load_zero,map_zero,mul_zero]
  exact (dirDist_eq_zero.mpr le_sup_right).le

theorem add (h : i ≠ j) (p : r.Moves o c Z i j hp d) (q : r.Moves o c Z i j hq d) :
    r.Moves o c Z i j (add_nonneg hp hq) d := by
  intro B wi wj
  rw [map_add] at wi wj ⊢
  have k := (dir_gap_push _ (pairKernel_go V (lower_le B i hp) i j r.q) ..).trans
    (q _ (by rw [wd_lower]; linarith)
      (by rw [wd_lower_ne _ _ _ h.symm]; linarith [map_nonneg mass hp]))
  have l := (dir_gap_push _ (pairKernel_go V (lower_le B j hq) i j r.q) ..).trans
    (p _ (by rw [wd_lower_ne _ _ _ h]; linarith [map_nonneg mass hq])
      (by rw [wd_lower]; linarith))
  rw [Z.push_lower B i hp hq,coeff_lower,Z.push_comm B h hp hq] at k
  rw [Z.push_lower B j hq hp,coeff_lower',Z.load_eq _ _ (add_comm Q P)
    (hq := add_nonneg hp hq)] at l
  rw [add_comm (mass P),mul_add,mul_add]
  exact (dir_gap_triangle ..).trans (add_le_add k l)

theorem reset (p : r.Moves o c Z i j hp d) {e : ℝ}
    (cost : ∀ B, codim (Z B) ≤ coeff o c B i j * ((e-d)*mass P)) :
    r.Moves o c (⊤ : Cargo V) i j hp e := by
  intro B wi wj
  let K := pairKernel V B i j r.q
  rw [Cargo.load_top V B j hp]
  refine ((dirDist_triangle _ (Z.load B i hp) (K ⊔ cut V B j hp)).trans
    (add_le_add ((dirDist_push_le (V.go (lower_le B i hp)) ⊤ (Z _)).trans
      ((dir_codim _).le.trans (cost _)))
      ((dirDist_mono le_rfl (sup_le_sup le_rfl (Z.load_le B j hp))).trans (p B wi wj)))).trans ?_
  rw [coeff_lower]; exact le_of_eq (by ring)

theorem nsmul (h : i ≠ j) (p : r.Moves o c Z i j hp d) (n : ℕ) :
    r.Moves o c Z i j (nsmul_nonneg hp n) d := by
  induction n with
  | zero => exact Moves.zero.cast (zero_smul ..).symm
  | succ n ih => exact (ih.add h p).cast (succ_nsmul ..).symm

end Moves

lemma Band.steps {a : TimeCell} (g : r.Band a) (l : Loaded o c V)
    (h : i ≠ j) {d : ℝ} (hd : 0 < d) :
    r.Moves o c (g.triangles V i j r.b) i j (cell_nn a hd.le) (6*τ*r.m) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d / (r.h-r.b))
  have hn0 : 0 < (n : ℝ) := (div_pos hd (sub_pos.mpr r.bh)).trans hn
  let s := d / n
  have hs : 0 ≤ s := (div_pos hd hn0).le
  have ht : r.b + s ≤ r.h := by
    rw [div_lt_iff₀ (sub_pos.mpr r.bh), mul_comm] at hn
    linarith only [show s < r.h - r.b from (div_lt_iff₀ hn0).mpr hn]
  have one : r.Moves o c (g.triangles V i j r.b) i j (cell_nn a hs) (6*τ*r.m) := by
    intro B wi wj
    rw [cell_mass] at wi wj ⊢
    exact g.charge l h hs ht
      ((le_add_of_nonneg_right (mul_nonneg hs a.mass_pos.le)).trans wi) wj
  refine (one.nsmul h n).cast ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, show (n:ℝ)*s = d from mul_div_cancel₀ _ hn0.ne']

lemma Mobile.moves (p : r.Mobile P) (l : Loaded o c V) (h : i ≠ j) :
    r.Moves o c (⊤ : Cargo V) i j p.nonneg (7*τ*r.m) := by
  induction p with
  | zero => exact .zero
  | add _ _ ih jh => exact ih.add h jh
  | tick x g small =>
    refine (g.steps l h x.pos).reset (fun B => ?_)
    refine (g.cheap l h).trans (mul_le_mul_of_nonneg_left (small.trans ?_) (l.cnn ..))
    rw [cell_mass]
    exact le_of_eq (by ring)

lemma Mobile.move (p : r.Mobile P) (l : Loaded o c V) (h : i ≠ j)
    (wi : r.M + mass P ≤ wd o B i) (wj : r.M + mass P ≤ wd o B j) :
    dirDist (cut V B i p.nonneg) (pairKernel V B i j r.q ⊔ cut V B j p.nonneg) ≤
      coeff o c B i j * (7*τ*r.m*mass P) := by
  simpa only [Cargo.load_top] using p.moves l h B wi wj

end Rig

theorem BoxLaw.vessel_image (m : BoxLaw o V) (B) (h : i ≠ j) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    vessel V B i j hp hq = imageSubobject (V.go (double_le B i j hp hq)) := by
  rw [← m.vessel_push _ h,cut,push_go]

namespace Rig
variable {x z : I}

variable (r)

theorem fog_pull (m : BoxLaw o V) (h : x ≠ z) (g : B ≤ D)
    (ox : ∀ i, Off (D x - B x) (r.X i).pole)
    (oz : ∀ i, Off (D z - B z) (r.Z i).pole) :
    pull (V.go g) (r.fog V x z D) = r.fog V x z B := by
  rw [fog,pull_iInf]
  exact iInf_congr fun i => m.pull_query h g _ _ (ox i).trims (oz i).trims

theorem fog_fwd (m : BoxLaw o V) (B) (h : x ≠ z) :
    pairKernel V B x z r.q ≤ r.fog V x z B :=
  le_iInf fun i => m.le_query h r.q.continuous (r.cov i) _ _

theorem fog_rev (m : BoxLaw o V) (B) (h : x ≠ z) :
    pairKernel V B z x r.q ≤ r.fog V x z B := by
  refine le_iInf fun i => ?_
  rw [query_comm]
  exact m.le_query h.symm r.q.continuous (r.rev i) _ _

variable {r}
variable {a s : ℝ} {A : Pole}
variable (l : Loaded o c V)
include l

theorem exchangeGap (h : x ≠ z) (mA : r.Mobile A) (mP : r.Mobile P)
    (wx : r.M + mass A + mass P ≤ wd o B x)
    (wa : r.M + mass A ≤ wd o B z) (wp : r.M + mass P ≤ wd o B z) :
    dirDist (vessel V B x z mA.nonneg mP.nonneg)
      (r.fog V x z B ⊔ vessel V B x z mP.nonneg mA.nonneg) ≤
      coeff o c B x z * (7*τ*r.m*(mass P + mass A)) := by
  have p := mP.move (B := lower B x A) l h.symm
    (by rw [wd_lower_ne _ _ _ h.symm]; exact wp) (by rw [wd_lower]; linarith)
  have q := mA.move (B := lower B x P) l h
    (by rw [wd_lower]; linarith) (by rw [wd_lower_ne _ _ _ h.symm]; exact wa)
  have p' := (dir_gap_push _ ((r.fog_go V x z (lower_le B x mA.nonneg)).mono
    (r.fog_rev l.box _ h) le_rfl) ..).trans p
  have q' := (dir_gap_push _ ((r.fog_go V x z (lower_le B x mP.nonneg)).mono
    (r.fog_fwd l.box _ h) le_rfl) ..).trans q
  rw [l.box.vessel_push B h mA.nonneg, push_lower _ _ _ mA.nonneg,
    cut_congr _ (add_comm ..) (hq := add_nonneg mP.nonneg mA.nonneg),
    coeff_lower',coeff_symm] at p'
  rw [push_lower _ _ _ mP.nonneg,l.box.vessel_push B h mP.nonneg,coeff_lower] at q'
  rw [mul_add,mul_add]
  exact (dir_gap_triangle ..).trans (add_le_add p' q')

omit l in
private theorem budget {p : ℝ} (r : Rig τ)
    (ha : 0 ≤ a) (hs : a+1 ≤ s) (hp : a-τ ≤ p) (hpa : p ≤ a) :
    r.q.mu * (s+a-p) + (r.M-r.q.mu) * r.q.transpose.mu +
      7*τ*r.m*(p+a) ≤ (1+40*τ)*s*r.m := by
  have q0 : 0 ≤ r.q.mu := Profile.mu_nonneg r.nn
  have p0 : 0 ≤ r.q.transpose.mu :=
    Profile.mu_nonneg ((Profile.transpose_nonneg _).mpr r.nn)
  have ht := r.pos
  have hm := r.mpos
  have s1 : 1 ≤ s := by linarith
  have main : r.q.mu * (s+a-p) ≤ (1+5*τ)*r.m * ((1+τ)*s) :=
    mul_le_mul r.near (by linarith [mul_le_mul_of_nonneg_left s1 ht.le])
      (by linarith) (by positivity)
  have small : (r.M-r.q.mu) * r.q.transpose.mu ≤ τ*r.m*s :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ q0) p0).trans
      (r.cost.trans (le_mul_of_one_le_right (by positivity) s1))
  have gap : 7*τ*r.m*(p+a) ≤ 7*τ*r.m*(2*s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s0 : 0 < s := by linarith
  have nn : 0 ≤ τ*r.m*s := by positivity
  linarith only [main, small, gap, nn, mul_le_mul_of_nonneg_left r.small nn]

private theorem raised (h : x ≠ z) (mA : r.Mobile A) (mP : r.Mobile P)
    (hs : mass A + 1 ≤ s) (hp : mass A - τ ≤ mass P) (hpa : mass P ≤ mass A)
    (wx : wd o B x = s + mass A) (wz : wd o B z = r.M + mass A) :
    dirDist (vessel V B x z mA.nonneg mP.nonneg ⊔ vessel V B x z mP.nonneg mA.nonneg)
      (r.fog V x z B) ≤ coeff o c B x z * ((1+40*τ)*s*r.m) := by
  rw [dirDist_sup]
  have ha := map_nonneg mass mA.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget r ha hs hp hpa) (l.cnn ..))
  rw [mul_add]
  refine add_le_add ?_ (exchangeGap l h mA mP (by linarith [r.one]) wz.ge (by linarith))
  refine (dirDist_mono le_rfl (r.fog_rev l.box _ h)).trans ?_
  have ex : wd o (lower (lower B x P) z A) x = s + mass A - mass P := by
    rw [wd_lower_ne _ _ _ h,wd_lower,wx]
  have ez : wd o (lower (lower B x P) z A) z = r.M := by
    rw [wd_lower,wd_lower_ne _ _ _ h.symm,wz,add_sub_cancel_right]
  rw [l.box.vessel_image _ h,dir_image,l.pullback h.symm r.nn r.nul,
    l.cost h.symm r.nn r.nul (r.fst.trans ez.ge)
      (r.snd.trans ((by linarith [r.one] : r.M ≤ s + mass A - mass P).trans ex.ge)),
    ex,ez,coeff_lower,coeff_lower',coeff_symm]

omit l in
private theorem pad (r : Rig τ) :
    ∃ p : Pole, 0 ≤ p ∧ mass p = r.M - r.m ∧ ∀ i, Off p (r.Z i).pole := by
  let v : Place ℚ := .finite (ratPlace ⟨2,Nat.prime_two⟩)
  have hp := smul_nonneg (sub_nonneg.mpr r.mM) (Pole.atBase_nonneg v)
  refine ⟨_,hp,by simp, fun i => (Pole.apart_iff hp (r.Z i).nonneg).mp ?_⟩
  rintro (y|y)
  · exact .inr ((r.Z i).isAnchor y)
  · left; simp

/-- Exchange estimate: modulo comparison fog, summing the vessels
costs little more than the expected base volume. -/
theorem exchange (h : x ≠ z) (mA : r.Mobile A) (mP : r.Mobile P)
    (hs : mass A + 1 ≤ s) (hp : mass A - τ ≤ mass P) (hpa : mass P ≤ mass A)
    (wx : wd o B x = s + mass A) (wz : wd o B z = r.m + mass A) :
    dirDist (vessel V B x z mA.nonneg mP.nonneg ⊔ vessel V B x z mP.nonneg mA.nonneg)
      (r.fog V x z B) ≤ coeff o c B x z * ((1+40*τ)*s*r.m) := by
  obtain ⟨p,nn,w,off⟩ := pad r
  let D := lower B z (-p)
  have g : B ≤ D := by
    intro i
    by_cases e : i = z
    · simpa [D,e]
    · simp [D,e]
  have ox (i) : Off (D x - B x) (r.X i).pole := by simp [Off,D,h,(r.X i).nonneg]
  have oz (i) : Off (D z - B z) (r.Z i).pole := by simpa [D] using off i
  have cx : wd o D x = s + mass A := (wd_lower_ne _ _ _ h).trans wx
  have cz : wd o D z = r.M + mass A := by
    rw [wd_lower,wz,map_neg,w]; ring
  rw [← r.fog_pull l.box h g ox oz,← dirDist_push]
  have k := raised l h mA mP hs hp hpa cx cz
  rw [show coeff o c D x z = _ from coeff_lower' ..] at k
  refine (dirDist_mono ?_ le_rfl).trans k
  exact ((vessel_go ..).sup (vessel_go ..)).push_le

end Rig
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
