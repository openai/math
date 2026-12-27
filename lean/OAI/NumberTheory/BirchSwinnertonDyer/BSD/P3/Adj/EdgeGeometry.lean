module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Saving
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ContactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

/-!
# Edge-section pressure

On a fixed edge slot, detect vanishing of arrows factorizable through
increases paid by sparse savings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj

open SharedCat P2
open scoped NNReal

section

variable {C T : Type*} [Category* C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Arrow passes through increase by a pin. -/
def Through (F : T ⥤ C) (p : Cut T) {Z : C} {d : T} (f : Z ⟶ F.obj d) : Prop :=
  ∃ g, g ≫ F.map (homOfLE (sub_le_self d p.property)) = f

namespace Through
variable {F : T ⥤ C} {p q : Cut T} {Z : C} {d : T} {f f' : Z ⟶ F.obj d}

lemma add [Preadditive C] (hf : Through F p f) (hf' : Through F p f') :
    Through F p (f+f') := by
  obtain ⟨g,rfl⟩ := hf
  obtain ⟨g',rfl⟩ := hf'
  exact ⟨g+g',Preadditive.add_comp ..⟩

lemma vanishes [HasZeroMorphisms C] (hf : Through F p f)
    (hz : IsZero (F.obj (d - p.val))) : f = 0 := by
  obtain ⟨g,rfl⟩ := hf
  rw [hz.eq_of_tgt g 0, zero_comp]

lemma mk {a : T} (ha : a ≤ d - p.val) (g : Z ⟶ F.obj a) (u : a ⟶ d) :
    Through F p (g ≫ F.map u) :=
  ⟨g ≫ F.map (homOfLE ha), by rw [Category.assoc, ← F.map_comp]; rfl⟩

lemma crt (hs : CartSq F p q) (hp : Through F p f) (hq : Through F q f) :
    Through F (p+q) f := by
  obtain ⟨g,e⟩ := hp
  obtain ⟨h,z⟩ := hq
  let a := d - (p+q).val
  have u : a + p.val = d - q.val := by change d - (_+_) + p.val = _; abel
  have v : a + q.val = d - p.val := by change d - (_+_) + q.val = _; abel
  have s := hs.at' u v (sub_add_cancel ..)
    (homOfLE (u ▸ le_add_of_nonneg_right p.property))
    (homOfLE (v ▸ le_add_of_nonneg_right q.property))
    (homOfLE (sub_le_self _ q.property)) (homOfLE (sub_le_self _ p.property))
  let w := z.trans e.symm
  refine ⟨s.lift h g w, ?_⟩
  rw [← s.lift_fst h g w, Category.assoc, ← F.map_comp] at z
  exact z

lemma sum {ι : Type*} (p : ι → Cut T) (hs : Pairwise fun i j => CartSq F (p i) (p j))
    (hf : ∀ i, Through F (p i) f) (s : Finset ι) :
    Through F (∑ i ∈ s, p i) f := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using mk (p := 0) (by simp) f (𝟙 _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine crt (CartSq.sum_left s p (fun j hj => hs ?_)).symm (hf i) ih
    rintro rfl; contradiction

lemma change {A : Type*} [Category* A] (M : C ⥤ A)
    (hk : Through F p (F.map (homOfLE (sub_le_self d q.property))))
    {Z : A} {f : Z ⟶ (F ⋙ M).obj d}
    (hf : Through (F ⋙ M) q f) : Through (F ⋙ M) p f := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨g,rfl⟩ := hf
  refine ⟨g ≫ M.map k, ?_⟩
  rw [Category.assoc]
  exact congrArg (g ≫ ·) ((M.map_comp ..).symm.trans (congrArg M.map hk))

lemma of_killed [Abelian C] (hp : QSlot.Reg F p) (hk : QSlot.Killed (QSlot F [p]) q) (d) :
    Through F p (F.map (homOfLE (sub_le_self d q.property))) := by
  have w : F.map (homOfLE (sub_le_self d q.property)) ≫ (QSlot.π F [p]).app d = 0 := by
    rw [NatTrans.naturality, hk.eq_zero _ (sub_add_cancel ..).le, comp_zero]
  exact ⟨(hp.ses_app d).lift _ w, (hp.ses_app d).lift_f _ w⟩

end Through
end

-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}
variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {i j : I} (ij : i ≠ j) {E : Cut Seam}

/-- Fee incurred by unary motion. -/
def fee (P : Type) [AddCommGroup P] [Lattice P] [HasOrdinary P] (i : I) : Pole →+o Twist I P Seam :=
  (Twist.unaryHom i).comp (ordinary P)

def pin (P : Type) [AddCommGroup P] [Lattice P] [HasOrdinary P]
    (i : I) (f : Pole) (hf : 0 ≤ f) : Cut (Twist I P Seam) :=
  ⟨fee P i f, map_nonneg _ hf⟩

lemma val_pin {I P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    (i : I) (f hf) : (pin P i f hf).val = fee P i f := rfl

abbrev edge (X : Sh I T C) (Q : C ⥤ A) (i j : I) (E : Cut Seam) :=
  QSlot X [seamCut i j E] ⋙ sections I C ⋙ Q

private def pin' (P : Type) [AddCommGroup P] [Lattice P] [HasOrdinary P]
    (f : Pole) (hf : 0 ≤ f) : Cut P :=
  ⟨ordinary P f, map_nonneg _ hf⟩

include S

omit S [Q.Additive] [PreservesFiniteLimits Q] in
lemma edge_crt [Q.Additive] [PreservesFiniteLimits Q] {c : ℝ}
    (S : Sounder X Q c)
    (i j : I) (E : Cut Seam) {f g : Pole} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : f ⊓ g = 0) :
    CartSq (edge X Q i j E) (pin P i f hf) (pin P i g hg) :=
  ((S.regular _).crt S.sheaf (S.frame.cr i (p := pin' P f hf) (q := pin' P g hg)
    (RefinesPole.apart_ordinary (P := P) ((Pole.apart_iff hf hg).mpr h)))).1.map _

omit S [Q.Additive] [PreservesFiniteLimits Q] in
lemma Through.rule [Q.Additive] [PreservesFiniteLimits Q] {c : ℝ}
    (S : Sounder X Q c) {i j : I} {E : Cut Seam}
    {D : A} {d : T} {z : D ⟶ (edge X Q i j E).obj d}
    {f g : Cut T} (hg : Through (edge X Q i j E) g z)
    (h : FrameRule (seamCut i j E) f g) :
    Through (edge X Q i j E) f z :=
  change _ (of_killed
    ((S.frame.regular_pair S.sheaf h).subperm (List.Perm.swap ..).subperm).head
    ((S.frame.killed_pair S.sheaf h).of_iso
      (QSlot.perm _ (List.Perm.swap ..) ≪≫ QSlot.appendIso X [f] [seamCut i j E])) _) hg

omit S in
lemma Pair.Compares.rule {I P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {i j : I} (ij : i ≠ j) {E : Cut Seam} {u v : Pair E.val} {t : ℝ} {f g} (h : u.Compares v t f g) :
    FrameRule (seamCut i j E) (Adj.pin P i f h.nonneg) (Adj.pin P j g h.guards.nonneg) :=
  .costPin ij (p := pin' P _ h.nonneg) (q := pin' P _ h.guards.nonneg)
    ⟨_,_,rfl,rfl,h.nonneg,h.pin,h.guards⟩

omit S [Q.Additive] [PreservesFiniteLimits Q] in
private lemma low [Q.Additive] [PreservesFiniteLimits Q] {c : ℝ}
    (S : Sounder X Q c) {i j : I} (ij : i ≠ j)
    (E : Cut Seam) (d : T) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ f g : Pole, f.width ≤ -b → g.width ≤ -b →
      IsZero ((edge X Q i j E).obj (d + fee P i f + fee P j g)) := by
  obtain ⟨a,ha⟩ := S.frame.toInertia.eventual.lower_move [seamCut i j E] d
  let b := max 1 (max (a i) (a j))
  refine ⟨b, le_max_left .., fun f g hf hg => ?_⟩
  let r : I → P := -(unitVec i (ordinary P f) + unitVec j (ordinary P g))
  have e : d + fee P i f + fee P j g = d - Twist.rectangleHom r := by
    simp only [r, map_neg, map_add, sub_neg_eq_add, add_assoc]; rfl
  rw [e]
  refine Q.map_isZero ?_
  apply (S.regular (seamCut i j E)).Γ_zero
    (ha 0 Move.zero r {i,j} ?_) (by simp [ij])
  rintro k (rfl|rfl)
  all_goals simp [r,unitVec,ij,Ne.symm ij,RefinesPole.mass_ordinary]
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_neg.mpr hf)
  · exact ((le_max_right ..).trans (le_max_right ..)).trans (le_neg.mpr hg)

omit S [Q.Additive] [PreservesFiniteLimits Q] in
private lemma mono_left [Q.Additive] [PreservesFiniteLimits Q] {c : ℝ}
    (S : Sounder X Q c) {i j : I} (ij : i ≠ j)
    (E : Cut Seam) (d : T) (s : ℝ≥0) :
    Mono ((edge X Q i j E).map (stepR d (window p i s))) := by
  have h := ((S.regular_contact p ij E s).subperm (List.Perm.swap ..).subperm).head
  have := h.mono_map (stepR d (window p i s)) le_rfl
  exact (sections I C ⋙ Q).map_mono _

open Real
variable {B : ℝ}

omit S in
lemma pos_rev {t : TimeAxis} (h : 0 < (revCut E).val t) : 0 < E.val t⁻¹ := by
  rw [coe_revCut, Seam.toProfile_rev, Profile.transpose_apply] at h
  exact pos_of_mul_pos_right h (inv_pos.mpr t.R_pos).le

omit S in
lemma Bounded.rev_time (h : Bounded E.val B) (t : TimeAxis)
    (ht : 0 < (revCut E).val t) : t.R ≤ exp B :=
  exp_le_exp.mpr ((le_abs_self _).trans (by simpa using h.span _ (pos_rev ht)))

include ij

private lemma drop (d : T) {s t : ℝ≥0}
    (hr : FrameRule (seamCut j i (revCut E) : Cut T) (window p j s) (window p i t))
    (hz : IsZero ((edge X Q i j E).obj
      (d + fee P i (Pole.window p t) - fee P j (Pole.window p s)))) :
    IsZero ((edge X Q i j E).obj d) := by
  rw [seamCut_rev] at hr
  let g := (edge X Q i j E).map (stepR d (window p i t))
  have : Mono g := mono_left S ij E d t
  have hd : Through (edge X Q i j E) (window p i t) g := by
    simpa only [Category.id_comp] using Through.mk (F := edge X Q i j E) (p := window p i t)
      (by simp) (𝟙 _) (stepR d (window p i t))
  rw [IsZero.iff_id_eq_zero, ← cancel_mono g, Category.id_comp, zero_comp]
  exact (hd.rule S hr).vanishes hz

/-- Triangle vanishing with slope controlled by delays. -/
lemma vanishing (h : Bounded E.val B) (d : T) :
    ∃ b : ℝ, ∀ f g : Pole, 0 ≤ g.width → f.width + exp B * g.width ≤ -b →
      IsZero ((edge X Q i j E).obj (d + fee P i f + fee P j g)) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hp : 0 < log p.val := Phase.period_pos p
  obtain ⟨b,hb,hv⟩ := low S ij E d
  obtain ⟨M,hM⟩ := (revCut E).val.toProfile.bounded
  have hM' := (abs_nonneg _).trans (hM 1)
  refine ⟨b + exp B * (b + 2*M*log p.val), fun f g hg hfg => ?_⟩
  let s : ℝ≥0 := ⟨(g.width + b)/log p.val,
    div_nonneg (by linarith) hp.le⟩
  let t : ℝ≥0 := ⟨exp B * (s + 2*M), by positivity⟩
  refine drop S ij _ (rule_window p s t (revCut E) (exp_pos _).le hM' h.rev_time
    (fun x => (le_abs_self _).trans (hM x)) le_rfl ij.symm) ?_
  rw [add_right_comm, add_sub_assoc, ← map_sub, add_assoc d, ← map_add]
  have hs : s * log p.val = g.width + b := div_mul_cancel₀ _ hp.ne'
  have ht : t * log p.val = exp B * (g.width + b + 2*M*log p.val) := by
    change exp B * (s + 2*M) * _ = _
    rw [mul_assoc, add_mul, hs]
  apply hv
  · simp [Pole.window_eq,ht]; linarith
  · simp [Pole.window_eq,hs]

open Marker Filter

/-- Parameters at which diagonal forcing holds. -/
structure Funding (B d L : ℝ) (J : ℕ) : Prop where
  depth : 4 * B * exp B ≤ d
  room : 4 * d ≤ L
  save : L + exp B * L < J * (d / exp B)

/-- Fee for Taylor at one matched pair. -/
def price (P : Type) [AddCommGroup P] [Lattice P] [HasOrdinary P]
    (i j : I) (o : Ori) {F : Profile} (u : Pair F) : Twist I P Seam :=
  fee P i (o.basic u.a) + fee P j (o.basic u.b)

omit S ij in
lemma price_nonneg {I P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {i j : I} (o : Ori) {F : Profile} (u : Pair F) :
    0 ≤ price P i j o u :=
  add_nonneg (map_nonneg _ (o.basic_nonneg _)) (map_nonneg _ (o.basic_nonneg _))

omit S ij in
private lemma price_bound (o : Ori) (a : Qbar) (N : ℕ) :
    (o.basic (a + N)).width ≤
      o.aperture * (100 + hgt a + log 2) + o.aperture * log N := by
  rw [← mul_add, o.basic_width]
  refine mul_le_mul_of_nonneg_left ?_ o.aperture_pos.le
  have := hgt_add_le a N
  rw [hgt_natCast] at this
  linarith

variable {o : Ori} {d : ℝ} {J : ℕ}

lemma Funding.bridge (hf : Funding B d o.aperture J) (hE : Bounded E.val B)
    (u : Pair E.val) (p : Nat.Primes) (s : ℝ≥0) (D : T) :
    ∃ v : Pair E.val,
      (∃ G, u.Compares v d (Pole.window p s) G) ∧
      ∀ (Z : A) (z : Z ⟶ (edge X Q i j E).obj (D + price P i j o v)),
      (∀ k : Fin J, ∀ F G, (h : v.Compares (Pair.diag _ k.val) (2*d) F G) →
        Through (edge X Q i j E) (pin P i F h.nonneg) z) → z = 0 := by
  obtain ⟨b, hb⟩ := vanishing S ij hE D
  have hh : 2 * B * exp B ≤ d := by
    apply le_trans _ hf.depth
    have := hE.pos; gcongr; norm_num
  obtain ⟨c', hc⟩ := u.shift_diag hE hh J
  let fee₀ (a : Qbar) := o.aperture * (100 + hgt a + log 2)
  let K := fee₀ u.a + exp B * fee₀ u.b + c' + b
  have hK : ∀ᶠ N : ℕ in atTop, K ≤
      (J * (d / exp B) - (o.aperture + exp B * o.aperture)) * log N :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.mpr hf.save)).eventually (eventually_ge_atTop K)
  obtain ⟨n,h₁,h₂,R,hR,hw,hj⟩ := ((u.self_shift hE hf.depth p s).and
    ((tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt).eventually (hK.and hc))).exists
  refine ⟨_, h₁, fun Z z hz => ?_⟩
  choose G hG using hj
  apply (Through.sum (fun j => pin P i (R j) (hG j).nonneg)
    (fun _ _ h => edge_crt S i j E _ _ (hR h)) (fun k => hz k _ (G k) (hG k)) Finset.univ).vanishes
  have e (f : Fin J → Cut T) : (∑ i, f i).val = ∑ i, (f i).val :=
    map_sum (⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩ : Cut T →+ T) _ _
  simp only [e, val_pin, ← map_sum, price]
  rw [← add_assoc, add_sub_right_comm, add_sub_assoc, ← map_sub]
  refine hb _ _ (Pole.width_nonneg (o.basic_nonneg _)) ?_
  have hi := price_bound o u.a (p.val^n)
  have hj := mul_le_mul_of_nonneg_left (price_bound o u.b (p.val^n)) (exp_pos B).le
  rw [Pole.width_sub]
  dsimp only [Pair.shift] at hi hj ⊢
  dsimp [K,fee₀] at h₂
  linarith only [hi,hj,h₂,hw]

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
