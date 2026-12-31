module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Ribbon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstIndex
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-! # The tight-budget locking lemma

A sharp determinant inequality for one piece forces sharpness
for every subquotient in the chain. Then morphisms split into two
morphisms cost no extra, provided the images are transverse modulo
a well-specializing common part.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}

structure Panel (τ : PlaceTower) (F : GField) where
  n : ℕ
  inc : F ≤ τ.K n
  s : Finset (FinPlace (τ.K n))
  H : ℝ
  nn : 0 ≤ H

section
variable {C : Ac.{0}} [Abel C] {X Y : C}
  {f a b : Mor X Y} {T : Sb X} {A B : Sb Y}

private lemma switch_cap (e : f = a+b) (ha : a.push T ≤ A) (hb : b.push T ≤ B) :
    T ⊓ a.pull (A⊓B) = T ⊓ f.pull B := by
  subst f
  ext x
  simp only [Sb.mem_inf, Mor.mem_pull, Mor.add_apply]
  refine and_congr_right fun hx => ?_
  have h₁ : a x ∈ A := Mor.push_le_iff.mp ha hx
  have h₂ : b x ∈ B := Mor.push_le_iff.mp hb hx
  simp [h₁]
  exact ⟨fun h => B.add_mem h h₂,fun h => by simpa using B.sub_mem h h₂⟩

private lemma switch_fill (e : f = a+b) (ha : a.push T ≤ A) (hb : b.push T ≤ B)
    (full : A ≤ f.push T) :
    a.push T ⊔ A ⊓ B = A := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ ha]
  apply inf_eq_right.mpr
  exact full.trans (by
    rw [e]; exact (add_push ..).trans (sup_le_sup le_rfl hb))

private lemma split_rk [Measured C] {R K J : Sb X}
    (e : R ≤ T) (h : K ≤ J) (s : R ≤ J) :
    rk (T⊓K) ≤ rk (R⊓K) + (rk (T⊓J) - rk R) := by
  have g := rk_sup_add_rk_inf R (T⊓K)
  rw [← inf_assoc, inf_eq_left.mpr e] at g
  have : R ⊔ T⊓K ≤ T⊓J := sup_le (le_inf e s) (inf_le_inf le_rfl h)
  linarith [rk_mono this]
end

namespace Panel
variable (p : Panel τ F) {M : Press g τ}
  {X Y : (frame g).plan.rows} {f : Mor X Y} {D R : Sb (M.gen X)}
  {A B : Sb (M.gen Y)}

abbrev glass (v : FinPlace (τ.K p.n)) : Glass τ F := ⟨⟨_,p.inc,v⟩,0,p.H,p.nn⟩

def loss (f : Mor X Y) (D : Sb (M.gen X)) (B : Sb (M.gen Y)) : ℝ :=
  ∑ v ∈ p.s, v.toPlace.weight *
    (rk ((p.glass v).sp D ⊓ ((p.glass v).seg M f).pull ((p.glass v).sp B)) -
      rk ((p.glass v).sp (D ⊓ (M.gen.map f).pull B)))

lemma loss_bot (h : Sharp (M.gen.map f) D) :
    p.loss f D ⊥ = ∑ v ∈ p.s, v.toPlace.weight *
      rk ((p.glass v).sp D ⊓ ((p.glass v).seg M f).ker) := by
  unfold Sharp at h
  simp [loss,h]

lemma loss_split (h : Sharp (M.gen.map f) D) (e : R ≤ D) :
    p.loss f D ⊥ ≤ p.loss f R ⊥ + p.loss f D ((M.gen.map f).push R) := by
  rw [loss_bot p h, loss_bot p (h.mono e), loss, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_add,h.cap e]
  apply mul_le_mul_of_nonneg_left _ v.toPlace.weight_pos.le
  exact split_rk ((p.glass v).mono e)
    (by rw [← Mor.pull_bot]; exact Mor.pull_mono _ bot_le)
    (Mor.push_le_iff.mp ((p.glass v).push_le le_rfl))

lemma angle (pd : Paid M D) (pb : Paid M B) (pa : Paid M A) (pr : Paid M R)
    (sup : (M.gen.map f).push D ⊔ B = A)
    (cap : D ⊓ (M.gen.map f).pull B = R) :
    p.loss f D B ≤ fee M D + fee M B - fee M A - fee M R := by
  have h := (M.ar p.n).angle_map f D B p.s (fun _ => 0) (fun _ => p.H)
  simp_rw [AR.loss_eq_inf] at h
  change M.d X D + M.d Y B + ↑(p.loss f D B) ≤
    M.d Y ((M.gen.map f).push D ⊔ B) + M.d X (D ⊓ (M.gen.map f).pull B) at h
  rw [sup,cap,pd.eq,pb.eq,pa.eq,pr.eq] at h
  simp only [← EReal.coe_add,EReal.coe_le_coe_iff] at h
  linarith

structure Tight (f : Mor X Y) (D : Sb (M.gen X)) : Prop where
  sharp : Sharp (M.gen.map f) D
  paid : Paid M D
  full : fee M D - fee M ((M.gen.map f).push D) ≤ p.loss f D ⊥

lemma loss_le (pd : Paid M D) (sh : Sharp (M.gen.map f) D) :
    p.loss f D ⊥ ≤ fee M D - fee M ((M.gen.map f).push D) := by
  simpa using p.angle (f:=f) pd paid_bot (pd.push f) paid_bot (sup_bot_eq _)
    (by rw [Mor.pull_bot]; exact sh)

variable {p}

lemma Tight.loss_ge (d : p.Tight f D) (e : R ≤ D) (pr : Paid M R) :
    fee M D + fee M ((M.gen.map f).push R) - fee M ((M.gen.map f).push D) - fee M R ≤
      p.loss f D ((M.gen.map f).push R) := by
  linarith [p.loss_split d.sharp e,p.loss_le pr (d.sharp.mono e),d.full]

lemma Tight.sub (d : p.Tight f D) (e : R ≤ D) (pr : Paid M R) : p.Tight f R := by
  refine ⟨d.sharp.mono e,pr,?_⟩
  linarith [p.loss_split d.sharp e,d.full,p.angle d.paid (pr.push f) (d.paid.push f) pr
    (sup_eq_left.mpr ((M.gen.map f).push_mono e)) (d.sharp.cap e)]

lemma submod (pa : Paid M A) (pb : Paid M B)
    (ps : Paid M (A⊔B)) (pi : Paid M (A⊓B)) :
    fee M (A⊔B) + fee M (A⊓B) ≤ fee M A + fee M B := by
  have h := M.angle 0 _ A B ∅ (fun _ => 0) (fun _ => 0)
  rw [Finset.sum_empty,EReal.coe_zero,add_zero,pa.eq,pb.eq,ps.eq,pi.eq,
      ← EReal.coe_add, ← EReal.coe_add,EReal.coe_le_coe_iff] at h
  linarith

lemma Tight.lock {a b : Mor X Y} (d : p.Tight f D)
    (e : R ≤ D) (pr : Paid M R)
    (fill : (M.gen.map f).push D = A⊔B)
    (get : (M.gen.map f).push R = B)
    (pa : Paid M A) (pi : Paid M (A⊓B))
    (clean : ∀ r : Glass τ F, r.sp (A⊓B) = r.sp A ⊓ r.sp B)
    (sum : f = a+b)
    (ha : (M.gen.map a).push D ≤ A) (hb : (M.gen.map b).push D ≤ B) :
    fee M (A⊔B) + fee M (A⊓B) = fee M A + fee M B := by
  apply le_antisymm
  · exact submod pa (get ▸ pr.push f) (fill ▸ d.paid.push f) pi
  have map : M.gen.map f = M.gen.map a + M.gen.map b := by rw [sum,M.gen.map_add]
  have cap := switch_cap map ha hb
  have bill := d.loss_ge e pr
  rw [get,fill] at bill
  have cost := p.angle d.paid pi pa pr
    (switch_fill map ha hb (by rw [fill]; exact le_sup_left))
    (cap.trans (by rw [← get,d.sharp.cap e]))
  have eq : p.loss a D (A⊓B) = p.loss f D B := by
    unfold loss
    congr 1; ext v
    rw [cap, clean, switch_cap _ ((p.glass v).push_le ha) ((p.glass v).push_le hb)]
    rw [sum, Glass.seg_add]
  linarith

end Panel

variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
open Mixed Filter
variable {V : Width g} [Powered M] {f : Profile F.G}

lemma Ahead.mass_lt (hh : 0 ≤ h) (e : Ahead W F I h) :
    (profile c I h).mass < W.w := by
  rw [profile_mass,max_eq_left hh]
  exact (div_lt_iff₀ (by exact_mod_cast F.d_pos)).mpr e

lemma slot_paid (hf : f.Step) : Paid M (slot M W a f) := by
  have h : M.h (slot M W a f) < ⊤ := (power M).slot_fin hf
  unfold Engine.h at h
  intro e; simp [e] at h

lemma slot_affine (hf : f.Step) (hv : f.mass < V.w) (hw : f.mass < W.w) :
    fee M (slot M V a f) - fee M (slot M W a f) =
      (axes a).r F * f.moment * (V.w - W.w) := by
  have h := (power M).affine F (axes a) V W f hf hv hw
  change M.h (slot M V a f) = M.h (slot M W a f) + _ at h
  rw [(slot_paid hf).h,(slot_paid hf).h, ← EReal.coe_add,EReal.coe_eq_coe_iff] at h
  linarith

lemma rad_tight {q : Nat.Primes} {s : ℝ}
    (hf : f.Step) (hw : f.mass < W.w) (hop : Hop V.w W.w (Finsupp.single q s)) :
    ∃ p : Panel τ F,
      p.Tight (rad F (axes a) V W (Finsupp.single q s)) (slot M V a f) := by
  let i : Ix := Finsupp.single q s
  change Hop _ _ i at hop
  have hv := hw.trans_le (hop_le hop)
  obtain ⟨n,inc⟩ := τ.cofinal F
  have fit : f.mass + i.degree < V.w := by rwa [← lt_sub_iff_add_lt, hop.sub_degree]
  obtain ⟨H,hH,e⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr fun v : AbovePrime (τ.K n) q =>
    (power M).loss_eq (m:=axes a) inc v hf hop.nn fit.le)).exists
  let p : Panel τ F := ⟨n,inc, FinPlace.placesOver _ q,H,hH⟩
  have sh : Sharp (M.gen.map (rad F (axes a) V W i)) (slot M V a f) := by
    apply sharp_of_rank
    rw [rad_slot hf hop,slot_rank ⟨hf,hv.le⟩,slot_rank ⟨hf,hw.le⟩]
  refine ⟨p,sh,slot_paid hf,?_⟩
  have eq : V.w - W.w = i q := by rw [← hop.sub_degree]; simp [i]
  rw [p.loss_bot sh,rad_slot hf hop,slot_affine hf hv hw,eq,
      ← one_mul ((axes a).r F * _ * _), ← FinPlace.sum_weight_placesOver (τ.K n) q, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v vin
  apply mul_le_mul_of_nonneg_left _ v.toPlace.weight_pos.le
  rw [← e ⟨v,by simpa using vin⟩,Machine.loss]
  apply rk_mono
  rw [← M.rad_ker hop]
  exact inf_le_inf le_rfl ((M.ar n).sp_le_ker v _ _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
/-! # Small integral covering masks force fee modularity -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open LinearAlgebra.Langlands
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
open Mesh Filter Mixed
variable {V : Width g} {m : ℕ} {f q : Vec g → ℝ}

lemma via_array [Powered M] {b : Vec g} {A : Coeff F b a} {u : ℝ}
    (ha : Pos a) (hp : Over F P) (e : Fits W F I h) (p : Drop a h f)
    (eu : Fits W F I u) (hs : Safe A)
    (zero : ∀ j : Mesh.Grid g m, f (hi a j) < u → ∀ᶠ n in U.f,
      (A *ₜ Dmat F (actual c P) a *ₜ tr (cell F a j)) n = 0) :
    Deck.span M W (profile c I u) A ≤ stair M W a c I P m f := by
  have ov := actual_over hp c
  obtain ⟨Z,ht⟩ := ((safe_T ov ha).tall W).exists
  have had := hs.mul (safe_D ov ha)
  have cancel : A *ₜ Dmat F (actual c P) a *ₜ Tmat F (actual c P) a = A := by
    funext n; rw [cmul_assoc, cmul_apply, cmul_apply, DT ov, Matrix.mul_one]
  rw [← cancel, ← push_span eu.loaded had ht,
      ← (carry_T (c:=c) e ht).stair ha p]
  apply Mor.push_mono
  rw [stair_array ha (e.wider ht.1) p]
  apply array_test
  intro j
  change (M.gen.map (row Z Z (tr (cell F a j)))).push _ ≤ _
  rw [push_span (eu.wider ht.1).loaded had (tall_same (bound_tr cell_bound))]
  rcases lt_or_ge (f (hi a j)) u with lt | ge
  · rw [span_congr (A':=0) (zero j lt),span_zero]; exact bot_le
  · exact le_trans (span_le profile_step) (rect_mono le_rfl ge)

def Favours (m : ℕ) (q f : Vec g → ℝ) {n} (k : Slot a n) : Prop :=
  ∀ i : Mesh.Grid g m, Low k (hi a i) →
    ∃ j : Mesh.Grid g m, Low k (hi a j) ∧ q (hi a i) ≤ f (hi a j)

lemma favours_alt {n} (k : Slot a n) :
    Favours m (f⊔q) f k ∨ Favours m (f⊔q) q k := by
  unfold Favours
  by_cases h : ∀ i : Mesh.Grid g m, Low k (hi a i) →
    ∃ j : Mesh.Grid g m, Low k (hi a j) ∧ q (hi a i) ≤ f (hi a j)
  · left
    intro i hi'
    rcases le_total (q (hi a i)) (f (hi a i)) with e|e
    · exact ⟨_,hi',max_le le_rfl e⟩
    simpa only [Pi.sup_apply, sup_eq_right.mpr e] using h i hi'
  right
  push Not at h
  obtain ⟨j,hj,e⟩ := h
  intro i hi'
  rcases le_total (f (hi a i)) (q (hi a i)) with le|le
  · exact ⟨_,hi', max_le le le_rfl⟩
  exact ⟨_,hj,(max_le le_rfl le).trans (e i hi').le⟩

def CoverMask (P : Mark g) (s : (n : ℕ) → Set (Slot a n)) (A : Coeff F a a) : Prop :=
  ∀ᶠ n in U.f, BinaryJet.Covers (s n) ((Tmat F P a *ₜ A *ₜ Dmat F P a) n)

lemma mask_sends [Powered M] {A : Coeff F a a} {s}
    (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (pq : Drop a h q) (p : Drop a h f) (ht : Tall V W A)
    (mask : CoverMask (actual c P) s A)
    (fav : ∀ n, ∀ k ∈ s n, Favours m q f k) :
    (M.gen.map (row V W A)).push (stair M V a c I P m q) ≤ stair M W a c I P m f := by
  unfold stair
  rw [push_iSup]
  apply iSup_le
  intro i
  have d := hi_depth ha i
  have eu := pq.fits e d
  have hr := safe_R (actual_over hp c) d
  rw [tile_eq d.pos,push_span eu.loaded hr ht]
  apply via_array ha hp e p eu (hr.mul ht.safe)
  intro j lt
  filter_upwards [mask,eventually_all.mpr (low_iff ha j)] with n cover rules
  change ((padIn F a (hi a i) 0 *ₜ Tmat F (actual c P) a) *ₜ A *ₜ Dmat F (actual c P) a *ₜ tr (cell F a j)) n = 0
  rw [cmul_assoc _ _ A,cmul_assoc (padIn _ _ _ _)]
  let B := (Tmat F (actual c P) a *ₜ A *ₜ Dmat F (actual c P) a) n
  rw [cmul_apply, cmul_apply]
  change padIn F a (hi a i) 0 n * B * tr (cell F a j) n = 0
  apply Matrix.ext
  intro r t
  rw [Matrix.zero_apply,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : cell F a j n t y = 0
  · exact mul_eq_zero_of_right _ hy
  refine mul_eq_zero_of_left ?_ _
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : padIn F a (hi a i) 0 n r x = 0
  · exact mul_eq_zero_of_left hx _
  refine mul_eq_zero_of_right _ ?_
  by_contra hn
  obtain ⟨k,hk,kx,yk⟩ := cover x y hn
  have low := in_zero_iff.mp (ins_in hx)
  obtain ⟨l,hl,le⟩ := fav n k hk i (fun i => Nat.le_trans (kx i) (low i))
  have jl := (rules l y (ins_in hy)).mp (fun i => Nat.le_trans (yk i) (hl i))
  exact lt.not_ge (le.trans (p.anti (hi_depth ha j) (hi_depth ha l) (hi_mono ha jl)))

lemma eventually_get {α : Type*} {β : α → Type*} [∀ i, Nonempty (β i)]
    {r : ∀ i, β i → Prop} {l : Filter α}
    (e : ∀ᶠ i in l, ∃ x, r i x) : ∃ x : ∀ i, β i, ∀ᶠ i in l, r i (x i) :=
  ⟨fun i => Classical.epsilon (r i), e.mono fun _ => Classical.epsilon_spec⟩

lemma split_mask (ha : Pos a) (hp : Over F P) (cl : Classic P) {i : Ix} (hi : 0 ≤ i)
    (big : 2 * overhead P a ≤ i.degree) (s : (n : ℕ) → Set (Slot a n)) :
    ∃ A B : Coeff F a a, scalar F a i = A+B ∧ Bound A i.degree ∧ Bound B i.degree ∧
      CoverMask P s A ∧ CoverMask P (fun n => (s n)ᶜ) B := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let ψ := φ.comp (algebraMap (𝓞 F) F)
  obtain ⟨t,ht⟩ := bound_T hp ha
  obtain ⟨d,hd⟩ := bound_D hp ha
  obtain ⟨m,hm⟩ := OrdFrame.Gauge.axes (axes a)
  let x := (t.larger d).change (max_self _)
  obtain ⟨y,hy⟩ := (x.mul x).ascend (v:=i.degree) (by rwa [← two_mul])
  let z := OrdFrame.Gauge.ofWidth ((frame g).widthOf i hi)
  obtain ⟨q,hq⟩ := y.joint z
  let b := ((m.mul m).mul q).change (show _ = i.degree by ring)
  let R : ∀ n, Matrix (Slot a n) (Slot a n) (𝓞 F) := scalar F a i

  have e : ∀ᶠ n in (frame g).U.f, ∃ X : Matrix (Slot a n) (Slot a n) (𝓞 F),
      (∀ j k, house (X j k : F) ≤ b n) ∧
      BinaryJet.Covers (s n) (T F P a n * X * D F P a n) ∧
      BinaryJet.Covers (s n)ᶜ (T F P a n * (R n - X) * D F P a n) := by
    filter_upwards [ht,hd,hm] with n hn gn cn
    have hψ (v : 𝓞 F) : ‖ψ v‖ ≤ house (v : F) :=
      norm_le_pi_norm (fun f : (F →+* ℂ) => f v) φ
    obtain ⟨X,Y,sum,cX,cY,hX,_⟩ := masks_T hp cl (a:=a) (n:=n) ψ (x:=x n)
      (fun j k => (hψ _).trans ((hn j k).trans (le_max_left ..)))
      (fun j k => (hψ _).trans ((gn j k).trans (le_max_right ..)))
      (s n) (OrdFrame.factor i n)
    rw [natCast_zsmul] at sum
    have ry : R n - X = Y := sub_eq_iff_eq_add'.mpr sum.symm
    refine ⟨X,?_,cX,ry.symm ▸ cY⟩
    intro j k
    refine (pi_norm_le_iff_of_nonneg (b.pos n).le).mpr fun f =>
      (hX (f.comp (algebraMap (𝓞 F) F)) j k).trans ?_
    rw [pow_two, Int.cast_natCast, abs_of_nonneg (by positivity), add_comm]
    have hn' : x n * x n + z n ≤ q n := (add_le_add (hy n) le_rfl).trans (hq n)
    rw [Nat.card_eq_fintype_card] at cn
    have := x.pos n
    exact mul_le_mul (mul_le_mul cn cn (by positivity) (m.pos n).le)
      hn' (add_nonneg (by positivity) (z.pos n).le) (mul_self_nonneg _)
  obtain ⟨A,hA⟩ := eventually_get e
  have bA : Bound (show Coeff F a a from A) i.degree := ⟨b,hA.mono fun _ => And.left⟩
  exact ⟨A,R-A,(add_sub_cancel ..).symm,bA,(bound_scalar hi).sub bA,
    hA.mono (fun _ h => h.2.1),hA.mono (fun _ h => h.2.2)⟩

lemma Glass.sp_inf {Z : (frame g).plan.rows} (r : Glass τ F)
    {x y : Sb (M.gen Z)} (e : r.sp (x⊔y) = r.sp x ⊔ r.sp y) :
    r.sp (x⊓y) = r.sp x ⊓ r.sp y := by
  refine eq_rank (le_inf (r.mono inf_le_left) (r.mono inf_le_right)) ?_
  have h := rk_sup_add_rk_inf (r.sp x) (r.sp y)
  rw [← e,r.rk_sp,r.rk_sp,r.rk_sp,← mul_add,← rk_sup_add_rk_inf,mul_add] at h
  rw [r.rk_sp]
  exact (add_left_cancel h).le

variable [Issued M]

lemma basin_paid (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    {x} (hx : x ∈ basin M W a c I P h) : Paid M x := by
  obtain ⟨f,p,rfl⟩ := hx
  exact low_paid ha hp e p

lemma stair_paid (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) : Paid M (stair M W a c I P m f) :=
  basin_paid ha hp e (stair_basin ha hp e p m)

set_option backward.isDefEq.respectTransparency.types false in
lemma stair_modular (ha : Pos a) (hp : Over F P) (cl : Classic P) (hh : 0 ≤ h)
    (e : Ahead W F I h) (p : Drop a h f) (pq : Drop a h q) :
    fee M (stair M W a c I P m (f⊔q)) + fee M (stair M W a c I P m (f⊓q)) =
      fee M (stair M W a c I P m f) + fee M (stair M W a c I P m q) := by
  let i : Ix := Finsupp.single ⟨2,Nat.prime_two⟩ (max (2 * overhead (actual c P) a) 0)
  have hi : 0 ≤ i := Finsupp.single_nonneg.mpr (le_max_right ..)
  obtain ⟨V,hv⟩ := widen W (Ix.degree_nonneg hi)
  have hop : Hop V.w W.w i := ⟨hi,W.nonneg, by rw [hv]; ring⟩
  have vw : i.degree = V.w - W.w := by rw [hv]; ring
  obtain ⟨l,t⟩ := rad_tight (M:=M) (a:=a) profile_step (e.mass_lt (c:=c) hh) hop
  let s (n) : Set (Slot a n) := {k | Favours m (f⊔q) f k}
  obtain ⟨A,B,sum,ba,bb,ma,mb⟩ := split_mask ha (actual_over hp c) (actual_classic cl c) hi (by simp [i]) s
  have ps := p.sup pq
  have ew := e.fits
  have ev := ew.wider (hop_le hop)
  have carry := carry_rad (M:=M) (a:=a) (c:=c) hp ew hop
  have t' := t.sub (stair_rect (m:=m) (P:=P) ha ps) (stair_paid ha hp ev ps)
  rw [stair_sup,stair_inf ha hp ew p pq]
  refine t'.lock (a:=row V W A) (b:=row V W B) ?_ (stair_paid ha hp ev pq)
    ((carry.stair ha ps).trans stair_sup) (carry.stair ha pq)
    (stair_paid ha hp ew p) ?_
    (fun r => r.sp_inf (sp_stair_sup r ha hp ew p pq)) ?_ ?_ ?_
  · rw [stair_sup]; exact le_sup_right
  · rw [← stair_inf ha hp ew p pq]; exact stair_paid ha hp ew (p.inf pq)
  · rw [rad_eq,sum,map_add]
  · exact mask_sends ha hp ew ps p ⟨hop_le hop, vw ▸ ba⟩ ma (fun _ _ h => h)
  · exact mask_sends ha hp ew ps pq ⟨hop_le hop, vw ▸ bb⟩ mb
      (fun _ k h => (favours_alt k).resolve_left h)

lemma basin_modular (ha : Pos a) (hp : Over F P) (cl : Classic P) (hh : 0 ≤ h)
    (e : Room W F I a P h)
    {x y} (hx : x ∈ basin M W a c I P h) (hy : y ∈ basin M W a c I P h) :
    fee M (x⊔y) + fee M (x⊓y) = fee M x + fee M y := by
  obtain ⟨f,p,rfl⟩ := hx
  obtain ⟨q,pq,rfl⟩ := hy
  rw [← low_sup, ← low_inf ha hp (e.ahead ha).fits p pq]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((fee_limit ha hp hh e (p.sup pq)).add (fee_limit ha hp hh e (p.inf pq)))
    ((fee_limit ha hp hh e p).add (fee_limit ha hp hh e pq))
    (.of_forall fun _ => stair_modular ha hp cl hh (e.ahead ha) p pq)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
