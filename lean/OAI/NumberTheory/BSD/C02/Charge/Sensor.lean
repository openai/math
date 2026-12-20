module

public import OAI.NumberTheory.BSD.C02.Charge.Consume
import OAI.NumberTheory.RankCircuits.W.Depth

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Cart.Engine

open RankCircuits Spectrum Momentum
open Sampler Bell
open Filter MeasureTheory
open scoped Topology Pointwise NumberField RealInnerProductSpace

variable {p : Nat.Primes} {α β σ τ : Type}

section

variable {A : Type} [CommRing A] [Algebra (Cp p) A]
  {b c e : Bell p A}

lemma le_iff_absorbs (hb : b.Stock) : c ≤ b ↔ b.Absorbs c :=
  ⟨hb.absorbs.mono, fun h => le_trans (le_mul_of_one_le_left' hb.pos) h.le⟩

lemma absorbs_mul (hc : 1 ≤ c) (he : 1 ≤ e) :
    b.Absorbs (c * e) ↔ b.Absorbs c ∧ b.Absorbs e :=
  ⟨fun h => ⟨h.mono (le_mul_of_one_le_right' he), h.mono (le_mul_of_one_le_left' hc)⟩,
    fun h => h.1.mul h.2⟩

lemma absorbs_of_factor (hc : 1 ≤ c) (h : b.Absorbs c) :
    b.Absorbs (c * e) ↔ b.Absorbs e :=
  ⟨fun i => i.mono (le_mul_of_one_le_left' hc), h.mul⟩

lemma absorbs_prod {ι : Type*} {s : Finset ι} {X : ι → Bell p A}
    (hx : ∀ i ∈ s, 1 ≤ X i) :
    b.Absorbs (∏ i ∈ s, X i) ↔ ∀ i ∈ s, b.Absorbs (X i) :=
  ⟨fun h _ i => h.mono (Finset.single_le_prod hx i), Absorbs.prod⟩

lemma covers_mul (hb : b.Stock) (hc : 1 ≤ c) (he : 1 ≤ e) :
    c * e ≤ b ↔ c ≤ b ∧ e ≤ b := by
  simp only [le_iff_absorbs hb]
  exact absorbs_mul hc he

lemma covers_prod {ι : Type*} {s : Finset ι} {X : ι → Bell p A}
    (hb : b.Stock) (hx : ∀ i ∈ s, 1 ≤ X i) :
    (∏ i ∈ s, X i) ≤ b ↔ ∀ i ∈ s, X i ≤ b := by
  simp only [le_iff_absorbs hb]
  exact absorbs_prod hx

end

/-- A common hypothesis (e.g. of two bells to be compared). -/
structure Carries (x : Plane) (s : α → σ) (b : Bell p (α → Cp p)) : Prop where
  stock : b.Stock
  covers : record p s (loc x) ≤ b

lemma carries_record (p : Nat.Primes) [Finite α] (x : Plane) (s : α → σ) :
    Carries x s (record p s (loc x)) :=
  ⟨stock_record .., le_rfl⟩

variable {x y : Plane} {s : α → σ} {f : α → Ainf p}
    {b c : Bell p (α → Cp p)}

namespace Carries

lemma pos (h : Carries x s b) : 1 ≤ b := h.stock.pos

lemma mono (h : Carries x s b) (e : b ≤ c) (i : c.Stock) : Carries x s c :=
  ⟨i,h.covers.trans e⟩

lemma mul_right (h : Carries x s b) (hc : c.Stock) : Carries x s (b * c) :=
  h.mono (le_mul_of_one_le_right' hc.pos) (h.stock.mul hc)

lemma mul_left (h : Carries x s b) (hc : c.Stock) : Carries x s (c * b) :=
  mul_comm b c ▸ h.mul_right hc

lemma pair {t : α → τ} (h : Carries x s b) (hc : Carries x t c) :
    Carries x (fun a => (s a, t a)) (b * c) :=
  ⟨h.stock.mul hc.stock, (record_pair ..).le.trans (mul_le_mul' h.covers hc.covers)⟩

lemma eq_of (h : Carries x s b) (hc : Carries x s c)
    (test : ∀ z, Carries x s z → (b ≤ z ↔ c ≤ z)) :
    b = c :=
  le_antisymm ((test c hc).mpr le_rfl) ((test b h).mp le_rfl)

variable [Finite α]

lemma change {t : α → τ} (h : Carries x s b)
    (i : ∀ a a', s a = s a' → t a = t a') :
    Carries x t b :=
  ⟨h.stock,(record_le _ _ i).trans h.covers⟩

lemma retains (h : Carries x s b) :
    b.Retains x (pullAlg _ (Set.rangeFactorization s)) := by
  have j : Carries x (Set.rangeFactorization s) b :=
    h.change (fun _ _ e => Subtype.ext e)
  exact (le_iff_absorbs h.stock).mp j.covers

@[expose] def world [Timbre] (h : Carries x s b) : World scene p (Set.range s) :=
  b.world x _ h.retains

end Carries

variable {j : ℤ} {d d' : ℝ}

lemma picked_ok (p : Nat.Primes) (d) : Eligible p (picked p d) d := by
  have h : ∃ j, Eligible p j d := W.exists_bound p d
  rw [picked, dite_eq_left h]
  exact h.choose_spec

lemma Eligible.mono (h : Eligible p j d) (e : d' ≤ d) : Eligible p j d' :=
  le_trans (mul_le_mul_of_nonneg_left e (Model.scale_pos p j).le) h

open W Timbre

private abbrev dil (p : Nat.Primes) (j : ℤ) := (p.val : ℝ)^j

private abbrev zone (p : Nat.Primes) (U : Pane) (j : ℤ) :=
  U.scale (Model.scale_pos p j)

private def readout (f : α → Ainf p) (U : Pane) (i : ℕ) (j : ℤ) : Word scene (Cp p) α :=
  (WLabel.sensorWord p baseFrame U.U U.cell i j).map f

private def scan (f : α → Ainf p) (U : Pane) (i : ℕ) (j : ℤ) : Word scene (Cp p) α :=
  .cut baseFrame _ (zone p U j).cell (readout f U i j)

private lemma scan_eval (w : World scene p α)
    (f : α → Ainf p) (U : Pane) (i : ℕ) (j : ℤ) :
    w.x.eval (scan f U i j) = ghost j (D^[i] (w.proj baseFrame U.U f)) := by
  have a : w.x.eval (readout f U i j) = ghost j (D^[i] (w.proj baseFrame U.U f)) := by
    have v := WLabel.eval_word p (w.map f) baseFrame U.U U.cell i j
    rw [World.proj_map] at v
    rw [readout, ← w.x.eval_map]
    exact v
  have s : w.M.wact.e baseFrame U.U (D^[i] (w.proj baseFrame U.U f)) =
      D^[i] (w.proj baseFrame U.U f) := by
    clear a
    induction i with
    | zero => exact w.M.wact.idempotent baseFrame U.cell _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact w.M.D_support baseFrame U.cell ih

  rw [scan,Model.Symbol.eval,a]
  exact (w.M.ghost_e baseFrame U.cell _ _).symm.trans (congrArg _ s)

variable {k : ℕ} {U : Pane}

private lemma deep_scan {w : World scene p α} (hj : Eligible p j d) :
    Deep k d (w.proj baseFrame U.U f) ↔
      ∀ i ∈ Finset.range k, w.N (scan f U i j) ≤ Real.exp (-(dil p j * d)) := by
  simp only [Finset.mem_range,World.N,scan_eval]
  exact deep_ghost hj

lemma eventually_deep {w : World scene p α}
    (h : Deep k d (w.proj baseFrame U.U f)) (e : d' < d) :
    ∀ᶠ N in 𝓝 w.N, ∀ z : World scene p α, z.N = N →
      Deep k d' (z.proj baseFrame U.U f) := by
  let j := picked p d
  have hj := picked_ok p d
  have g : ∀ᶠ N in 𝓝 w.N,
      ∀ i ∈ Finset.range k, N (scan f U i j) ≤ Real.exp (-(dil p j * d')) := by
    rw [eventually_all_finset]
    intro i hi
    have t : Tendsto (fun N => N (scan f U i j)) (𝓝 w.N) (𝓝 (w.N (scan f U i j))) :=
      (continuous_apply _).continuousAt
    refine t.eventually (p := fun y => y ≤ _) ?_
    exact ge_mem_nhds (((deep_scan hj).mp h i hi).trans_lt
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left e (Model.scale_pos p j)))))
  filter_upwards [g] with N n z rfl
  exact (deep_scan (hj.mono e.le)).mpr n

variable [Timbre]

private lemma digitsAt_succ (x : Plane) (f : α → Ainf p) (k U d j) :
    digitsAt x f (k+1) U d j = digitsAt x f k U d j * request x f U k j d := by
  rw [digitsAt,digitsAt,Finset.prod_range_succ,← mul_assoc]

section Retained

variable {A : Type} [CommRing A] [Algebra (Cp p) A]
  {e : Bell p A} {φ : (α → Cp p) →ₐ[Cp p] A}

lemma one_request (x : Plane) (f : α → Ainf p) (U i j d) :
    1 ≤ request x f U i j d :=
  test_pos ..

private lemma send_request (φ : (α → Cp p) →ₐ[Cp p] A) (x : Plane) (f : α → Ainf p)
    (U i j d) :
    send φ (request x f U i j d) =
    test p x (.cut baseFrame _ (zone p U j).cell (Term.ofWord φ (readout f U i j)))
      (dil p j * d) := by
  rw [request, send_test, Term.map, sensor, Term.map_ofWord, readout, Term.ofWord_map]
  rfl

variable [Finite α]

private lemma scan_world (h : e.Retains x φ) (f : α → Ainf p) (U i j) :
    (e.world x φ h).N (scan f U i j) =
      ‖(model e x).act.e baseFrame (zone p U j).U
        (play e x (Term.ofWord φ (readout f U i j)))‖ := by
  rw [World.N, scan, Model.Symbol.eval, world_eval]
  rfl

private lemma absorbs_request (h : e.Retains x φ) {i : ℕ} :
    e.Absorbs (send φ (request x f U i j d)) ↔
      (e.world x φ h).N (scan f U i j) ≤ Real.exp (-(dil p j * d)) := by
  rw [send_request, scan_world]
  exact absorbs_test_cut_iff (h.term_live _) baseFrame _ (zone p U j).away _

private lemma absorbs_digitsAt (h : e.Retains x φ) (hj : Eligible p j d) :
    e.Absorbs (send φ (digitsAt x f k U d j)) ↔
      Deep k d ((e.world x φ h).proj baseFrame U.U f) := by
  rw [digitsAt, map_mul, map_prod,
    absorbs_of_factor (((stock_record ..).send φ).pos) (h.obs f), deep_scan hj, absorbs_prod]
  · exact forall₂_congr fun _ _ => absorbs_request h
  · exact fun _ _ => (map_one (send φ)).ge.trans ((send φ).monotone' (one_request ..))

/-- Correctness of digit-cell semantics. -/
theorem absorbs_digits (h : e.Retains x φ) :
    e.Absorbs (send φ ((digits x f k).atCell U d)) ↔
      Deep k d ((e.world x φ h).proj baseFrame U.U f) :=
  absorbs_digitsAt h (picked_ok p d)

theorem deep_transport (hx : e.Retains x φ) (hy : e.Retains y φ)
    (g : ∀ q ∈ U.U, d' ≤ d + ⟪x-y,q⟫)
    (h : Deep k d ((e.world x φ hx).proj baseFrame U.U f)) :
    Deep k d' ((e.world y φ hy).proj baseFrame U.U f) := by
  let j := picked p (max d d')
  have hj : Eligible p j (max d d') := picked_ok ..
  rw [deep_scan (hj.mono (le_max_left ..))] at h
  rw [deep_scan (hj.mono (le_max_right ..))]
  simp only [scan_world] at h ⊢
  intro i hi
  let loss := dil p j * (d-d')

  have r : ∀ q ∈ (zone p U j).U, ⟪y-x,q⟫ ≤ loss := by
    rintro _ ⟨q,hq,rfl⟩
    rw [real_inner_smul_right, ← neg_sub x y, inner_neg_left]
    exact mul_le_mul_of_nonneg_left (by linarith [g q hq]) (Model.scale_pos p j).le
  refine (transport (hx.term_live _) (hy.term_live _) baseFrame
    (zone p U j).cell (y-x) rfl r).trans ?_
  refine (mul_le_mul_of_nonneg_left (h i hi) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg _ (by unfold loss; ring))

/-- Upgrade the last digit. In the chosen compilation of the target
action, all sensors except the last are already paid for; the last one
can be upgraded at the stated cost. -/
private lemma upgrade (h : e.Retains x φ)
    (hd : d ≤ d')
    (prev : Deep k d' ((e.world x φ h).proj baseFrame U.U f))
    (now : Deep (k+1) d ((e.world x φ h).proj baseFrame U.U f)) :
    Budget e (e * send φ ((digits x f (k+1)).atCell U d')) ((d'-d) * U.mass) := by
  let j := picked p d'
  have hj : Eligible p j d' := picked_ok ..
  change Budget e (e * send φ (digitsAt x f (k+1) U d' j)) _
  rw [digitsAt_succ, map_mul, ← mul_assoc]
  let old := (absorbs_digitsAt h hj).mpr prev
  apply Budget.right _ (mul_le_mul_left old.le _)
  rw [send_request]
  have n := (deep_scan (hj.mono hd)).mp now k (Finset.mem_range.mpr k.lt_succ_self)
  rw [scan_world] at n
  refine Budget.mono (test_cost (h.term_live _) _ _ (zone p U j).away n _) ?_

  change (zone p U j).mass * _ ≤ _
  rw [← mul_sub, max_eq_left (mul_nonneg (Model.scale_pos p j).le (sub_nonneg.mpr hd)),
    ← mul_assoc, mul_comm (zone p U j).mass, Pane.mul_mass_scale, mul_comm]

private lemma stock_request (h : e.Retains x φ) (stock : e.Stock) (f : α → Ainf p) (U i j d) :
    (e * send φ (request x f U i j d)).Stock := by
  rw [send_request]
  apply stock_mul_test stock
  exact h.term_live _

end Retained

private lemma pull_request (g : β → α) (x : Plane) (f : α → Ainf p) (U i j d) :
    Bell.pull p g (request x f U i j d) = request x (f ∘ g) U i j d := by
  rw [Bell.pull, request, request, send_test, Term.map, sensor, sensor, Term.map_ofWord]
  rfl

private lemma pull_digitsAt (g : β → α) (x : Plane) (f : α → Ainf p) (k U d j) :
    Bell.pull p g (digitsAt x f k U d j) = digitsAt x (f ∘ g) k U d j := by
  simp only [digitsAt,map_mul,pull_record,map_prod,pull_request]

abbrev dc (x : Plane) (f : α → Ainf p) (k : ℕ) (U : Pane) (d : ℝ) :=
  (digits x f k).atCell U d

lemma pull_dc (g : β → α) (x : Plane) (f : α → Ainf p) (k U d) :
    Bell.pull p g (dc x f k U d) = dc x (f ∘ g) k U d :=
  pull_digitsAt ..

lemma slide_dc (t x : Plane) (f : α → Ainf p) (k U d) :
    slide t (dc x f k U d) = dc (x+t) f k U d := by
  simp only [dc,digits,digitsAt,map_mul,slide_record,shift_loc,map_prod,request,slide_test]

variable [Finite α]

private lemma carries_digitsAt (x : Plane) (f : α → Ainf p) (k U d j) :
    Carries x f (digitsAt x f k U d j) := by
  induction k with
  | zero =>
    simpa [digitsAt] using carries_record p x f
  | succ k ih =>
    rw [digitsAt_succ]
    refine ih.mono (le_mul_of_one_le_right' (one_request ..)) ?_
    have a := stock_request ih.retains ih.stock Subtype.val U k j d
    rw [← Bell.pull, pull_request] at a
    exact a

lemma carries_dc (x : Plane) (f : α → Ainf p) (k U d) :
    Carries x f (dc x f k U d) :=
  carries_digitsAt ..

private lemma test_digitsAt (h : Carries x s b)
    (g : σ → Ainf p) (hj : Eligible p j d) :
    digitsAt x (g ∘ s) k U d j ≤ b ↔
      Deep k d (h.world.proj baseFrame U.U (g ∘ Subtype.val)) := by
  rw [le_iff_absorbs h.stock]
  exact (iff_of_eq (congrArg b.Absorbs
    (pull_digitsAt (Set.rangeFactorization s) x (g ∘ Subtype.val) k U d j).symm)).trans
    (absorbs_digitsAt h.retains hj)

/-- In a stock already paying for a symbol, characterize when a digit
test is covered. -/
lemma Carries.d_iff (h : Carries x s b) (g : σ → Ainf p) :
    dc x (g ∘ s) k U d ≤ b ↔
      Deep k d (h.world.proj baseFrame U.U (g ∘ Subtype.val)) :=
  test_digitsAt h g (picked_ok ..)

lemma Carries.d_self (h : Carries x f b) :
    dc x f k U d ≤ b ↔
      Deep k d (h.world.proj baseFrame U.U Subtype.val) :=
  h.d_iff id

/-- Any eligible compilation agrees. -/
lemma digitsAt_eq (hj : Eligible p j d) :
    digitsAt x f k U d j = dc x f k U d := by
  apply (carries_digitsAt ..).eq_of (carries_dc ..)
  intro b h
  exact (test_digitsAt h id hj).trans h.d_self.symm

/-- Upgrade cost (through k+1 digits), given target depth already
through k digits. -/
theorem dc_upgrade
    (hb : b.Stock) (hd : d ≤ d')
    (prev : dc x f k U d' ≤ b)
    (now : dc x f (k+1) U d ≤ b) :
    Budget b (dc x f (k+1) U d') ((d'-d) * U.mass) := by
  have h := (carries_dc ..).mono prev hb
  have i := upgrade h.retains hd (h.d_self.mp prev) (h.d_self.mp now)
  rw [← Bell.pull, ← dc, pull_dc] at i
  exact i.right (le_mul_of_one_le_left' hb.pos)

/-! ## Digit-cell laws -/

section World

omit [Timbre] [Finite α]

private lemma proj_def (w : World scene p α) (T : Set Plane) (f : α → Ainf p) :
    w.proj baseFrame T f = w.M.wact.e baseFrame T (w.x.wval f) := rfl

private lemma proj_sub {w : World scene p α} {V : Pane}
    (sub : V.U ⊆ U.U) (h : Deep k d (w.proj baseFrame U.U f)) :
    Deep k d (w.proj baseFrame V.U f) := by
  have eq : w.M.wact.e baseFrame V.U (w.proj baseFrame U.U f) =
      w.proj baseFrame V.U f := by
    rw [proj_def, w.M.wact.inter _ V.cell U.cell, Set.inter_eq_left.mpr sub]
    rfl
  rw [← eq]
  -- cf. Model.deep_e
  exact h.apply (w.M.wact.e baseFrame V.U).toAddMonoidHom fun _ _ => by
    rw [← w.M.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def]
    exact (w.M.wact.e baseFrame V.U).map_smul _ _

private lemma proj_cut {w : World scene p α} {v : Plane} (hv : v ≠ 0) (c : ℝ) :
    Deep k d (w.proj baseFrame U.U f) ↔
      Deep k d (w.proj baseFrame (U.left v c).U f) ∧
      Deep k d (w.proj baseFrame (U.left (-v) (-c)).U f) := by
  refine ⟨fun h => ⟨proj_sub Set.inter_subset_left h, proj_sub Set.inter_subset_left h⟩,
    fun h => ?_⟩
  have cut : IsCut U.U v c := ⟨U.cell, hv, fun z => (U.away z).elim⟩
  rw [proj_def, ← w.M.wact.cut baseFrame cut]
  exact h.1.add h.2

private lemma proj_const (w : World scene p α) (U : Pane) (r : Ainf p) :
    w.proj baseFrame U.U (fun _ => r) = 0 := by
  have e : (fun _ : α => r) = r • (1 : α → Ainf p) := by ext; simp
  rw [e, map_smul, proj_def, map_one,
    w.M.wact.one_zero baseFrame U.cell U.away, smul_zero]

private lemma proj_dvd (w : World scene p α)
    (h : ∀ a, (p.val : Ainf p)^k ∣ f a) :
    Deep k d (w.proj baseFrame U.U f) := by
  choose g hg using h
  have e : f = ((p.val : Ainf p)^k) • g := funext hg
  rw [e, map_smul, Algebra.smul_def, map_pow, map_natCast]
  exact deep_of_p_pow_dvd (dvd_mul_right ..)

private lemma proj_frob (w : World scene p α) (i : ℤ) :
    Deep k d (w.proj baseFrame (zone p U i).U f) ↔
    Deep k ((p.val : ℝ)^(-i) * d) (w.proj baseFrame U.U (fun a => phi (-i) (f a))) := by
  rw [← deep_phi (-i), proj_def, Model.phi_e _ baseFrame (zone p U i).cell,
    Model.Symbol.phi_wval, show (zone p U i).U = (p.val : ℝ)^i • U.U from rfl,
    smul_smul, zpow_neg, inv_mul_cancel₀ (Model.scale_pos p i).ne', one_smul]
  rfl

end World

lemma dc_cut {v : Plane} (hv : v ≠ 0) (r : ℝ) :
    dc x f k U d = dc x f k (U.left v r) d * dc x f k (U.left (-v) (-r)) d := by
  apply (carries_dc ..).eq_of ((carries_dc ..).mul_right (carries_dc ..).stock)
  intro z h
  rw [covers_mul h.stock (carries_dc ..).pos (carries_dc ..).pos,
    h.d_self, h.d_self, h.d_self]
  exact proj_cut hv r

lemma dc_free (h : ∀ w : World scene p (Set.range f),
    Deep k d (w.proj baseFrame U.U Subtype.val)) :
    dc x f k U d = record p f (loc x) :=
  le_antisymm ((carries_record p x f).d_self.mpr (h _)) (carries_dc ..).covers

lemma dc_dvd (h : ∀ a, (p.val : Ainf p)^k ∣ f a) :
    dc x f k U d = record p f (loc x) := by
  apply dc_free
  intro w
  apply proj_dvd
  rintro ⟨_,a,rfl⟩
  exact h a

lemma dc_const (r : Ainf p) :
    dc x (fun _ : α => r) k U d = record p (fun _ => r) (loc x) := by
  apply dc_free
  intro w
  have e : (Subtype.val : Set.range (fun _ : α => r) → Ainf p) = fun _ => r := by
    funext v; exact v.property.choose_spec.symm
  rw [e, proj_const]
  exact deep_zero

lemma dc_zero_order : dc x f 0 U d = record p f (loc x) :=
  dc_free (fun _ => deep_empty)

lemma dc_weaken {l : ℕ} (e : l ≤ k) : dc x f l U d ≤ dc x f k U d := by
  have h := carries_dc x f k U d
  exact h.d_self.mpr ((h.d_self.mp le_rfl).shorten e)

lemma dc_mono (e : d ≤ d') : dc x f k U d ≤ dc x f k U d' := by
  have h := carries_dc x f k U d'
  exact h.d_self.mpr ((h.d_self.mp le_rfl).mono e)

lemma dc_nonpos (e : d ≤ 0) : dc x f k U d = record p f (loc x) :=
  dc_free (fun _ => deep_nonpos e)

lemma dc_posPart (x : Plane) (f : α → Ainf p) (k U d) :
    dc x f k U d⁺ = dc x f k U d := by
  rcases le_total d 0 with h|h
  · rw [dc_nonpos h, posPart_eq_zero.mpr h, dc_nonpos le_rfl]
  · rw [posPart_eq_self.mpr h]

lemma dc_empty : dc x f k .empty d = record p f (loc x) := by
  apply dc_free
  intro w
  rw [proj_def, show Pane.empty.U = ∅ from rfl, w.M.wact.empty]
  exact deep_zero

lemma dc_mul (r : Ainf p) :
    dc x (fun a => r * f a) k U d ≤ dc x f k U d := by
  have h := carries_dc x f k U d
  apply (h.d_iff (r * ·)).mpr
  change Deep k d (h.world.proj _ _ (r • Subtype.val))
  rw [map_smul, Algebra.smul_def]
  exact (h.d_self.mp le_rfl).mul_left _

lemma dc_add {g : α → Ainf p} :
    dc x (f + g) k U d ≤ dc x f k U d * dc x g k U d := by
  have a := carries_dc x f k U d
  have b := carries_dc x g k U d
  have h := a.pair b
  apply (h.d_iff fun t => t.1 + t.2).mpr
  change Deep k d (h.world.proj _ _ ((Prod.fst ∘ Subtype.val) + (Prod.snd ∘ Subtype.val)))
  rw [map_add]
  exact ((h.d_iff Prod.fst).mp (le_mul_of_one_le_right' b.pos)).add
    ((h.d_iff Prod.snd).mp (le_mul_of_one_le_left' a.pos))

lemma dc_transport (g : ∀ q ∈ U.U, d' ≤ d + ⟪x-y,q⟫) :
    dc y f k U d' ≤ dc x f k U d * record p f (loc y) := by
  have a := carries_dc x f k U d
  have b := carries_record p y f
  have hx := a.mul_right b.stock
  have hy := b.mul_left a.stock
  apply hy.d_self.mpr
  exact deep_transport hx.retains hy.retains g (hx.d_self.mp (le_mul_of_one_le_right' b.pos))

lemma dc_frob (i : ℤ) :
    dc x f k (U.scale (Model.scale_pos p i)) d =
    dc x (phi (-i) ∘ f) k U ((p.val : ℝ)^(-i) * d) := by
  refine (carries_dc ..).eq_of ((carries_dc ..).change
    (fun _ _ h => (phi (-i)).injective h)) ?_
  intro z h
  rw [h.d_self, h.d_iff]
  exact proj_frob h.world i

private lemma dc_tail_aux (hb : b.Stock) (hd : d ≤ d')
    (prev : dc x f k U d' ≤ b) {l : ℕ} (now : dc x f l U d ≤ b) :
    Budget b (dc x f l U d') (((l-k : ℕ) : ℝ) * (d'-d) * U.mass) := by
  rcases le_total l k with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, zero_mul]
    exact Budget.zero.mpr ((dc_weaken h).trans prev)
  induction l, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul]
    exact Budget.zero.mpr prev
  | succ l hl ih =>
    have s := (carries_dc x f l U d').stock
    rw [Nat.succ_sub hl, Nat.cast_succ, add_mul, one_mul, add_mul]
    apply ((ih ((dc_weaken l.le_succ).trans now)).adjoin hb).trans
    exact dc_upgrade (hb.mul s) hd (le_mul_of_one_le_left' hb.pos)
      (now.trans (le_mul_of_one_le_right' s.pos))

theorem dc_tail (hb : b.Stock)
    (prev : dc x f k U d' ≤ b) {l : ℕ} (now : dc x f l U d ≤ b) :
    Budget b (dc x f l U d') (((l-k : ℕ) : ℝ) * (d'⁺-d⁺)⁺ * U.mass) := by
  rw [← dc_posPart] at now prev ⊢
  rcases le_total d⁺ d'⁺ with h|h
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr h)]
    exact dc_tail_aux hb h prev now
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h), mul_zero, zero_mul]
    exact Budget.zero.mpr ((dc_mono h).trans now)

theorem valid_digits (x : Plane) (f : α → Ainf p) (k : ℕ) :
    (digits x f k).Valid k where
  nonneg := Nat.cast_nonneg k
  stock U d := (carries_dc ..).stock
  zero U := dc_nonpos le_rfl
  empty d := dc_empty
  cut U _ hv r d := dc_cut hv r
  cost U a b := by
    have h := carries_dc x f k U a
    simpa only [Nat.sub_zero] using
      dc_tail h.stock (k:=0) (d':=b) (by rw [dc_zero_order]; exact h.covers) le_rfl

end OAI.NumberTheory.BSD.C02.Cart.Engine
