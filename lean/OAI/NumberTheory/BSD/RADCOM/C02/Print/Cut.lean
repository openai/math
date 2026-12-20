module

import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Normalization

/-!
# Cut a contracted wire

Two basic contextual inequalities for the joint contraction at
separation J. Cut the wire between the endpoints and pay independently
for the two factors. And, increasing J, pay at most the increase in price
of a plain wire. Neither uses markings.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K} {R A : Type} [Fintype R] [Finite A]

@[instance_reducible] def kronecker (K R : Type) [Field K] : Gen K (R × R) :=
  { wire K Unit 0 with T := Matrix.of fun p _ => if p.1 = p.2 then 1 else 0 }

lemma kronecker_push : Pushes C (wire K _ 0) (kronecker K R) 0 := by
  refine ⟨in_wire (Finset.mem_insert_self ..), ?_, Matrix.of (fun _ p => if p.1 = p.2 then 1 else 0),
    ?_, ?_⟩
  · exact in_wire (K := K) (R := Unit) (a := 0) (s := ∅) (Finset.mem_insert_self ..)
  · rintro _ ⟨r,s⟩
    change C.scalar (if r = s then 1 else 0) ≤ ↑(0 - 0 + 0 : ℝ)
    split <;> simp
  · rintro ⟨u,v⟩ _
    change (∑ᶠ p : R × R, (if p.1 = p.2 then 1 else 0) * (wire K _ 0).T (u,v) p) =
      if u = v then 1 else 0
    simp [finsum_eq_sum_of_fintype, wire_apply]

variable [ScoreAPI] [GetsAPI] [WidthAPI]

lemma moved_cut (na : ¬ C.arch) (e : Plane) (a : ℝ) (x : Gen K R) :
    Cheaper C (x.move (· - a • e)) (attach (peel e a x) (wire K R 0)) 0 := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  have h : Iso (x.move (· - a • e)) (contract e a x (kronecker K R))
      (Equiv.prodPUnit _).symm := by
    refine ⟨?_, fun i => (add_zero (x.s i)).symm, fun r i => ?_⟩
    · exact fun _ _ _ => ⟨fun h => ⟨h, fun _ => rfl⟩, fun h => h.1⟩
    · change x.T r i = ∑ s, x.T s i * (if s = r then 1 else 0)
      simp
  intro P z
  obtain ⟨_, k⟩ := contract_wire (A := R) e a x
  rw [pin_iso P h, ← pin_iso P k]
  exact kronecker_push.contract_cheaper na e a x P z

omit [ScoreAPI] [GetsAPI] [WidthAPI] [Finite A] in
lemma contract_move (e : Plane) (a b : ℝ) (x : Gen K R) (y : Gen K (R × A)) :
    Iso (contract e (a+b) x y)
      (contract e b (x.move (· - a • e)) y) (Equiv.refl _) := by
  refine ⟨fun p i j => and_congr_left' ?_, fun _ => rfl, fun _ _ => rfl⟩
  apply (congrArg (fun v => v.rel p i.1 j.1) (show x.view.map (· - (a+b) • e) =
    ((x.view.map (· - a • e)).map (· - b • e)) from ?_)).to_iff
  rw [View.map_map, add_smul]
  simp [sub_add_eq_sub_sub, Function.comp_def]

omit [ScoreAPI] [GetsAPI] [WidthAPI] [Finite A] in
lemma contract_attach (e : Plane) (b : ℝ) (z : Gen K Unit)
    (x : Gen K R) (y : Gen K (R × A)) :
    Iso (contract e b (attach z x) y)
      (attach (z.move (· - b • e)) (contract e b x y)) (Equiv.prodAssoc ..) := by
  refine ⟨?_, fun i => add_assoc (z.s i.1.1) (x.s i.1.2) (y.s i.2), ?_⟩
  · rintro p ⟨⟨h,i⟩,j⟩ ⟨⟨h',i'⟩,j'⟩
    refine Iff.trans (and_congr_left' ?_) and_assoc
    exact (congrArg (fun v => v.rel p (h,i) (h',i'))
      (View.map_prod z.view x.view (· - b • e))).to_iff
  · rintro u ⟨⟨h,i⟩,j⟩
    change (∑ r, z.T () h * x.T r i * y.T (r,u) j) = z.T () h * ∑ r, x.T r i * y.T (r,u) j
    simp [Finset.mul_sum, mul_assoc]

public theorem contract_cut (na : ¬ C.arch) (e : Plane) (a b : ℝ)
    (x : Gen K R) (y : Gen K (R × A)) :
    Cheaper C (contract e (a+b) x y)
      (attach ((peel e a x).move (· - b • e)) (contract e b (wire K R 0) y)) 0 := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  intro P z
  rw [pin_iso P (contract_move ..), ← pin_iso P (contract_attach ..)]
  simpa using (moved_cut na e a x).contract (.refl y) na e b P z

omit [GetsAPI] [WidthAPI] in
lemma pin_attach [C.Full] (P : Price Site C) (z : Gen K A) (w : Gen K Unit)
    (y : Gen K A) :
    pin P z (attach w y) = ask P w + pin P z y := by
  rw [pin_eq, pin_eq, ← ask_prod]
  let e : z.X × w.X × y.X ≃ w.X × z.X × y.X :=
    ⟨fun (i,j,k) => (j,i,k), fun (j,i,k) => (i,j,k), fun _ => rfl, fun _ => rfl⟩
  refine ask_iso P (e := e) ⟨?_, ?_, ?_⟩
  · exact fun _ _ _ => and_left_comm
  · exact fun i => add_left_comm (z.s i.1) (w.s i.2.1) (y.s i.2.2)
  · rintro _ ⟨i,j,k⟩
    change (∑ᶠ a, z.T a i * (w.T () j * y.T a k)) =
      w.T () j * ∑ᶠ a, z.T a i * y.T a k
    let := Fintype.ofFinite A
    simp [finsum_eq_sum_of_fintype, mul_left_comm (z.T _ _), Finset.mul_sum]

lemma pin_cut (na : ¬ C.arch) (P : Price Site C) (e : Plane) (a b : ℝ)
    (x : Gen K R) (y : Gen K (R × A)) (z : Gen K A) :
    pin P z (contract e (a+b) x y) ≤
      ask P (peel e a x) + pin P z (contract e b (wire K R 0) y) := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  apply (contract_cut na e a b x y P z).trans
  rw [pin_attach]
  simp only [sub_eq_add_neg, ask_translate P na, WithBot.coe_zero, add_zero, le_refl]

lemma pin_bound [Nonempty R] (na : ¬ C.arch) (P : Price Site C)
    {e : Plane} (unit : ‖e‖ = 1) (x : Gen K R) (y : Gen K (R × A)) (z : Gen K A) :
    ∃ b : ℝ, ∀ J : ℝ, 0 ≤ J →
      pin P z (contract e J x y) ≤ ↑(b + J * Real.log (Nat.card R)) := by
  let o := wire K R 0
  have bdd (v : WithBot ℝ) : ∃ b : ℝ, v ≤ ↑b := by
    induction v
    · exact ⟨0, bot_le⟩
    · exact ⟨_, le_rfl⟩
  obtain ⟨b,hb⟩ := bdd (ask P (peel e 0 x) + pin P z (contract e 0 o y))
  refine ⟨b, fun J hJ => ?_⟩
  have p := pin_cut na P e 0 J x y z
  have q := pin_cut na P e J 0 o y z
  rw [zero_add] at p
  rw [add_zero, ← exposed_eq, exposed_wire na P unit hJ, add_comm] at q
  apply (p.trans (add_le_add_right q _)).trans
  rw [← add_assoc, WithBot.coe_add]
  exact add_le_add_left hb _

omit [ScoreAPI] [GetsAPI] [WidthAPI] in
lemma cheaper_slope (f : ℝ → ℝ) (m B : ℝ)
    (cv : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      f (a*x + b*y) ≤ a*f x + b*f y)
    (bd : ∀ x : ℝ, 0 ≤ x → f x ≤ B + x*m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f y ≤ f x + (y-x)*m := by
  by_contra! h
  have ndu : 0 < B + x*m - f x := by linarith [bd y (hx.trans hxy)]
  obtain ⟨b, hb, hb1, hb'⟩ : ∃ b, 0 < b ∧ b < 1 ∧
      b < (f y - (f x + (y-x)*m)) / (B + x*m - f x) := by
    simp_rw [← lt_min_iff]
    exact exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr h) ndu))
  let z := x + (y-x)/b
  have hz : 0 ≤ z := add_nonneg hx (div_nonneg (sub_nonneg.mpr hxy) hb.le)
  have hz' : (1-b)*x + b*z = y := by unfold z; field_simp; ring
  have p := cv x z _ _ (sub_nonneg.mpr hb1.le) hb.le (sub_add_cancel _ _)
  rw [hz'] at p
  linarith [(lt_div_iff₀ ndu).mp hb', mul_le_mul_of_nonneg_left (bd z hz) hb.le,
    congrArg (· * m) hz']

omit [GetsAPI] [WidthAPI] in
lemma cheaper_score (na : ¬ C.arch) (P : Price Site C)
    {X S : Type} [Finite X] {v : View S X} (sep : v.Separates)
    {s : X → ℝ} (hs : v.Score s) (T : X → K) (d : ℝ → S → Site)
    (aff : ∀ a b x y : ℝ, a+b = 1 → d (a*x + b*y) = a • d x + b • d y)
    (m B : ℝ) (bd : ∀ x : ℝ, 0 ≤ x → P.score (v.map (d x)) s T ≤ ↑(B + x*m))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    P.score (v.map (d y)) s T ≤ P.score (v.map (d x)) s T + ↑((y-x)*m) := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  by_cases h : T = 0
  · rw [(P.score_eq_bot (sep.map _)).mpr h]
    exact bot_le
  rw [← P.scoreReal_mk (sep.map _) s h, ← P.scoreReal_mk (sep.map _) s h,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  refine cheaper_slope (fun x => P.scoreReal (v.map (d x)) s T) m B ?_ ?_ hx hxy
  · intro x y a b ha hb hab
    have := P.score_joint na sep hs hs (d x) (d y) T ha hb hab
    rw [← add_smul, hab, one_smul, ← aff a b _ _ hab] at this
    exact this
  · intro t ht
    rw [← WithBot.coe_le_coe, P.scoreReal_mk (sep.map _) s h]
    exact bd t ht

def locations (e : Plane) (J : ℝ) : Plane ⊕ Plane → Site :=
  Sum.elim (fun p => cloud 1 (p - J • e)) (cloud 1)

omit [ScoreAPI] [GetsAPI] [WidthAPI] in
lemma loc_aff (e : Plane) (a b x y : ℝ) (hab : a+b = 1) :
    locations e (a*x + b*y) = a • locations e x + b • locations e y := by
  funext p
  simp only [locations, Pi.add_apply, Pi.smul_apply]
  cases p with
  | inl p =>
      simp only [Sum.elim_inl, cloud, one_smul]
      refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
      · simp
      · simp [add_smul, mul_smul, smul_sub]
        rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
  | inr p => rw [Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, ← add_smul, hab, one_smul]

public theorem separation_cheaper [Nonempty R] (na : ¬ C.arch) {e : Plane} (unit : ‖e‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (x : Gen K R) (y : Gen K (R × A)) :
    Cheaper C (contract e b x y) (contract e a x y)
      ((b-a) * Real.log (Nat.card R)) := by
  intro P z
  let g := z.traceProd (contract e 0 x y)
  let v : View (Plane ⊕ Plane) (z.X × x.X × y.X) :=
    (z.view.map .inr).prod ((x.view.map .inl).prod (y.view.map .inr))
  have eq (J) : pin P z (contract e J x y) =
      P.score (v.map (locations e J)) g.s (g.T ()) := by
    change P.score ((z.view.prod ((x.view.map (· - J • e)).prod y.view)).map (cloud 1))
      g.s (g.T ()) = _
    simp only [v, View.map_prod, View.map_map]
    rfl
  obtain ⟨B,hB⟩ := pin_bound na P unit x y z
  simp only [eq] at hB ⊢
  refine cheaper_score na P ?_ ?_ _ (locations e) (loc_aff e) _ _ hB ha hab
  · exact (z.sep.map _).prod ((x.sep.map _).prod (y.sep.map _))
  · exact (z.hs.map _).prod ((x.hs.map _).prod (y.hs.map _))

end OAI.NumberTheory.HeckeWeil.T.Gen
