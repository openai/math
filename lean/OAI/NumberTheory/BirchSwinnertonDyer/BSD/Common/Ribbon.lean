module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiagonalMetric


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory LineBundle

section Meter

variable {R : Type} [CommRing R] {X : Sch R} {M N : LineBundle X}

def LineBundle.Price.setoid (X : Sch R) : Setoid (Σ L : LineBundle X, L.Price) where
  r x y := ∃ e, x.2.Matches y.2 e
  iseqv := ⟨fun _ => ⟨_, matches_refl _⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩,
    fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.trans k⟩⟩

/-- Price Picard group: line bundles with metrics, up to isometric isomorphism. -/
def Sch.Meter (X : Sch R) := Quotient (LineBundle.Price.setoid X)

namespace LineBundle.Price

def cl (m : M.Price) : X.Meter := Quotient.mk _ ⟨_, m⟩

lemma cl_eq {m : M.Price} {n : N.Price} :
    m.cl = n.cl ↔ ∃ e, m.Matches n e := Quotient.eq

lemma Matches.cl {m : M.Price} {n : N.Price} {e : M.Iso N} (h : m.Matches n e) :
    m.cl = n.cl := cl_eq.mpr ⟨_, h⟩

end LineBundle.Price

namespace Sch.Meter

@[elab_as_elim] lemma induction {P : X.Meter → Prop} (c : X.Meter)
    (h : ∀ (L : LineBundle X) (m : L.Price), P m.cl) : P c :=
  Quotient.inductionOn c fun x => h x.1 x.2

instance : Zero X.Meter := ⟨Price.one.cl⟩

instance : Add X.Meter := ⟨Quotient.map₂ (fun x y => ⟨_, x.2.mul y.2⟩)
  (fun _ _ ⟨_, h⟩ _ _ ⟨_, k⟩ => ⟨_, h.mul k⟩)⟩

lemma commute (a b : X.Meter) : a+b = b+a := by
  induction a using induction
  induction b using induction
  exact Price.cl_eq.mpr ⟨.comm .., fun _ _ _ _ => LineMod.Price.matches_comm _ _⟩

lemma zero_add (a : X.Meter) : 0+a = a := by
  induction a using induction
  exact Price.cl_eq.mpr ⟨.lid .., fun _ _ _ _ => LineMod.Price.matches_lid _⟩

lemma exists_neg (a : X.Meter) : ∃ b, b+a = 0 := by
  induction a using induction
  rename_i L m
  exact ⟨m.dual.cl, Price.cl_eq.mpr ⟨.invMul .., fun _ _ _ _ => LineMod.Price.matches_dual _⟩⟩

instance : Neg X.Meter := ⟨fun a => (exists_neg a).choose⟩

instance : AddCommGroup X.Meter where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    induction a using induction; induction b using induction; induction c using induction
    exact Price.cl_eq.mpr ⟨.assoc .., fun _ _ _ _ => LineMod.Price.matches_assoc _ _ _⟩
  add_comm := commute
  zero_add := zero_add
  add_zero a := (commute ..).trans (zero_add a)
  neg_add_cancel a := (exists_neg a).choose_spec

end Sch.Meter

namespace LineBundle.Price
variable (m : M.Price)
@[simp] lemma cl_one : one.cl = (0 : X.Meter) := rfl
@[simp] lemma cl_mul (n : N.Price) : (m.mul n).cl = m.cl + n.cl := rfl
@[simp] lemma cl_pow (a : ℕ) : (m.pow a).cl = a • m.cl := by
  induction a with
  | zero => rw [zero_smul]; rfl
  | succ a ih => rw [succ_nsmul, ← ih]; rfl

end LineBundle.Price

-- On a rigid scheme over algebraically closed field, the kernel over Pic
-- is torsion free: lift a metric-compatible isomorphism of powers using one fiber.

variable {K : Type} [Field K] [IsAlgClosed K]

lemma LineMod.Frame.pow_surjective {M : LineMod K} {d : ℕ} (hd : 0 < d)
    (w : (M^d).Frame) : ∃ x : M.Frame, x.pow d = w := by
  let e : M.Frame := Classical.ofNonempty
  let a := w.ratio (e.pow d)
  obtain ⟨r, h⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hd
  have hr : r ≠ 0 := by rintro rfl; simp [hd.ne'] at h; exact a.ne_zero h.symm
  refine ⟨(Units.mk0 r hr) • e, ?_⟩
  rw [Frame.smul_pow, show Units.mk0 r hr ^ d = a from Units.ext h, ratio_smul]

variable {X : Sch K} {M N : LineBundle X} {d : ℕ}

lemma LineBundle.Iso.exists_root (hd : 0 < d) (g : Iso (M^d) (N^d))
    (h : M.cl = N.cl) (x : X.pt (.id K))
    (hx : Function.Injective (Sch.Arg.of x).eval) : ∃ e : M.Iso N, e.pow d = g := by
  let u : (M.fiber x).Frame := Classical.ofNonempty
  obtain ⟨w, hwe⟩ := LineMod.Frame.pow_surjective (M := N.fiber x) hd
    ((u.pow d).map (g.app x))
  obtain ⟨e, he⟩ := Iso.exists_normalized h x u w
  refine ⟨e, Iso.rigid _ _ _ hx (u.pow d) ?_⟩
  exact (u.map_powCongr _ _).trans ((congrArg (·.pow d) he).trans hwe)

lemma LineBundle.Price.cl_eq_of_nsmul {m : M.Price} {n : N.Price}
    (hd : 0 < d) (eq : d • m.cl = d • n.cl) (h : M.cl = N.cl)
    (x : X.pt (.id K)) (hx : Function.Injective (Sch.Arg.of x).eval) :
    m.cl = n.cl := by
  rw [← cl_pow, ← cl_pow] at eq
  obtain ⟨g, hg⟩ := Price.cl_eq.mp eq
  obtain ⟨e, rfl⟩ := g.exists_root hd h x hx
  refine Matches.cl (e := e) ?_
  intro F _ f y
  let u : (M.fiber y).Frame := Classical.ofNonempty
  rw [LineMod.Price.matches_frame_iff _ _ _ u]
  apply (pow_left_inj₀ ((n y).nonneg _) ((m y).nonneg _) hd.ne').mp
  rw [← LineMod.Price.pow_tpow, ← LineMod.Price.pow_tpow,
    ← LineMod.Frame.val_pow, ← LineMod.Frame.val_pow, ← LineMod.Frame.map_powCongr]
  exact hg y (u.pow d).val

end Meter

namespace Biext
open GS.Var

section Price

variable {K : Type} [Field K] {A B : GS K} (P : Biext A B)

/-- Canonical metric, at all points in normed fields. As for `logNorm`,
only intended for abelian varieties. -/
def price : P.line.Price where
  atPoint {_} _ {f} x := LineMod.Price.ofFrame
    (fun e => Real.exp (P.logNorm f (P.panel.enc x.1 x.2 e))) (fun _ => Real.exp_pos _)

lemma price_bc {L : Type} [Field L] (i : K →+* L) :
    (P.bc i).price = P.price.bc i := rfl

variable {F : Type} [NormedField F] {f : K →+* F} [A.IsAV] [B.IsAV]

lemma price_enc (x : A.pt f) (y : B.pt f) (e : (P.panel.fiber x y).Frame) :
    P.price (f := f) (x, y) e.val = Real.exp (P.logNorm f (P.panel.enc x y e)) := by
  refine LineMod.Price.ofFrame_val (p := fun d => Real.exp (P.logNorm f (P.panel.enc x y d)))
    (h := fun _ => Real.exp_pos _) ?_ e
  intro d r
  rw [Panel.enc_smul, P.logNorm_smul, Real.exp_add, Real.exp_log (norm_pos_iff.mpr r.ne_zero)]

lemma price_total (x : P.line.Total f) :
    P.price x.point x.frame.val = Real.exp (P.logNorm f (P.frame.symm x)) :=
  P.price_enc _ _ x.frame

lemma price_frame (x : (P.obj f).E) :
    P.price (P.frame x).point (P.frame x).frame.val = Real.exp (P.logNorm f x) := by
  rw [price_total, Equiv.symm_apply_apply]

variable {X : Sch K}

def slot (a : A.Var X) (b : B.Var X) : X.Meter :=
  (P.price.pull (pair a b)).cl

@[simp] lemma slot_flip (a : A.Var X) (b : B.Var X) :
    P.flip.slot b a = P.slot a b := by
  refine Price.cl_eq.mpr ⟨.refl _, ?_⟩
  intro F _ f x
  let e : (P.panel.fiber (a.app _ x) (b.app _ x)).Frame := Classical.ofNonempty
  refine (LineMod.Price.matches_frame_iff _ _ _ e).mpr ?_
  exact (P.price_enc _ _ e).trans (by rw [← P.logNorm_flip]; exact (P.flip.price_enc _ _ e).symm)

lemma price_token {a : A.Var X} {b : B.Var X} {C : Ctx X}
    (t : P.panel.Token C a b) (x : X.pt f) (s : C (.of x)) :
    P.price.pull (pair a b) x (t.recipe.app s).val = Real.exp (P.logNorm f (t.val s)) := by
  rw [← t.recipe_val]; exact P.price_enc ..

@[simp] lemma slot_add_left (a a' : A.Var X) (b : B.Var X) :
    P.slot (a+a') b = P.slot a b + P.slot a' b := by
  let L := P.panel.onPair a b
  let L' := P.panel.onPair a' b
  let C := L.frameCtx.prod L'.frameCtx
  let x : P.panel.Token C a b := P.panel.token _ _
    ((Ctx.Recipe.taut L).restrict (Ctx.fst ..))
  let y : P.panel.Token C a' b := P.panel.token _ _
    ((Ctx.Recipe.taut L').restrict (Ctx.snd ..))
  let z := P.join.token x y
  obtain ⟨e, h⟩ := z.recipe.exists_iso (x.recipe.mul y.recipe) (by
    rw [Ctx.Recipe.weight_mul]; exact P.join.weight_token ..)
  rw [slot, slot, slot, ← Price.cl_mul]
  refine Price.Matches.cl (e := e) ?_
  intro F _ f u
  let s : C (.of u) :=
    ((Classical.ofNonempty : (L.fiber u).Frame), (Classical.ofNonempty : (L'.fiber u).Frame))
  rw [LineMod.Price.matches_frame_iff _ _ _ (z.recipe.app s)]
  have he : (z.recipe.app s).map (e.app u) = (x.recipe.app s).mul (y.recipe.app s) :=
    congrArg (fun v => v.app s) h
  rw [he, LineMod.Frame.val_mul, P.price_token z]
  change (_ : LineMod.Price _).mul _ _ = _
  rw [LineMod.Price.mul_tmul, P.price_token x, P.price_token y, ← Real.exp_add]
  exact congrArg Real.exp (P.logNorm_h_add _ ((x.snd s).trans (y.snd s).symm)).symm

@[simp] lemma slot_add_right (a : A.Var X) (b b' : B.Var X) :
    P.slot a (b+b') = P.slot a b + P.slot a b' := by
  simpa only [slot_flip] using P.flip.slot_add_left b b' a

def slotLeft (b : B.Var X) : A.Var X →+ X.Meter :=
  AddMonoidHom.mk' (fun a => P.slot a b) (fun _ _ => slot_add_left ..)

def slotRight (a : A.Var X) : B.Var X →+ X.Meter :=
  AddMonoidHom.mk' (P.slot a) (P.slot_add_right a)

@[simp] lemma slot_zero_left (b : B.Var X) : P.slot 0 b = 0 := map_zero (P.slotLeft b)
@[simp] lemma slot_zero_right (a : A.Var X) : P.slot a 0 = 0 := map_zero (P.slotRight a)

variable (a : A.Var X) (b : B.Var X) (n : ℕ)

@[simp] lemma slot_neg_left : P.slot (-a) b = -P.slot a b := map_neg (P.slotLeft b) _
@[simp] lemma slot_neg_right : P.slot a (-b) = -P.slot a b := map_neg (P.slotRight a) _

@[simp] lemma slot_nsmul_left : P.slot (n • a) b = n • P.slot a b := map_nsmul (P.slotLeft b) _ _
@[simp] lemma slot_nsmul_right : P.slot a (n • b) = n • P.slot a b := map_nsmul (P.slotRight a) _ _

end Price

section Ribbon

variable {K : Type} [Field K] {A : GS K} (P : Biext A A)

/-- Diagonal line bundle. -/
def ribbon : LineBundle A.space := P.line.pull (pair (gen A) (gen A))

def rate : P.ribbon.Price := P.price.pull (pair (gen A) (gen A))

variable {X : Sch K} (x y : A.Var X)

lemma rate_slot : (P.rate.pull x.mor).cl = P.slot x x := rfl

lemma rate_pow_slot (n : ℕ) :
    ((P.rate.pow n).pull x.mor).cl = n • P.slot x x :=
  (P.rate.pull x.mor).cl_pow n

variable [A.IsAV]

lemma rate_neg : ∃ e, (P.rate.pull (-gen A).mor).Matches P.rate e :=
  Price.cl_eq.mp (show P.slot (-gen A) (-gen A) = P.slot (gen A) (gen A) by simp)

lemma rate_zoom (n : ℕ) :
    ∃ e, (P.rate.pull (n • gen A).mor).Matches (P.rate.pow (n^2)) e := by
  rw [← Price.cl_eq, rate_slot, slot_nsmul_left, slot_nsmul_right, Price.cl_pow, sq, mul_smul]
  rfl

lemma rate_shear {a p b : ℕ} (h : a = p*b) :
    ∃ e, (((P.rate.pow a).pull (x-y).mor).mul ((P.rate.pow b).pull (x+p • y).mor)).Matches
      (((P.rate.pow (a+b)).pull x.mor).mul ((P.rate.pow (a+p^2*b)).pull y.mor)) e := by
  subst a
  simp [← Price.cl_eq, rate_pow_slot, sub_eq_add_neg]
  module

lemma rate_shift [IsAlgClosed K]
    (h : A.swapCls A P.line.cl = P.line.cl) (n : ℕ)
    (t : A.pt (.id K)) (ht : (2*n) • t = 0) :
    ∃ e, ((P.rate.pow n).pull (gen A + const t).mor).Matches (P.rate.pow n) e := by
  let x := gen A
  let y : A.Var A.space := const t
  have hy : (2*n) • y = 0 := by unfold y; rw [← map_nsmul, ht, map_zero]
  rw [← Price.cl_eq]
  refine Price.cl_eq_of_nsmul (d := 2) (by decide) ?_ ?_ (0 : A.pt _) (A.rigid_eval _)
  · rw [rate_pow_slot, Price.cl_pow]
    change (2 : ℕ) • n • P.slot (x+y) (x+y) = (2 : ℕ) • n • P.slot x x
    rw [← mul_smul, ← mul_smul, slot_add_left, smul_add, ← slot_nsmul_left _ y,
      hy, slot_zero_left, add_zero, slot_add_right, smul_add,
      ← slot_nsmul_right _ _ y, hy, slot_zero_right, add_zero]
  · rw [cl_pull, cl_pow, map_nsmul]
    change n • pairCls (x+y) (x+y) P.line.cl = n • pairCls x x P.line.cl
    have symm : pairCls x y P.line.cl = pairCls y x P.line.cl :=
      (congrArg (pairCls x y) h.symm).trans (GS.pairCls_swap ..)
    have zero : pairCls y y P.line.cl = 0 := by
      let u : A.space ⟶ Sch.spec (.id K) := ⟨fun f _ => ⟨f, rfl⟩, fun _ k _ => Subtype.ext k.symm⟩
      exact ((P.ribbon.trivializeOfPt t Classical.ofNonempty).pull u).cl

    rw [P.biPrimitive.left x y, P.biPrimitive.right_add, P.biPrimitive.right_add, zero, add_zero, symm,
      add_assoc, smul_add, smul_add, ← two_nsmul, ← mul_smul, ← P.biPrimitive.left.nsmul_pull y,
      hy, P.biPrimitive.left.zero_pull, add_zero]

lemma rate_origin (n : ℕ) :
    ∃ e, ((P.rate.pow n).pull (0 : A.Var A.space).mor).Matches Price.one e := by
  rw [← Price.cl_eq, rate_pow_slot, slot_zero_left, smul_zero, Price.cl_one]

lemma rate_normalize {n : ℕ} (s : (P.ribbon^n).Section)
    (hs : s.app (0 : A.pt (.id K)) ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ {F : Type} [NormedField F] (f : K →+* F),
      (P.rate.pow n).pay (0 : A.pt f) (a • s) = 1 := by
  obtain ⟨e, h⟩ := P.rate_origin n
  let t := e.sections (s.pull _)
  let x : A.pt (.id K) := 0
  let c : K := t.app x
  have hc : c ≠ 0 := (map_ne_zero_iff (e.app x) (e.app x).injective).mpr hs
  refine ⟨c⁻¹, inv_ne_zero hc, fun {F} _ f => ?_⟩
  rw [Price.pay_smul]
  have k : (P.rate.pow n).pay (0 : A.pt f) s = ‖f c‖ := by
    let y : A.pt f := A.map _ rfl x
    refine (h.pay y (s.pull _)).symm.trans ?_
    exact congrArg norm (show (t.app y : F) = f c from (t.naturality _ _ rfl).symm)
  rw [k, ← norm_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, norm_one]

end Ribbon

section Bounds

variable {K : Type} [Field K] {A : GS K} [A.IsAV] (P : Biext A A) {m : ℕ}
variable {F : Type} [NormedField F] {f : K →+* F}

lemma rate_read (s : (P.ribbon^m).Section) (e : P.ribbon.Total f) :
    (P.rate.pow m).pay e.point s = ‖e.read s‖ *
      Real.exp (m * P.logNorm f (P.onDiag (𝟙 _) e)) := by
  rw [P.rate.pay_read, Real.exp_nat_mul, show P.rate e.point e.frame.val = _ from P.price_enc _ _ e.frame]
  rfl

lemma rate_tame (s : (P.ribbon^m).Section) (D : Album K)
    (x : ∀ i, A.pt (D.embed i)) :
    ∃ c : D.V →₀ ℝ, ∀ i, (P.rate.pow m).pay (x i) s ≤ Real.exp (c (D.v i)) := by
  obtain ⟨y, h⟩ := A.lift_album D x
  let e : P.ribbon.Total D.base := ⟨y, (D.frame _).some⟩
  obtain ⟨c, hc⟩ := D.bound (e.read s)
  obtain ⟨d, hd⟩ := (P.logNorm_tame D (P.onDiag (𝟙 _) e)).mul m
  refine ⟨c+d, fun i => ?_⟩
  rw [← h, Finsupp.add_apply, Real.exp_add]
  refine (P.rate_read s (P.ribbon.mapTotal (D.ev i) (D.comm i) e)).trans_le ?_
  rw [Total.map_read]
  have l := (abs_le.mp (hd i)).2
  dsimp only at l; rw [map_onDiag] at l
  exact mul_le_mul (hc i) (Real.exp_le_exp.mpr l) (Real.exp_pos _).le (Real.exp_pos _).le

lemma rate_upper (s : (P.ribbon^m).Section) (D : Album K) :
    ∃ c : D.V →₀ ℝ, ∀ (i) (x : A.pt (D.embed i)),
      (P.rate.pow m).pay x s ≤ Real.exp (c (D.v i)) := by
  obtain ⟨c, h⟩ := P.rate_tame s
    (D.reindex (fun z : (i : D.I) × A.pt (D.embed i) => z.1)) (fun z => z.2)
  exact ⟨c, fun i x => h ⟨i, x⟩⟩

lemma rate_bound (s : (P.ribbon^m).Section) (f : K →+* F) :
    ∃ c : ℝ, ∀ x : A.pt f, (P.rate.pow m).pay x s ≤ c := by
  obtain ⟨_, h⟩ := P.rate_upper s (Album.single f Unit)
  exact ⟨_, h ()⟩

variable {ι : Type} [Fintype ι] {s : ι → (P.ribbon^m).Section}

lemma rate_lower (h : Generated s) (D : Album K) :
    ∃ c : D.V →₀ ℝ, ∀ (i) (x : A.pt (D.embed i)),
      ∃ j, Real.exp (-(c (D.v i))) ≤ (P.rate.pow m).pay x (s j) := by
  obtain ⟨c, hc⟩ := P.discrepancy_bound (𝟙 _) h D
  refine ⟨c, fun i x => ?_⟩
  let e : P.ribbon.Total (D.embed i) := ⟨x, Classical.ofNonempty⟩
  obtain ⟨j, hj⟩ := Album.norm_mx' _ (h.vals_ne (e.pow m))
  refine ⟨j, le_trans (Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp (hc i e)).2))
    (le_of_eq ?_)⟩
  refine Eq.trans ?_ (P.rate_read (s j) e).symm
  change Real.exp (-((e.pow m).fs s - _)) = _
  rw [Total.fs, sub_eq_add_neg, neg_add, Real.exp_add, neg_neg, neg_neg,
    Real.exp_log (norm_pos_iff.mpr (h.vals_ne _)), ← hj]
  rfl

end Bounds
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
