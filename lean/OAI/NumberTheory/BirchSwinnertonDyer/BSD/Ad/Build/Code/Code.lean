module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dephase

/-! Charging binary additive codes for archimedean prices.
`cost` is price minus lam times log Frobenius. Local checks may
be imposed freely (`cut`); a local read gives a free conversion to
the image code. We combine these, imposing extra checks so
the read is injective on the code.

Formulate an abstract line charging criterion (`lines`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat

namespace BSD.Ad.Build.Code

abbrev B := Fin 2

variable {E I J L : Type} [PseudoMetricSpace E] {lam : ℝ} (P : Price E lam)
variable [Finite I] [Finite J] [AddCommGroup I] [AddCommGroup J]
variable {f : Format E I} {g : Format E J}

structure Ready (f : Format E I) : Prop where
  move a : f.Morph f (· + a)
  sep : f.ASep id
  read {a : I} (h : a ≠ 0) : ∃ (r : I →+ B) (x : E), f.Local x r ∧ r a ≠ 0

open scoped Classical in
def ind (C : AddSubgroup I) (i : I) : ℂ := if i ∈ C then 1 else 0

def word (f : Format E I) (C : AddSubgroup I) : Ten E ℂ := Ten.of f (ind C)

def cost (f : Format E I) (C : AddSubgroup I) :=
  P.real (word f C) - lam/2 * Real.log (Nat.card C)

omit [PseudoMetricSpace E] in
lemma nz (f : Format E I) (C : AddSubgroup I) : (word f C).NZ := by
  intro h
  have := congrFun (show ind C = 0 from h) 0
  simp [ind] at this

variable {C : AddSubgroup I}

omit [Finite I] in
private lemma sur (r : I →+ B) {a} (ha : a ∈ C) (hr : r a ≠ 0) (l : B) :
    ∃ i ∈ C, r i = l := by
  fin_cases l
  · exact ⟨0,C.zero_mem,map_zero r⟩
  · exact ⟨a,ha, (by generalize r a = x at *; fin_cases x <;> simp_all)⟩

lemma cut (h : Ready f) (r : I →+ B) {x} (hr : f.Local x r)
    {a} (ha : a ∈ C) (hn : r a ≠ 0) :
    cost P f (C ⊓ r.ker) ≤ cost P f C := by
  let D := C ⊓ r.ker
  choose i hi he using sur r ha hn
  have card : Nat.card C = Nat.card D * Nat.card B := by
    rw [← Nat.card_prod]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun p =>
      ⟨(p.1 : I) + i p.2, C.add_mem p.1.2.1 (hi _)⟩) ⟨?_,?_⟩)
    · rintro ⟨a,l⟩ ⟨b,k⟩ e
      have e' : (a:I) + i l = (b:I) + i k := congrArg Subtype.val e
      have : l = k := by
        simpa [he, show r a = 0 from a.2.2, show r b = 0 from b.2.2] using congrArg r e'
      subst k
      exact Prod.ext (Subtype.ext (add_right_cancel e')) rfl
    · rintro ⟨a,ha⟩
      refine ⟨(⟨a - i (r a),C.sub_mem ha (hi _), by simp [he]⟩,r a), Subtype.ext (sub_add_cancel ..)⟩
  let b := Box.of f
  let w (l : B) (j : I) : ℂ := if r j = l then 1 else 0
  have sep (l) : f.Sep (w l) :=
    Format.Local.sep (p := x) (fun _ _ h => by simp [w, hr h])
  let k (l) := (Ker.id b ℂ).preWeight (sep l)
  have act l y (j : I) : (k l).act y j = if r j = l then y j else 0 := by simp [k,w,ite_mul]
  have h₁ : lse (lam/2) (fun _ : B => P (word f D)) ≤ P (word f C) := by
    refine (lse_mono _ ?_).trans (P.kraus k ?_ (ind C))
    · intro l
      refine Eq.trans_le ?_ (P.read_le (b := b) _ (· + i l) (add_left_injective _) (h.move _))
      refine P.apply_mk_congr (funext fun (j : I) => ?_)
      classical
      change ind D j = (k l).act _ (j + i l : I)
      rw [act]
      by_cases hz : r j = 0 <;> simp [ind,D,C.add_mem_cancel_right (hi l),he,hz]
    · intro y
      let := Fintype.ofFinite b.I
      simp only [l2_sq,act]
      rw [Finset.sum_comm]
      simp [apply_ite]
  rw [lse_const B P.halfPos.le, ← P.coe_real (nz f D), ← P.coe_real (nz f C),
    ← WithBot.coe_add, WithBot.coe_le_coe] at h₁
  change cost P f D ≤ _
  rw [cost,cost, card, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  linarith only [h₁]

lemma image_inj (h : Ready f) (R : I →+ J) (hr : f.Morph g R)
    (hi : ∀ a ∈ C, R a = 0 → a = 0) :
    cost P g (C.map R) ≤ cost P f C := by
  classical
  have inj {a b} (h : a - b ∈ C) (e : R a = R b) : a = b :=
    sub_eq_zero.mp (hi _ h (by rw [map_sub,e,sub_self]))
  have card : Nat.card C = Nat.card (C.map R) :=
    Nat.card_congr (Equiv.Set.imageOfInjOn R (C : Set I)
      (fun _ ha _ hb => inj (C.sub_mem ha hb)))
  let d := QuotientAddGroup.mk' C
  have hd : f.ASep d := by
    intro s a b
    rw [← map_add, ← map_add]
    exact congrArg d (h.sep s a b)
  rw [cost,cost,card]
  apply sub_le_sub_right
  apply P.real_le (nz _ _)
  refine Eq.trans_le ?_ (P.graded_read_injective (b := Box.of f) (c := Box.of g) hd hr
    (fun _ _ e => inj (QuotientAddGroup.eq_iff_sub_mem.mp e))
    (x := ind C) (fun i h => QuotientAddGroup.eq_zero_iff _ |>.mpr (by simpa [ind] using h)))
  refine P.apply_mk_congr (funext fun (j : J) => ?_)
  rw [ind,Ker.act_apply]
  simp only [ind,Ker.delta_val]
  split
  · next hj =>
      obtain ⟨a,ha,rfl⟩ := AddSubgroup.mem_map.mp hj
      rw [finsum_eq_single (α := (Box.of f).I) _ a]
      · simp [ha]
      · intro b hb
        by_cases h : b ∈ C
        · rw [_root_.ite_eq_right (show R b ≠ R a from fun e => hb (inj (C.sub_mem h ha) e)),mul_zero]
        simp [h]
  · next hj =>
      refine (finsum_eq_zero_of_forall_eq_zero fun i => ?_).symm
      by_cases h : i ∈ C
      · rw [_root_.ite_eq_right (show R i ≠ j from fun e => hj ⟨_,h,e⟩),mul_zero]
      simp [h]

lemma image (h : Ready f) (R : I →+ J) (hr : f.Morph g R) (C : AddSubgroup I) :
    cost P g (C.map R) ≤ cost P f C := by
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    by_cases hi : ∀ a ∈ C, R a = 0 → a = 0
    · exact image_inj P h R hr hi
    push Not at hi
    obtain ⟨a,ha,h₀,hne⟩ := hi
    obtain ⟨r,x,hl,hn⟩ := h.read hne
    have e : (C ⊓ r.ker).map R = C.map R := by
      apply le_antisymm (AddSubgroup.map_mono inf_le_left)
      rintro _ ⟨b,hb,rfl⟩
      obtain ⟨c,⟨hc,h₁ : R _ = 0⟩,eq⟩ := sur r (C := C ⊓ R.ker) ⟨ha,h₀⟩ hn (r b)
      exact ⟨b - c, ⟨C.sub_mem hb hc, by simp [eq]⟩, by rw [map_sub, h₁, sub_zero]⟩
    rw [← e]
    exact (ih (C ⊓ r.ker) (lt_of_le_not_ge inf_le_left (fun e => hn (e ha).2))).trans (cut P h r hl ha hn)

-- Local reconstruction (maximal checks) for the given examples.
def Checks (f : Format E I) (enc : L → I) (r : I →+ B) : Prop :=
  (∃ x, f.Local x r) ∧ ∀ l, r (enc l) = 0

def clean (f : Format E I) (enc : L → I) := ⨅ r, ⨅ (_ : Checks f enc r), r.ker

omit [PseudoMetricSpace E] [Finite I] in
lemma mem_clean {enc : L → I} {a : I} :
    a ∈ clean f enc ↔ ∀ r, Checks f enc r → r a = 0 := by simp [clean]

lemma cost_clean (h : Ready f) (enc : L → I) (C) :
    cost P f (C ⊓ clean f enc) ≤ cost P f C := by
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    by_cases e : ∀ a ∈ C, a ∈ clean f enc
    · rw [inf_eq_left.mpr e]
    simp only [mem_clean] at e
    push Not at e
    obtain ⟨a,ha,r,hr,hn⟩ := e
    have e : r.ker ⊓ clean f enc = clean f enc :=
      inf_eq_right.mpr (fun _ ha => mem_clean.mp ha r hr)
    rw [← e,← inf_assoc]
    obtain ⟨x,hx⟩ := hr.1
    exact (ih (C ⊓ r.ker) (lt_of_le_not_ge inf_le_left (fun e => hn (e ha).2))).trans
      (cut P h r hx ha hn)

section
omit [PseudoMetricSpace E] [Finite I]

def Reader (f : Format E I) (enc : L → I) (m : L → B) (x : E) (r : I →+ B) : Prop :=
  f.Local x r ∧ ∀ l, r (enc l) = m l

def Link (f : Format E I) (C : AddSubgroup I) (enc : L → I)
    (m : L → B) (x y : E) : Prop :=
  ∃ r s, Reader f enc m x r ∧ Reader f enc m y s ∧
    ∀ a ∈ C, a ∈ clean f enc → r a = s a

variable {x y z : E} {enc : L → I} {m n : L → B} {r s : I →+ B}

lemma Link.trans (h : Link f C enc m x y) (h' : Link f C enc m y z) :
    Link f C enc m x z := by
  obtain ⟨u,r,hu,hr,a⟩ := h
  obtain ⟨s,v,hs,hv,b⟩ := h'
  refine ⟨u,v,hu,hv,fun i hi he => ?_⟩
  rw [a i hi he,← b i hi he,← sub_eq_zero]
  exact mem_clean.mp he (r - s)
    ⟨⟨y,fun _ _ e => congrArg₂ (· - ·) (hr.1 e) (hs.1 e)⟩,
      fun l => sub_eq_zero.mpr ((hr.2 l).trans (hs.2 l).symm)⟩

lemma Reader.sub (h : Reader f enc m x r) (h' : Reader f enc n x s) :
    Reader f enc (m - n) x (r - s) :=
  ⟨fun _ _ e => congrArg₂ (· - ·) (h.1 e) (h'.1 e),
    fun l => congrArg₂ (· - ·) (h.2 l) (h'.2 l)⟩

lemma Link.sub (h : Link f C enc m x y) (h' : Link f C enc n x y) :
    Link f C enc (m - n) x y := by
  obtain ⟨u,r,hu,hr,a⟩ := h
  obtain ⟨s,v,hs,hv,b⟩ := h'
  exact ⟨_,_,hu.sub hs,hr.sub hv,fun i hi he => congrArg₂ (· - ·) (a i hi he) (b i hi he)⟩

end

variable {T U A : Type}

/-- Shared bits. Physical bits indexed by `T`, then tap `A`. -/
def diag (T A : Type) : AddSubgroup (T → A → B) :=
  (AddMonoidHom.mk' (fun v : T → B => fun t (_ : A) => v t) (fun _ _ => rfl)).range

def proj (t : T) (i : A) : (T → A → B) →+ B :=
  AddMonoidHom.mk' (· t i) (fun _ _ => rfl)

variable [Fintype T] [Fintype A] (x : T → A → E)

def fmt : Format E (T → A → B) := .pi fun t => .legs (x t)

omit [PseudoMetricSpace E] in
lemma fmt_ready : Ready (fmt x) := by
  have h (t i) : (fmt x).Local (x t i) (proj t i) := fun _ _ e => e t i rfl
  exact ⟨fun _ _ _ _ e t i hi => congrArg (· + _) (e t i hi),
    fun s a b => funext fun t => funext fun i => (h t i).asep s a b,
    fun {a} ha => by
      contrapose! ha
      exact funext fun t => funext fun i => ha _ _ (h t i)⟩

abbrev Touch (msg : T → L → B) :=
  Link (fmt x) (diag T A) (fun l t _ => msg t l)

omit [PseudoMetricSpace E] in
lemma touch (msg : T → L → B) (t : T) (i j : A) :
    Touch x msg (msg t) (x t i) (x t j) := by
  refine ⟨proj t i, proj t j,
    ⟨fun _ _ e => e t i rfl,fun _ => rfl⟩,
    ⟨fun _ _ e => e t j rfl,fun _ => rfl⟩,?_⟩
  rintro _ ⟨_,rfl⟩ _; rfl

variable [DecidableEq E] [Nonempty A]

lemma charge : cost P (fmt x) (diag T A) =
    (∑ t, (P.width (Finset.univ.image (x t)) - lam/2)) * Real.log 2 := by
  classical
  let i₀ : A := Classical.ofNonempty
  have card : Nat.card (diag T A) = 2 ^ Fintype.card T := by
    rw [show Nat.card (diag T A) = Nat.card (T → B) from Nat.card_congr {
      toFun a t := a.1 t i₀
      invFun b := ⟨fun t _ => b t,b,rfl⟩
      left_inv := by rintro ⟨_,_,rfl⟩; rfl
      right_inv := fun _ => rfl
    }]
    simp [B, Nat.card_eq_fintype_card]
  let v (a : A → B) : ℂ := if (∃ b, a = fun _ => b) then 1 else 0
  let u (t) := Ten.of (Format.legs (x t)) v
  have stack t : Ten.IsStack (Finset.univ.image (x t)) (fun _ : B => 1) (u t) := by
    refine Ten.isStack_points _ (fun _ => 1) (Finset.univ_nonempty.image _)
      (Format.legs_on (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (fun b _ => b) ?_ (fun b => _root_.ite_eq_left ⟨b,rfl⟩) ?_
    · intro p hp b c h; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp; exact h i rfl
    · intro a ha
      change v a = 0
      exact _root_.ite_eq_right (by rintro ⟨b,e⟩; exact ha ⟨b,e.symm⟩)
  have e : word (fmt x) (diag T A) = Ten.pi u := by
    refine congrArg (Ten.of (fmt x)) (funext fun a => ?_)
    change ind _ a = ∏ᶠ t, v (a t)
    rw [ind, finprod_eq_prod_of_fintype]
    split
    · next h =>
        obtain ⟨b,rfl⟩ := h
        exact (Finset.prod_eq_one (fun t _ => _root_.ite_eq_left ⟨b t,rfl⟩)).symm
    · next h =>
        obtain ⟨t,ht⟩ : ∃ t, ¬ ∃ b, a t = fun _ => b := by
          by_contra! ht
          choose b hb using ht
          exact h ⟨b,(funext hb).symm⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (_root_.ite_eq_right ht)).symm
  rw [cost,e,P.real_pi u (fun t => by simp [(stack t).nz_iff]),
    card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,finsum_eq_sum_of_fintype]
  simp only [fun t => P.real_stack_one (stack t), B, Nat.card_fin,Nat.cast_ofNat,
    ← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

/-- Routing inequality. For each output bit, witness a chain connecting
its two taps through the shared input bits. -/
lemma lines [Fintype U] (s t : U → E) (msg : T → (U → B) → B)
    (h : ∀ u, Touch x msg (fun l => l u) (s u) (t u)) :
    ∑ u, (P.width {s u, t u} - lam/2) ≤
    ∑ i, (P.width (Finset.univ.image (x i)) - lam/2) := by
  let y (u) (b : Bool) := cond b (s u) (t u)
  have eq u : Finset.univ.image (y u) = {s u, t u} := by ext; simp [y]
  let enc l i (_ : A) := msg i l
  let C := diag T A ⊓ clean (fmt x) enc
  choose r q hr hq both using h
  let R := AddMonoidHom.pi fun u => AddMonoidHom.pi fun b => cond b (r u) (q u)
  have loc : (fmt x).Morph (fmt y) R := by
    rintro p a b e u (_|_) rfl
    · exact (hq u).1 e
    · exact (hr u).1 e
  have e : C.map R = diag U Bool := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      refine ⟨fun u => r u a, funext fun u => funext ?_⟩
      rintro (_|_)
      · exact both u a ha.1 ha.2
      · rfl
    · rintro _ ⟨l,rfl⟩
      refine ⟨enc l,⟨⟨_,rfl⟩, mem_clean.mpr (fun _ h => h.2 l)⟩, funext fun u => funext ?_⟩
      rintro (_|_)
      · exact (hq u).2 l
      · exact (hr u).2 l
  have z := (image P (fmt_ready x) R loc C).trans (cost_clean P (fmt_ready x) enc _)
  simpa only [e, charge, eq,mul_le_mul_iff_left₀ log_two_pos] using z

end BSD.Ad.Build.Code

end OAI.NumberTheory.BirchSwinnertonDyer
