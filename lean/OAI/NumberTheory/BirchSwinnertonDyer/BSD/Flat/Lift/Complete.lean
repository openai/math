module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Semiring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Duality

/-!
# Spectral completeness for modular supply

As in H, via blocking to spread diagonal overhead. Also a
menu form using spectral comparison against max of alternatives
and producing terms from words in the menu.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

variable {P J K : Type} [Field K] {m n k : ℕ} {a b c d r s : ℝ}

abbrev wordProduct (x : J → Ten P K) {n : ℕ} (w : Fin n → J) : Ten P K :=
  Ten.pi (fun i ↦ x (w i))

def Word (x : J → Ten P K) (n : ℕ) (t : Ten P K) : Prop :=
  ∃ w : Fin n → J, Nonempty (t.Iso (wordProduct x w))

def WordTerm (x : J → Ten P K) (n : ℕ) (B : Box P) (v : B.I → K) : Prop :=
  ∃ w : Fin n → J, Term (wordProduct x w) B v

def MenuApprox (x : J → Ten P K) (n : ℕ) (t : Ten P K) (a r : ℝ) : Prop :=
  ∀ s : K, Combo (WordTerm x n t.toBox) a r (s • t.val)

def MenuSupply (x : J → Ten P K) (t : Ten P K) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, MenuApprox x n (t^n) (c^N) (e^N)

variable {x : J → Ten P K} {y z t : Ten P K} {B C : Box P}

lemma Word.term (h : Word x n t) {v : B.I → K} (g : Term t B v) : WordTerm x n B v :=
  let ⟨_,⟨e⟩⟩ := h
  ⟨_,g.src e⟩

lemma word_word (x : J → Ten P K) {n : ℕ} (w : Fin n → J) :
    Word x n (wordProduct x w) := ⟨w,⟨.refl _⟩⟩

lemma word_pow (x : J → Ten P K) (n : ℕ) (j : J) : Word x n (x j ^ n) :=
  word_word x (fun _ ↦ j)

lemma Word.mul (h : Word x m y) (g : Word x n z) : Word x (m+n) (y*z) := by
  obtain ⟨u,⟨e⟩⟩ := h
  obtain ⟨v,⟨f⟩⟩ := g
  let w : Fin m ⊕ Fin n → J := Sum.elim u v
  exact ⟨_,⟨(e.mul f).trans <| (Ten.Iso.piSum (fun i ↦ x (w i))).symm.trans
    (.piReindex _ finSumFinEquiv.symm)⟩⟩

lemma WordTerm.outer {u : B.I → K} {v : C.I → K} (h : WordTerm x m B u)
    (g : WordTerm x n C v) : WordTerm x (m+n) (B.prod C) (outer u v) :=
  let ⟨_,h⟩ := h
  let ⟨_,g⟩ := g
  ((word_word ..).mul (word_word ..)).term (h.outer g)

lemma MenuApprox.mono (h : MenuApprox x n t a r) (e : a ≤ b) (f : r ≤ s) :
    MenuApprox x n t b s := fun _ ↦ (h _).mono e f

lemma MenuApprox.iso (h : MenuApprox x n y a r) (e : y.Iso z) :
    MenuApprox x n z a r := by
  intro s
  rw [show s • z.val = (s • y.val) ∘ e.symm from funext fun i ↦
    congrArg (s * ·) (e.symm.val_eq i).symm]
  refine (h s).map (fun u ↦ u ∘ e.symm) (fun _ _ ↦ rfl) (fun _ h _ ↦ h _) (fun _ h _ ↦ h _) ?_
  rintro _ ⟨_,t⟩
  exact ⟨_,t.pull _ e.symm.toEmb.morph⟩

lemma MenuApprox.fill (h : MenuApprox x m (t^m) a r) {j} (hx : (x j).NZ) (n : ℕ) :
    MenuApprox x (m+n) (t^(m+n)) (Nat.card (t^n).I * a) (Nat.card (t^n).I * r) := by
  let := Fintype.ofFinite (t^n).I
  refine MenuApprox.iso ?_ (Ten.Iso.powAdd ..).symm
  intro s
  change Combo _ _ _ (s • outer (t^m).val (t^n).val)
  rw [← outer_basis]
  refine Combo.sum_const fun i ↦ ?_
  conv => arg 3; rw [← mul_one r]
  exact (h _).outer (whole_basis _) (small_basis _)
    fun _ w ↦ w.outer ((word_pow x n j).term (term_basis (hx.pow _) i))

/-! ### Passing from a block to unrestricted exponents -/

lemma menuSupply_block {j} (hx : (x j).NZ)
    (h : ∀ c : ℝ, 1 < c → ∀ e : ℝ, 0 < e → e < 1 →
      ∃ k : ℕ, 0 < k ∧ ∀ᶠ L : ℕ in atTop, ∀ b ≤ L,
        MenuApprox x (k*b) (t^(k*b)) (c^(k*L)) (e^(k*L))) :
    MenuSupply x t := by
  intro c hc e he
  obtain ⟨a, ha, ac⟩ := exists_between hc
  have a0 : 0 < a := by linarith
  obtain ⟨d,d0,de,d1⟩ := (by
    simpa using exists_between (lt_min he zero_lt_one) :
    ∃ d, 0 < d ∧ d < e ∧ d < 1)
  obtain ⟨k,hk,H⟩ := h a ha d d0 d1
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 H
  let C := (max 1 (Nat.card t.I : ℝ)) ^ k
  have C0 : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (L₀*k), rate_gap (C*a^k) a0 ac, rate_gap C d0 de]
    with N hN cnt err n hn
  let L := N/k+1
  have hL : L₀ ≤ L := ((Nat.le_div_iff_mul_le hk).mpr hN).trans (Nat.le_succ _)
  have hb : n/k ≤ L := (Nat.div_le_div_right hn).trans (Nat.le_succ _)
  have kr : (Nat.card (t^(n%k)).I : ℝ) ≤ C :=
    card_pow_le (le_max_right ..) (le_max_left ..) (Nat.mod_lt _ hk).le
  have bounds : N ≤ k*L ∧ k*L ≤ k+N := by
    have := Nat.div_add_mod N k
    have := Nat.mod_lt N hk
    unfold L; rw [Nat.mul_succ]
    omega
  rw [← Nat.div_add_mod n k]
  rw [mul_assoc, ← pow_add] at cnt
  exact ((hL₀ _ hL _ hb).fill hx (n%k)).mono
    ((mul_le_mul kr (pow_le_pow_right₀ ha.le bounds.2) (by positivity) C0).trans cnt)
    ((mul_le_mul kr (pow_le_pow_of_le_one d0.le d1.le bounds.1) (by positivity) C0).trans err)

lemma menuApprox_single :
    MenuApprox (fun _ : Unit ↦ y) n t a r ↔ Approx (y^n) t a r :=
  ⟨fun h s ↦ (h s).mp (fun _ ⟨_,g⟩ ↦ g),
   fun h s ↦ (h s).mp (fun _ g ↦ ⟨fun _ ↦ (),g⟩)⟩

lemma MenuSupply.single (h : MenuSupply (fun _ : Unit ↦ y) t) (hy : y.NZ) :
    y.Supplies t :=
  ⟨fun _ ↦ hy, fun _ hc _ he ↦ by simpa [menuApprox_single] using h _ hc _ he⟩

lemma supply_block (hy : y.NZ)
    (h : ∀ c : ℝ, 1 < c → ∀ e : ℝ, 0 < e → e < 1 →
      ∃ k : ℕ, 0 < k ∧ ∀ᶠ L : ℕ in atTop, ∀ b ≤ L,
        Approx (y^(k*b)) (t^(k*b)) (c^(k*L)) (e^(k*L))) :
    y.Supplies t := by
  refine MenuSupply.single (menuSupply_block (j := ()) hy ?_) hy
  simpa only [menuApprox_single]

/-! ### Stack of words -/

lemma word_unit (x : J → Ten P K) : Word x 0 1 :=
  ⟨Fin.elim0, ⟨(Ten.Iso.piEmpty _).symm⟩⟩

variable [Finite P]

def Pack (x : J → Ten P K) (n : ℕ) (y : Ten P K) (a : ℝ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (f : I → Ten P K),
    (Nat.card I : ℝ) ≤ a ∧ Ten.IsStack (full P) f y ∧ ∀ i, Word x n (f i)

lemma Pack.nonneg (h : Pack x n y a) : 0 ≤ a :=
  let ⟨_,_,_,hc,_⟩ := h
  (Nat.cast_nonneg _).trans hc

lemma Pack.mono (h : Pack x n y a) (e : a ≤ b) : Pack x n y b :=
  let ⟨_,w,_,hc,g⟩ := h
  ⟨_,w,_,hc.trans e,g⟩

lemma Pack.iso (h : Pack x n y a) (e : y.Iso z) : Pack x n z a :=
  let ⟨_,w,_,hc,g,h⟩ := h
  ⟨_,w,_,hc,g.iso e,h⟩

lemma Pack.mul (h : Pack x m y a) (g : Pack x n z b) : Pack x (m+n) (y*z) (a*b) := by
  have := h.nonneg
  obtain ⟨_,_,_,hc,hy,h⟩ := h
  obtain ⟨_,_,_,gc,gz,g⟩ := g
  refine ⟨_,inferInstance,_,?_,hy.mul gz,fun i ↦ (h i.1).mul (g i.2)⟩
  rw [Nat.card_prod, Nat.cast_mul]
  gcongr

lemma Pack.approx (h : Pack x n y a) (g : Approx y t b r) :
    MenuApprox x n t (b*a) r := by
  intro s
  refine (g s).split h.nonneg ?_
  obtain ⟨_,_,_,hc,hy,h⟩ := h
  exact fun _ e ↦ ((e.of_stack hy).mono hc le_rfl).mp (fun _ ⟨i,hi⟩ ↦ (h i).term hi)

variable [Nonempty P]

lemma pack_unit (x : J → Ten P K) : Pack x 0 1 1 :=
  ⟨Unit,inferInstance,_,by simp, Ten.IsStack.unit (full_nonempty P) (Box.on_full _),
    fun _ ↦ word_unit x⟩

lemma Pack.pow (h : Pack x m y a) (n : ℕ) : Pack x (m*n) (y^n) (a^n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    exact (pack_unit x).iso (Ten.Iso.powZero y).symm
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (ih.mul h).iso (Ten.Iso.powSucc y n).symm

lemma pack_diag (x : J → Ten P K) (n : ℕ) :
    Pack x 0 (Ten.diag K (full P) (Fin n)) n :=
  ⟨_,inferInstance,_,by simp, Ten.isStack_diag K (full_nonempty P) _, fun _ ↦ word_unit x⟩

lemma menuSupply_of_pack {j} (hx : (x j).NZ)
    (h : ∀ a : ℝ, 1 < a → ∃ k : ℕ, 0 < k ∧ ∃ y, Pack x k y (a^k) ∧ y.Supplies (t^k)) :
    MenuSupply x t := by
  refine menuSupply_block hx fun c hc e he _ ↦ ?_
  obtain ⟨a,ha,hac⟩ := rate_two hc
  obtain ⟨k,hk,y,pack,sup⟩ := h a ha
  have a0 : 0 < a := by linarith
  have ak : 1 < a^k := one_lt_pow₀ ha hk.ne'
  refine ⟨k,hk,?_⟩
  filter_upwards [sup.2 _ ak (e^k) (by positivity)] with L hL b hb
  rw [pow_mul, pow_mul]
  refine MenuApprox.iso ?_ (Ten.Iso.powMul ..).symm
  refine ((pack.pow b).approx (hL b hb)).mono ?_ le_rfl
  grw [show (a^k)^b ≤ (a^k)^L from pow_le_pow_right₀ ak.le hb]
  rw [← mul_pow, ← mul_pow]
  gcongr

/-! ### Spectral completeness -/

variable [NumberField K]

lemma powered (hy : y.NZ)
    (h : ∀ F : TF P K, F.Modular → F.Normalized → F t ≤ F y) :
    ∃ n : ℕ, 0 < n ∧ (y^n * Ten.diag K (full P) (Fin (2^n))).Supplies (t^n) := by
  simpa using power_comparison (fun v w : Ten P K ↦ w.Supplies v)
    (fun h ↦ Ten.supplies_of_le h) (fun h g ↦ g.trans h)
    Ten.Supplies.add_right Ten.Supplies.mul_right t y hy
    (fun F hn hm ↦ h F ⟨hn.1,fun h ↦ hm _ _ h⟩ hn) 1

lemma menu_complete [Finite J] {j} (hx : (x j).NZ)
    (h : ∀ F : TF P K, F.Modular → F.Normalized → ∃ j, F t ≤ F (x j)) :
    MenuSupply x t := by
  refine menuSupply_of_pack hx fun a ha ↦ ?_
  obtain ⟨k,hk,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually (eventually_ge_atTop
      ((Nat.card J : ℝ)*2)))).exists
  let y := Ten.dsum (full P) fun i ↦ x i ^ k
  have st : Ten.IsStack (full P) (fun i ↦ x i ^ k) y :=
    Ten.isStack_dsum (full_nonempty P) _ (fun _ ↦ Box.on_full _)
  have yn : y.NZ := st.nz_iff.mpr ⟨j, hx.pow _⟩
  have pack : Pack x k y (Nat.card J) :=
    ⟨_,‹_›,_,le_rfl,st,word_pow x k⟩
  obtain ⟨n,hn,sup⟩ := powered (t := t^k) yn (by
    intro F hm hn
    obtain ⟨i,hi⟩ := h F hm hn
    refine le_trans ?_ (hm.mono (Ten.supplies_of_le (st.le_block_sum i)))
    rw [F.pow,F.pow]
    exact nsmul_le_nsmul_right hi _)
  refine ⟨k*n,by positivity, _, ?_,
    sup.trans (Ten.supplies_of_le (Ten.Iso.powMul ..).le)⟩
  refine ((pack.pow n).mul (pack_diag ..)).mono ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, pow_mul]
  gcongr

lemma complete (hy : y.NZ)
    (h : ∀ F : TF P K, F.Modular → F.Normalized → F t ≤ F y) :
    y.Supplies t :=
  MenuSupply.single
    (menu_complete (j := ()) hy (fun F hm hn ↦ ⟨(), h F hm hn⟩)) hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
