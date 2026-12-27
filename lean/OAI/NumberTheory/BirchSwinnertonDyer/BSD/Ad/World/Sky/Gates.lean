module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Rays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad




open CAT Info Set Function
namespace World.Sky

variable {S : World} {X Y Z : Type}
  [Finite X] [Finite Y] [Finite Z]

section
variable [Nonempty X] [Nonempty Y] [Nonempty Z]
variable (x : S.Sky X) (y : S.Sky Y) (z : S.Sky Z)
variable (i : Equiv.Perm X) (j : Equiv.Perm Y)

/-- Displacement under a gate. -/
def wobble : ℝ := dist x (i ◂ₛ x)

/-- Gate fixes state. -/
def Quiet : Prop := i ◂ₛ x = x

theorem wobble_nonneg : 0 ≤ x.wobble i := dist_nonneg

@[simp] theorem wobble_refl : x.wobble (.refl _) = 0 := by simp [wobble]

theorem wobble_zero : x.wobble i = 0 ↔ x.Quiet i := by rw [wobble,Quiet,dist_eq_zero,eq_comm]

@[simp] theorem wobble_symm : x.wobble i.symm = x.wobble i := by
  rw [wobble,wobble,← dist_perm i, perm_perm_symm, dist_comm]

theorem wobble_trans (k : Equiv.Perm X) :
    x.wobble (i.trans k) ≤ x.wobble i + x.wobble k := by
  unfold wobble
  rw [perm_trans, add_comm]
  exact (dist_triangle x (k ◂ₛ x) _).trans (by rw [dist_perm])

@[simp] theorem wobble_shift (t : ℝ) : (x.shift t).wobble i = x.wobble i := by
  rw [wobble,wobble,perm_shift,dist_shift_shift]

theorem wobble_le (x' : S.Sky X) :
    x.wobble i ≤ x'.wobble i + 2 * dist x x' := by
  unfold wobble
  refine (dist_triangle4 x x' (i ◂ₛ x') _).trans ?_
  rw [dist_perm, dist_comm x' x]
  linarith

theorem wobble_prod :
    (x ⊗ₛ y).wobble (i.prodCongr j) ^ 2 = x.wobble i ^ 2 + y.wobble j ^ 2 := by
  unfold wobble
  rw [perm_prodCongr,dist_sq_ten]

theorem wobble_left :
    (x ⊗ₛ y).wobble (i.prodCongr (.refl _)) = x.wobble i := by
  rw [wobble,wobble,perm_prodCongr,perm_refl,dist_ten_right]

theorem wobble_right :
    (x ⊗ₛ y).wobble ((Equiv.refl _).prodCongr j) = y.wobble j := by
  rw [wobble,wobble,perm_prodCongr,perm_refl,dist_ten_left]

variable {x y z i j}

theorem wobble_rewire (e : X ≃ Y) (h : e ◂ₛ x = y)
    (p : ∀ a, e (i a) = j (e a)) :
    x.wobble i = y.wobble j := by
  have r : i.trans e = e.trans j := Equiv.ext p
  rw [wobble,wobble, ← dist_perm e,← perm_trans,r,perm_trans,h]

theorem wobble_strip (e : X ≃ Y × Z) (z : S.Sky Z) (h : e ◂ₛ x = y ⊗ₛ z)
    (p : ∀ a, e (i a) = (j (e a).1,(e a).2)) :
    x.wobble i = y.wobble j := by
  rw [← wobble_left y z j]
  exact wobble_rewire _ h p

theorem quiet_rewire (e : X ≃ Y) (h : e ◂ₛ x = y)
    (p : ∀ a, e (i a) = j (e a)) :
    x.Quiet i ↔ y.Quiet j := by
  rw [← wobble_zero, ← wobble_zero,wobble_rewire e h p]

theorem quiet_strip (e : X ≃ Y × Z) (z : S.Sky Z) (h : e ◂ₛ x = y ⊗ₛ z)
    (p : ∀ a, e (i a) = (j (e a).1,(e a).2)) :
    x.Quiet i ↔ y.Quiet j := by
  rw [← wobble_zero, ← wobble_zero,wobble_strip e z h p]

theorem quiet_symm : x.Quiet i.symm ↔ x.Quiet i := by
  rw [← wobble_zero, ← wobble_zero,wobble_symm]

theorem quiet_shift (t : ℝ) : (x.shift t).Quiet i ↔ x.Quiet i := by
  rw [← wobble_zero, ← wobble_zero,wobble_shift]

theorem quiet_prod : (x ⊗ₛ y).Quiet (i.prodCongr j) ↔ x.Quiet i ∧ y.Quiet j := by
  unfold Quiet
  rw [perm_prodCongr,ten_eq_ten]

theorem Quiet.symm (h : x.Quiet i) : x.Quiet i.symm := quiet_symm.mpr h

theorem Quiet.zero (h : x.Quiet i) : x.wobble i = 0 := x.wobble_zero i |>.mpr h


theorem Quiet.trans {k : Equiv.Perm X} (h : x.Quiet i) (p : x.Quiet k) :
    x.Quiet (i.trans k) := by rw [Quiet,perm_trans,h,p]

variable (x y)

/-- Implement C as the difference between A;B and B;A. -/
theorem wobble_commutator (a b c : Equiv.Perm X)
    (p : ∀ v, b (a v) = c (a (b v))) :
    x.wobble c ≤ 2 * (x.wobble a + x.wobble b) := by
  have e : a.trans b = (b.trans a).trans c := Equiv.ext p
  have e' : (b.trans a).symm.trans (a.trans b) = c := by rw [e]; ext; simp
  rw [← e']
  apply (wobble_trans ..).trans
  rw [wobble_symm]
  linarith only [x.wobble_trans a b, x.wobble_trans b a]

theorem wobble_via (a b : Equiv.Perm (X × Y))
    (p : ∀ v,
      let w := a (b v)
      b (a v) = (i w.1,w.2)) :
    x.wobble i ≤ 2 * ((x ⊗ₛ y).wobble a + (x ⊗ₛ y).wobble b) := by
  rw [← wobble_left x y i]
  exact wobble_commutator _ _ _ _ p

theorem quiet_via {a b : Equiv.Perm (X × Y)}
    (ha : (x ⊗ₛ y).Quiet a) (hb : (x ⊗ₛ y).Quiet b)
    (p : ∀ v,
      let w := a (b v)
      b (a v) = (i w.1,w.2)) :
    x.Quiet i := by
  rw [← wobble_zero]
  apply le_antisymm _ (wobble_nonneg ..)
  exact (x.wobble_via y a b p).trans (by rw [ha.zero,hb.zero]; norm_num)

theorem wobble_controlL (f : X → Equiv.Perm Y) :
    (y ⊗ₛ x).wobble (controlL f) = (x ⊗ₛ y).wobble (control f) :=
  wobble_rewire _ (ten_swap ..) (fun _ => rfl)

theorem quiet_controlL (f : X → Equiv.Perm Y) :
    (y ⊗ₛ x).Quiet (controlL f) ↔ (x ⊗ₛ y).Quiet (control f) := by
  rw [← wobble_zero,← wobble_zero,wobble_controlL]

end


section
variable [Nonempty X] [AddCommGroup Y] [AddCommGroup Z]
variable (x : S.Sky X) (y : S.Sky Y) (z : S.Sky Z)
variable (f : X → Y)

theorem disp_eq : x.disp f y = (x ⊗ₛ y).wobble (shear f) := rfl
theorem push_iff : x.Push f y ↔ (x ⊗ₛ y).Quiet (shear f) := Iff.rfl
theorem disp_nonneg : 0 ≤ x.disp f y := dist_nonneg
theorem disp_zero_iff : x.disp f y = 0 ↔ x.Push f y := wobble_zero ..

theorem wobble_shearL : (y ⊗ₛ x).wobble (shearL f) = x.disp f y := wobble_controlL ..

@[simp] theorem disp_zero : x.disp (fun _ => 0) y = 0 := by
  have h : shear (fun _ : X => (0 : Y)) = Equiv.refl _ := by ext <;> simp
  rw [disp_eq,h,wobble_refl]

theorem push_zero : x.Push (fun _ => 0) y := (disp_zero_iff ..).mp (disp_zero ..)

@[simp] theorem disp_neg : x.disp (fun a => -f a) y = x.disp f y := by
  have h : shear (fun a => -f a) = (shear f).symm := by ext <;> simp
  rw [disp_eq,h,wobble_symm,disp_eq]

theorem disp_add (g : X → Y) :
    x.disp (fun a => f a + g a) y ≤ x.disp f y + x.disp g y := by
  have h : shear (fun a => f a + g a) = (shear f).trans (shear g) := by ext <;> simp [sub_sub]
  rw [disp_eq,disp_eq,disp_eq,h]
  exact wobble_trans ..

@[simp] theorem disp_shift (t : ℝ) :
    (x.shift t).disp f (y.shift t) = x.disp f y := by
  rw [disp_eq,disp_eq,← shift_ten,wobble_shift]

theorem push_shift (t : ℝ) :
    (x.shift t).Push f (y.shift t) ↔ x.Push f y := by
  rw [← disp_zero_iff,← disp_zero_iff,disp_shift]

theorem disp_le (x' : S.Sky X) (y' : S.Sky Y) :
    x.disp f y ≤ x'.disp f y' + 2 * dist (x ⊗ₛ y) (x' ⊗ₛ y') :=
  wobble_le ..

variable {V : Type} [Finite V] [Nonempty V]

theorem perm_disp (e : V ≃ X) (v : S.Sky V) :
    (e ◂ₛ v).disp f y = v.disp (fun a => f (e a)) y := by
  rw [disp_eq,disp_eq]
  symm
  exact wobble_rewire (e.prodCongr (Equiv.refl _)) (by dance; intros; rfl) (fun _ => rfl)

theorem disp_perm (e : Y ≃+ Z) :
    x.disp (fun a => e (f a)) (e ◂ₛ y) = x.disp f y := by
  rw [disp_eq,disp_eq]
  symm
  refine wobble_rewire ((Equiv.refl _).prodCongr (e : Y ≃ Z)) (by dance; intros; rfl) ?_
  simp

theorem disp_fst (v : S.Sky V) :
    (x ⊗ₛ v).disp (fun a => f a.1) y = x.disp f y := by
  rw [disp_eq,disp_eq]
  exact wobble_strip (((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (Equiv.prodComm ..))).trans
    (Equiv.prodAssoc ..).symm) v (by dance; intros; rfl) (fun _ => rfl)

theorem disp_snd (v : S.Sky V) :
    (v ⊗ₛ x).disp (fun a => f a.2) y = x.disp f y := by
  rw [disp_eq,disp_eq]
  exact wobble_strip ((Equiv.prodAssoc ..).trans (Equiv.prodComm ..)) v
    (by dance; intros; rfl) (fun _ => rfl)

theorem disp_inl :
    x.disp (fun a => (f a, 0)) (y ⊗ₛ z) = x.disp f y := by
  rw [disp_eq,disp_eq]
  refine wobble_strip (Equiv.prodAssoc ..).symm z (by dance; intros; rfl) ?_
  simp

theorem disp_inr :
    x.disp (fun a => (0, f a)) (z ⊗ₛ y) = x.disp f y := by
  rw [disp_eq,disp_eq]
  refine wobble_strip (((Equiv.refl _).prodCongr (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm) z (by dance; intros; rfl) ?_
  simp

theorem disp_row (v : S.Sky V) (g : V → Y) :
    (x ⊗ₛ v).disp (fun a => f a.1 + g a.2) y ≤ x.disp f y + v.disp g y := by
  rw [← disp_fst x y f v,← disp_snd v y g x]
  exact disp_add ..

theorem disp_column (g : X → Z) :
    x.disp (fun a => (f a,g a)) (y ⊗ₛ z) ≤ x.disp f y + x.disp g z := by
  rw [← disp_inl x y z f,← disp_inr x z y g]
  simpa using x.disp_add (y ⊗ₛ z) (fun a => (f a,0)) (fun a => (0,g a))

theorem disp_prod (v : S.Sky V) (g : V → Z) :
    (x ⊗ₛ v).disp (Prod.map f g) (y ⊗ₛ z) ^ 2 = x.disp f y ^ 2 + v.disp g z ^ 2 := by
  rw [disp_eq,disp_eq,disp_eq, ← wobble_prod]
  congr 1
  exact wobble_rewire (Equiv.prodProdProdComm ..) (by dance; intros; rfl) (fun _ => rfl)

/-- Route a shear through a relay register. -/
theorem disp_comp (g : Y →+ Z) :
    x.disp (fun a => g (f a)) z ≤ 2 * (x.disp f y + y.disp g z) := by
  let q := x ⊗ₛ z ⊗ₛ y
  let a : Equiv.Perm ((X × Z) × Y) := shear (fun p => - f p.1)
  let b : Equiv.Perm ((X × Z) × Y) := controlL (fun t =>
    (Equiv.refl X).prodCongr (Equiv.subRight (g t)))
  have h : q.wobble a = x.disp f y :=
    (disp_fst x y (fun v => - f v) z).trans (disp_neg ..)
  have k : q.wobble b = y.disp g z := by
    rw [← wobble_shearL y z g]
    exact wobble_strip ((Equiv.prodAssoc ..).trans (Equiv.prodComm ..)) x
      (by unfold q; dance; intros; rfl) (fun _ => rfl)
  rw [disp_eq,← h,← k]
  apply wobble_via
  simp [a,b,sub_sub]

theorem push_prod (v : S.Sky V) (g : V → Z) :
    (x ⊗ₛ v).Push (Prod.map f g) (y ⊗ₛ z) ↔ x.Push f y ∧ v.Push g z := by
  simp only [← disp_zero_iff]
  rw [← sq_eq_zero_iff,disp_prod]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff]

variable {x y z f}

theorem Push.disp (h : x.Push f y) : x.disp f y = 0 :=
  (disp_zero_iff ..).mpr h

theorem push_of_nonpos (h : x.disp f y ≤ 0) : x.Push f y :=
  (disp_zero_iff ..).mp (le_antisymm h (disp_nonneg ..))

theorem Push.add {g : X → Y} (h : x.Push f y) (k : x.Push g y) :
    x.Push (fun a => f a + g a) y :=
  push_of_nonpos (by simpa [h.disp,k.disp] using x.disp_add y f g)

theorem Push.comp (g : Y →+ Z) (h : x.Push f y) (k : y.Push g z) :
    x.Push (fun a => g (f a)) z :=
  push_of_nonpos (by simpa [h.disp,k.disp] using x.disp_comp y z f g)

theorem Push.trans {z : S.Sky Y} (h : x.Push f y) (k : y.Push id z) :
    x.Push f z :=
  Push.comp (.id _) h k

theorem Push.column {g : X → Z} (h : x.Push f y) (k : x.Push g z) :
    x.Push (fun a => (f a,g a)) (y ⊗ₛ z) :=
  push_of_nonpos (by simpa [h.disp,k.disp] using x.disp_column y z f g)

end

section
variable [Nonempty X]
variable {A : Type}
variable {x x' : S.Sky X} {i : Equiv.Perm X}

theorem Quiet.mix (h : x.Quiet i) (h' : x'.Quiet i) (t : ℝ) :
    (CAT.mix t x x').Quiet i := by
  rw [Quiet,perm_mix,h,h']

theorem quiet_beacon (t : ℝ) (i : Equiv.Perm X) : (S.beacon X t).Quiet i :=
  S.perm_beacon i t

theorem quiet_read (f : X → A) {l u : ℝ} (h : l ≤ u)
    (p : ∀ a b, f (i a) = f (i b) ↔ f a = f b) :
    (S.read f l u).Quiet i := by
  rw [Quiet,perm_read _ _ _ h]
  refine S.read_congr (fun a b => ?_) h
  rw [← p, i.apply_symm_apply, i.apply_symm_apply]

theorem wobble_flow (x : S.Sky X) (f : X → A) (t : ℝ)
    (p : ∀ a b, f (i a) = f (i b) ↔ f a = f b) :
    ((S.lamp f).flow x t).wobble i ≤ x.wobble i := by
  have e := x.perm_flow_pre f i t
  rw [S.lamp_congr (f:=fun a => f (i a)) (g:=f) p] at e
  rw [wobble,e]
  exact Direction.short ..

theorem Quiet.flow (h : x.Quiet i) (f : X → A) (t : ℝ)
    (p : ∀ a b, f (i a) = f (i b) ↔ f a = f b) :
    ((S.lamp f).flow x t).Quiet i := by
  rw [← wobble_zero]
  exact le_antisymm ((x.wobble_flow f t p).trans h.zero.le) (wobble_nonneg ..)


@[fun_prop] theorem continuous_wobble (i : Equiv.Perm X) :
    Continuous (fun x : S.Sky X => x.wobble i) :=
  continuous_id.dist (continuous_perm i)

@[fun_prop] theorem continuous_disp [AddCommGroup Y]
    {I : Type*} [TopologicalSpace I] {p : I → S.Sky X} {q : I → S.Sky Y}
    (hp : Continuous p) (hq : Continuous q) (f : X → Y) :
    Continuous (fun a => (p a).disp f (q a)) :=
  (continuous_wobble _).comp (continuous_ten hp hq)

theorem isClosed_quiet (i : Equiv.Perm X) :
    IsClosed {x : S.Sky X | x.Quiet i} :=
  isClosed_eq (continuous_perm i) continuous_id

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
