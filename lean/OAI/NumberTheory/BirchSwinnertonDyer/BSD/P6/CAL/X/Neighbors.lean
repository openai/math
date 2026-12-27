module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Chain

/-!
# Hecke neighbors and kernels

For torsion killed by an odd prime, we find a standard Hecke
representative such that the corresponding map kills it.
The map applies all along our chain, respecting the marks.
We record upper bounds on kernel sizes; that lets us postpone
writing down kernels until the final combined maps of interest.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular GF.Ell UpperHalfPlane Lift

/-- Marked map of tori, kernel covered by ι (upper bound only). -/
structure Arc (ι : Type) (τ τ' : ℍ) (k : ℂ) : Prop extends Sends τ τ' k where
  ne : k ≠ 0
  cover : ∃ u : ι → ℂ, ∀ z, cl τ' (k*z) = 0 → ∃ i, cl τ z = cl τ (u i)

variable {ι κ : Type} {τ τ' τ'' : ℍ} {k k' : ℂ}

namespace Arc

lemma refl (i : ι) (τ : ℍ) : Arc ι τ τ 1 where
  toSends := sends_self τ
  ne := one_ne_zero
  cover := ⟨fun _ => 0,fun z h => ⟨i,by simpa using h⟩⟩

lemma comp (h' : Arc ι τ' τ'' k') (h : Arc κ τ τ' k) :
    Arc (ι × κ) τ τ'' (k'*k) where
  toSends := h'.toSends.comp h.toSends
  ne := mul_ne_zero h'.ne h.ne
  cover := by
    obtain ⟨u',hu'⟩ := h'.cover
    obtain ⟨u,hu⟩ := h.cover
    refine ⟨fun p => u p.2 + u' p.1 / k, fun z hz => ?_⟩
    rw [mul_assoc] at hz
    obtain ⟨i,hi⟩ := hu' _ hz
    obtain ⟨j,hj⟩ := hu (z-u' i / k)
      (by rw [mul_sub,mul_div_cancel₀ _ h.ne,map_sub,hi,sub_self])
    exact ⟨⟨i,j⟩,by rw [map_add,← hj,map_sub,sub_add_cancel]⟩

lemma pull (h' : Arc ι τ' τ'' k') (h : Sends τ τ' k) (hk : k ≠ 0)
    (inj : ∀ z, cl τ' (k*z) = 0 → cl τ z = 0) :
    Arc ι τ τ'' (k'*k) where
  toSends := h'.toSends.comp h
  ne := mul_ne_zero h'.ne hk
  cover := by
    obtain ⟨u,hu⟩ := h'.cover
    refine ⟨fun i => u i / k, fun z hz => ?_⟩
    rw [mul_assoc] at hz
    obtain ⟨i,hi⟩ := hu _ hz
    refine ⟨i,?_⟩
    rw [← sub_eq_zero,← map_sub]
    exact inj _ (by rw [mul_sub,mul_div_cancel₀ _ hk,map_sub,hi,sub_self])

lemma kernel [Finite ι] (h : Arc ι τ τ' k) {w : ι → ℂ}
    (inj : Function.Injective (cl τ ∘ w)) (zero : ∀ i, cl τ' (k*w i) = 0) :
    Kernel τ τ' k w where
  ne := h.ne
  inj := inj
  iff z := by
    constructor
    · intro hz
      obtain ⟨u,hu⟩ := h.cover
      choose f e using fun i => hu _ (zero i)
      have fi : Function.Injective f :=
        fun i j g => inj ((e i).trans (g.symm ▸ (e j).symm))
      obtain ⟨i,hi⟩ := hu _ hz
      obtain ⟨j,rfl⟩ := Finite.surjective_of_injective fi i
      exact ⟨j,hi.trans (e j).symm⟩
    · rintro ⟨i,hi⟩
      exact (h.map hi).trans (zero i)

/-! ## Triangular maps -/

variable {p : ℕ} [NeZero p]

private lemma mod_val (m : ℤ) :
    ∃ a : ℤ, m = (m : ZMod p).val + p * a := by
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (m - (m : ZMod p).val) p).mp (by simp)
  obtain ⟨a,ha⟩ := d
  exact ⟨a, by linear_combination ha⟩

lemma up (hp : Odd p) (e : p * (τ:ℂ) = τ') :
    Arc (ZMod p) τ τ' p where
  toSends :=
    have r : Rows τ τ' p 1 0 0 p := ⟨by simpa,by simp⟩
    r.sends (by decide) (by simp) (by simp) (by obtain ⟨_,rfl⟩ := hp; omega)
  ne := NeZero.ne _
  cover := by
    refine ⟨fun i => i.val / (p:ℂ), fun z hz => ?_⟩
    rw [cl_zero,mem_lattice, ← e] at hz
    obtain ⟨m,n,h⟩ := hz
    obtain ⟨a,ha⟩ := mod_val (p:=p) n
    nth_rw 1 [ha] at h
    push_cast at h
    refine ⟨n,cl_eq.mpr (mem_lattice.mpr ⟨m,a,?_⟩)⟩
    rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, div_eq_iff (NeZero.ne _)]
    linear_combination h

lemma down (hp : Odd p) (b : ℤ) (hb : 4 ∣ b)
    (e : p * (τ':ℂ) = τ + b) :
    Arc (ZMod p) τ τ' 1 where
  toSends :=
    have r : Rows τ τ' 1 p (-b) 0 1 := ⟨by push_cast; rw [e]; ring,by simp⟩
    r.sends (by obtain ⟨_,rfl⟩ := hp; omega) (by omega) (by simp) (by decide)
  ne := one_ne_zero
  cover := by
    refine ⟨fun i => i.val * (τ':ℂ), fun z hz => ?_⟩
    rw [one_mul,cl_zero,mem_lattice] at hz
    obtain ⟨m,n,rfl⟩ := hz
    obtain ⟨a,ha⟩ := mod_val (p:=p) m
    refine ⟨m,cl_eq.mpr (mem_lattice.mpr ⟨a,n+b*a,?_⟩)⟩
    nth_rw 1 [ha]
    push_cast
    linear_combination -(a:ℂ)*e

end Arc

/-! ## Along the chain -/

def Route (ι : Type) (z z' : ℍ) (k : ℂ) :=
  ∀ j, Arc ι (rung j z) (rung j z') k

def scale {p : ℕ} (i : Hecke.Idx p) : ℂ := i.elim p (fun _ => 1)

variable {p : ℕ} [NeZero p]

lemma down_step (z : ℍ) (i : ZMod p) (j : ℕ) :
    p * (rung j (nbr (some i) z) : ℂ) =
      rung j z + (4 : ℂ) * (2^j * i.val) := by
  rw [rung_val,nbr_some,rung_val]
  field_simp [NeZero.ne (p:ℂ)]

lemma up_step (p : ℕ) [NeZero p] (z : ℍ) (j : ℕ) :
    p * (rung j z : ℂ) = rung j (nbr (p := p) none z) := by
  rw [rung_val,rung_val,nbr_none]
  ring

lemma route (hp : Odd p) (z : ℍ) (i : Hecke.Idx p) :
    Route (ZMod p) z (nbr i z) (scale i) := by
  intro j
  cases i with
  | none => exact Arc.up hp (up_step ..)
  | some i =>
    exact Arc.down hp (4 * (2^j * i.val)) (dvd_mul_right ..)
      (by push_cast; exact down_step ..)

def Kills (z : ℍ) (k w : ℂ) : Prop := cl (rung 0 z) (k*w) = 0

lemma choose_nbr (hp : p.Prime) (odd : Odd p) (z : ℍ) (w : ℂ)
    (hw : p • cl (rung 0 z) w = 0) :
    ∃ i : Hecke.Idx p, Kills (nbr i z) (scale i) w := by
  rw [← map_nsmul,nsmul_eq_mul,cl_zero,mem_lattice] at hw
  obtain ⟨m,n,h⟩ := hw
  by_cases hm : (m:ZMod p) = 0
  · obtain ⟨a,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hm
    push_cast at h
    refine ⟨none,cl_zero.mpr (mem_lattice.mpr ⟨a,n,?_⟩)⟩
    rw [← up_step]
    change _ = (p:ℂ)*w
    linear_combination h
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h2
    have := (ZMod.natCast_eq_zero_iff _ _).mp (show ((2:ℕ) : ZMod p) = 0 by simpa)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with e|e
    · exact hp.ne_one e
    · obtain ⟨_,h⟩ := odd; omega
  have h4 : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  let i : ZMod p := n / (m * 4)
  have d : (p:ℤ) ∣ n - m * 4 * i.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold i
    rw [mul_div_cancel₀ _ (mul_ne_zero hm h4),sub_self]
  obtain ⟨a,e⟩ := d
  have E := congrArg (Int.cast (R := ℂ)) e
  push_cast at E
  refine ⟨some i,cl_zero.mpr (mem_lattice.mpr ⟨m,a,?_⟩)⟩
  change _ = 1*w
  apply mul_left_cancel₀ (NeZero.ne (p : ℂ))
  linear_combination h - E + (m:ℂ) * down_step z i 0

variable {z z' z'' : ℍ}

lemma Route.comp (h' : Route ι z' z'' k') (h : Route κ z z' k) :
    Route (ι × κ) z z'' (k'*k) :=
  fun j => (h' j).comp (h j)

lemma Route.kill (h' : Route ι z' z'' k') {w} (hw : Kills z' k w) :
    Kills z'' (k'*k) w := by
  rw [Kills,mul_assoc]
  exact (h' 0).map_null hw

lemma rung_pow (z : ℍ) (j : ℕ) :
    (rung j z : ℂ) = 2^j * (rung 0 z : ℂ) := by rw [rung_val,rung_zero]

lemma rung_forget (z : ℍ) (j : ℕ) (w : ℂ) (hw : cl (rung j z) w = 0) :
    cl (rung 0 z) w = 0 := by
  rw [cl_zero,mem_lattice] at *
  obtain ⟨m,n,rfl⟩ := hw
  exact ⟨m*2^j,n,by rw [rung_pow z j]; push_cast; ring⟩

lemma rung_lift (z : ℍ) (j : ℕ) (w : ℂ) (hw : cl (rung 0 z) w = 0) :
    cl (rung j z) (2^j*w) = 0 := by
  rw [cl_zero,mem_lattice] at *
  obtain ⟨m,n,rfl⟩ := hw
  exact ⟨m,2^j*n,by rw [rung_pow z j]; push_cast; ring⟩

/-! ## Rotate at the CM chain -/

abbrev hub := rung 0 cm

def barRoot : ℂ := -1 - root

lemma root_mul : root * barRoot = 2 := by unfold barRoot; linear_combination -root_sq

lemma bar_sq : barRoot^2 + barRoot + 2 = 0 := by unfold barRoot; linear_combination root_sq

lemma rotate {j : ℕ} (hj : j ≤ 2) :
    Sends hub (rung j cm) (root^j) ∧ ∀ w,
      cl (rung j cm) (root^j*w) = 0 → cl hub w = 0 := by
  have h0 := cm_zero.carries (by decide) (by decide)
  have h1 := cm_one.carries (by decide) (by decide)
  interval_cases j
  · rw [pow_zero]
    exact ⟨sends_self _,by simp [hub]⟩
  · rw [pow_one]
    exact ⟨h0,fun w => (cm_zero.zero_iff w).mp⟩
  · rw [pow_two]
    exact ⟨h1.comp h0,fun w hw =>
      (cm_zero.zero_iff _).mp ((cm_one.zero_iff _).mp (by rwa [← mul_assoc]))⟩

lemma Route.rotate (h : Route ι cm z k) {j : ℕ} (hj : j ≤ 2) :
    Arc ι hub (rung j z) (k * root^j) :=
  (h j).pull (X.rotate hj).1 (pow_ne_zero _ cm_zero.ne) (X.rotate hj).2

lemma spin {w} (hw : cl hub w = 0) :
    cl hub (barRoot*w) = 0 :=
  (cm_zero.zero_iff _).mp (by
    rw [← mul_assoc,root_mul]
    simpa using rung_lift cm 1 w hw)

lemma Kills.rotate {w} (hw : Kills z k w) (j : ℕ) :
    cl (rung j z) (k * root^j * (barRoot^j*w)) = 0 := by
  rw [mul_assoc,← mul_assoc (root^j),← mul_pow,root_mul,mul_left_comm]
  exact rung_lift z j _ hw

/-! ## The final kernels -/

namespace PairWalk

def dot (w d : ℂ) (a b : ℕ) := a • w + b • d

structure Grid (p m : ℕ) (w d : ℂ) : Prop where
  cop : p.Coprime m
  odd_left : Odd p
  odd_right : Odd m
  left : addOrderOf (cl hub w) = p
  right : addOrderOf (cl hub d) = m

section

variable {G : Type} [AddCommGroup G]

private lemma shares {p m : ℕ} (hc : p.Coprime m) {x : G}
    (hp : p • x = 0) (hm : m • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hp) (addOrderOf_dvd_of_nsmul_eq_zero hm)))

private lemma val_inj {p : ℕ} [NeZero p] {x : G} (hx : addOrderOf x = p)
    {a b : ZMod p} (h : a.val • x = b.val • x) : a = b := by
  rw [nsmul_inj_mod,hx,Nat.mod_eq_of_lt a.val_lt,Nat.mod_eq_of_lt b.val_lt] at h
  exact ZMod.val_injective _ h

private lemma duo {p m : ℕ} [NeZero p] [NeZero m]
    (hc : p.Coprime m) {x y : G} (hx : addOrderOf x = p) (hy : addOrderOf y = m)
    {a a' : ZMod p} {b b' : ZMod m}
    (e : a.val • x + b.val • y = a'.val • x + b'.val • y) :
    a = a' ∧ b = b' := by
  have x0 : p • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hx)
  have y0 : m • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hy)
  have ex : a.val • x = a'.val • x := by
    apply sub_eq_zero.mp
    apply shares hc
    · rw [smul_sub,smul_comm p,smul_comm p,x0,smul_zero,smul_zero,sub_self]
    · have : a.val • x - a'.val • x = b'.val • y - b.val • y :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [e,add_comm])
      rw [this,
        smul_sub,smul_comm m,smul_comm m,y0,smul_zero,smul_zero,sub_self]
  rw [ex,add_right_inj] at e
  exact ⟨val_inj hx ex,val_inj hy e⟩

private lemma double_order {p : ℕ} {x : G} (hx : addOrderOf x = p)
    (odd : Odd p) (j : ℕ) : addOrderOf ((2^j:ℕ) • x) = p := by
  subst p
  exact ((Nat.coprime_two_right.mpr odd).pow_right j).addOrderOf_nsmul

end

variable {m : ℕ} [NeZero m] {w d : ℂ}

def mesh (w d : ℂ) (j : ℕ) (v : ZMod p × ZMod m) :=
  barRoot^j * dot w d v.1.val v.2.val

lemma Grid.mesh_inj (h : Grid p m w d) {j : ℕ} (hj : j ≤ 2) :
    Function.Injective (fun v : ZMod p × ZMod m => cl hub (mesh w d j v)) := by
  intro v v' e
  have e' := (rotate hj).1.map e
  rw [← sub_eq_zero,← map_sub] at e'
  have e'' := rung_forget cm j _ e'
  simp only [mesh,← mul_assoc,← mul_pow,root_mul,map_sub,sub_eq_zero] at e''
  have cdot (a b) :
      cl hub (2^j * dot w d a b) =
      a • ((2^j:ℕ) • cl hub w) + b • ((2^j:ℕ) • cl hub d) := by
    simp only [← map_nsmul, ← map_add]
    congr 1
    unfold dot
    simp only [nsmul_eq_mul]; push_cast; ring
  rw [cdot,cdot] at e''
  exact Prod.ext_iff.mpr (duo h.cop (double_order h.left h.odd_left j)
    (double_order h.right h.odd_right j) e'')

structure Reach (p m : ℕ) (w d : ℂ) (z : ℍ) (k : ℂ) : Prop
    extends Grid p m w d where
  path : Route (ZMod p × ZMod m) cm z k
  kill_left : Kills z k w
  kill_right : Kills z k d

lemma Reach.kernel (h : Reach p m w d z k) {j : ℕ} (hj : j ≤ 2) :
    Kernel hub (rung j z) (k * root^j) (mesh (p := p) (m := m) w d j) := by
  apply (h.path.rotate hj).kernel (h.mesh_inj hj)
  intro v
  unfold mesh dot
  rw [mul_add,mul_add,map_add]
  simp only [mul_smul_comm,map_nsmul,h.kill_left.rotate,h.kill_right.rotate,smul_zero,add_zero]

lemma Reach.collision (h : Reach p m w d z k) {w' : ℂ}
    (hw' : Kills z k w') (ho : p • cl hub w' = 0) :
    ∃ n : ℕ, n • cl hub w = cl hub w' := by
  obtain ⟨⟨a,b⟩,e⟩ := (h.kernel (j := 0) (by decide)).iff w' |>.mp (by simpa using! hw')
  simp only [mesh,pow_zero,one_mul,dot,map_add,map_nsmul] at e
  rw [e,smul_add,smul_comm p,
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h.left),smul_zero,zero_add] at ho
  have hd := shares h.cop ho (by rw [smul_comm m,
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h.right),smul_zero])
  exact ⟨a.val,by rw [e,hd,add_zero]⟩

private lemma start (hm : m = 1 ∨ m.Prime) (od : Odd m)
    (hd : m • cl hub d = 0) :
    ∃ z k, Route (ZMod m) cm z k ∧ Kills z k d := by
  rcases hm with rfl|hm
  · exact ⟨_,_,fun _ => Arc.refl (0 : ZMod 1) _,by simpa [Kills] using hd⟩
  obtain ⟨i,e⟩ := choose_nbr hm od cm d hd
  exact ⟨_,_, route od _ _,e⟩

lemma loop (hp : p.Prime) (op : Odd p) (hm : m = 1 ∨ m.Prime)
    (om : Odd m) (cop : p.Coprime m) (hd : addOrderOf (cl hub d) = m)
    (w : ZMod (p+1) → ℂ)
    (ho : ∀ i, addOrderOf (cl hub (w i)) = p)
    (apart : ∀ i i' (n : ℕ), n • cl hub (w i) = cl hub (w i') → i = i') :
    ∃ (z : ℍ) (e : ZMod (p+1) ≃ Hecke.Idx p),
      ∀ i, ∃ k, Reach p m (w i) d (nbr (e i) z) k := by
  obtain ⟨z,k,h,g⟩ := start hm om (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hd))
  have null i : p • cl hub (w i) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq (ho i))
  have hk i : p • cl (rung 0 z) (k*w i) = 0 := by
    rw [← map_nsmul,← mul_smul_comm]
    exact (h 0).map_null (by rw [map_nsmul]; exact null i)
  choose f hf using fun i => choose_nbr hp op z _ (hk i)
  have reach i : Reach p m (w i) d (nbr (f i) z) (scale (f i)*k) :=
    ⟨⟨cop,op,om,ho i,hd⟩, (route op z _).comp h,
      by rw [Kills,mul_assoc]; exact hf i,
      (route op z _).kill g⟩
  have inj : Function.Injective f := by
    intro i i' e
    obtain ⟨n,hn⟩ := (reach i).collision (by rw [e]; exact (reach i').kill_left) (null i')
    exact apart i i' n hn
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [Hecke.Idx,ZMod.card]⟩
  exact ⟨z,Equiv.ofBijective f bij,fun i => ⟨_,reach i⟩⟩

end PairWalk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X
