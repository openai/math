module
public import OAI.NumberTheory.BSD.AG.Curve.PointDiv
public import OAI.NumberTheory.BSD.AG.Curve.Monomial
public import OAI.NumberTheory.BSD.AG.Curve.Two

/-!
# The monomial basis

For the internal model; also fill the public MonomialAPI.
Base case: apply the calculation from Two. Induction:
use leading monomial and evaluation at the origin, then
division by z.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

open RankCircuits.EC (Weight weights mem_weights xpow ypow weight_eq)

variable {E : Geo} {A : Type} [CommRing A] {S T : Space} {R : LR}

theorem unit_section_lr (L : Line (Spec R)) : ∃ u : (Val (Spec R))ˣ, L.Section u.val := by
  let p : Point (Spec R) := ⟨R,RingHom.id R⟩
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp (L.regAt_frame p).eventually
  obtain ⟨a,ha,h⟩ := principal_at ho p hp
  exact ⟨L.frame p,fun q => hU (h q ((show IsUnit a from ha).map q.x))⟩

namespace Model
variable (m : Model E)

@[implicit_reducible] def mon (S : Space) (n i : ℕ) : Val (m.over S) :=
  m.zO S ^ (n-i) * m.xO S ^ xpow i * m.yO S ^ ypow i

theorem mon_section (S : Space) {n i : ℕ} (h : i ∈ weights n) :
    (n • m.thetaO S).Section (m.mon S n i) := by
  have hs := (((m.section_zO S).pow (n-i)).mul ((m.section_xO S).pow (xpow i))).mul
    ((m.section_yO S).pow (ypow i))
  obtain ⟨le,ne⟩ := mem_weights.mp h
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul,
    add_assoc, mul_comm _ 2, mul_comm _ 3, weight_eq ne, Nat.sub_add_cancel le] at hs
  exact hs

@[simp] theorem mon_bc (g : Hom S T) (n i : ℕ) :
    (m.bc g).val (m.mon T n i) = m.mon S n i := rfl

theorem mon_step (S : Space) {n i : ℕ} (h : i ∈ weights n) :
    m.mon S (n+1) i = m.zO S * m.mon S n i := by
  have := (mem_weights.mp h).1
  rw [mon, mon, show n+1-i = (n-i)+1 by omega, pow_succ']
  simp only [mul_assoc]

theorem mon_origin (S : Space) (n : ℕ) :
    (m.origin S).val (m.mon S n n) = (-1)^ypow n := by
  ext
  simp [mon]

theorem mon_unit (n : ℕ) (p : S R) :
    IsUnit (m.mon S n n (m.origin S p)) := by
  simp [mon]
  exact isUnit_one.neg.pow _

theorem evalSurj (S : Space) {n : ℕ} (hn : n ≠ 1) :
    m.EvalSurj (n • m.thetaO S) :=
  m.evalSurj_of_unit (m.mon_section S (mem_weights.mpr ⟨le_rfl,hn⟩)) (fun p => m.mon_unit n p.x)

local notation "F" => Hom.fst S (C m)

@[implicit_reducible] def comb (n : ℕ) (c : ℕ → Val S) : Val (m.over S) :=
  ∑ i ∈ weights n, (F).val (c i) * m.mon S n i

variable {n : ℕ} {L : Line S} {c d : ℕ → Val S}

@[implicit_reducible] def twist (L : Line S) (n : ℕ) : Line (m.over S) :=
  L.pull F + n • m.thetaO S

theorem twist_zero (L : Line S) : m.twist L 0 = L.pull F := by simp [twist]

theorem twist_succ (L : Line S) (n : ℕ) :
    m.twist L (n+1) = m.twist L n + m.thetaO S := by simp [twist, add_smul, add_assoc]

@[simp] theorem twist_origin (L : Line S) (n : ℕ) :
    (m.twist L n).pull (m.origin S) = L := by
  simp [twist]
  rfl

theorem comb_section (n : ℕ) (hc : ∀ i, L.Section (c i)) :
    (m.twist L n).Section (m.comb n c) := by
  rw [comb, ← Line.mem_sections]
  exact Submodule.sum_mem _ (fun i hi => ((hc i).pull F).mul (m.mon_section S hi))

theorem comb_congr (h : ∀ i ∈ weights n, c i = d i) :
    m.comb n c = m.comb n d :=
  Finset.sum_congr rfl (fun i hi => by rw [h i hi])

theorem comb_zero (c : ℕ → Val S) : m.comb 0 c = (F).val (c 0) := by
  rw [comb, show weights 0 = {0} by decide, Finset.sum_singleton, mon]
  simp [xpow, ypow]

theorem comb_step (n : ℕ) (hc : c 1 = 0) :
    m.comb (n+1) c =
      (F).val (c (n+1)) * m.mon S (n+1) (n+1) + m.zO S * m.comb n c := by
  have e : m.zO S * m.comb n c =
      ∑ i ∈ weights n, (F).val (c i) * m.mon S (n+1) i := by
    rw [comb, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [mul_left_comm, m.mon_step S hi])
  rw [e, comb]
  by_cases hn : n = 0
  · subst n
    rw [show weights (0+1) = weights 0 by decide, hc, map_zero, zero_mul, zero_add]
    rw [zero_add]
  · have w : weights (n+1) = insert (n+1) (weights n) := by
      ext; simp only [mem_weights, Finset.mem_insert]; omega
    rw [w, Finset.sum_insert (by simp [mem_weights])]

theorem comb_origin (n : ℕ) (hc : c 1 = 0) :
    (m.origin S).val (m.comb n c) = c n * (-1)^ypow n := by
  have z : (m.origin S).val (m.zO S) = 0 := Val.ext _ _ (fun _ => m.z_o _)
  cases n with
  | zero =>
    rw [comb_zero, show ypow 0 = 0 from rfl, pow_zero, mul_one]
    rfl
  | succ n =>
    rw [m.comb_step n hc, map_add, map_mul, map_mul, mon_origin, z, zero_mul, add_zero]
    rfl

variable {s : Val (m.over S)}

theorem untwist (hs : (m.twist L n).Section s) (x : S R) :
    ∃ (u : R) (t : Val (m.over (Spec R))), IsUnit u ∧
      (n • m.thetaO (Spec R)).Section t ∧
      ∀ q : m.C R, t (m.atPt q) = u * s (x,q) := by
  obtain ⟨u,hu⟩ := unit_section_lr (-(L.pull (test x)))
  let g := Hom.fst (Spec R) m.C
  have h := (hu.pull g).mul (hs.pull (m.bc (test x)))
  rw [Line.neg_pull, twist, Line.add_pull, Line.nsmul_pull, thetaO_bc] at h
  change (-(L.pull (test x)).pull g +
    ((L.pull (test x)).pull g + n • m.thetaO (Spec R))).Section _ at h
  rw [neg_add_cancel_left] at h
  refine ⟨_,_,u.isUnit.map (Val.eval (RingHom.id R : Spec R R)),h,fun q => ?_⟩
  rw [Val.mul_apply, Hom.val_apply, Hom.val_apply, bc_atPt]
  rfl

variable [CartierAPI]

theorem theta_sections [Smooth E A] {t : Val (m.over (Spec A))}
    (ht : (m.thetaO (Spec A)).Section t) :
    ∃ a : A, t = a • m.zO (Spec A) :=
  m.theta_sections_of_cartier (m.thetaCartier (good_spec E A)) ht

theorem scalar [Smooth E A] {t : Val (m.over (Spec A))}
    (ht : (0 : Line _).Section t) :
    ∃ a : A, t = a • 1 := by
  have hz := (m.section_zO _).mul ht
  rw [add_zero] at hz
  obtain ⟨a,ha⟩ := m.theta_sections hz
  exact ⟨a, (m.thetaCartier (good_spec E A)).cancel ht (Line.Section.one.smul a)
    (by rw [ha, mul_smul_comm, mul_one])⟩

theorem twist_one_origin (h : GoodOn E S) (hs : (m.twist L 1).Section s) :
    (m.origin S).val s = 0 := by
  refine Val.ext _ _ (fun {R} x => ?_)
  have := h x
  obtain ⟨u,t,hu,ht,e⟩ := m.untwist hs x
  rw [one_smul] at ht
  obtain ⟨a,rfl⟩ := m.theta_sections ht
  have z : a * m.z (m.o R) = u * s (x,m.o R) := e (m.o R)
  change s (x,m.o R) = 0
  exact hu.mul_right_eq_zero.mp (by rw [← z, z_o, mul_zero])

theorem twist_zero_const (hs : (m.twist L 0).Section s)
    (x : S R) (q : m.C R) : s (x,q) = s (x,m.o R) := by
  by_cases h : Smooth E R
  · obtain ⟨u,t,hu,ht,e⟩ := m.untwist hs x
    rw [zero_smul] at ht
    obtain ⟨a,rfl⟩ := m.scalar ht
    exact hu.mul_left_cancel ((e q).symm.trans (e (m.o R)))
  · rw [m.eq_o q h]

theorem const_of_reg (hs : Reg s) (x : S R) (q : m.C R) :
    s (x,q) = s (x,m.o R) :=
  m.twist_zero_const (L := 0)
    (by rwa [twist_zero, Line.zero_pull, Line.zero_section_iff]) x q

theorem leading (h : GoodOn E S) (hs : (m.twist L n).Section s) :
    ∃ a : Val S, L.Section a ∧ (n = 1 → a = 0) ∧
      (m.twist L n).Section ((F).val a * m.mon S n n) ∧
      (m.origin S).val ((F).val a * m.mon S n n) = (m.origin S).val s := by
  by_cases hn : n = 1
  · subst n
    refine ⟨0,L.section_zero, fun _ => rfl, ?_, ?_⟩
    · rw [map_zero,zero_mul]; exact Line.section_zero _
    · rw [map_zero,zero_mul,map_zero,m.twist_one_origin h hs]
  have hm := m.mon_section S (mem_weights.mpr ⟨le_refl n,hn⟩)
  have hs' := hs.pull (m.origin S)
  rw [twist_origin] at hs'
  have hi := (hm.pull (m.origin S)).inv (fun p => m.mon_unit n p.x)
  have ha := hs'.mul hi
  rw [Line.nsmul_pull, thetaO_origin, smul_zero, neg_zero, add_zero] at ha
  refine ⟨_,ha,fun h1 => (hn h1).elim,(ha.pull F).mul hm, ?_⟩
  let b := (m.origin S).val (m.mon S n n)
  have e : b.inv * b = 1 :=
    Val.ext _ _ (fun p => Ring.inverse_mul_cancel _ (m.mon_unit n p))
  change (m.origin S).val s * b.inv * b = _
  rw [mul_assoc, e, mul_one]

theorem comb_exists (h : GoodOn E S) (hs : (m.twist L n).Section s) :
    ∃ c : ℕ → Val S, (∀ i, L.Section (c i)) ∧ c 1 = 0 ∧ s = m.comb n c := by
  induction n generalizing s with
  | zero =>
    let a := (m.origin S).val s
    have ha := hs.pull (m.origin S)
    rw [twist_origin] at ha
    let c (i : ℕ) := if i = 0 then a else 0
    refine ⟨c, fun i => ?_, by simp [c], ?_⟩
    · unfold c; split
      · exact ha
      · exact L.section_zero
    · rw [comb_zero, show c 0 = a by simp [c]]
      exact Val.ext _ _ (fun p => m.twist_zero_const hs p.1 p.2)
  | succ n ih =>
    obtain ⟨a,ha,h1,hat,ea⟩ := m.leading h hs
    obtain ⟨u,hu,eu⟩ := m.divide h (hs.sub hat) (by rw [map_sub,ea,sub_self])
    rw [twist_succ, add_sub_cancel_right] at hu
    obtain ⟨c,hc,hc1,rfl⟩ := ih hu
    let d (i : ℕ) := if i = n+1 then a else c i
    have hd1 : d 1 = 0 := by
      unfold d
      split
      · exact h1 (by omega)
      · exact hc1
    refine ⟨d, fun i => ?_, hd1, ?_⟩
    · unfold d; split
      · exact ha
      · exact hc i
    · have e : m.comb n d = m.comb n c :=
        m.comb_congr (fun i hi => ite_eq_right (ne_of_lt (Nat.lt_succ_of_le (mem_weights.mp hi).1)))
      rw [m.comb_step n hd1, show d (n+1) = a by simp [d], e, ← eu, add_sub_cancel]

theorem comb_unique (h : GoodOn E S)
    (hc : ∀ i, L.Section (c i)) (hd : ∀ i, L.Section (d i))
    (hc1 : c 1 = 0) (hd1 : d 1 = 0)
    (he : m.comb n c = m.comb n d) :
    ∀ i ∈ weights n, c i = d i := by
  have top {k : ℕ} (e : m.comb k c = m.comb k d) : c k = d k :=
    (isUnit_one.neg.pow (ypow k)).mul_right_cancel (by
      rw [← m.comb_origin k hc1, ← m.comb_origin k hd1, e])
  induction n with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (mem_weights.mp hi).1
    exact top he
  | succ n ih =>
    have eq := top he
    rw [m.comb_step n hc1, m.comb_step n hd1, eq, add_right_inj] at he
    intro i hi
    by_cases htop : i = n+1
    · rw [htop]; exact eq
    · apply ih ((m.thetaCartier h).cancel (m.comb_section n hc) (m.comb_section n hd) he)
      rw [mem_weights] at hi ⊢
      omega

omit [CartierAPI] in
theorem comb_weight (n : ℕ) (c : ℕ → Val S) :
    m.comb n c = ∑ i : Weight n, (F).val (c i) * m.mon S n i :=
  (Finset.sum_attach _ _).symm

theorem expansion (h : GoodOn E S) (hs : (m.twist L n).Section s) :
    ∃! c : Weight n → Val S, (∀ i, L.Section (c i)) ∧
      s = ∑ i, (F).val (c i) * m.mon S n i := by
  obtain ⟨c,hc,hc1,rfl⟩ := m.comb_exists h hs
  refine ⟨fun i => c i, ⟨fun i => hc _, m.comb_weight n c⟩, ?_⟩
  rintro d ⟨hd,e⟩
  let f (i : ℕ) := if hi : i ∈ weights n then d ⟨i,hi⟩ else 0
  have fi (i : Weight n) : f i = d i := dite_eq_left i.prop
  have hf (i : ℕ) : L.Section (f i) := by
    unfold f; split
    · exact hd _
    · exact L.section_zero
  have eq : m.comb n c = m.comb n f := by
    rw [e, comb_weight]
    simp_rw [fi]
  have uni := m.comb_unique h hc hf hc1 (dite_eq_right (by simp [mem_weights])) eq
  exact funext fun i => ((uni i i.prop).trans (fi i)).symm

variable (A) [Smooth E A]

theorem exists_basis (n : ℕ) :
    ∃ b : Module.Basis (Weight n) A (n • m.thetaO (Spec A)).Γ,
      ∀ i, (b i).val = m.mon (Spec A) n i := by
  let N := n • m.thetaO (Spec A)
  let v : Weight n → N.Γ := fun i => ⟨_,m.mon_section _ i.prop⟩
  let r := Spec.equiv A
  let d (c : Weight n → A) (i : Weight n) := (r (c i)).val
  let g (f : Weight n → Val (Spec A)) :=
    ∑ i, (Hom.fst (Spec A) m.C).val (f i) * m.mon (Spec A) n i
  have e (c : Weight n → A) : (∑ i, c i • v i).val = g (d c) := by
    rw [Submodule.coe_sum]
    rfl
  have exp (t : N.Γ) : ∃! f, (∀ i, (0 : Line _).Section (f i)) ∧ t.val = g f :=
    m.expansion (good_spec E A) (n := n) (by
      rw [twist, Line.zero_pull, zero_add]; exact t.property)
  have li : LinearIndependent A v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hd (c : Weight n → A) (j) : (0 : Line _).Section (d c j) :=
      Line.zero_section_iff.mpr (r (c j)).reg
    have he : d c = d 0 :=
      (exp 0).unique ⟨hd c, by rw [← e, hc]⟩ ⟨hd 0, by rw [← e]; simp⟩
    exact r.injective (O.ext (congrFun he i))
  have span : ⊤ ≤ Submodule.span A (Set.range v) := by
    intro t _
    obtain ⟨f,hf,he⟩ := (exp t).exists
    let c (i) := r.symm ⟨_, Line.zero_section_iff.mp (hf i)⟩
    have eq : d c = f := funext fun i => congrArg O.val (r.apply_symm_apply _)
    have ht : t = ∑ i, c i • v i := Subtype.ext (by rw [e, eq, he])
    rw [ht]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
  exact ⟨Module.Basis.mk li span, fun i => congrArg Subtype.val (Module.Basis.mk_apply ..)⟩

def basis (n : ℕ) : Module.Basis (Weight n) A (n • m.thetaO (Spec A)).Γ :=
  (m.exists_basis A n).choose

@[simp] theorem basis_val (n : ℕ) (i : Weight n) :
    (m.basis A n i).val = m.mon (Spec A) n i :=
  (m.exists_basis A n).choose_spec i

theorem split_pos {n : ℕ} (hn : 0 < n) : m.Split (n • m.thetaO (Spec A)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 by rfl, one_smul]
    exact m.split_theta_of_cartier (m.thetaCartier (good_spec E A))
  | succ n _ ih => rw [succ_nsmul]; exact m.split_add ih

end Model

theorem monomialAPI [Model.CartierAPI] [CoordAPI] [ThetaAPI] : MonomialAPI where
  expansion h _ _ _ hs := (publicModel _).expansion h hs
  exists_basis E A _ _ n := (publicModel E).exists_basis A n

end OAI.NumberTheory.BSD.AG.Curve
