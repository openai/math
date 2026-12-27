module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cohom

/-!
# A finite approx. fundamental cycle detecting cup products

Local Euler formulation: liftability for shears has index p;
the resulting pairing has rank two. Dualize to obtain the cycle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

namespace Cycle

open Common Function

variable {p : Primes}
  {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Cyclotomic. -/
abbrev χ : Gq p →ₜ* ℤ_[p] := cyclo ℚ_[p] p

/-- Scalar continuous crossed homomorphisms. -/
def crosses (α : Gq p → ℤ_[p]) (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module ℤ_[p] M] : AddSubgroup (Gq p → M) where
  carrier := {f | Continuous f ∧ ∀ g h, f (g*h) = f g + α g • f h}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' hf hh := ⟨hf.1.add hh.1, fun g h => by simp [hf.2,hh.2,smul_add]; abel⟩
  neg_mem' hf := ⟨hf.1.neg, fun g h => by simp [hf.2,add_comm]⟩

abbrev X (p : Primes) : Type := crosses (p := p) (fun _ => 1) (ZMod p)
abbrev Y (p : Primes) : Type := crosses (p := p) χ (ZMod p)

lemma plus (a : X p) (g h : Gq p) : a.val (g*h) = a.val g + a.val h := by
  rw [a.property.2,one_smul]

/-- Two coordinate choices. -/
structure Axes (p : Primes) where
  a : X p
  b : X p
  s : Gq p
  t : Gq p
  as_one : a.val s = 1
  at_zero : a.val t = 0
  bs_zero : b.val s = 0
  bt_one : b.val t = 1

abbrev Chain (p : Primes) := FreeAbelianGroup (Gq p × Gq p)

def run (f : Gq p → Gq p → M) : Chain p →+ M := FreeAbelianGroup.lift (uncurry f)

lemma run_of (f : Gq p → Gq p → M) (g h : Gq p) :
    run f (FreeAbelianGroup.of (g,h)) = f g h := by simp [run]

lemma run_map (c : Chain p) (u : M →+ N) {f : Gq p → Gq p → M} {t : Gq p → Gq p → N}
    (r : ∀ g h, u (f g h) = t g h) : u (run f c) = run t c := by
  suffices u.comp (run f) = run t from DFunLike.congr_fun this _
  ext ⟨g,h⟩
  rw [AddMonoidHom.comp_apply,run_of,run_of,r]

variable [Module ℤ_[p] M]

def diff (f : Gq p → M) (g h : Gq p) : M := f (g*h) - f g - χ g • f h

def pulse (a : X p) (f : Gq p → M) (g h : Gq p) : M :=
  (a.val g).val • χ g • f h

def probe (c : Chain p) (a : X p) (f : Gq p → M) : M := run (pulse a f) c

def Sharp (A : Axes p) (c : Chain p) (τ : Gq p) : Prop :=
  ∀ y : Y p, probe c A.a y.val = 0 → probe c A.b y.val = 0 → y.val τ = 0 → y=0

variable [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul ℤ_[p] M]

lemma pad_map [Module ℤ_[p] N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul ℤ_[p] N]
    (u : M →+ N) (r : ℤ_[p]) (x : M) :
    u (r • x) = r • u x := by
  refine PadicInt.denseRange_natCast.induction_on r ?_ (by simp [Nat.cast_smul_eq_nsmul])
  exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const)

abbrev moduleOf (α : Gq p →ₜ* ℤ_[p]) (D : Type) [AddCommGroup D] [Module ℤ_[p] D]
    [TopologicalSpace D] [DiscreteTopology D] [ContinuousSMul ℤ_[p] D] : CRep ℤ (Gq p) :=
  intRep (fun g (x : D) => α g • x)
    (by simp) (by simp [mul_smul]) (fun _ => smul_add _) (fun _ => α.continuous.smul continuous_const)

variable (D : Type) [AddCommGroup D] [Module ℤ_[p] D]
    [TopologicalSpace D] [DiscreteTopology D] [ContinuousSMul ℤ_[p] D]

lemma crosses_card (n : ℕ) (d : CyclicOf (p.val^n) D) :
    Nat.card (crosses (χ (p:=p)) D) = (Nat.card D)^3 := by
  have := d.finite
  let T := moduleOf (χ (p:=p)) D
  have e : recip p T D = ⊤ := top_unique fun u _ g x => pad_map (M:=D) u _ x
  change Nat.card T.Z1 = _
  rw [euler T D n d d.killed n d.card, _root_.ite_eq_left rfl,e,AddSubgroup.card_top,d.card_hom d.killed]
  change Nat.card D * Nat.card D * Nat.card D = _
  ring

lemma Y_card (p : Primes) : Nat.card (Y p) = p.val ^ 3 :=
  (crosses_card _ 1 (by rw [pow_one]; exact cyclic_mod p)).trans
    (congrArg (· ^ 3) (cyclic_mod p).card)

local instance (p : Primes) : Finite (Y p) :=
  Nat.finite_of_card_ne_zero (by rw [Y_card]; exact pow_ne_zero _ p.2.ne_zero)

lemma crosses_other (α : Gq p →ₜ* ℤ_[p]) {g : Gq p}
    (h : algebraMap ℤ_[p] (ZMod p) (α g) ≠ algebraMap ℤ_[p] (ZMod p) (χ g)) :
    Nat.card (crosses α (ZMod p)) = p.val ^ 2 := by
  let T := moduleOf α (ZMod p)
  have e : recip p T (ZMod p) = ⊥ := by
    apply bot_unique
    intro u hu
    apply DFunLike.ext
    intro x
    have v : α g • u x = χ g • u x := (pad_map (M:=ZMod p) u _ x).symm.trans (hu g x)
    rw [Algebra.smul_def,Algebra.smul_def] at v
    exact of_not_not fun h' => h (mul_right_cancel₀ h' v)
  change Nat.card T.Z1 = _
  rw [euler_mod T p (cyclic_mod p).killed 1 ((cyclic_mod p).card.trans (pow_one _).symm),
    _root_.ite_eq_left rfl,e,AddSubgroup.card_bot,mul_one]

section Shear

variable {D} (i : ZMod p →+ D) (a b : X p)

def tap (g : Gq p) : ZMod p × ZMod p →+ ZMod p where
  toFun v := a.val g * v.1 + b.val g * v.2
  map_zero' := by simp
  map_add' := by simp [mul_add]; intros; abel

abbrev Box (p : Primes) (D : Type) := D × ZMod p × ZMod p

abbrev shear : CRep ℤ (Gq p) :=
  intRep (fun g (x : Box p D) => χ g • (x.1 + i (tap a b g x.2), x.2))
    (by
      have h (c : X p) : c.val 1 = 0 := by simpa using plus c 1 1
      simp [tap,h])
    (by
      intro g h x
      have e (v) : tap a b (g*h) v = tap a b h v + tap a b g v := by
        simp [tap,plus]; ring
      simp [Prod.smul_mk,e,pad_map,mul_smul,smul_add,add_assoc])
    (by simp [Prod.smul_mk,smul_add]; intros; abel)
    (by
      intro x
      have ha := a.property.1
      have hb := b.property.1
      have hi : Continuous i := continuous_of_discreteTopology
      simp only [tap,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      fun_prop)

def proj : (shear i a b).Z1 →+ Y p × Y p where
  toFun z :=
    (⟨fun g => (z g).2.1,z.continuous.snd.fst,fun g h => by beta_reduce; rw [z.mul]; rfl⟩,
     ⟨fun g => (z g).2.2,z.continuous.snd.snd,fun g h => by beta_reduce; rw [z.mul]; rfl⟩)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma proj_range (y : Y p × Y p) : y ∈ (proj i a b).range ↔
    ∃ f : Gq p → D, Continuous f ∧ ∀ g h,
      diff f g h = i (pulse a y.1.val g h + pulse b y.2.val g h) := by
  have key (v : Y p × Y p) g h : i (pulse a v.1.val g h + pulse b v.2.val g h) =
      χ g • i (tap a b g (v.1.val h,v.2.val h)) := by
    rw [← pad_map]
    congr 1
    simp [tap,pulse,Algebra.smul_def]; ring
  simp only [key,diff,sub_eq_iff_eq_add']
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,z.continuous.fst, fun g h => by rw [z.mul,← smul_add]; rfl⟩
  · rintro ⟨f,hf,e⟩
    refine ⟨.mk (fun g => (f g,y.1.val g,y.2.val g))
      (hf.prodMk (y.1.property.1.prodMk y.2.property.1)) ?_, rfl⟩
    intro g h
    rw [e,y.1.property.2,y.2.property.2,← smul_add]
    rfl

lemma proj_ker : Nat.card (proj i a b).ker = Nat.card (crosses (χ (p:=p)) D) := by
  have h (z : (proj i a b).ker) g : (z.val g).2 = 0 :=
    congrArg (fun y : Y p × Y p => (y.1.val g,y.2.val g)) z.property
  refine Nat.card_congr
    { toFun := fun z => ⟨_,z.val.continuous.fst,?_⟩
      invFun := fun y => ⟨.mk (fun g => (y.val g,0)) (y.property.1.prodMk continuous_const) ?_,rfl⟩
      left_inv := fun z => Subtype.ext (CRep.Z1.ext fun g => Prod.ext rfl (h z g).symm)
      right_inv := fun _ => rfl }
  · intro g g'
    rw [z.val.mul]
    change _ + χ g • (_ + i (tap a b g (z.val g').2)) = _
    rw [h,map_zero,map_zero,add_zero]
  · intro g g'
    change (_,_) = (y.val g,0) + χ g • ((y.val g'+i (tap a b g 0),0) : Box p D)
    simp [Prod.smul_mk,y.property.2]

variable {i} {n : ℕ} (inj : Injective i) (d : CyclicOf (p.val^n) D) (pos : n ≠ 0)

include inj d pos in
/-- Liftable pairs have index p. -/
lemma index {g : Gq p} (ha : a.val g ≠ 0) :
    Nat.card ((Y p × Y p) ⧸ (proj i a b).range) = p.val := by
  have := d.finite
  let T := shear i a b
  have k := (cyclic_mod p).killed.of_dvd (dvd_pow_self p.val pos)
  have kt : KilledBy (p.val^n) T := fun _ => Prod.ext (d.killed _) (Prod.ext (k _) (k _))
  let j : ZMod p →+ T := (AddMonoidHom.inl _ _).comp i
  let π : (T →+ D) →+ (ZMod p →+ D) := j.compHom'
  have e : recip p T D = π.ker := by
    apply SetLike.ext
    intro u
    change (∀ g x, _ = _) ↔ π u = 0
    have iff (s : Gq p) (x : T) : u (T.ρ s x) = χ s • u x ↔ π u (tap a b s x.2) = 0 := by
      have act : T.ρ s x = χ s • (x + j (tap a b s x.2)) := by
        refine Prod.ext rfl ?_
        change χ s • x.2 = χ s • (x.2 + 0)
        rw [add_zero]
      rw [act,pad_map,((Group.isUnit s).map χ).smul_left_cancel,map_add,add_eq_left]
      rfl
    constructor
    · intro h
      apply DFunLike.ext
      intro z
      have q := (iff g (0,z/(a.val g),0)).mp (h _ _)
      simpa [tap,mul_div_cancel₀ _ ha] using q
    · intro h s x
      exact (iff s x).mpr (DFunLike.congr_fun h _)
  have hs : Surjective π := d.extend kt j (fun _ _ h => inj (congrArg Prod.fst h))
  have ht : Nat.card T = Nat.card D * (p.val * p.val) := by
    change Nat.card (_ × _ × _) = _
    rw [Nat.card_prod,Nat.card_prod,(cyclic_mod p).card]
  have calculation : p.val * Nat.card (proj i a b).range * (Nat.card D)^3 =
      Nat.card (Y p × Y p) * (Nat.card D)^3 := by
    rw [mul_assoc,← crosses_card D n d,← proj_ker i a b,← size,
      euler T D n d kt (n+2) (by rw [ht,d.card,pow_add,pow_two]),
      _root_.ite_eq_left rfl,e]
    have h := size_onto _ hs
    rw [d.card_hom kt,d.card_hom k,(cyclic_mod p).card] at h
    rw [mul_assoc (Nat.card T),mul_left_comm p.val,← mul_assoc p.val,← h,ht,proj_ker,
      crosses_card D n d,Nat.card_prod,Y_card]
    ring
  have h := mul_right_cancel₀ (pow_ne_zero _ Nat.card_pos.ne') calculation
  exact mul_right_cancel₀ Nat.card_pos.ne'
    ((AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm.trans h.symm)

lemma hit {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (c : CyclicOf n C) (f : A →+ B) (k : KilledBy n B) (x : B)
    (h : ∀ u : B →+ C, (∀ t, u (f t) = 0) → u x = 0) : ∃ t, f t = x := by
  let q := QuotientAddGroup.mk' f.range
  refine (QuotientAddGroup.eq_zero_iff _).mp (c.eq_zero ?_ (fun u => h (u.comp q) (fun t => ?_)))
  · intro y
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective f.range y
    rw [← map_nsmul,k,map_zero]
  · exact (congrArg u ((QuotientAddGroup.eq_zero_iff _).mpr ⟨t,rfl⟩)).trans (map_zero _)

variable (A : Axes p)

include inj d pos in
lemma character :
    ∃ u : (Y p × Y p) →+ ZMod p, ∃ τ : Gq p,
      (∀ y ∈ (proj i A.a A.b).range, u y = 0) ∧
      ∀ y : Y p, u (y,0) = 0 → u (0,y) = 0 → y.val τ = 0 → y=0 := by
  let R := (proj i A.a A.b).range
  have hr : Nat.card (_ ⧸ R) = p.val :=
    index _ _ inj d pos (g:=A.s) (by rw [A.as_one]; exact one_ne_zero)
  have := isAddCyclic_of_prime_card hr
  let e : (_ ⧸ R) ≃+ ZMod p :=
    addEquivOfAddCyclicCardEq (hr.trans (cyclic_mod p).card.symm)

  let u := e.toAddMonoidHom.comp (QuotientAddGroup.mk' R)
  have hu y : u y = 0 ↔ y ∈ R := (e.map_eq_zero_iff).trans (QuotientAddGroup.eq_zero_iff _)
  let v := (u.comp (AddMonoidHom.inl _ _)).prod (u.comp (AddMonoidHom.inr _ _))
  have surj : Surjective v := by
    intro z
    apply hit (cyclic_mod p) v (fun _ => Prod.ext ((cyclic_mod p).killed _) ((cyclic_mod p).killed _))
    intro t ht
    let r := t (1,0)
    let s := t (0,1)
    have eval (x y : ZMod p) : t (x,y) = x*r+y*s := by
      have hx : x.val • ((1,0) : ZMod p × ZMod p) + y.val • (0,1) = (x,y) := by ext <;> simp
      rw [← hx,map_add,map_nsmul,map_nsmul]
      simp [r,s]
    let c := r.val • A.a + s.val • A.b
    have ceq (g) : c.val g = r * A.a.val g + s * A.b.val g := by
      change r.val • A.a.val g + s.val • A.b.val g = _
      simp
    have hall (y : Y p × Y p) : y ∈ (proj i c 0).range := by
      have h : (r.val • y.1,s.val • y.1) ∈ R := by
        apply (hu _).mp
        have dec : (r.val • y.1,s.val • y.1) =
            r.val • (y.1,(0:Y p)) + s.val • (0,y.1) := by simp
        rw [dec,map_add,map_nsmul,map_nsmul]
        simp only [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm r,mul_comm s,← eval]
        exact ht y.1
      obtain ⟨f,hf,q⟩ := (proj_range i _ _ _).mp h
      refine (proj_range ..).mpr ⟨f,hf,fun g h => ?_⟩

      rw [q]; congr 1
      simp [pulse,ceq,Algebra.smul_def]
      ring
    have hc g : c.val g = 0 := by
      by_contra h
      have : Subsingleton (_ ⧸ (proj i c 0).range) :=
        subsingleton_of_forall_eq 0 (QuotientAddGroup.mk'_surjective _ |>.forall.mpr
          (fun y => (QuotientAddGroup.eq_zero_iff _).mpr (hall y)))
      exact p.2.ne_one ((index _ 0 inj d pos h).symm.trans Nat.card_unique)
    have hr0 : r = 0 := by simpa [ceq,A.as_one,A.bs_zero] using hc A.s
    have hs0 : s = 0 := by simpa [ceq,A.at_zero,A.bt_one] using hc A.t
    simpa [hr0,hs0] using eval z.1 z.2
  have hv : Nat.card v.ker = p.val ^ 1 := by
    apply mul_left_cancel₀ (show Nat.card (ZMod p × ZMod p) ≠ 0 from Nat.card_pos.ne')
    rw [← size_onto v surj,Y_card,Nat.card_prod,(cyclic_mod p).card]; ring
  let ev (g : Gq p) : v.ker →+ ZMod p :=
    { toFun := fun y => y.val.val g
      map_zero' := rfl
      map_add' _ _ := rfl }
  obtain ⟨τ,hτ⟩ := cut (· = (0 : v.ker)) rfl (fun _ => ev)
    (fun _ _ h => Subtype.ext (Subtype.ext (funext h))) hv.le
  refine ⟨u,τ 0,fun y => (hu y).mpr,fun y hy hy' h => ?_⟩
  exact congrArg Subtype.val (hτ ⟨y,Prod.ext hy hy'⟩ (fun j => by fin_cases j; exact h))

include inj d pos in
lemma detect' (k : KilledBy (p.val^n) M) {f : Gq p → M} (hf : Continuous f) :
    ∃ c τ, run (diff f) c = 0 ∧ Sharp A c τ := by
  obtain ⟨u,τ,hu,base⟩ := character inj d pos A
  let e (g h : Gq p) : (Y p × Y p) →+ D :=
    { toFun := fun y => i (pulse A.a y.1.val g h + pulse A.b y.2.val g h)
      map_zero' := by simp [pulse]
      map_add' := by simp [pulse,smul_add]; intros; abel }
  let sample := (run (diff f)).prod (run e)
  have ready : ∃ c, sample c = (0,i.comp u) := by
    apply hit d sample (fun _ => Prod.ext (k _) (DFunLike.ext _ _ fun _ => d.killed _))
    intro t ht
    have ky : KilledBy (p.val^n) (Y p) :=
      fun _ => Subtype.ext (funext fun _ => (cyclic_mod p).killed.of_dvd (dvd_pow_self _ pos) _)
    obtain ⟨y,hy⟩ := (d.eval_bijective (fun _ => Prod.ext (ky _) (ky _))).2
      (t.comp (AddMonoidHom.inr _ _))
    have eq (w) : t (0,w) = w y := DFunLike.congr_fun hy.symm w
    let v := -(t.comp (AddMonoidHom.inl _ _))
    have lift (g h) : diff (v ∘ f) g h = e g h y := by
      have : t ((diff f g h,0)+(0,e g h)) = 0 := by
        simpa [sample,run_of] using ht (FreeAbelianGroup.of (g,h))
      rw [map_add,eq] at this
      simpa [diff,pad_map] using show v (diff f g h) = _ from (neg_eq_of_add_eq_zero_right this)
    rw [eq,AddMonoidHom.comp_apply,hu y,map_zero]
    exact (proj_range ..).mpr ⟨_,continuous_of_discreteTopology.comp hf,lift⟩
  obtain ⟨c,hc⟩ := ready
  have zero (z : Y p × Y p) (δ : Gq p → Gq p → ZMod p)
      (eq : ∀ g h, e g h z = i (δ g h)) (h : run δ c = 0) : u z = 0 := by
    apply inj
    have hz : i (u z) = run e c z := DFunLike.congr_fun (congrArg Prod.snd hc.symm) z
    rw [hz]
    have q := run_map c (AddMonoidHom.eval z) (f:=e) (t:=fun g h => i (δ g h)) eq
    rw [← run_map c i (f:=δ) (by simp),h] at q
    exact q
  refine ⟨c,τ,congrArg Prod.fst hc,fun y ha hb => base y ?_ ?_⟩
  · exact zero _ _ (by simp [e,pulse]) ha
  · exact zero _ _ (by simp [e,pulse]) hb

end Shear

open Topology in
/-- Given a cochain with discrete p-power coefficients, we can find a chain
killing its differential while retaining cup detection in characteristic p. -/
theorem detect (A : Axes p) {n : ℕ} (pos : n ≠ 0) (k : KilledBy (p.val^n) M)
    {f : Gq p → M} (hf : Continuous f) :
    ∃ c τ, run (diff f) c = 0 ∧ Sharp A c τ := by
  let : Algebra ℤ_[p] (ZMod (p.val^n)) := (PadicInt.toZModPow n).toAlgebra
  have : ContinuousSMul ℤ_[p] (ZMod (p.val^n)) := by
    apply continuousSMul_of_algebraMap
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    refine tendsto_nhds_of_eventually_eq ?_
    have hp : ‖(0 : ℤ_[p])‖ < (p.val : ℝ)^(-(n:ℤ)) := by
      rw [norm_zero]; exact zpow_pos (by exact_mod_cast p.2.pos) _
    filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hp)] with x hx
    apply (RingHom.mem_ker (f := PadicInt.toZModPow n)).mp
    rw [PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact le_of_lt hx
  have d : CyclicOf (p.val^n) (ZMod (p.val^n)) :=
    ⟨pow_ne_zero _ p.2.ne_zero,inferInstance,by simp⟩
  obtain ⟨i,hi⟩ := not_forall.mp (mt (d.eq_zero ((cyclic_mod p).killed.of_dvd (dvd_pow_self _ pos))) one_ne_zero)

  refine detect' (i:=i) ?_ d pos A k hf
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h
  exact hi (by rw [← inv_mul_cancel₀ h, ← ZMod.natCast_zmod_val x⁻¹,
    ← nsmul_eq_mul,map_nsmul,hx,smul_zero])

end Cycle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
