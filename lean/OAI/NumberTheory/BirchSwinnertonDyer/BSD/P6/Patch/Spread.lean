module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Sail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Label
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Selection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.VertexSeries

/-!
# Two-step enlargement: specialized spreading, Frobenius placement and evaluation suites
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {k : Type} [Field k]
variable {ρ : RepMat Γ ι ℤ_[p]} {a : ℤ_[p]} {P : Primes → Polynomial ℤ_[p]}
variable {τ : Branch p}

theorem pass_smul {R S : Type} [CommRing R] [CommRing S] (i : R →+* S)
    (x : R) (A : Matrix ι ι R) :
    i.mapMatrix (x • A) = i x • i.mapMatrix A := by
  ext r c : 1; exact map_mul i x (A r c)

theorem Spread.pass {k' : Type} [Field k'] {i : ℤ_[p] →+* k} (h : Spread ρ a i)
    (f : k →+* k') : Spread ρ a (f.comp i) where
  span := by
    let W := Submodule.span k' (Set.range (pushM (f.comp i) ρ))
    have hh (A : Matrix ι ι k) : f.mapMatrix A ∈ W := by
      have : A ∈ Submodule.span k (Set.range (pushM i ρ)) := by simp [h.span]
      induction this using Submodule.span_induction with
      | zero => rw [map_zero]; exact W.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact W.add_mem h₁ h₂
      | smul x A _ h => rw [pass_smul]; exact W.smul_mem _ h
      | mem A hA =>
        obtain ⟨g,rfl⟩ := hA
        exact Submodule.subset_span ⟨g,rfl⟩
    apply eq_top_iff.mpr
    rintro A -
    induction A using Matrix.induction_on' with
    | h_zero => exact W.zero_mem
    | h_add _ _ h₁ h₂ => exact W.add_mem h₁ h₂
    | h_std_basis r c x =>
      simpa [Matrix.smul_single] using W.smul_mem x (hh (Matrix.single r c 1))
  arch := by
    intro h'
    apply h.arch
    have hinj : Function.Injective (f.mapMatrix (m := ι)) := by
      intro A B h
      ext r c; exact f.injective (congrFun (congrFun h r) c)
    apply hinj; rwa [map_one,pass_smul]

theorem descend_Fp (i : ℤ_[p] →+* k) (hp : (p.val : k) = 0) :
    ∃ f : ZMod p.val →+* k, f.comp PadicInt.toZMod = i := by
  have h : RingHom.ker PadicInt.toZMod ≤ RingHom.ker i := by
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,hp]
  exact ⟨_, RingHom.liftOfSurjective_comp _ (ZMod.ringHom_surjective _) ⟨i,h⟩⟩

theorem Frame.pass (h : Frame S ρ P a) (hv : (p.val : k) = 0 → Vertical ρ a)
    (i : ℤ_[p] →+* k) :
    Spread ρ a i := by
  by_cases hp : (p.val : k) = 0
  · obtain ⟨f,rfl⟩ := descend_Fp i hp
    exact Spread.pass (hv hp) f
  · obtain ⟨f,rfl⟩ := extend_Qp i (isUnit_iff_ne_zero.mpr hp)
    exact h.spread.pass f

theorem Frame.sail_spread (h : Frame S ρ P (sign τ)) (hv : (p.val : k) = 0 → Vertical ρ (sign τ))
    (φ : Board p m →+* k) :
    Submodule.span k (Set.range (pushM φ (sail ρ τ m))) = ⊤ ∧
    pushM φ (sail ρ τ m) mirror ≠ 1 := by
  have hs := h.pass hv (φ.comp (algebraMap ℤ_[p] _))
  have E (g) : pushM φ (sail ρ τ m) g =
      φ (coat τ m g) • pushM (φ.comp (algebraMap ℤ_[p] _)) ρ (blur g) := by
    change φ.mapMatrix _ = _
    rw [sail_apply,pass_smul]; rfl
  refine ⟨?_,?_⟩
  · apply eq_top_iff.mpr
    rw [← hs.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have hu := (((Group.isUnit (still g)).map (coat τ m)).map φ).ne_zero
    apply (Submodule.smul_mem_iff _ hu).mp
    exact Submodule.subset_span ⟨still g, by rw [E, blur_still]⟩
  · rw [E, coat_mirror, blur_mirror, map_intCast]
    convert hs.arch using 2
    rw [map_intCast]

/-! ## Shadow and impulse

The normal subgroup acting trivially on both old representations, and its cosets
with one dial coordinate set to 1.
-/

variable {g : G}

def shadow (p : Primes) (m : Finset Tape) : Subgroup G where
  carrier := {g | blur g = 1 ∧ ∀ q ∈ m, dial p q g = 0}
  one_mem' := ⟨map_one _, by simp⟩
  inv_mem' := @fun _ h => ⟨by simp [h.1], fun q hq => by simp [h.2 q hq]⟩
  mul_mem' := @fun _ _ h j => ⟨by simp [h.1,j.1],
    fun q hq => by simp [dial_mul,h.2 q hq,j.2 q hq]⟩

instance (p m) : (shadow p m).Normal where
  conj_mem g hg u := ⟨by simp [hg.1], fun q hq => by rw [dial_conj,hg.2 q hq]⟩

theorem shadow_sail (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (hg : g ∈ shadow p m) :
    sail ρ τ m g = 1 := by
  rw [sail_scalar _ _ _ hg.1, coat_one _ (by simp [cycG_apply,hg.1]) hg.2,one_smul]

theorem shadow_aft (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (hg : g ∈ shadow p m) :
    aft ρ τ m g = 1 := by
  rw [aft,twin_apply,shadow_sail ρ τ ((shadow p m).inv_mem hg)]
  simp [cycG_apply,hg.1]

structure Impulse (p : Primes) (m : Finset Tape) (q : Tape) (g : G) : Prop where
  mem : q ∈ m
  blank : blur g = 1
  exp (r : Tape) : r ∈ m → dial p r g = if r=q then 1 else 0

namespace Impulse

variable (h : Impulse p m q g)
include h

theorem one : dial p q g = 1 := by simp [h.exp _ h.mem]

theorem cyc_one : cycG p g = 1 := by simp [cycG_apply,h.blank]

theorem to_shadow (e : n ⊆ m) (hn : q ∉ n) : g ∈ shadow p n :=
  ⟨h.blank,fun r hr => by rw [h.exp _ (e hr), _root_.ite_eq_right (ne_of_mem_of_not_mem hr hn)]⟩

theorem coat_eq (τ : Branch p) : coat τ m g = 1 + key p m q := by
  rw [coat_single τ h.cyc_one h.mem (fun r hr hn => by simp [h.exp r hr,hn]),
    h.one, helix_one]

theorem sail_eq (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) :
    sail ρ τ m g = (1 + key p m q) • 1 := by
  rw [sail_scalar _ _ _ h.blank,h.coat_eq]

theorem test_eq (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) :
    (1 - sail ρ τ m g).det = (-key p m q) ^ Fintype.card ι := by
  rw [h.sail_eq,add_smul,one_smul,sub_add_eq_sub_sub,sub_self,zero_sub,← neg_smul,
    Matrix.det_smul, Matrix.det_one, mul_one]

theorem conj (u : G) : Impulse p m q (u*g*u⁻¹) :=
  ⟨h.mem,by simp [h.blank],fun r hr => by rw [dial_conj,h.exp r hr]⟩

theorem stable : ∀ᶠ x in fine g, Impulse p m q x := by
  have he : ∀ᶠ x in fine g, ∀ r ∈ m, dial p r x = dial p r g :=
    (eventually_all_finset m).mpr fun _ _ => fine_dial ..
  filter_upwards [fine_blur g,he] with x hx he
  exact ⟨h.mem,hx.trans h.blank,fun r hr => by rw [he _ hr,h.exp _ hr]⟩

theorem find {P : G → Prop} (hp : ∀ᶠ x in fine g, P x) (t : Finset Tape) :
    ∃ r, Returning p r ∧ Away r t ∧ Impulse p m q (frob r) ∧ ∃ u : G, P (u*frob r*u⁻¹) := by
  obtain ⟨r,hr,ha,u,hi,hP⟩ := returning_frob h.cyc_one (h.stable.and hp) t
  exact ⟨r,hr,ha,by simpa [← mul_assoc] using hi.conj u⁻¹,u,hP⟩

end Impulse

theorem Impulse.donor (hi : Impulse p m q (frob r)) (hr : r ∉ m) : Donor p m r :=
  ⟨q,hi.mem,ne_of_mem_of_not_mem hi.mem hr,by rw [hi.one]; exact one_ne_zero⟩

theorem Mobile.impulse (hm : Mobile p m) (hq : q ∈ m) :
    Impulse p m q (tau p q) := by
  have h := tau_inertia p q
  refine ⟨hq,h.blur_eq_one (hm.ret hq).moving,fun r hr => ?_⟩
  split
  · subst r; exact (hm.ret hq).dial_tau
  · exact h.dial_zero (hm.apart hq hr (Ne.symm ‹_›)) p

theorem Mobile.remote (hm : Mobile p m) (hq : q ∈ m) :
    ∃ y, Mobile p (enlarge m y) ∧ Fresh m y ∧
      ∀ i, Impulse p m q (frob (y i)) := by
  apply hm.pick (P := fun _ r => Impulse p m q (frob r))
  intro _ t
  obtain ⟨r,hr,ha,hi,-⟩ := (hm.impulse hq).find (P := fun _ => True) (by simp) t
  exact ⟨r,hr,ha,hi⟩

theorem Mobile.adjust (hm : Mobile p m) {f : G → Prop}
    (hf : ∀ q ∈ m, q ∉ n → ∀ x t, Inertia q t → f x → f (x*t))
    (hg : g ∈ shadow p n) (hg' : f g)
    (hq : q ∈ m) (hq' : q ∉ n) :
    ∃ x, Impulse p m q x ∧ f x := by
  let d (r : Tape) : ℤ_[p] := if r=q then 1 else 0
  have build (s : Finset Tape) (hs : s ⊆ m \ n) :
      ∃ x, blur x = 1 ∧ f x ∧ ∀ r ∈ m, r ∈ n ∨ r ∈ s → dial p r x = d r := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨g,hg.1,hg',?_⟩
      rintro r _ (hr | hr)
      · simp [hg.2 r hr,d,ne_of_mem_of_not_mem hr hq']
      · simp at hr
    | @insert r s _ ih =>
      obtain ⟨hr,hs⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨hr,hr'⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨x,hb,hx,h⟩ := ih hs
      obtain ⟨t,ht,hd⟩ := (hm.ret hr).dial_full (d r - dial p r x)
      refine ⟨x*t,by simp [hb,ht.blur_eq_one (hm.ret hr).moving],
        hf r hr hr' _ _ ht hx,fun u hu hu' => ?_⟩
      rw [dial_mul]
      by_cases he : u = r
      · rw [he,hd,add_sub_cancel]
      · rw [ht.dial_zero (hm.apart hr hu (Ne.symm he)),add_zero]
        exact h _ hu (by simpa [he] using hu')
  obtain ⟨x,hb,hx,h⟩ := build _ (Finset.Subset.refl _)
  exact ⟨x,⟨hq,hb,fun r hr => h _ hr (by simp [hr, em])⟩,hx⟩

/-! ## Evaluation pairs -/

theorem Law.conj_fixed {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {σ : RepMat G ι R} {z : G → ι → M} (h : Law σ z) (hg : σ g = 1) (u : G) :
    z (u*g*u⁻¹) = act (σ u) (z g) := by
  rw [h,h u g,map_mul,hg,mul_one,add_comm (z u),add_assoc,← h u u⁻¹,
    mul_inv_cancel,h.one,add_zero]

theorem act_lossless {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (σ : RepMat G ι R) (g) : Function.Injective (act (M := M) (σ g)) :=
  Function.LeftInverse.injective (g := act (σ g⁻¹))
    fun _ => by rw [← mul_act,← map_mul,inv_mul_cancel,map_one,one_act]

theorem star_dot_act (σ : RepMat G ι k) (χ : G →* k) (g) (b v : ι → k) :
    act (starM χ σ g) b ⬝ᵥ act (σ g) v = χ g * (b ⬝ᵥ v) := by
  rw [starM_apply, act_eq, act_eq, Matrix.smul_mulVec, smul_dotProduct,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec, smul_eq_mul]

variable {H : Type} [AddCommGroup H] [Module k H]

structure FullPair (A : G → H →ₗ[k] (ι → k)) (β : G → ι → k) (w : Bool → G) : Prop where
  onto (i) : Function.Surjective (A (w i))
  joint : Function.Surjective (fun v i => β (w i) ⬝ᵥ A (w i) v)

structure Launch (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    (φ : Board p m →+* k)
    (A : G → H →ₗ[k] (ι → k)) (β : G → ι → k) : Prop where
  primal (v) : letI := Module.compHom k φ
               Primal (arena S m) (sail ρ τ m) (fun g => A g v)
  peace : letI := Module.compHom k φ
          Peace (arena S m) (aft ρ τ m) β
  dim : Fintype.card ι < Module.finrank k H
  joint_inj (v) : (∀ g, A g v = 0) → v = 0
  class_ne (b) : letI := Module.compHom k φ
                 β ≠ post (aft ρ τ m) b

variable {A : G → H →ₗ[k] (ι → k)} {β : G → ι → k} {φ : Board p m →+* k}

namespace Launch
variable (h : Launch S ρ τ φ A β)
include h

theorem transfer {w w' : Bool → G} (hw : FullPair A β w)
    (hg : ∀ i, w' i ∈ shadow p m)
    (he : ∀ i, ∃ u : G, A (u*w' i*u⁻¹) = A (w i) ∧ β (u*w' i*u⁻¹) = β (w i)) :
    FullPair A β w' := by
  let := Module.compHom k φ
  let V := sail ρ τ m
  let W := aft ρ τ m
  choose u hu hu' using he
  have ha (i v) : A (w i) v = act (V (u i)) (A (w' i) v) := by
    rw [← hu]
    exact (h.primal v).law.conj_fixed (shadow_sail _ _ (hg i)) _
  have hb (i) : β (w i) = act (W (u i)) (β (w' i)) :=
    (hu' i).symm.trans (h.peace.law.conj_fixed (shadow_aft _ _ (hg i)) _)
  constructor
  · intro i b
    obtain ⟨v,hv⟩ := hw.onto i (act (V (u i)) b)
    rw [ha] at hv
    exact ⟨v,act_lossless V _ hv⟩
  · intro b
    let χ := pushC φ (pushC (algebraMap ℤ_[p] _) (cycG p))
    obtain ⟨v,hv⟩ := hw.joint (fun i => χ (u i) * b i)
    refine ⟨v,funext fun i => mul_left_cancel₀ ((Group.isUnit (u i)).map χ).ne_zero ?_⟩
    have e : β (w i) ⬝ᵥ A (w i) v = χ (u i) * b i := congrFun hv i
    have E : pushM φ W = starM χ (pushM φ V) := pushM_starM ..
    rw [← e, hb, ha, ← star_dot_act (pushM φ V), ← E]
    rfl

theorem quiet (hq : Away q (arena S m)) {t} (ht : Inertia q t) (x : G) :
    A (x*t) = A x ∧ β (x*t) = β x := by
  let := Module.compHom k φ
  constructor
  · apply LinearMap.ext
    intro v
    have hv := (h.primal v).law x t
    have ht' := (h.primal v).quiet q hq t ht
    simpa [ht'] using hv
  · rw [h.peace.law,h.peace.quiet q hq t ht,act_zero,add_zero]

variable [FiniteDimensional k H]

theorem stable (x : G) : ∀ᶠ y in fine x, A y = A x ∧ β y = β x := by
  let := Module.compHom k φ
  let b := Module.finBasis k H
  have hb : ∀ᶠ y in fine x, ∀ i, A y (b i) = A x (b i) :=
    eventually_all.mpr fun i => (h.primal (b i)).toTrail.fine _
  exact (hb.mono fun _ hh => b.ext hh).and (h.peace.toTrail.fine _)

theorem insert_pair (hn : Mobile p n) (e : m ⊆ n)
    (y : Bool → Tape) (hy : ∀ i, y i ∈ n) (hy' : ∀ i, y i ∉ m)
    (w : Bool → G) (hs : ∀ i, w i ∈ shadow p m) (hw : FullPair A β w) :
    ∃ x, Mobile p (enlarge n x) ∧ Fresh n x ∧
      (∀ i, Impulse p n (y i) (frob (x i))) ∧ FullPair A β (fun i => frob (x i)) := by
  let f i u := A u = A (w i) ∧ β u = β (w i)
  let P i q := Impulse p n (y i) (frob q) ∧ ∃ u : G, f i (u*frob q*u⁻¹)
  have find (i t) : ∃ q, Returning p q ∧ Away q t ∧ P i q := by
    obtain ⟨v,hv,ha,hb⟩ := hn.adjust (f := f i) (by
      intro q hq hq' x t ht hx
      obtain ⟨l,r⟩ := h.quiet (hn.away_arena e hq hq' S) ht x
      exact ⟨l.trans hx.1,r.trans hx.2⟩) (hs i) ⟨rfl,rfl⟩ (hy i) (hy' i)
    exact hv.find (P := f i) ((h.stable v).mono fun _ hh => ⟨hh.1.trans ha,hh.2.trans hb⟩) t
  obtain ⟨x,hx,hf,hP⟩ := hn.pick find
  exact ⟨x,hx,hf,fun i => (hP i).1,
    h.transfer hw (fun i => (hP i).1.to_shadow e (hy' i)) fun i => (hP i).2⟩

end Launch

/-! ## Packaging the two-stage enlargement -/

theorem Impulse.cost_ne (hi : Impulse p m q (frob r)) (hr : Returning p r)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) : cost ρ τ m r ≠ 0 := by
  rw [hr.cost_eq,hi.test_eq]
  intro h
  have hh := congrArg (lone p hi.mem) h
  rw [map_pow,map_neg,lone_key,map_zero] at hh
  exact pow_ne_zero _ (neg_ne_zero.mpr PowerSeries.X_ne_zero) hh

theorem Impulse.kick (hi : Impulse p m q g)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (x : Bool → Tape) :
    let l := enlarge m x
    ∃ f, sail ρ τ l g = (1 + f) • 1 ∧
      f - key p l q ∈ Ideal.span (Set.range fun i => key p l (x i)) := by
  intro l
  refine ⟨coat τ l g - 1, by rw [sail_scalar _ _ _ hi.blank, add_sub_cancel], ?_⟩
  rw [sub_sub, ← Ideal.Quotient.eq, coat_apply, hi.blank, map_one, Units.val_one,
    map_one, one_mul, map_prod, Finset.prod_eq_single q]
  · rw [hi.one,helix_one]
  · intro r hr hn
    rcases mem_enlarge.mp hr with hr|⟨i,rfl⟩
    · rw [hi.exp _ hr, _root_.ite_eq_right hn, helix_zero, map_one]
    · apply helix_kill p; rw [Ideal.Quotient.eq_zero_iff_mem]; apply Ideal.subset_span; exact ⟨i,rfl⟩
  · exact fun hn => (hn (sub_enlarge m x hi.mem)).elim

structure Boost (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (φ : Board p m →+* k)
    (A : G → H →ₗ[k] (ι → k)) (β : G → ι → k) (y x : Bool → Tape) : Prop where
  remote : Fresh m y
  main : Fresh (enlarge m y) x
  mobile : Mobile p (enlarge (enlarge m y) x)
  guarded : Guarded p (enlarge (enlarge m y) x)
  cost_y (i) : cost ρ τ m (y i) ≠ 0
  cost_x (i) : cost ρ τ (enlarge m y) (x i) ≠ 0
  remote_test (i) : φ ((1 - sail ρ τ m (frob (y i))).det) ≠ 0
  main_one (i) : sail ρ τ m (frob (x i)) = 1
  kick (i) :
    let l := enlarge (enlarge m y) x
    ∃ f, sail ρ τ l (frob (x i)) = (1 + f) • 1 ∧
      f - key p l (y i) ∈ Ideal.span (Set.range fun j => key p l (x j))
  full : FullPair A β (fun i => frob (x i))

theorem Launch.advance_of_full [FiniteDimensional k H]
    (h : Launch S ρ τ φ A β)
    (hm : Mobile p m) (hg : Guarded p m) (hp : (RingHom.ker φ).IsPrincipal)
    (hw : ∃ w, (∀ i, w i ∈ shadow p m) ∧ FullPair A β w) :
    ∃ y x, Boost ρ τ φ A β y x := by
  obtain ⟨w,hs,hw⟩ := hw
  obtain ⟨q,hq,hsq⟩ := hg.ne_square hp
  obtain ⟨y,hn,hy,iy⟩ := hm.remote hq
  obtain ⟨x,hl,hx,ix,hfull⟩ :=
    h.insert_pair hn (sub_enlarge ..) y (enlarge_mem m y) hy.new w hs hw
  have hg' := hg.enlarge fun i => (iy i).donor (hy.new i)
  have hg'' := hg'.enlarge fun i => (ix i).donor (hx.new i)
  refine ⟨y,x,hy,hx,hl,hg'',
    fun i => (iy i).cost_ne (hn.ret (enlarge_mem ..)) _ _,
    fun i => (ix i).cost_ne (hl.ret (enlarge_mem ..)) _ _,
    fun i => ?_,
    fun i => shadow_sail ρ τ ((ix i).to_shadow (sub_enlarge ..) (hy.new i)),
    fun i => (ix i).kick ρ τ x,
    hfull⟩
  rw [(iy i).test_eq,map_pow,map_neg]
  exact pow_ne_zero _ (neg_ne_zero.mpr fun he => hsq (by simp [he]))

theorem Launch.advance [FiniteDimensional k H] (h : Launch S ρ τ φ A β)
    (hf : Frame S ρ P (sign τ)) (hv : (p.val : k) = 0 → Vertical ρ (sign τ))
    (hm : Mobile p m) (hg : Guarded p m) (hp : (RingHom.ker φ).IsPrincipal) :
    ∃ y x, Boost ρ τ φ A β y x := by
  apply h.advance_of_full hm hg hp
  obtain ⟨span,arch⟩ := hf.sail_spread hv φ
  obtain ⟨q,hq,hsq⟩ := hg.ne_square hp
  let σ := tau p q
  let a := φ (coat τ m σ)
  let b := φ (coat τ m σ⁻¹)
  have hs : blur σ = 1 := (hm.impulse hq).blank
  have hab : a*b = 1 := by
    rw [show a*b = φ _ * φ _ from rfl, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one,map_one]
  have ha : a^2 ≠ 1 := by simpa only [a,σ,hm.coat_tau τ hq] using hsq
  have sweet : ((a - 1) * (b - 1)) ^ 2 ≠ 1 := by
    have u : IsUnit (1 - ((coat τ m σ - 1) * (coat τ m σ⁻¹ - 1)) ^ 2) :=
      (isUnit_map_iff (trimTo p m) _).mp (by simp [σ, hm.coat_tau τ hq])
    have hu := (u.map φ).ne_zero
    simp only [map_sub,map_pow,map_mul,map_one] at hu
    exact Ne.symm (sub_ne_zero.mp hu)
  suffices s : Selection (shadow p m) (pushM φ (sail ρ τ m)) (pushM φ (aft ρ τ m))
      mirror σ a b A β by
    obtain ⟨w,hw,h₁,h₂⟩ := s.select
    exact ⟨w,hw,h₁,h₂⟩
  have ne : a ≠ 1 := fun e => ha (by rw [e,one_pow])
  let := Module.compHom k φ
  refine ⟨hf.le,hab,sweet,?_,?_,span,arch,?_,?_,?_,?_,ne,?_,h.dim,
    fun v => (h.primal v).law,h.joint_inj,fun v => (h.primal v).arch,
    h.peace.law,h.class_ne⟩
  · intro g h
    change φ.mapMatrix _ = _
    rw [shadow_sail _ _ h,map_one]
  · intro g h
    change φ.mapMatrix _ = _
    rw [shadow_aft _ _ h,map_one]
  · intro g
    refine ⟨by simp [hs],fun q _ => ?_⟩
    rw [dial_mul,dial_conj,dial_inv,add_neg_cancel]
  · change φ.mapMatrix _ = _
    rw [sail_scalar _ _ _ hs,pass_smul,map_one]
  · change φ.mapMatrix _ = _
    rw [aft_scalar _ _ _ hs,pass_smul,map_one]
  · intro e; rw [← e] at hab; exact ha ((sq a).trans hab)
  · intro e; exact ne (by simpa [e] using hab)

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
