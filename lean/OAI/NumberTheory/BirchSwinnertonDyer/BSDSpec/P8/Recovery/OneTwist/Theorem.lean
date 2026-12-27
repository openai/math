module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Permutation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Marking
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.RecoveryTheorem

/-!
# Reading the coincidences
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Recovery.OneTwist
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open Filter BSD BSD.Common Abelian
variable {ℓ q : Nat.Primes} {w : Mark} {K L : Base}

lemma closedMark (w : Mark) : IsClosed {t | w.I t} ∧ ∀ t, w.I t → ∀ n : ℕ, w.I (t ^ n) := by
  obtain ⟨p,v,d,w⟩ := w
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  obtain ⟨σ,e⟩ := Prolong.conjugate v w
  have e' (t : G) : w.Inertia t ↔ σ * t * σ⁻¹ ∈ v.inertia := Prolong.inertia_iff v w e t
  simp only [Mark.I,e']
  refine ⟨v.isClosed_inertia.preimage ((continuous_const.mul continuous_id').mul continuous_const),
    fun t h n => ?_⟩
  rw [← conj_pow]
  exact v.inertia.pow_mem h n

lemma wt_exp (χ : ArtChar K) (g) : χ.localWt g ^ χ.order = 1 :=
  congrArg (fun f : _ →* ℂ => f ((galAxis K).symm g)) (pow_orderOf_eq_one χ.wt)

variable {χ : ArtChar K}

lemma Prescription.strike (X : Prescription ℓ w χ) :
    ∃ t, w.I (port K t) ∧ Primary ℓ t ∧ IsPrimitiveRoot (χ.localWt t) ℓ.val := by
  obtain ⟨g,ig,n⟩ := X.active
  obtain ⟨t,k,p⟩ := Primary.isolate ℓ (galAxis K g)
  have pow (h) : χ.localWt h ^ ℓ.val = 1 := X.order ▸ wt_exp χ h
  refine ⟨t, k _ ((closedMark w).1.preimage port_cont) ?_, p, ?_⟩
  · intro d _
    change w.I (port K _)
    rw [map_pow, port_on]
    exact (closedMark w).2 _ ig _
  · rw [k.wt _ (wt_open _) (pow _), wt_on]
    exact wt_prim X.order n

lemma on_primary {τ : GalAbs ℚ} (p : Primary ℓ τ) {c : G} {g}
    (e : shift (port K) c g = τ) : Primary ℓ g := by
  subst τ
  exact Primary.reflection (shift (port K) c)
    ((continuous_const.mul port_cont).mul continuous_const)
    ((MulAut.conj _).injective.comp port_inj) p

variable [NumberField K] {A : AV K}

section
variable [Algebra ℚ_[q] ℂ]

lemma on_good (hg : GoodAt w A.spec) (n : q ≠ w.p)
    {τ : GalAbs ℚ} (i : w.I τ) {c : G} {g}
    (e : shift (port K) c g = τ) : A.ρVC q g = 1 := by
  obtain ⟨d,rfl⟩ := (galAxis K).surjective g
  rw [shift_apply, port_on] at e
  have hd : (d : GalAbs ℚ) = c⁻¹ * τ * c := by rw [← e]; group
  have h : A.ρT q (galAxis K d) = 1 :=
    LinearMap.ext fun x => DFunLike.congr_fun ((tateProbe q n).good hg _ _ i d hd) x
  change ((A.ρT q _).baseChange ℚ_[q]).baseChange ℂ = _
  rw [h, LinearMap.baseChange_one, LinearMap.baseChange_one]

omit [NumberField K] in
lemma on_small (h : 2 * A.dim < ℓ.val - 2) (s : Tune ℓ q)
    {t} (p : Primary ℓ t) : A.ρVC q t = 1 :=
  (p.spread s A).trivial (by rw [GS.finrank_VpC]; omega)

end

variable {m : Mode} {C : Color ℓ m (GalAbs K)}

def Clear (ℓ : Nat.Primes) (w : Mark) (m : Mode) (A : AV K) : Prop :=
  2 * A.dim < ℓ.val - 2 ∨ (m = .line ∧ GoodAt w A.spec)

lemma Prescription.source (X : Prescription ℓ w χ) (hℓ : 2 < ℓ.val)
    (r : C.Realizes χ.localWt) (clear : Clear ℓ w m A)
    [Algebra ℚ_[q] ℂ] (s : Tune ℓ q) (n : q ≠ w.p) :
    ∃ t, Source (port K) C (A.ρVC q) χ.localWt t ∧ w.I (port K t) ∧ Primary ℓ (port K t) := by
  obtain ⟨t,i,p,prim⟩ := X.strike
  have pt := p.map _ port_cont
  have triv (c : GalAbs ℚ) (g) (e : shift (port K) c g = port K t) : A.ρVC q g = 1 :=
    clear.elim (fun h => on_small h s (on_primary pt e)) (fun h => on_good h.2 n i e)
  refine ⟨t,⟨r,hℓ,prim,triv 1 t (by simp [shift_apply]),?_,?_⟩,i,pt⟩

  · rw [port_range]
    intro d hd
    let g : K.fixingSubgroup := ⟨_, X.split d⁻¹ _ i.1⟩
    have e : d⁻¹ * (g : GalAbs ℚ) * (d⁻¹)⁻¹ = port K t := by
      change d⁻¹ * ((d⁻¹)⁻¹ * port K t * d⁻¹) * (d⁻¹)⁻¹ = _
      group
    refine ⟨galAxis K g, ?_, triv d⁻¹ _ (by rwa [shift_apply, port_on]), ?_⟩
    · rw [port_on, ← e]; group
    · rw [wt_on]
      exact X.quiet d⁻¹ (mt (K.fixingSubgroup.inv_mem_iff).mp hd) g (e.symm ▸ i)
  · intro hr
    rw [GS.finrank_VpC]
    exact clear.resolve_right (fun h => hr h.1)

variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F']
  {D : EulerProduct F} {D' : EulerProduct F'}

lemma Track.contest (a : Track A C D) [Algebra ℚ_[q] ℂ] (s : Tune ℓ q) (n : q ≠ w.p)
    (good : ℓ.val ≤ 3 → GoodAt w A.spec)
    {τ : GalAbs ℚ} (i : w.I τ) (p : Primary ℓ τ) :
    Contest τ (port K) C (A.ρVC q) := by
  intro c t e
  have pt := on_primary p e
  refine ⟨pt.spread s A, fun _ h => on_good (good h) n i e, fun ne => ?_⟩
  obtain ⟨k,hk⟩ := ((show Tendsto _ _ _ from pt).eventually
    (a.perm.mem_nhds C.perm.ker.one_mem)).exists
  exact C.cycle_of_pow ne hk

omit [NumberField K] in
lemma nonzero (h : 0 < A.dim) (q : Nat.Primes) [Algebra ℚ_[q] ℂ] :
    Nontrivial (A.VpC q) := by
  apply nontrivial_of_finrank_pos (R := ℂ)
  rw [GS.finrank_VpC]
  positivity

omit [NumberField K] in
lemma Track.open_ker (a : Track A C D) {ψ} (r : C.Realizes ψ) :
    IsOpen (SetLike.coe ψ.ker) := by
  by_cases h : m = .line
  · rw [← r.line h]; exact a.weight
  refine Subgroup.isOpen_mono ?_ a.perm
  intro g (hg : C.perm g = 1)
  exact (r.cut h g).mp (by rw [hg]; rfl)

variable [NumberField L] {B : AV L} {C' : Color ℓ m (GalAbs L)} {c : G}

def Identified (A : AV K) (B : AV L) (χ : ArtChar K)
    [Algebra K L] (p : Along K L c) (ψ : GalAbs L →* ℂ)
    (q : Nat.Primes) [Algebra ℚ_[q] ℂ] : Prop :=
  Nonempty ((A.ρVC q).twist χ.localWt ≃ᵣ coind (path p) ((B.ρVC q).twist ψ))

lemma Track.identify (a : Track A C D) (b : Track B C' D') (X : Prescription ℓ w χ)
    (hℓ : 2 < ℓ.val) (ha : 0 < A.dim) (hb : 0 < B.dim)
    (r : C.Realizes χ.localWt)
    (clear : Clear ℓ w m A) (good : ℓ.val ≤ 3 → GoodAt w B.spec)
    (h : Coincide D D') :
    ∃ (c : G) (_ : Algebra K L) (p : Along K L c)
      (ψ : GalAbs L →* ℂ) (q : Nat.Primes) (_ : Algebra ℚ_[q] ℂ),
      C'.Realizes ψ ∧ (m ≠ .line → ∀ g, ψ g ^ ℓ.val = 1) ∧
      Tune ℓ q ∧ Rigid A B q ∧ Identified A B χ p ψ q := by
  obtain ⟨q,s,n,rig,u⟩ := ((Tune.frequently ℓ).and_eventually
    ((eventually_cofinite_ne w.p).and ((large A B).and (a.mon.read b.mon h)))).exists
  let inst := padicComplex q
  have := nonzero ha q
  have := nonzero hb q

  obtain ⟨t,src,i,pt⟩ := X.source hℓ r clear s n
  obtain ⟨c,z⟩ := recognize src port_inj (b.contest s n good i pt) port_inj u.some
  obtain ⟨al,p⟩ := inclusion (lies_in z.le)
  obtain ⟨_,ψ,-,r',-,pow,e⟩ := z.data
  exact ⟨c,al,p,ψ,q,inst,r',pow,s,rig,e _ (path_eq p)⟩

section
variable {H H' : Type} [Group H] [Group H']
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ H V} {ρ' : Representation ℂ H' V'}
    {x : H →* ℂ} {y : H' →* ℂ} {r : H' →* H}

lemma scalar_eq (i : Injective r) (e : ρ.twist x ≃ᵣ coind r (ρ'.twist y))
    [Nontrivial V'] (t : H') (a : ρ (r t) = 1) (b : ρ' t = 1) :
    x (r t) = y t := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V')
  obtain ⟨u,hu⟩ := e.surjective (single (ρ'.twist y) i v)
  change e u = _ at hu
  have h := e.comm (r t) u
  rw [hu, ← single_act, twist_apply, twist_apply, a, b, LinearMap.smul_apply, LinearMap.smul_apply,
    End.one_apply, End.one_apply, map_smul, hu, ← map_smul] at h
  exact smul_left_injective ℂ hv (single_inj _ _ h)

end

section

variable [Algebra K L] {p : Along K L c} {ψ : GalAbs L →* ℂ} [Algebra ℚ_[q] ℂ]

lemma Identified.size (e : Identified A B χ p ψ q) :
    A.dim = finrank K L * B.dim := by
  obtain ⟨e⟩ := e
  have d := e.toLinearEquiv.finrank_eq
  rw [finrank_coindV _ _ (GalAbs.restrict_injective _), GS.finrank_VpC, GS.finrank_VpC,
    mul_left_comm _ 2, Nat.mul_right_inj (by decide : 2 ≠ 0), GalAbs.index_range_restrict] at d
  exact d

lemma Identified.restriction (e : Identified A B χ p ψ q) (s : Tune ℓ q)
    (ha : 2 * A.dim < ℓ.val - 2) (hb : 0 < B.dim)
    (ord : χ.order = ℓ.val) (o : IsOpen (SetLike.coe ψ.ker)) (exp : ∀ g, ψ g ^ ℓ.val = 1) :
    restrict χ p = ψ := by
  have le : B.dim ≤ A.dim := e.size ▸ Nat.le_mul_of_pos_left _ finrank_pos
  have small := lt_of_le_of_lt (Nat.mul_le_mul_left 2 le) ha
  have cont : Continuous (path p) := (GalAbs.restrict _).continuous
  have op : IsOpen (SetLike.coe (restrict χ p).ker) := (wt_open _).preimage cont
  have rp (x) : restrict χ p x ^ ℓ.val = 1 := ord ▸ wt_exp χ _
  refine MonoidHom.ext fun g => ?_
  obtain ⟨t,k,pt⟩ := Primary.isolate ℓ g
  rw [← k.wt _ op (rp g), ← k.wt _ o (exp g)]
  have := nonzero hb q
  obtain ⟨u⟩ := e
  exact scalar_eq (GalAbs.restrict_injective _) u t
    (on_small ha s (pt.map _ cont)) (on_small small s pt)

end

lemma Track.complete (a : Track A C D) (b : Track B C' D') (X : Prescription ℓ w χ)
    (r : C.Realizes χ.localWt)
    (line : m = .line → ∀ g, C'.weight g ^ ℓ.val = 1)
    (ha : 0 < A.dim) (hb : 0 < B.dim) (gap : 2 * A.dim + 1 < ℓ.val)
    (h : Coincide D D') : ∃ c, Via A B χ C' c := by
  have four : 3 < ℓ.val := by omega
  have small : 2 * A.dim < ℓ.val - 2 := by
    obtain ⟨_,_⟩ := ℓ.prop.odd_of_ne_two (by omega)
    omega
  obtain ⟨c,al,p,ψ,q,i,r',pow,s,rig,e⟩ :=
    a.identify b X (by omega) ha hb r (Or.inl small) (by intro; omega) h
  have exp : ∀ g, ψ g ^ ℓ.val = 1 := by
    by_cases y : m = .line
    · rw [← r'.line y]
      exact line y
    · exact pow y
  have eq := e.restriction s small hb X.order (b.open_ker r') exp
  subst ψ
  obtain ⟨u⟩ := e
  exact ⟨c, rig.via p r' u⟩

end BSDSpec.P8.Recovery.OneTwist

/-!
## Odd-order competitors
-/

namespace BSDSpec.P8.Recovery.OneTwist
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open BSD BSD.Common Abelian
/-! ## Twisted equality of characters -/

section
variable {H H' : Type} [Group H] [Group H']
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ H V} {ρ' : Representation ℂ H' V'}
    {r : H' →* H}

lemma Chart.char (e : Chart ρ r ρ') (s : Surjective r) (g) :
    ρ.character (r g) = ρ'.character g := by
  have inj : Injective e.proj := by
    intro x y h
    refine e.ext fun t => ?_
    obtain ⟨t,rfl⟩ := s t
    rw [e.proj_act, e.proj_act, h]

  let u := LinearEquiv.ofBijective e.proj ⟨inj, fun v => ⟨_, e.proj_slot v⟩⟩
  rw [character, ← LinearMap.trace_conj' _ u, character]
  congr 1
  refine LinearMap.ext fun x => ?_
  change e.proj _ = _
  rw [e.proj_act]
  exact congrArg _ (u.apply_symm_apply x)

end

lemma char_adj {k V H : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k H V) (g : H) (a : k)
    (b : V ≃ₗ[k] Dual k V)
    (h : ∀ x y, b (ρ g x) (ρ g y) = a * b x y) :
    ρ.character g = a * ρ.character g⁻¹ := by
  have adj : b.conj (ρ g) = a • (ρ g⁻¹).dualMap := by
    refine LinearMap.ext fun z => LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := b.surjective z
    change b (ρ g (b.symm (b x))) y = a * b x (ρ g⁻¹ y)
    rw [b.symm_apply_apply, ← h, Representation.self_inv_apply]
  rw [character, ← LinearMap.trace_conj' _ b, adj, map_smul]
  change a * ρ.dual.character g = _
  rw [char_dual]

lemma odd_cancel (a b x y x' y' : ℂ) {m n : ℕ}
    (mx : Odd m) (ny : Odd n)
    (xs : x ^ m = 1) (ys : y ^ n = 1)
    (ix : x * x' = 1) (iy : y * y' = 1)
    (e : x * a = y * b) (f : x' * a = y' * b) :
    a = b := by
  have nx : x ≠ 0 := by rintro rfl; simp at ix
  apply mul_left_cancel₀ nx
  rw [e]
  by_cases nb : b = 0
  · simp [nb]
  congr 1
  have s : y ^ 2 = x ^ 2 := by
    apply mul_right_cancel₀ nb
    linear_combination -y * e + x^2*y * f - x*y*a * ix + x^2*b * iy
  obtain ⟨k,hk⟩ := mx.mul ny
  calc
    y = y ^ ((m*n)+1) := by rw [pow_succ, mul_comm m n, pow_mul, ys, one_pow, one_mul]
    _ = x ^ ((m*n)+1) := by rw [show m*n+1 = 2*(k+1) by omega, pow_mul, pow_mul, s]
    _ = x := by rw [pow_succ, pow_mul, xs, one_pow, one_mul]

lemma adj {K : Type} [Field K] [CharZero K] (A : AV K)
    (q : Nat.Primes) [Algebra ℚ_[q] ℂ] (g) :
    (A.ρVC q).character g =
      algebraMap ℚ_[q] ℂ (algebraMap ℤ_[q] ℚ_[q] (cyc K q g).val) *
        (A.ρVC q).character g⁻¹ := by
  have tr (t) : (A.ρVC q).character t = algebraMap ℚ_[q] ℂ ((A.ρV q).character t) :=
    LinearMap.trace_baseChange (A.ρV q t) ℂ
  obtain ⟨b,-,sim⟩ := A.exists_symplectic q
  rw [tr, tr, char_adj _ _ _ b (sim g), map_mul]

variable {K L : Base} [NumberField K] [NumberField L] {A : AV K} {B : AV L}
  {χ : ArtChar K} {ψ : ArtChar L} {c : G}

section
variable [Algebra K L] {p : Along K L c} {q : Nat.Primes} [Algebra ℚ_[q] ℂ]

lemma Identified.odd (e : Identified A B χ p ψ.localWt q) (x : Odd χ.order) (y : Odd ψ.order)
    (degree : finrank K L = 1) :
    (A.ρVC q).character = ((B.res K).ρVC q).character := by
  have i : Injective (path p) := GalAbs.restrict_injective _
  have s : Surjective (path p) := by
    rw [← MonoidHom.range_eq_top, ← Subgroup.index_eq_one]
    exact (GalAbs.index_range_restrict _).trans degree

  have base (g) : χ.localWt (path p g) * (A.ρVC q).character (path p g) =
      ψ.localWt g * ((B.res K).ρVC q).character (path p g) := by
    obtain ⟨u⟩ := e
    rw [Chart.char (ρ := (B.res K).ρVC q) ⟨B.resCoindVpC q p.route, i, inferInstance⟩ s g]
    have h := Chart.char ⟨u,i,inferInstance⟩ s g
    rw [character, character, twist_apply, twist_apply, map_smul, map_smul] at h
    exact h
  funext t
  obtain ⟨g,rfl⟩ := s t
  refine odd_cancel _ _ _ _ (χ.localWt (path p g⁻¹)) (ψ.localWt g⁻¹) x y
    (wt_exp χ _) (wt_exp ψ _) ?_ ?_ (base g) ?_
  · rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [adj A, adj (B.res K), ← map_inv, mul_left_comm, base, mul_left_comm]

lemma Identified.equivalent (e : Identified A B χ p ψ.localWt q)
    (x : Odd χ.order) (y : Odd ψ.order) (rig : Rigid A B q)
    (ha : 0 < A.dim) (le : A.dim ≤ B.dim) :
    EquivalentPairs A.spec B.spec := by
  have onto := Towers.onto L B (lt_of_lt_of_le ha le)
    (K := K) (by rwa [Towers.dim, ← e.size])
  have degree : finrank K L = 1 := by
    rw [finrank_eq_one_iff_of_nonzero' _ one_ne_zero]
    simpa [Algebra.smul_def, Surjective] using onto
  let j := AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℚ K L)
    ⟨(algebraMap K L).injective,onto⟩
  let f := j.symm.toAlgHom.toRingHom
  refine ⟨j.symm,(Points.spec_isogenous_iff A.toGS (B.bc f).toGS).mpr ?_⟩
  exact (rig (e.odd x y degree)).trans (.of_iso (Towers.along K f
    (RingHom.ext j.symm_apply_apply) (RingHom.ext j.apply_symm_apply) B))

end

/-! ## Conclusions for fixed prescriptions -/

variable {ℓ : Nat.Primes} {w : Mark}

theorem Prescription.distinguishes (X : Prescription ℓ w χ)
    (hℓ : 2 < ℓ.val)
    (ha : 0 < A.dim) (ga : GoodAt w A.spec)
    (le : A.dim ≤ B.dim)
    (gb : ℓ.val ≤ 3 → GoodAt w B.spec)
    (ne : ¬ EquivalentPairs A.spec B.spec) :
    Distinguishes A.spec B.spec χ := by
  intro ψ y coin
  obtain ⟨c,al,p,t,q,i,r,-,-,rig,e⟩ :=
    (line_track A χ ℓ).identify (line_track B ψ ℓ) X hℓ ha (ha.trans_le le)
      (Color.realizes_line _ _) (Or.inr ⟨rfl,ga⟩) gb coin
  rw [← r.line rfl] at e
  have x : Odd χ.order := X.order.symm ▸ ℓ.prop.odd_of_ne_two hℓ.ne'
  exact ne (e.equivalent x y rig ha le)

theorem Prescription.recovers (X : Prescription ℓ w χ)
    (ha : 0 < A.dim) (gap : 2 * A.dim + 1 < ℓ.val) (hb : 0 < B.dim) :
    Reconstruction ℓ w χ A.spec B.spec where
  line ψ y := by
    have a := line_track A χ ℓ
    have b := line_track B ψ ℓ
    have r := Color.realizes_line ℓ χ.localWt
    exact a.criterion b X r
      (a.complete b X r (fun _ g => y ▸ wt_exp ψ g) ha hb gap)
      (line_answer A B χ ψ ℓ) (fun Y => ⟨ψ,Y, Color.realizes_line _ _⟩)
  size _ := size A B hb
  fields M _ _ _ j N _ _ _ d cut n := by
    intro answer same
    have m := cut_degree cut X
    have both (k : Variant) {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
        {D : EulerProduct E} {D' : EulerProduct F}
        (a : Track A (letters k j m) D)
        (b : Track B (letters k d n) D') : Criterion K L D D' answer same := by
      have r := Letters.realizes k j m cut
      exact a.criterion b X r
        (a.complete b X r (fun h => absurd h (not_line k)) ha hb gap)
        (field_answer A B cut n k)
        (fun ⟨ψ,Y,u⟩ => ⟨ψ,Y,Letters.realizes _ _ _ u⟩)
    exact ⟨both .full (Letters.full ..) (Letters.full ..),
      both .kernel (Letters.kernel ..) (Letters.kernel ..),
      cyclic A B cut n⟩

open Filter

theorem allCoincidences : AllCoincidences where
  ok _ _ _ χ av := twist_ok av.av χ
  primes K _ ℓ n := by
    have ev : ∀ᶠ p : Nat.Primes in cofinite, n ≤ p.val :=
      Subtype.val_injective.tendsto_cofinite.eventually
        (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop n)
    obtain ⟨_,⟨s,c⟩,b⟩ := ((frequent_marks K ℓ).and_eventually ev).exists
    exact ⟨_, b,c,s⟩
  prescribe _ _ _ _ _ cong s := prescribe s cong
  cuts _ _ χ := existence χ
  theorem_ K _ _ _ _ X _ av h d _ _ _ bv b := X.recovers
    (av.av.spec_dim ▸ h) (av.av.spec_dim ▸ d) (bv.av.spec_dim ▸ b)

theorem distinction : Distinction where
  five K _ _ av h := by
    let ℓ : Nat.Primes := ⟨5, by decide⟩
    obtain ⟨_,⟨s,c⟩,ga⟩ := ((frequent_marks K ℓ).and_eventually (good_cofinite K av.av)).exists
    obtain ⟨χ,X⟩ := prescribe s c
    refine ⟨χ, X.order, fun L _ _ bv le ne =>
      X.distinguishes (B := bv.av) (by decide) (av.av.spec_dim ▸ h) ga ?_ (by intro; contradiction) ne⟩
    exact av.av.spec_dim.ge.trans (le.trans bv.av.spec_dim.le)
  three K L _ _ _ _ av h bv le ne := by
    let ℓ : Nat.Primes := ⟨3, by decide⟩
    obtain ⟨_,⟨s,c⟩,ga,gb⟩ := ((frequent_marks K ℓ).and_eventually
      ((good_cofinite K av.av).and (good_cofinite L bv.av))).exists
    obtain ⟨χ,X⟩ := prescribe s c
    exact ⟨χ,X.order,X.distinguishes (by decide) (av.av.spec_dim ▸ h) ga
      (av.av.spec_dim.ge.trans (le.trans bv.av.spec_dim.le)) (fun _ => gb) ne⟩
  zero _ _ _ χ av :=
    (iff_of_eq (congrArg (· = 0) av.av.spec_dim)).trans
      (line_track av.av χ ⟨2, by decide⟩).zero

end BSDSpec.P8.Recovery.OneTwist

end OAI.NumberTheory.BirchSwinnertonDyer
