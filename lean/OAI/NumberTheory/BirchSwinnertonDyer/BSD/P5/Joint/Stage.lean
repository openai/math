module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Slide.Hol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Length

/-! Local analytic eigen-residue formula: explicit cokernel,
equivariant for constant coefficients and the analytic variable.
Uses the nilpotent translation from `Translation`.  -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Slide Precision Germ

namespace Branch

variable (p : Nat.Primes)

def L : ℂ := Complex.log p.val

lemma nz : L p ≠ 0 := by
  intro h
  have e : Complex.exp (L p) = p.val :=
    Complex.exp_log (by exact_mod_cast p.prop.ne_zero)
  rw [h,Complex.exp_zero] at e
  exact p.prop.ne_one (by exact_mod_cast e.symm)

def P (z : ℂ) : ℂ := (p.val : ℂ)^(-z)

def leaf (x z : ℂ) := 1 - x * P p z

lemma power (z : ℂ) : P p z = Complex.exp ((- L p) * z) := by
  rw [P,Complex.cpow_def_of_ne_zero (by exact_mod_cast p.prop.ne_zero),mul_neg,neg_mul,L]

lemma derivP (z) : HasDerivAt (P p) ((- L p) * P p z) z := by
  rw [funext (power p),mul_comm]
  simpa using ((hasDerivAt_id' z).const_mul (- L p)).cexp

lemma derivLeaf (x z) : HasDerivAt (leaf p x) (L p * (x * P p z)) z := by
  rw [show L p * (x * P p z) = -(x * (- L p * P p z)) by ring]
  exact ((derivP p z).const_mul x).const_sub 1

lemma diff (x) : Differentiable ℂ (leaf p x) :=
  fun _ => (derivLeaf ..).differentiableAt

lemma simple (x z) (h : leaf p x z = 0) : deriv (leaf p x) z ≠ 0 := by
  rw [(derivLeaf ..).deriv, ← sub_eq_zero.mp h,mul_one]
  exact nz p

def knots (D : Disk) (x : ℂ) := zeros (leaf p x) D.set

lemma finite (D x) : (knots p D x).Finite :=
  zeros_finite (diff p x) (simple p x) D.compact

instance (D x) : Fintype (knots p D x) := (finite p D x).fintype

def number (D : Disk) (x : ℂ) := Fintype.card (knots p D x)

end Branch

namespace Pin

open Branch

variable {S : Probe} [S.Saturated] {J : Type*}
variable (m : Pin S J) (p : Nat.Primes) (i : Index) (D : Disk)

abbrev desk := Slide.desk m.B
def F : m.desk := ⟨m.phi,m.phi_tame⟩

def U : m.X ⟶ m.X :=
  M {m with phi := 𝟙 _, phi_tame := Tame.id _} p

lemma eval_U (z : ℂ) : (Entire.eval z).map (m.U p) = P p z • 𝟙 _ :=
  eval_M ..

def medium : Media (L p) m.desk (End (G i m.X D)) where
  nz := nz p
  g := tell i m.X D
  z := var i m.X D
  U := (O i D).map (m.U p)
  D := derivative i m.X D
  cz b := by
    exact ((O i D).map_comp ..).symm.trans ((congrArg (O i D).map
      (Entire.variableMap_naturality (Entire.const b.prop)).symm).trans ((O i D).map_comp ..))
  cu b := by
    have e : m.U p ≫ Entire.const b.prop = Entire.const b.prop ≫ m.U p :=
      Entire.ext ((Formal.time_comp_const ..).trans (Formal.const_comp_time ..).symm)
    exact ((O i D).map_comp ..).symm.trans ((congrArg (O i D).map e).trans ((O i D).map_comp ..))
  cd b := (derivative_const _ b.prop).symm
  dz :=
    (d_scalar i m.X _ (𝟙 _) differentiable_id (fun _ => Entire.eval_variableMap ..)
      (fun z => by simp)).trans ((O i D).map_id _)
  du := by
    change (O i D).map (m.U p) ≫ derivative i m.X D =
      derivative i m.X D ≫ (O i D).map (m.U p) -
        ((tell i m.X D (algebraMap ℂ _ (L p))).coeHom ≫ (O i D).map (m.U p))
    rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', tell_scalar, ← Functor.map_comp, ← Functor.map_neg]
    apply d_scalar i m.X _ _ (fun z => (derivP p z).differentiableAt) (m.eval_U p)
    intro z
    rw [(derivP p z).deriv,Linear.smul_comp,Category.id_comp,Functor.map_neg,
      Functor.map_smul,eval_U,smul_smul,neg_mul,neg_smul]
    rfl

lemma medium_d : ((m.medium p i D).d m.F).coeHom = m.d p i D := by
  have e : Entire.const m.phi_tame ≫ m.U p = m.M p :=
    Entire.ext (Formal.const_comp_time ..)
  change 𝟙 _ - ((O i D).map (Entire.const m.phi_tame) ≫ (O i D).map (m.U p)) = _
  rw [← Functor.map_comp,e,d,Functor.map_sub,CategoryTheory.Functor.map_id]

lemma medium_dx (x : ℂ) :
    ((m.medium p i D).dx x).coeHom = (O i D).map (𝟙 m.X - x • m.U p) := by
  change 𝟙 _ - ((tell i m.X D (algebraMap ℂ _ x)).coeHom ≫ (O i D).map (m.U p)) = _
  rw [tell_scalar,← Functor.map_comp,Linear.smul_comp,Category.id_comp,Functor.map_sub,
    CategoryTheory.Functor.map_id]

def readings : Readout (m.medium p i D) (fun x => knots p D x)
    (fun _ => Subtype.val) (atDesk i m.B) where
  ev x k := read i m.X k.prop.1
  coeff x k b := read_coeff ..
  var x k := read_var ..
  residue x := Classical.choice (by
    change Nonempty (Residues ((m.medium p i D).dx x).coeHom _)
    rw [medium_dx]
    obtain ⟨U,h,z⟩ := zeros_cover (diff p x) (simple p x) D.set
    refine residues i m.X (κ := knots p D x) (fun k => k.prop.1) h z (fun w _ => ?_)
    change _ = leaf p x w • _
    rw [leaf,sub_smul,one_smul,mul_smul,Functor.map_sub,Functor.map_smul,
      CategoryTheory.Functor.map_id,eval_U]
    rfl)

abbrev Stage (N : Mask) {H} (q : G i m.X D ⟶ H) :=
  Stageplay N m.F (L p) (fun x => knots p D x) (fun _ => Subtype.val)
    (atDesk i m.B) (tell i m.X D) (var i m.X D) q

def stage {N : Mask} (h : N.Kills m.F) {H} {q : G i m.X D ⟶ H}
    (s : IsSES (m.d p i D) q) : m.Stage p i D N q :=
  (m.readings p i D).stageplay ((m.medium p i D).pass h) (by
    change IsSES ((m.medium p i D).d m.F).coeHom q
    rwa [medium_d])

open Limits SharedCat

lemma mono_of_kills {N : Mask} (h : N.Kills m.F) : Mono (m.d p i D) := by
  rw [← medium_d]
  exact ((m.readings p i D).chart ((m.medium p i D).pass h)).mono

/-- Cokernel decomposition on the canonical cokernel. -/
def picture {N : Mask} (h : N.Kills m.F) :
    m.Stage p i D N (cokernel.π (m.d p i D)) :=
  have := m.mono_of_kills p i D h
  m.stage p i D h (IsSES.cokernel _)

/-- Rank form, e.g. with b an idempotent. -/
lemma rank {N : Mask} (h : N.Kills m.F) {H} {q : G i m.X D ⟶ H}
    (s : IsSES (m.d p i D) q) {b : m.desk} (hb : Commute b m.F)
    {c : H ⟶ H} (hc : tell i m.X D b ≫ q = q ≫ c) :
    erk c = ∑ j : N.roots,
      (number p D j.val : ENNReal) * Ban.rk (b * N.e m.F j).val.coeHom := by
  let a := m.stage p i D h s
  rw [erk,a.toSeats.rank _ (fun _ => atDesk i m.B b) (a.coeff hb hc),Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ _ : knots p D j.val, erk ((atDesk i m.B b * atDesk i m.B (N.e m.F j)).coeHom) = _
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul, ← map_mul, ← erk_map i]
  rfl

lemma mask {N : Mask} :
    N.Kills m.F ↔ N.Kills (End.coeEnd m.phi) := by
  change _ ↔ N.Kills ((Slide.desk m.B).val m.F)
  rw [Mask.Kills,Mask.Kills,Polynomial.aeval_algHom_apply,
    map_eq_zero_iff (Slide.desk m.B).val Subtype.val_injective]

lemma exists_mask [IsIso m.phi] (ha : IsAlgebraic ℂ (End.coeEnd m.phi)) :
    ∃ N : Mask, N.Kills m.F := by
  obtain ⟨N,h⟩ := Mask.exists_mask (F := End.coeEnd m.phi) (fun _ _ h => (cancel_mono m.phi).mp h) ha
  exact ⟨N,m.mask.mpr h⟩

variable {p i D} {H} {q : G i m.X D ⟶ H}

lemma var_descent (s : IsSES (m.d p i D) q) :
    ∃ c, (var i m.X D).coeHom ≫ q = q ≫ c := by
  have e : m.d p i D ≫ (var i m.X D).coeHom ≫ q = 0 := by
    change (O i D).map _ ≫ (O i D).map m.X.variableMap ≫ q = 0
    rw [← Functor.map_comp_assoc,Entire.variableMap_naturality,
      Functor.map_comp,Category.assoc]
    change _ ≫ m.d p i D ≫ q = 0
    rw [s.zero,comp_zero]
  exact ⟨_,(s.g_desc _ e).symm⟩

lemma coeff_descent (s : IsSES (m.d p i D) q)
    {b : m.desk} (hb : Commute b m.F) :
    ∃ c, (tell i m.X D b).coeHom ≫ q = q ≫ c := by
  have w : m.d p i D ≫ (tell i m.X D b).coeHom = (tell i m.X D b).coeHom ≫ m.d p i D := by
    rw [← medium_d]
    exact (m.medium p i D).d_g hb
  have e : m.d p i D ≫ (tell i m.X D b).coeHom ≫ q = 0 := by
    rw [← Category.assoc,w,Category.assoc,s.zero,comp_zero]
  exact ⟨_,(s.g_desc _ e).symm⟩

end Pin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
