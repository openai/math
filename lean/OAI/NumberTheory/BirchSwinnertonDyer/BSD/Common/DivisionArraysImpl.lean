module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiagonalMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArrayAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.DivisionEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BarsottiWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AmpleBiext
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry
open BoundedArray

namespace House

open Filter

local notation "Ω" => AlgebraicClosure ℚ

variable {I : Type}

abbrev V := Place ℚ
abbrev fin (p : Nat.Primes) : V := .finite p
abbrev inf : V := .infinite ratInf

abbrev Cp (p : Nat.Primes) := PadicComplex (p : ℕ)

def F : V → Type
  | .finite p => Cp p
  | .infinite _ => ℂ

instance : (v : V) → NormedField (F v)
  | .finite p => inferInstanceAs (NormedField (Cp p))
  | .infinite _ => inferInstanceAs (NormedField ℂ)

structure Slot (I : Type) where
  idx : I
  v : V
  f : Ω →+* F v

lemma norm_int (p : Nat.Primes) (d : ℤ) :
    ‖(d : Cp p)‖ = ‖(d : ℚ_[p])‖ := by
  rw [← norm_algebraMap' (Cp p) (d : ℚ_[p]), map_intCast]

lemma denom (c : V →₀ ℝ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p : Nat.Primes, ‖(d : Cp p)‖ ≤ Real.exp (-c (fin p)) := by
  have h (p : Nat.Primes) : ∃ d : ℤ, d ≠ 0 ∧ ‖(d : ℚ_[p])‖ ≤ Real.exp (-c (fin p)) := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-c (fin p)))
      (Padic.norm_p_lt_one (p := p))
    refine ⟨(p:ℕ)^n,pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero),?_⟩
    rw [Int.cast_pow,Int.cast_natCast,norm_pow]
    exact hn.le
  choose d nd e using h
  have fs : {p | c (fin p) ≠ 0}.Finite :=
    Place.eventually_cofinite_iff.mp c.hasFiniteSupport
  refine ⟨_,Finset.prod_ne_zero_iff.mpr (fun p (_ : p ∈ fs.toFinset) => nd p), fun p => ?_⟩
  rw [norm_int]
  by_cases g : c (fin p) = 0
  · simpa only [g,neg_zero,Real.exp_zero] using Padic.norm_int_le_one (p := p)
      (∏ p ∈ fs.toFinset, d p)
  · obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem d (fs.mem_toFinset.mpr g)
    rw [hk,Int.cast_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one k)).trans (e p)

lemma bounded_iff (x : I → Ω) :
    IsBounded x ↔ ∃ c : V →₀ ℝ, ∀ s : Slot I, ‖s.f (x s.idx)‖ ≤ Real.exp (c s.v) := by
  constructor
  · rintro ⟨⟨C,_,h⟩,d,nd,hd⟩
    let c : V → ℝ
      | .finite p => -Real.log ‖algebraMap ℚ p.Completion (d : ℚ)‖
      | .infinite _ => Real.log C
    have fs : c.HasFiniteSupport :=
      Place.eventually_cofinite_iff.mpr
        ((Place.eventually_cofinite_iff.mp (Place.hasFiniteSupport_log_norm (d : ℚ))).mono
          (fun _ hp => (congrArg Neg.neg hp).trans (neg_zero)))
    refine ⟨Finsupp.ofSupportFinite c fs,?_⟩
    rintro ⟨i,p|p,f⟩
    · change Ω →+* Cp p at f
      have t := (facts.integral_iff _).mp (hd i) _ f.toRatAlgHom
      rw [RingHom.toRatAlgHom_apply,map_mul,map_intCast,norm_mul,norm_int] at t
      change ‖f (x i)‖ ≤ Real.exp (-Real.log ‖algebraMap ℚ _ (d : ℚ)‖)
      rw [map_intCast, Real.exp_neg]
      have pos := norm_pos_iff.mpr (show (d : p.Completion) ≠ 0 by exact_mod_cast nd)
      rw [Real.exp_log pos,← one_div,le_div_iff₀' pos]
      exact t
    · exact (h i (RingHom.toRatAlgHom f)).trans (Real.le_exp_log C)
  · rintro ⟨c,h⟩
    obtain ⟨d,nd,e⟩ := denom c
    refine ⟨⟨_,(Real.exp_pos (c inf)).le, fun i f => h ⟨i,inf,f.toRingHom⟩⟩,d,nd, fun i =>
      (facts.integral_iff _).mpr fun p _ f => ?_⟩
    rw [map_mul,map_intCast,norm_mul]
    let q : Nat.Primes := ⟨p,Fact.out⟩
    exact (mul_le_mul (e q) (h ⟨i,fin q,f.toRingHom⟩) (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; simp)

def book (I : Type) : Album Ω where
  V := V
  I := Slot I
  v := Slot.v
  F s := F s.v
  embed := Slot.f
  const_bound x := (bounded_iff _).mp (IsBounded.const x)
  add_bound := by
    let c : V → ℝ := (fun
      | .finite _ => 0
      | .infinite _ => Real.log 2)
    have hc : c.HasFiniteSupport :=
      Place.eventually_cofinite_iff.mpr (Eventually.of_forall (fun _ => rfl))
    refine ⟨Finsupp.ofSupportFinite c hc,?_⟩
    rintro ⟨i,p|p,f⟩ x y
    · change ‖x + y‖ ≤ Real.exp 0 * _
      rw [Real.exp_zero,one_mul]
      exact IsUltrametricDist.norm_add_le_max (S := Cp p) x y
    · exact Album.norm_add_log_two ..

def push (I : Type) : R I →+* (book I).R where
  toFun x := ⟨fun (s : Slot I) => s.f (x.val s.idx),(bounded_iff _).mp x.property⟩
  map_zero' := (book I).ext fun (s : Slot I) => map_zero s.f
  map_one' := (book I).ext fun (s : Slot I) => map_one s.f
  map_add' _ _ := (book I).ext fun (s : Slot I) => map_add s.f _ _
  map_mul' _ _ := (book I).ext fun (s : Slot I) => map_mul s.f _ _

abbrev ev (i : I) := (R.eval i).toRingHom

lemma sep (a b : R I) (h : ∀ i, ev i a = ev i b) : a = b :=
  R.ext (funext h)

lemma bezout {J : Type} [Fintype J] (x : J → R I) (h : Away (fun j => (x j).val)) :
    Ideal.span (Set.range x) = ⊤ := by
  obtain ⟨y,hy⟩ := facts.bezout (fun j => R.equiv (x j)) h
  have e : ∑ j, x j * R.equiv.symm (y j) = 1 := by
    apply R.equiv.injective
    simpa
  rw [Ideal.eq_top_iff_one, ← e]
  exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))

lemma coord_lift {J : Type} [Fintype J] (x : I → J → Ω)
    (ne : ∀ i, x i ≠ 0)
    (h : (book I).Tame (fun (s : Slot I) => Real.log ‖fun j => s.f (x s.idx j)‖)) :
    ∃ y : J → R I, Ideal.span (Set.range y) = ⊤ ∧ ∀ i j, ev i (y j) = x i j := by
  obtain ⟨c,hc⟩ := h
  have b (j) : IsBounded (fun i => x i j) := (bounded_iff _).mpr ⟨c,fun s =>
    (norm_le_pi_norm (fun j => s.f (x s.idx j)) j).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr ((le_abs_self _).trans (hc s))))⟩

  have e (s : Slot I) : ∃ j, Real.exp (-c s.v) ≤ ‖s.f (x s.idx j)‖ := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (ne s.idx)
    have nz : (fun j => s.f (x s.idx j)) ≠ 0 :=
      Function.ne_iff.mpr ⟨k,(map_ne_zero _).mpr hk⟩
    obtain ⟨j,hj⟩ := Album.norm_mx' _ nz
    refine ⟨j,?_⟩
    rw [hj, ← Real.le_log_iff_exp_le (norm_pos_iff.mpr nz)]
    exact (abs_le.mp (hc s)).1
  refine ⟨fun j => ⟨_,b j⟩,bezout _ ?_,fun _ _ => rfl⟩
  obtain ⟨d,nd,hd⟩ := denom c
  refine ⟨⟨_,Real.exp_pos (-c inf),fun i f => e ⟨i,inf,f.toRingHom⟩⟩,d,nd,fun p _ i f => ?_⟩
  let q : Nat.Primes := ⟨p,Fact.out⟩
  obtain ⟨j,hj⟩ := e ⟨i,fin q,f.toRingHom⟩
  exact ⟨j,(hd q).trans hj⟩

open LineBundle

local notation "O" => RingHom.id Ω

lemma magnify {m : ℕ} (h : 0 < m) (x : ℝ) : |x| ≤ |m • x| := by
  rw [nsmul_eq_mul,abs_mul,Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h)

section

variable {A : GS Ω} (P : Biext A A)

def endpoint (u : (P.diagonal (𝟙 _)).Total O) (m : ℕ) : (P.obj O).E :=
  (P.obj O).v.mul m ((P.obj O).h.mul m (P.onDiag _ u))

lemma normalize (x : A.pt O) (m : ℕ) (hm : 0 < m) :
    ∃ u : (P.diagonal (𝟙 _)).Total O, u.point = x ∧
      endpoint P u m = P.pick (m • x) (m • x) := by
  let u : (P.diagonal (𝟙 _)).Total O := ⟨x,Classical.ofNonempty⟩
  have : ∃ a : Ωˣ, a • endpoint P u m = P.pick (m • x) (m • x) := by
    apply ExistsUnique.exists
    apply (P.obj O).torsor
    · simp [endpoint,P.fst_onDiag,u]
    · simp [endpoint,P.snd_onDiag,u]
  obtain ⟨a,ea⟩ := this

  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Ω) (mul_pos hm hm)
  have ne : z ≠ 0 := by
    intro e
    rw [e,zero_pow (mul_pos hm hm).ne'] at hz
    exact a.ne_zero hz.symm
  let b := Units.mk0 z ne
  have hb : b ^ (m*m) = a := Units.ext hz
  refine ⟨b • u,rfl,?_⟩
  rw [endpoint, P.smul_onDiag, (P.obj O).h_mul_smul, (P.obj O).v_mul_smul,
    zpow_natCast,zpow_natCast, ← pow_mul,hb]
  exact ea

lemma tame_diag [A.IsAV] (x : I → A.pt O) (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (hf : (Set.range fun i => m i • x i).Finite) :
    ∃ u : I → (P.diagonal (𝟙 _)).Total O, (∀ i, (u i).point = x i) ∧
      (book I).Tame (fun s => P.logNorm ((book I).embed s) (P.onDiag _ ((P.diagonal (𝟙 _)).mapTotal
        ((book I).embed s) rfl (u (Slot.idx s))))) := by
  choose u hu he using fun i => normalize P (x i) (m i) (hm i)
  refine ⟨u,hu,(P.tame_finite (book I) (fun (s : Slot I) => endpoint P (u s.idx) (m s.idx)) ?_).mono
    fun s => ?_⟩
  · exact (hf.image (fun z => P.pick z z)).subset (Set.range_subset_iff.mpr
      fun s => ⟨_, Set.mem_range_self _, (he _).symm⟩)

  · rw [← P.map_onDiag,endpoint,P.map_v_mul,P.map_h_mul,P.logNorm_v_mul,P.logNorm_h_mul]
    simp only [natCast_zsmul]
    exact (magnify (hm _) _).trans (magnify (hm _) _)

end

lemma av (A : AV Ω) (x : I → A.pt O) (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (hf : (Set.range fun i => m i • x i).Finite) :
    ∃ a : A.pt (R.const I), ∀ i, A.map (g:=O) (ev i) rfl a = x i := by
  obtain ⟨P,k,_,n,t,E,h⟩ := A.exists_biext_ample
  obtain ⟨u,hu,z⟩ := tame_diag P x m hm hf
  let w (s) := (P.diagonal (𝟙 _)).mapTotal (g:= (book I).embed s)
    ((book I).embed s) rfl (u (Slot.idx s))
  have d : (book I).Tame (fun s => ((w s).pow k).fs t) :=
    ((P.discrepancy_tame _ h.generated (book I) w).add (z.mul k)).congr
      (fun _ => sub_add_cancel ..)
  simp only [w, ← Total.map_pow, Total.fs, Total.vals_map] at d
  let v (i) := (u i).pow k
  obtain ⟨y,hy,e⟩ := coord_lift (fun i => (v i).vals t)
    (fun i => Generated.vals_ne h.generated (v i)) (d.neg.congr fun _ => neg_neg _)
  obtain ⟨a,ha⟩ := h.descend (p:= R.const I) ev (fun _ => rfl) sep v y hy (fun i => funext (e i))
  exact ⟨a.point, fun i => (congrArg TotalRaw.point (ha i)).trans (hu i)⟩

open Sch

abbrev idx (s : (book I).I) := Slot.idx s

lemma affine (X : Sch Ω) [X.Aff] (x : I → X.pt O) (z : X.pt (book I).base)
    (e : ∀ s, X.map ((book I).ev s) ((book I).comm s) z =
      X.map ((book I).embed s) rfl (x (idx s))) :
    ∃ y : X.pt (R.const I), ∀ i, X.map (g:=O) (ev i) rfl y = x i := by
  have h (a : X.Func) : IsBounded (fun i => X.eval (x i) a) := by
    obtain ⟨c,h⟩ := (book I).bound (X.eval z a)
    refine (bounded_iff _).mpr ⟨c,fun s => ?_⟩
    have hs := h s
    rw [← eval_map_apply _ ((book I).comm s),e,eval_map_apply] at hs
    exact hs
  let u : X.Func →+* R I :=
    { toFun := fun a => ⟨_,h a⟩
      map_zero' := sep _ _ fun i => map_zero (X.eval (x i))
      map_one' := sep _ _ fun i => map_one (X.eval (x i))
      map_add' := fun _ _ => sep _ _ fun i => map_add (X.eval (x i)) _ _
      map_mul' := fun _ _ => sep _ _ fun i => map_mul (X.eval (x i)) _ _ }
  have hu : u.comp (algebraMap Ω X.Func) = R.const I :=
    RingHom.ext fun _ => sep _ _ fun i => eval_algebraMap (x i) _
  obtain ⟨y,hy⟩ := eval_surj hu
  refine ⟨y,fun i => eval_injective ?_⟩
  rw [eval_map,hy]
  rfl

lemma relative {X Y : Sch Ω} (p : X ⟶ Y) [IsAffineHom p.scheme.left]
    (x : I → X.pt O) (a : Y.pt (R.const I))
    (h : ∀ i, p.app O (x i) = Y.map (g:=O) (ev i) rfl a)
    (z : X.pt (book I).base)
    (hz : p.app _ z = Y.map (g:=(book I).base) (push I) rfl a)
    (e : ∀ s, X.map ((book I).ev s) ((book I).comm s) z =
      X.map ((book I).embed s) rfl (x (idx s))) :
    ∃ y, p.app _ y = a ∧ ∀ i, X.map (g:=O) (ev i) rfl y = x i := by
  let Z := fiberProd p (Y.ofPt a)
  have : IsAffineHom (fiberSnd p (Y.ofPt a)).scheme.left :=
    MorphismProperty.of_isPullback (fiberSquare p (Y.ofPt a)).scheme inferInstance
  have : IsAffine (spec (R.const I)).scheme.left := Aff.scheme _
  have : Z.Aff := ⟨isAffine_of_isAffineHom (fiberSnd p (Y.ofPt a)).scheme.left⟩
  obtain ⟨⟨⟨y,b⟩,g⟩,t⟩ := affine Z (fun i => ⟨(x i,⟨ev i,rfl⟩),h i⟩)
    ⟨(z,⟨push I,rfl⟩),hz⟩ (fun s => by apply Subtype.ext; apply Prod.ext; exact e s; rfl)
  have e' : b = specId _ := Subtype.ext (RingHom.ext fun v => sep _ _ fun i =>
    congrArg (fun w : Z.pt O => w.val.2.val v) (t i))

  subst b
  exact ⟨y,g.trans (Y.map_id _),fun i =>
    congrArg (fun w : Z.pt O => w.val.1) (t i)⟩

variable {A B : GS Ω} [A.IsAV] [B.IsAV] (P : Biext A B)

lemma frame_lift (x : I → (P.obj O).E)
    (a : A.pt (R.const I)) (b : B.pt (R.const I))
    (ha : ∀ i, (P.obj O).fst (x i) = A.map (g:=O) (ev i) rfl a)
    (hb : ∀ i, (P.obj O).snd (x i) = B.map (g:=O) (ev i) rfl b)
    (h : (book I).Tame (fun s => P.logNorm ((book I).embed s)
      (P.map (g:=(book I).embed s) ((book I).embed s) rfl (x (idx s))))) :
    ∃ y, (P.obj _).fst y = a ∧ (P.obj _).snd y = b ∧ ∀ i, P.map (g:=O) (ev i) rfl y = x i := by
  obtain ⟨z,hz,kz,e⟩ := P.lift_album (book I) _ h (A.map (g:=(book I).base) (push I) rfl a) (B.map (g:=(book I).base) (push I) rfl b)
    (fun s => by rw [P.fst_map,ha,A.map_map,A.map_map]; rfl)
    (fun s => by rw [P.snd_map,hb,B.map_map,B.map_map]; rfl)
  obtain ⟨y,hy,t⟩ := relative P.proj x (a,b)
    (fun i => Prod.ext (ha i) (hb i)) z (Prod.ext hz kz) e
  exact ⟨y,congrArg Prod.fst hy,congrArg Prod.snd hy,t⟩

lemma range_map {G H : Type} [AddCommMonoid G] [AddCommMonoid H] (f : G →+ H)
    {x : I → G} {m : I → ℕ} (h : (Set.range fun i => m i • x i).Finite) :
    (Set.range fun i => m i • f (x i)).Finite :=
  (h.image f).subset (Set.range_subset_iff.mpr fun i =>
    ⟨_,Set.mem_range_self i,map_nsmul ..⟩)

lemma semi {J : Type} [Finite J] (q : J → B.pts Ω)
    (x : I → (P.bloch q).pt O) (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (hf : (Set.range fun i => m i • x i).Finite) :
    ∃ y : (P.bloch q).pt (R.const I), ∀ i, (P.bloch q).map (g:=O) (ev i) rfl y = x i := by
  obtain ⟨a,ha⟩ := av ⟨A, inferInstance⟩ (fun i => (x i).base) m hm
    (range_map ((P.blochProj q).app _) hf)
  have l (j : J) := frame_lift P (fun i => (x i).frame j) a
    (B.map (g:=R.const I) (R.const I) rfl (q j))
    (fun i => ((x i).fst j).trans (ha i).symm)
    (fun i => by rw [B.map_map]; exact (x i).snd j)
  choose y h k e using fun j => l j (by
    refine (P.tame_finite (book I) (fun s => (m (idx s) • x (idx s)).frame j)
      ((hf.image (fun z => z.frame j)).subset (Set.range_subset_iff.mpr
        fun s => ⟨_,Set.mem_range_self (idx s),rfl⟩))).mono fun s => ?_
    let f := (P.blochLog q ((book I).embed s)).comp
      ((P.bloch q).map (f:=O) (g:=(book I).embed s) ((book I).embed s) rfl)
    change |f (x (idx s)) j| ≤ |f (m (idx s) • x (idx s)) j|
    rw [map_nsmul]
    exact magnify (hm _) _)
  exact ⟨⟨a,y,h,k⟩,fun i => P.bloch_ext q (ha i) (fun j => e j i)⟩

end House

theorem GS.divisionArrays_impl {I : Type} (G : GS (AlgebraicClosure ℚ)) [G.IsSplitSemiAV]
    (x : I → G.pts (AlgebraicClosure ℚ)) (m : I → ℕ)
    (hm : ∀ i, 0 < m i)
    (hf : (Set.range fun i => m i • x i).Finite) :
    ∃ y : G.pts (R I), ∀ i, G.mapPts (R.eval i) y = x i := by
  obtain ⟨A,n,q,⟨e⟩⟩ := G.exists_iso_bloch
  obtain ⟨z,hz⟩ := House.semi A.poincare q (fun i => e.hom.app (.id _) (x i)) m hm
    (House.range_map _ hf)
  refine ⟨e.inv.app (R.const I) z,fun i => ?_⟩
  refine (e.inv.naturality (g:=.id _) (House.ev i) rfl z).symm.trans ?_
  exact (congrArg (e.inv.app _) (hz i)).trans ((isoPt e _).symm_apply_apply _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
