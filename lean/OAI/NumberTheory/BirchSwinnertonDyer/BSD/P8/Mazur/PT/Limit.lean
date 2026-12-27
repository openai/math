module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS

/-!
# Poitou–Tate duality at the limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT

/-! ## Calibration and the finite coefficient pairing -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)
open scoped P6.Patch
open P6.Patch (Tight)

abbrev ref : Ref ℚ := .canon ℚ
abbrev spot {S : Finset Primes} (q : S) : SPlace ℚ S :=
  SPlace.finite (ratPlace q) q.prop

variable {S : Finset Primes} {p : Primes}

lemma supp (hp : p ∈ S) (n : ℕ) : SupportedOn S (p.val ^ n) :=
  (SupportedOn.prime hp).pow n

abbrev root (hp : p ∈ S) (n : ℕ) := muS ℚ _ (supp hp n)

namespace Root

variable (hp : p ∈ S)

abbrev up (n : ℕ) : root hp n ⟶ root hp (n+1) :=
  muS.inclusion _ _ _ (pow_dvd_pow _ (Nat.le_succ n))

def tone (n : ℕ) : root hp n →+ QModZ :=
  (QModZ.ofZMod _).comp (muRep.orient (RingHom.id _) (p.val ^ n)).symm.toAddMonoidHom

lemma tone_inj (n) : Injective (tone hp n) :=
  (QModZ.ofZMod_injective _).comp (muRep.orient _ _).symm.injective

lemma tone_ex (n : ℕ) (q : QModZ) (h : p.val ^ n • q = 0) :
    ∃ x, tone hp n x = q := by
  obtain ⟨z,rfl⟩ : q ∈ (QModZ.ofZMod (p.val ^ n)).range := by
    rw [QModZ.ofZMod_range]; exact h
  refine ⟨muRep.orient (RingHom.id _) _ z, ?_⟩
  exact congrArg _ ((muRep.orient _ _).symm_apply_apply z)

lemma root_val {m n : ℕ} [NeZero m] [NeZero n] {x : ZMod m} {y : ZMod n}
    (h : QModZ.ofZMod _ x = QModZ.ofZMod _ y) :
    bettiRoot m ^ x.val = bettiRoot n ^ y.val := by
  rw [QModZ.ofZMod_val, QModZ.ofZMod_val, ← sub_eq_zero, ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k,h⟩ := h
  rw [zsmul_one] at h
  apply qbarComplex.injective
  change qbarComplex _ = qbarComplex _
  rw [map_pow,map_pow, bettiRoot_complex, bettiRoot_complex,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  apply_fun ((↑) : ℚ → ℂ) at h
  push_cast at h
  exact ⟨k, by rw [h]; ring⟩

lemma tone_val {n m : ℕ} [NeZero m] (x : root hp n) (z : ZMod m)
    (h : tone hp n x = QModZ.ofZMod _ z) :
    muRep.val (K := ℚ) (n := p.val ^ n) x = bettiRoot m ^ z.val := by
  let e := muRep.orient (K := ℚ) (RingHom.id _) (p.val ^ n)
  rw [← e.apply_symm_apply x, muRep.val_orient, RingHom.id_apply]
  exact root_val h

lemma val_up (n : ℕ) (x : root hp n) :
    muRep.val (K := ℚ) (n := p.val ^ (n+1)) (up hp n x) = muRep.val x :=
  muRep.val_inclusion ℚ (pow_dvd_pow _ (Nat.le_succ n)) x

lemma tone_up (n : ℕ) (x : root hp n) :
    tone hp (n+1) (up hp n x) = tone hp n x := by
  obtain ⟨y,hy⟩ := tone_ex hp (n+1) (tone hp n x) (by
    rw [← map_nsmul, pow_succ',mul_smul]
    have : p.val ^ n • x = 0 := muRep.killedBy ℚ (p.val ^ n) x
    rw [this, smul_zero, map_zero])
  let z := (muRep.orient (K := ℚ) (RingHom.id _) (p.val ^ n)).symm x
  have : up hp n x = y :=
    muRep.ext ((val_up hp n x).trans ((tone_val hp x z rfl).trans (tone_val hp y z hy).symm))
  rwa [this]

lemma cycl (n) : (root hp n).absGal.IsCycl (p.val ^ n) := by
  change (muRep ℚ (p.val ^ n)).IsCycl _
  have c : CyclicOf (p.val ^ n) (ZMod (p.val ^ n)) := ⟨NeZero.ne _, inferInstance, by simp⟩
  exact ⟨c.of_equiv (muRep.orient (RingHom.id _) _), muRep.rho_eq_cycMod⟩

abbrev gate (n) := (root hp n).toCompactAt ref (spot ⟨p,hp⟩) 2

lemma bij_gate (n) : Bijective (gate hp n) :=
  (cycl hp n).bijective_toCompactAt (supp hp n) _ _ _

abbrev along (n) : localAt (root hp n) p ⟶ muRep ℚ_[p] (p.val ^ n) :=
  muS.atPlace ℚ _ _ ref (.finite (ratPlace p))

lemma val_along (n : ℕ) (x : root hp n) :
    muRep.val (along hp n x) = (ratPlace p).prolong (muRep.val x) :=
  muRep.val_along _ (ratPlace p).prolong x

/-- Calibrate positively from the local Brauer invariant at p. -/
def cal (n) : (root hp n).Hc ref 3 →+ QModZ :=
  ((muInv ℚ_[p] _).comp ((along hp n).H 2).hom.toAddMonoidHom).comp
    (LinearEquiv.ofBijective (gate hp n).hom (bij_gate hp n)).symm.toLinearMap.toAddMonoidHom

lemma cal_gate (n x) : cal hp n (gate hp n x) =
    muInv ℚ_[p] (p.val ^ n) ((along hp n).H 2 x) :=
  congrArg (fun y => muInv ℚ_[p] _ ((along hp n).H 2 y))
    ((LinearEquiv.ofBijective (gate hp n).hom (bij_gate hp n)).symm_apply_apply x)

private lemma at_iso {K : Type} [Field K] [NumberField K] [Places K]
    (n : ℕ) (h : SupportedOn S n) (r : Ref K) (v) :
    IsIso (muS.atPlace K n h r v) := inferInstance

lemma inj_cal (n) : Injective (cal hp n) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (bij_gate hp n).2 x
  obtain ⟨y,rfl⟩ := (bij_gate hp n).2 y
  rw [cal_gate, cal_gate] at h
  have hi : IsIso ((along hp n).H 2) := by
    have : IsIso (along hp n) := at_iso _ (supp hp n) ref _
    change IsIso ((HFunctor _ _ 2).map (along hp n))
    infer_instance
  exact congrArg _ ((ConcreteCategory.bijective_of_isIso ((along hp n).H 2)).1
    (muInv_injective _ _ h))

lemma cal_up (n x) : cal hp (n+1) ((up hp n).Hc ref 3 x) = cal hp n x := by
  obtain ⟨x,rfl⟩ := (bij_gate hp n).2 x
  let f := (up hp n).loc ref (.finite (ratPlace p))
  have h : gate hp (n+1) (f.H 2 x) = (up hp n).Hc ref 3 (gate hp n x) :=
    ConcreteCategory.congr_hom (toCompactAt_naturality ref _ (spot ⟨p,hp⟩) 2) x
  have k : f ≫ along hp (n+1) =
      along hp n ≫ muRep.inclusion ℚ_[p] (pow_dvd_pow _ (Nat.le_succ n)) :=
    hom_ext fun z => muRep.ext (by
      rw [CRep.comp_apply,CRep.comp_apply,val_along,muRep.val_inclusion,val_along]
      exact congrArg _ (val_up hp n z))
  rw [← h, cal_gate, cal_gate, ← ModuleCat.comp_apply, ← Hom.H_comp, k,
      Hom.H_comp, ModuleCat.comp_apply]
  exact muInv_inclusion ℚ_[p] (pow_dvd_pow p.val (Nat.le_succ n)) ((along hp n).H 2 x)

end Root

variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {M D : CRep R (GalS ℚ S)} {d : Duet p M D}

namespace Rows

variable (w : Rows d)

lemma cyclo (n) (g : GalAbs ℚ) (x y) :
    w.pair n ((w.l.obj n).absGal.ρ g x) ((w.s.obj n).absGal.ρ g y) =
      (cycMod ℚ (p.val ^ n) g).val.val • w.pair n x y := by
  let r := (cyc ℚ p g).val
  let k := (cycMod ℚ (p.val ^ n) g).val.val
  have h : algebraMap ℤ_[p] R r • x = k • x := by
    let : Module ℤ_[p] (w.l.obj n) := Module.compHom _ (algebraMap ℤ_[p] R)
    change r • x = _
    rw [(w.killed n).padic]
    unfold r k
    rw [cyc_toZModPow]
  obtain ⟨y,rfl⟩ := w.s.onto n y
  have hs := (w.s.f n).absGal.comm g y
  have hl := (w.l.f n).absGal.comm g x
  change w.s.f n (M.absGal.ρ g y) = (w.s.obj n).absGal.ρ g (w.s.f n y) at hs
  change w.l.f n ((w.l.obj n).absGal.ρ g x) = D.absGal.ρ g (w.l.f n x) at hl
  rw [← hs,w.reduce,w.reduce,hl,d.cyclo,← d.balanced,← map_smul,h,
    map_nsmul,map_nsmul]
  rfl

lemma pairing (hp : p ∈ S) (n) :
    ∃ P : Pair (w.l.obj n).ab (w.s.obj n).ab (root hp n),
      ∀ x y, Root.tone hp n (P.map x y) = w.pair n x y := by
  choose f hf using (fun (x : w.l.obj n) (y : w.s.obj n) =>
    Root.tone_ex hp n (w.pair n x y) (by
      change ((p.val ^ n) • w.pair n x) y = _
      rw [← map_nsmul, w.killed n _, map_zero]
      rfl))
  let F (x) : (w.s.obj n).ab →ₗ[ℤ] root hp n :=
    (AddMonoidHom.mk' (f x) (fun y z => Root.tone_inj hp n (by rw [hf,map_add,map_add,hf,hf]))).toIntLinearMap
  let P : (w.l.obj n).ab →ₗ[ℤ] (w.s.obj n).ab →ₗ[ℤ] root hp n :=
    (AddMonoidHom.mk' F (fun x z => LinearMap.ext fun y => Root.tone_inj hp n (by
      change Root.tone hp n (f (x+z) y) = Root.tone hp n (f x y + f z y)
      rw [hf,map_add,map_add,hf,hf,AddMonoidHom.add_apply]))).toIntLinearMap
  have : DiscreteTopology (w.l.obj n).ab := w.disc _
  have : DiscreteTopology (w.s.obj n).ab := w.s.disc _
  refine ⟨⟨P,?_,continuous_of_discreteTopology⟩,hf⟩
  intro g x y
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ g
  change f ((w.l.obj n).absGal.ρ g x) ((w.s.obj n).absGal.ρ g y) =
    (root hp n).absGal.ρ g (f x y)
  apply Root.tone_inj hp n
  rw [(Root.cycl hp n).rho,map_nsmul,hf,hf,w.cyclo]

def chord (hp : p ∈ S) (n) := (w.pairing hp n).choose

lemma tone (hp : p ∈ S) (n x y) :
    Root.tone hp n ((w.chord hp n).map x y) = w.pair n x y :=
  (w.pairing hp n).choose_spec x y

lemma nd (hp : p ∈ S) (n) : (w.chord hp n).map.Nondegenerate := by
  constructor
  · intro x hx
    apply (w.bij n).1
    rw [map_zero]
    ext y
    rw [← w.tone hp,hx,map_zero]
    rfl
  · intro y hy
    apply w.right n
    intro x
    rw [← w.tone hp,hy,map_zero]

end Rows

end

/-! ## The finite dualities in the towers -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)
open scoped P6.Patch
open P6.Patch (Tight)

section

variable {G R : Type} [Group G] [TopologicalSpace G] [CommRing R]
    {A B B' C : CRep R G}

def pull₂ (P : Pair A B C) (g : B' ⟶ B) : Pair A B' C where
  map := (P.map.flip.comp g.hom).flip
  comm t x y := by
    change P.map _ (g _) = _
    rw [g.comm, P.comm]
    rfl
  cont := P.cont.comp (continuous_fst.prodMk (g.cont.comp continuous_snd))

end

variable {S : Finset Primes} {p : Primes}

section

variable {R : Type} [CommRing R] {A B C A' B' C' : CRep R (GalS ℚ S)}
  (P : Pair A B C) (P' : Pair A' B' C')
  (f : A ⟶ A') (g : B' ⟶ B) (i : C ⟶ C')
  (h : ∀ x y, P'.map (f x) y = i (P.map x (g y)))

include h

lemma cupC_adj (x y) :
    P'.cupC ref (f.H1 x) y = i.Hc ref 3 (P.cupC ref x (g.Hc ref 2 y)) := by
  have h₁ := (pull₂ P g).cupC_map ref P (𝟙 _) g (𝟙 _) (fun _ _ => rfl) x y
  have h₂ := (pull₂ P g).cupC_map ref P' f (𝟙 _) i h x y
  rw [Hom.H1_id,LinearMap.id_apply,Hom.Hc_id,ModuleCat.id_apply] at h₁
  rwa [Hom.Hc_id,ModuleCat.id_apply, ← h₁] at h₂

end

lemma cup_adj {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B C A' B' C' : CRep R G}
    (P : Pair A B C) (P' : Pair A' B' C')
    (f : A ⟶ A') (g : B' ⟶ B) (i : C ⟶ C')
    (h : ∀ x y, P'.map (f x) y = i (P.map x (g y))) (x y) :
    P'.cup (f.H1 x) y = i.H 2 (P.cup x (g.H1 y)) := by
  have h₁ := (pull₂ P g).cup_map P (𝟙 _) g (𝟙 _) (fun _ _ => rfl) x y
  have h₂ := (pull₂ P g).cup_map P' f (𝟙 _) i h x y
  rw [Hom.H1_id,LinearMap.id_apply,Hom.H_id,ModuleCat.id_apply] at h₁
  rwa [Hom.H1_id,LinearMap.id_apply, ← h₁] at h₂

lemma perfect {R A B T : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    [Module R A] [Module R B] [Module R T] [Finite A]
    (P : A →ₗ[R] B →ₗ[R] T) (h : P.Nondegenerate)
    (i : T →+ QModZ) (hi : Injective i) :
    ∃ e : B ≃+ QModZ.Dual A, ∀ y x, e y x = i (P x y) := by
  let f : B →+ QModZ.Dual A := AddMonoidHom.mk'
    (fun y => i.comp (P.flip y).toAddMonoidHom)
    (fun _ _ => DFunLike.ext _ _ fun x =>
      show i (P x (_ + _)) = i (P x _) + i (P x _) by rw [map_add,map_add])
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩,fun _ _ => rfl⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    exact h.2 y fun x => hi ((DFunLike.congr_fun hy x).trans (map_zero i).symm)
  · intro χ
    apply (QModZ.mem_range_iff f χ).mpr
    intro ψ hψ
    obtain ⟨x,rfl⟩ := (QModZ.eval_bijective A).2 ψ
    have hx := h.1 x fun y => hi ((DFunLike.congr_fun hψ y).trans (map_zero i).symm)
    rw [hx,map_zero]; rfl

abbrev At {R : Type} [CommRing R] (X : CRep R (GalS ℚ S)) (q : S) :=
  X.loc ref (spot q)

abbrev atMap {R : Type} [CommRing R] {X Y : CRep R (GalS ℚ S)}
    (f : X ⟶ Y) (q : S) : At X q ⟶ At Y q := f.loc ref (spot q)

structure Bead (hp : p ∈ S) (n : ℕ) {A B : CRep ℤ (GalS ℚ S)}
    (P : Pair A B (root hp n)) where
  whole : B.Hc ref 2 ≃+ QModZ.Dual A.H1
  part (q : S) : (At B q).H 1 ≃+ QModZ.Dual (At A q).H1
  w_eq y x : whole y x = - Root.cal hp n (P.cupC ref x y)
  p_eq q y x : part q y x =
    Root.cal hp n ((root hp n).toCompactAt ref (spot q) 2
      ((P.loc ref (spot q)).cup x ((At B q).h1Equiv y)))

namespace Bead

variable {A B : CRep ℤ (GalS ℚ S)} {hp : p ∈ S} {n : ℕ} {P : Pair A B (root hp n)}

lemma exists' [Finite A] [Finite B] [DiscreteTopology A] [DiscreteTopology B]
    (h : P.map.Nondegenerate) (ha : Admissible S A) :
    Nonempty (Bead hp n P) := by
  have := finite_H1_global A ha
  have c := Root.cycl hp n
  obtain ⟨w, hw⟩ := perfect _
    (P.nondegenerate_cupC c (supp hp n) h ref) (-Root.cal hp n)
    (neg_injective.comp (Root.inj_cal hp n))
  have aux (q : S) : ∃ e : (At B q).H1 ≃+ QModZ.Dual (At A q).H1, ∀ y x, e y x =
      Root.cal hp n ((root hp n).toCompactAt ref (spot q) 2
        ((P.loc ref (spot q)).cup x y)) := by
    let : NontriviallyNormedField ((spot q : Place ℚ).Completion) :=
      inferInstanceAs (NontriviallyNormedField ℚ_[q.val])
    have : LocalFld ((spot q : Place ℚ).Completion) := by
      change LocalFld ℚ_[q.val]; infer_instance
    have := finite_H1_local (At A q)
    exact perfect _ ((P.loc ref (spot q)).nondegenerate_cup (c.loc ref _) h)
      ((Root.cal hp n).comp ((root hp n).toCompactAt ref (spot q) 2).hom.toAddMonoidHom)
      ((Root.inj_cal hp n).comp (c.injective_toCompactAt (supp hp n) ref _))
  choose e he using aux
  exact ⟨⟨w,fun q => (At B q).h1Equiv.toAddEquiv.trans (e q),hw, fun q y x => he _ _ _⟩⟩

lemma glue (u : Bead hp n P) (q y x) :
    u.whole (B.toCompactAt ref (spot q) 1 y) x =
      u.part q y (A.locH1 ref (spot q) x) := by
  have h := P.cupC_toCompactAt ref (spot q) x ((At B q).h1Equiv y)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [w_eq,p_eq,h]
  exact (congrArg Neg.neg (map_neg (Root.cal hp n) _)).trans (neg_neg _)

variable {A' B' : CRep ℤ (GalS ℚ S)} {n' : ℕ} {P' : Pair A' B' (root hp n')}

structure Square (u : Bead hp n P) (u' : Bead hp n' P') (f : A ⟶ A') (g : B' ⟶ B) : Prop where
  global_eq y x : u'.whole y (f.H1 x) = u.whole (g.Hc ref 2 y) x
  local_eq q y x :
    u'.part q y ((atMap f q).H1 x) = u.part q ((atMap g q).H 1 y) x

lemma square (u : Bead hp n P) (u' : Bead hp n' P') (f : A ⟶ A') (g : B' ⟶ B)
    (i : root hp n ⟶ root hp n')
    (h : ∀ x y, P'.map (f x) y = i (P.map x (g y)))
    (hi : ∀ z, Root.cal hp n' (i.Hc ref 3 z) = Root.cal hp n z) :
    Square u u' f g where
  global_eq y x := by rw [w_eq,w_eq,cupC_adj P P' f g i h,hi]
  local_eq q y x := by
    have nat z : (root hp n').toCompactAt ref (spot q) 2 ((atMap i q).H 2 z)
        = i.Hc ref 3 ((root hp n).toCompactAt ref (spot q) 2 z) :=
      ConcreteCategory.congr_hom (toCompactAt_naturality ref _ _ _) z
    rw [p_eq,p_eq,h1Equiv_natural,
      cup_adj (P.loc ref (spot q)) (P'.loc ref (spot q)) (atMap f q) (atMap g q) (atMap i q) h]
    exact (congrArg (Root.cal hp n') (nat _)).trans (hi _)

end Bead

namespace Rows

variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {M D : CRep R (GalS ℚ S)} {d : Duet p M D}
variable (w : Rows d) (hp : p ∈ S)

def bead (n : ℕ) : Bead hp n (w.chord hp n) := Classical.choice (by
  have : Finite (w.l.obj n).ab := w.finite _
  have : Finite (w.s.obj n).ab := w.s.finite _
  have : DiscreteTopology (w.l.obj n).ab := w.disc _
  have : DiscreteTopology (w.s.obj n).ab := w.s.disc _
  exact Bead.exists' (w.nd hp n) (w.admissible_l hp n))

lemma step (n) :
    Bead.Square (w.bead hp n) (w.bead hp (n+1)) (w.l.t n).ab (w.s.t n).ab := by
  refine Bead.square _ _ _ _ (Root.up hp n) (fun x y => ?_) (Root.cal_up hp n)
  apply Root.tone_inj hp (n+1)
  rw [Root.tone_up,w.tone,w.tone]
  exact (w.compatible n _ _).symm

lemma turn (n) (f : M ⟶ M) (g : D ⟶ D) (adj : d.Adjoint f g) :
    ∃ (f' : (w.s.obj n).ab ⟶ (w.s.obj n).ab) (g' : (w.l.obj n).ab ⟶ (w.l.obj n).ab),
      f.ab ≫ (w.s.f n).ab = (w.s.f n).ab ≫ f' ∧
      (w.l.f n).ab ≫ g.ab = g' ≫ (w.l.f n).ab ∧
      Bead.Square (w.bead hp n) (w.bead hp n) g' f' := by
  obtain ⟨f',hf⟩ := w.push f n
  obtain ⟨g',hg⟩ := w.pull g n
  refine ⟨f'.ab,g'.ab,hom_ext hf,hom_ext hg,
    Bead.square _ _ _ _ (𝟙 _) (fun x y => ?_) (fun z => by rw [Hom.Hc_id]; rfl)⟩
  apply Root.tone_inj hp n
  rw [CRep.id_apply,w.tone,w.tone]
  change w.pair n (g' x) y = w.pair n x (f' y)
  obtain ⟨y,rfl⟩ := w.s.onto n y
  rw [← hf,w.reduce,w.reduce, ← hg]
  exact adj _ _

end Rows

end

/-! ## Dualities on passing to the limit -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)
open scoped P6.Patch
open P6.Patch (Tight)

section
variable {A : ModuleCat.{0} ℤ} {X : ℕ → ModuleCat.{0} ℤ}
  {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {D : CRep ℤ G} [DiscreteTopology D]
lemma dual_limit {t : ∀ n, X (n+1) ⟶ X n} {f : ∀ n, A ⟶ X n}
    (h : IsTowerLimit (fun n => t n) (fun n => f n))
    (l : Ladder D) (e : ∀ n, X n ≃+ QModZ.Dual (l.obj n).H1)
    (c : ∀ n y x, e (n+1) y ((l.t n).H1 x) = e n (t n y) x) :
    ∃ i : A ≃+ QModZ.Dual D.H1, ∀ n y x,
      i y ((l.f n).H1 x) = e n (f n y) x := by
  obtain ⟨i,hi⟩ := limit_equiv
    (t := fun n => t n) (s := fun n => QModZ.dual (l.t n).H1.toAddMonoidHom)
    (X := fun n => X n) (Y := fun n => QModZ.Dual (l.obj n).H1)
    (fun n => (f n).hom.toAddMonoidHom)
    (fun n => QModZ.dual (l.f n).H1.toAddMonoidHom)
    h l.limit e (fun n y => DFunLike.ext _ _ (c n y))
  exact ⟨i,fun n y => DFunLike.congr_fun (hi n y)⟩
end


variable {S : Finset Primes} {p : Primes}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {M D : CRep R (GalS ℚ S)}

variable {d : Duet p M D}

structure Limit (w : Rows d) (hp : p ∈ S) where
  whole : M.ab.Hc ref 2 ≃+ QModZ.Dual D.ab.H1
  part (q : S) : (At M.ab q).H 1 ≃+ QModZ.Dual (At D.ab q).H1
  w_eq n y x :
    whole y ((w.l.f n).ab.H1 x) = (w.bead hp n).whole ((w.s.f n).ab.Hc ref 2 y) x
  p_eq q n y x :
    part q y ((atMap (w.l.f n).ab q).H1 x) =
      (w.bead hp n).part q ((atMap (w.s.f n).ab q).H 1 y) x

namespace Rows

variable (w : Rows d) (hp : p ∈ S)

abbrev spool : M.ab.Spool := forgetSpool w.s

abbrev ladder : Ladder D.ab where
  obj n := (w.l.obj n).ab
  f n := (w.l.f n).ab
  inj := w.l.inj
  cover := w.l.cover
  t n := (w.l.t n).ab
  step := w.l.step

abbrev ρ (q : S) := GalS.loc S ref (spot q)

lemma part_exists (q : S) :
    ∃ e : (At M.ab q).H 1 ≃+ QModZ.Dual (At D.ab q).H1, ∀ n y x,
      e y ((atMap (w.l.f n).ab q).H1 x) =
        (w.bead hp n).part q ((atMap (w.s.f n).ab q).H 1 y) x := by
  have := d.finite
  have := d.topology
  have : CompactSpace M.ab := Tight.compact_module R M
  let s := w.spool.res (ρ q)
  let l := w.ladder.res (ρ q)
  have : CompactSpace (M.ab.res (ρ q)) := ‹CompactSpace M.ab›
  have : DiscreteTopology (D.ab.res (ρ q)) := d.disc
  have := s.disc
  have := s.finite
  have aux (v : Place ℚ) : CompactSpace (GalAbs v.Completion) := inferInstance
  have := aux (spot q)
  exact dual_limit (t := fun n => (s.t n).H 1) (f := fun n => (s.f n).H 1)
    (s.hLimit 1 (fun n => finite_H_place (spot q : Place ℚ) (s.obj n) (1-1)))
    l (fun n => (w.bead hp n).part q) (fun n => (w.step hp n).local_eq q)

lemma limit : Nonempty (Limit w hp) := by
  have := d.finite
  have := d.topology
  have : CompactSpace M.ab := Tight.compact_module R M
  have : DiscreteTopology D.ab := d.disc
  have := w.spool.disc
  have W : ∃ e : M.ab.Hc ref 2 ≃+ QModZ.Dual D.ab.H1, ∀ n y x,
      e y ((w.l.f n).ab.H1 x) = (w.bead hp n).whole ((w.s.f n).ab.Hc ref 2 y) x :=
      dual_limit
        (t := fun n => (w.spool.t n).Hc ref 2) (f := fun n => (w.spool.f n).Hc ref 2)
        (compact_limit w.spool ref 2 (fun n => finite_Hc (w.spool.obj n) ref (w.admissible_s hp n) (2-1)))
        w.ladder (fun n => (w.bead hp n).whole) (fun n => (w.step hp n).global_eq)
  choose b hb using w.part_exists hp
  obtain ⟨a, ha⟩ := W
  exact ⟨⟨a,b, ha,hb⟩⟩

include w in
lemma local_finite (h : Finite (At D.ab ⟨p,hp⟩).invariants) :
    Finite ((At M.ab ⟨p,hp⟩).H 2) ∧
      Nat.card ((At M.ab ⟨p,hp⟩).H 2) ≤ Nat.card (At D.ab ⟨p,hp⟩).invariants := by
  let q : S := ⟨p,hp⟩
  let s := w.spool.res (ρ q)
  let l := w.ladder.res (ρ q)
  have := d.finite
  have := d.topology
  have : CompactSpace (M.ab.res (ρ q)) := Tight.compact_module R M
  have := s.disc
  have := s.finite
  have fin n i := finite_H_place (spot q : Place ℚ) (s.obj n) i
  have := fun n => fin n 2
  refine finite_limit (A := (M.ab.res (ρ q)).H 2) (X := fun n => (s.obj n).H 2)
    (s.hLimit 2 (fun n => fin n (2-1)))
    (Nat.card (D.ab.res (ρ q)).invariants) (fun n => ?_)
  have : DiscreteTopology (l.obj n) := w.disc _
  have : Finite (l.obj n) := w.finite _
  let : NontriviallyNormedField ((spot q : Place ℚ).Completion) :=
    inferInstanceAs (NontriviallyNormedField ℚ_[q.val])
  have : LocalFld ((spot q : Place ℚ).Completion) := by
    change LocalFld ℚ_[q.val]; infer_instance
  let P : Pair (l.obj n) (s.obj n) (At (root hp n) q) := (w.chord hp n).loc ref (spot q)
  rw [P.card_two ((Root.cycl hp n).loc ref _) (w.nd hp n),
      Nat.card_congr (l.obj n).h0Equiv.toEquiv]
  have : Finite (D.ab.res (ρ q)).invariants := h
  exact Nat.card_le_card_of_injective (l.f n).invts
    (fun _ _ e => Subtype.ext (l.inj n (congrArg Subtype.val e)))

end Rows

namespace Limit

variable {w : Rows d} {hp : p ∈ S} (a : Limit w hp)

lemma glue (q y x) :
    a.whole (M.ab.toCompactAt ref (spot q) 1 y) x =
      a.part q y (D.ab.locH1 ref (spot q) x) := by
  have : DiscreteTopology D.ab := d.disc
  obtain ⟨n,x,rfl⟩ := w.ladder.cover_H x
  have h : (w.s.f n).ab.Hc ref 2 (M.ab.toCompactAt ref (spot q) 1 y) =
      (w.s.obj n).ab.toCompactAt ref (spot q) 1 ((atMap (w.s.f n).ab q).H 1 y) :=
    (ConcreteCategory.congr_hom
      (toCompactAt_naturality ref (w.s.f n).ab (spot q) 1) y).symm
  have k : D.ab.locH1 ref (spot q) ((w.ladder.f n).H1 x) =
      (atMap (w.l.f n).ab q).H1 ((w.l.obj n).ab.locH1 ref (spot q) x) :=
    DFunLike.congr_fun (restH1_naturality (Rows.ρ q) (w.ladder.f n)) x
  rw [k, p_eq]
  exact (a.w_eq n _ x).trans (by rw [h]; exact (w.bead hp n).glue q _ x)

variable (f : M ⟶ M) (g : D ⟶ D) (adj : d.Adjoint f g)
include adj

lemma whole_nat y x :
    a.whole y (g.ab.H1 x) = a.whole (f.ab.Hc ref 2 y) x := by
  have : DiscreteTopology D.ab := d.disc
  obtain ⟨n,x,rfl⟩ := w.ladder.cover_H x
  obtain ⟨F,G,hf,hg,e⟩ := w.turn hp n f g adj
  have k : g.ab.H1 ((w.l.f n).ab.H1 x) = (w.l.f n).ab.H1 (G.H1 x) := by
    rw [← LinearMap.comp_apply, ← Hom.H1_comp, hg, Hom.H1_comp]
    rfl
  change a.whole y (g.ab.H1 ((w.l.f n).ab.H1 x)) = a.whole _ ((w.l.f n).ab.H1 x)
  rw [k,w_eq,w_eq,e.global_eq, ← ModuleCat.comp_apply, ← Hom.Hc_comp, ← hf,
    Hom.Hc_comp,ModuleCat.comp_apply]

lemma part_nat q y x :
    a.part q y ((atMap g.ab q).H1 x) = a.part q ((atMap f.ab q).H 1 y) x := by
  let l := w.ladder.res (Rows.ρ q)
  have : DiscreteTopology (D.ab.res (Rows.ρ q)) := d.disc
  have aux (v : Place ℚ) : CompactSpace (GalAbs v.Completion) := inferInstance
  have := aux (spot q)
  obtain ⟨n,x,rfl⟩ := l.cover_H x
  obtain ⟨F,G,hf,hg,e⟩ := w.turn hp n f g adj
  let u := atMap (w.l.f n).ab q
  let v := atMap (w.s.f n).ab q
  have k : (atMap g.ab q).H1 (u.H1 x) = u.H1 ((atMap G q).H1 x) := by
    have hk : u ≫ atMap g.ab q = atMap G q ≫ u := congrArg (atMap · q) hg
    rw [← LinearMap.comp_apply, ← Hom.H1_comp, hk, Hom.H1_comp]
    rfl
  have j : (atMap F q).H 1 (v.H 1 y) = v.H 1 ((atMap f.ab q).H 1 y) := by
    have hj : atMap f.ab q ≫ v = v ≫ atMap F q := congrArg (atMap · q) hf
    rw [← ModuleCat.comp_apply, ← Hom.H_comp, ← hj,Hom.H_comp,ModuleCat.comp_apply]
  exact (congrArg (a.part q y) k).trans ((a.p_eq q n _ _).trans
    (((e.local_eq q _ _).trans (congrArg (fun z => (w.bead hp n).part q z x) j)).trans
      (a.p_eq q n _ _).symm))

end Limit

end

/-! ## The local rule on cochains -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)
open scoped P6.Patch LocalNorm
open P6.Patch (Tight)

/-- Reading the invariant on passing to a larger field. -/
lemma read_cup {F K : Type}
    [NontriviallyNormedField F] [LocalFld F] [NontriviallyNormedField K] [LocalFld K]
    [NormedAlgebra F K] [FiniteDimensional F K]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    {A B T : CRep ℤ (GalAbs F)} (P : Pair A B T)
    {n : ℕ} (f : T ⟶ muRep F n)
    (x : A.Z1) (y : B.Z1)
    (m : ℕ) [NeZero m] (a : GalAbs K → GalAbs K → ZMod m)
    (h : ∀ g k,
      i (muRep.val (f (P.map (x (GalAbs.restrict i g))
        (B.ρ (GalAbs.restrict i g) (y (GalAbs.restrict i k)))))) =
        e (bettiRoot m ^ (a g k).val)) :
    Module.finrank F K • muInv F n (f.H 2 (P.cup (H1.mk x) (H1.mk y))) =
      Br.talk e m a := by
  rw [← muInv_res₂ F n i,muRep.res₂_apply,P.cup_mk]
  unfold Hom.H restH
  rw [CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls,
      CochainComplex.homologyMap_cls, ← Br.pulse_mu,Br.talk_apply]
  refine congrArg (Br.pulse _) ?_
  funext g k
  apply unitsRep.ext
  rw [muRep.val_toUnits, muRep.val_toUnits,muRep.val_orient,← map_pow]
  exact h g k

variable {p : Primes} {S : Finset Primes}

abbrev report (K : Common.Port p) (m : ℕ) :=
  @Br.talk K (inferInstance : NontriviallyNormedField K)
    K.emb (p.val ^ m) inferInstance

abbrev home (hp : p ∈ S) : S := ⟨p,hp⟩

lemma Bead.speak {hp : p ∈ S} {n : ℕ} {A B : CRep ℤ (GalS ℚ S)}
    {P : Pair A B (root hp n)} (u : Bead hp n P) (K : Common.Port p)
    (x : (localAt A p).Z1) (y : (localAt B p).Z1) (m : ℕ)
    (a : GalAbs K → GalAbs K → ZMod (p.val ^ m))
    (h : ∀ g k, QModZ.ofZMod _ (a g k) = Root.tone hp n
      (P.map (x (GalAbs.restrict K.enter g))
        ((localAt B p).ρ (GalAbs.restrict K.enter g) (y (GalAbs.restrict K.enter k))))) :
    Module.finrank ℚ_[p] K •
      u.part (home hp) ((localAt B p).h1Equiv.symm (H1.mk y)) (H1.mk x) = report K m a := by
  let C := localAt A p
  let D := localAt B p
  let Q : Pair C D (localAt (root hp n) p) := P.res (visit S p)
  rw [u.p_eq]
  change Module.finrank ℚ_[p] K • Root.cal hp n (Root.gate hp n
    (Q.cup (H1.mk x) (D.h1Equiv (D.h1Equiv.symm (H1.mk y))))) = _
  rw [LinearEquiv.apply_symm_apply,Root.cal_gate]
  exact @read_cup ℚ_[p] K _ _ (inferInstance : NontriviallyNormedField K) _ _ _
    K.enter K.emb C D _ Q _ (Root.along hp n) x y _ _ a
    (fun g k => congrArg K.emb (Root.tone_val hp _ _ (h g k).symm))

namespace Limit

variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
  {M D : CRep R (GalS ℚ S)} {d : Duet p M D} {hp : p ∈ S}
  {w : Rows d} (u : Limit w hp)

lemma speak (K : Common.Port p) (x : (localAt D.ab p).Z1) (y : (localAt M.ab p).Z1)
    (m : ℕ) (a : GalAbs K → GalAbs K → ZMod (p.val ^ m))
    (h : ∀ g k, QModZ.ofZMod _ (a g k) = d.pair (x (GalAbs.restrict K.enter g))
        ((localAt M.ab p).ρ (GalAbs.restrict K.enter g) (y (GalAbs.restrict K.enter k)))) :
    Module.finrank ℚ_[p] K •
      u.part (home hp) ((localAt M.ab p).h1Equiv.symm (H1.mk y)) (H1.mk x) = report K m a := by
  let L := localAt M.ab p
  let l := w.ladder.res (visit S p)
  have : DiscreteTopology (D.ab.res (visit S p)) := d.disc
  obtain ⟨n,x,rfl⟩ := (l.cover_Z x).exists
  let N := localAt (w.s.obj n).ab p
  let f : L ⟶ N := atMap (w.s.f n).ab (home hp)
  have Rf : f.H 1 (L.h1Equiv.symm (H1.mk y)) = N.h1Equiv.symm (H1.mk (f.Z1 y)) := by
    apply N.h1Equiv.injective
    rw [h1Equiv_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Hom.H1_mk]
  refine (congrArg (Module.finrank ℚ_[p] K • ·)
    (u.p_eq (home hp) n (L.h1Equiv.symm (H1.mk y)) (H1.mk x))).trans ?_
  change Module.finrank ℚ_[p] K •
    (w.bead hp n).part (home hp) (f.H 1 (L.h1Equiv.symm (H1.mk y))) (H1.mk x) = _
  rw [Rf]
  refine (w.bead hp n).speak K x (f.Z1 y) m a ?_
  intro g k
  rw [h,w.tone]
  let α := GalAbs.restrict K.enter g
  let β := GalAbs.restrict K.enter k
  change d.pair _ _ = w.pair n (x α) (N.ρ α (f (y β)))
  rw [← f.comm]
  exact (w.reduce n (x α) (L.ρ α (y β))).symm

end Limit

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT
