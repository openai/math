module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground

/-!
# Independent shuffling of wins
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor Law BSDSpec.P8.Law
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open scoped Classical
open MeasureTheory

variable {ι : Type} [Finite ι] {p : Nat.Primes}

private lemma count_pattern (s : Set ι) (c : ι → ZMod p.val) :
    (Nat.card {b : ι → ZMod p.val // ∀ i, (c i + b i ≠ 0 ↔ i ∈ s)} : ℝ) /
      Nat.card (ι → ZMod p.val) =
    (1 - (p.val : ℝ)⁻¹) ^ s.ncard * (p.val : ℝ)⁻¹ ^ (sᶜ).ncard := by
  let P (i : ι) (x : ZMod p.val) := -c i ≠ x ↔ i ∈ s
  let e : {b : ι → ZMod p.val // ∀ i, (c i + b i ≠ 0 ↔ i ∈ s)} ≃
      (∀ i, {x // P i x}) := {
    toFun b i := ⟨b.val i, by simpa only [P, Ne, neg_eq_iff_add_eq_zero] using b.property i⟩
    invFun b := ⟨fun i => (b i).val, fun i => by
      simpa only [P, Ne, neg_eq_iff_add_eq_zero] using (b i).property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let := Fintype.ofFinite ι
  rw [Nat.card_congr e,Nat.card_pi,Nat.card_pi]
  rw [Nat.cast_prod,Nat.cast_prod, ← Finset.prod_div_distrib,
      ← Fintype.prod_subtype_mul_prod_subtype (· ∈ s)]
  congr 1
  · conv_rhs => rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card, ← Finset.card_univ,
        ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i _
    have h : P i = fun x => x ≠ -c i := by ext; simp [P,i.property,eq_comm]
    rw [h,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    simp [Nat.card_eq_fintype_card,ZMod.card,Nat.cast_sub p.prop.one_lt.le,
      sub_div, p.prop.ne_zero]
  · conv_rhs => rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card, ← Finset.card_univ,
        ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i _
    have h : P i = fun x => x = -c i := by ext; simp [P,i.property,eq_comm]
    rw [h]
    simp [Nat.card_eq_fintype_card,ZMod.card]

/-- Condition for a fixed-linear-action slice:
can shift all scores independently by left multiplication. -/
@[expose] def Shuffle (p : Nat.Primes) (win : ι → GalAbs ℚ → Prop) (T : Set (GalAbs ℚ)) : Prop :=
  ∃ a : (ι → ZMod p.val) → GalAbs ℚ,
    (∀ b f, a b * f ∈ T ↔ f ∈ T) ∧ ∀ f ∈ T, ∃ c : ι → ZMod p.val,
      ∀ b i, win i (a b * f) ↔ c i + b i ≠ 0

lemma pattern_density {S : Set (GalAbs ℚ)} {A : Set Nat.Primes}
    (rep : Represents S A) {win : ι → GalAbs ℚ → Prop} {w : ι → Nat.Primes → Prop}
    (lc : ∀ i, IsLocallyConstant (win i)) (inv : ∀ i g f, win i (g*f*g⁻¹) ↔ win i f)
    (test : ∀ q ∈ A, ∀ i, w i q ↔ win i (ratPlace q).arithFrob)
    {L : Type*} [Finite L] (linear : GalAbs ℚ → L) (hl : IsLocallyConstant linear)
    (shuffle : ∀ f ∈ S, Shuffle p win (S ∩ {g | linear g = linear f}))
    (s : Set ι) :
    HasConditionalDensity A {q | ∀ i, w i q ↔ i ∈ s}
      ((1 - (p.val : ℝ)⁻¹) ^ s.ncard * (p.val : ℝ)⁻¹ ^ (sᶜ).ncard) := by
  let T := {f | ∀ i, win i f ↔ i ∈ s}
  have tc : IsClopen T := by
    apply clopen_of_lc (f := fun f i ↦ win i f) _ (fun x => ∀ i, x i ↔ i ∈ s)
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun f => ?_
    simpa only [funext_iff,eventually_all] using fun i => (lc i).eventually_eq f
  apply usingHaar
  intro _ _ μ _ _
  refine rep.transfer μ tc (fun g f ↦ by simp [T, inv])
    (.of_forall fun q hq => by simp [T,test q hq]) ?_
  have hm := rep.clopen.isOpen.measurableSet
  have tm := tc.isOpen.measurableSet
  refine slice_by μ (hm.inter tm) hm linear hl _ ?_
  intro f hf R
  have rm : MeasurableSet R := hm.inter (clopen_of_lc hl (· = linear f)).isOpen.measurableSet
  obtain ⟨a,h,k⟩ := shuffle f hf
  refine shift_eq μ (rm.inter tm) (fun b => (a b * ·)) (fun _ => measurePreserving_mul_left ..)
    h rm _ ?_
  intro g hg
  obtain ⟨c,hc⟩ := k g hg
  rw [show {b // a b * g ∈ T} = {b : ι → ZMod p.val // ∀ i, c i + b i ≠ 0 ↔ i ∈ s} by simp [T,hc]]
  exact count_pattern s c

structure Contest (A : AV ℚ) (p : Nat.Primes) (x : A.ShortMW p.val) where
  P : Biext A.toGS A.toGS
  ground : Ground P p
  dim : 0 < A.dim
  rank : A.rank = 1
  nz : x ≠ 0
  t : A.LiftProfile P p.val
  rules : Rules t

namespace Contest

variable {A : AV ℚ} {x : A.ShortMW p.val} (C : Contest A p x)

include C

lemma line : Module.finrank (ZMod p.val) (A.ShortMW p.val) = 1 :=
  C.ground.rank.trans C.rank

variable {L : A.Short p.val ≃ₗ[ZMod p.val] A.Short p.val}
    {f : GalAbs ℚ}

omit C in lemma rels (h : Module.finrank (ZMod p.val) (A.Coin p.val L) = 0)
    (hf : A.ρₙ p.val f = L) :
    A.TestOnto p.val f ∧ ∀ y, y ∈ A.relators p.val f := by
  have := Module.finrank_zero_iff.mp h
  rw [A.testOnto_iff _ _ _ hf,A.relators_eq _ _ _ hf]
  exact ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => LinearMap.mem_ker.mpr (Subsingleton.elim ..)⟩

lemma contact (h : Module.finrank (ZMod p.val) (A.Coin p.val L) = 0)
    (hf : A.ρₙ p.val f = L) :
    C.t.Wins f ↔ C.t.c f x x ≠ 0 := by
  obtain ⟨o,r⟩ := rels h hf
  let X : A.relators p.val f := ⟨x,r _⟩
  have b := (finrank_eq_one_iff_of_nonzero x C.nz).mp C.line
  have all (y : A.relators p.val f) : ∃ a : ZMod p.val, a • X = y := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (b.ge (Submodule.mem_top (x := y.val)))
    exact ⟨a,Subtype.ext ha⟩
  rw [AV.LiftProfile.Wins,and_iff_right o]
  have e : C.t.Nondegenerate f ↔ ∀ y, (∀ z, C.t.form f y z = 0) → y = 0 :=
    ⟨fun h y w => Subtype.ext (h y.val y.property (fun z hz => w ⟨z,hz⟩)),
     fun h y hy w => congrArg Subtype.val (h ⟨y,hy⟩ (fun z => w z.val z.property))⟩
  rw [e]
  change _ ↔ C.t.form f X X ≠ 0
  constructor
  · intro nh z
    have : X = 0 := nh X (fun y => by obtain ⟨a,rfl⟩ := all y; rw [map_smul,z,smul_zero])
    exact C.nz (congrArg Subtype.val this)
  · intro nz y z
    obtain ⟨a,rfl⟩ := all y
    have q := z X
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul] at q
    rw [(mul_eq_zero.mp q).resolve_right nz,zero_smul]

lemma locale (h : Module.finrank (ZMod p.val) (A.Coin p.val L) = 1)
    (hf : A.ρₙ p.val f = L) :
    C.t.Wins f ↔ A.locMap p.val L f hf x ≠ 0 := by
  let m := A.locMap p.val L f hf
  have inj : Injective m ↔ Surjective m :=
    m.injective_iff_surjective_of_finrank_eq_finrank (C.line.trans h.symm)
  rw [AV.LiftProfile.Wins,A.testOnto_iff _ _ _ hf]
  constructor
  · exact fun w e => C.nz ((inj.mpr w.1) (e.trans (map_zero m).symm))
  intro ne
  have sur : Surjective m := by
    have b := (finrank_eq_one_iff_of_nonzero (m x) ne).mp h
    intro y
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (b.ge (Submodule.mem_top (x := y)))
    exact ⟨_, map_smul m a x⟩
  refine ⟨sur, fun y hy _ => (inj.mpr sur) ?_⟩
  rw [A.relators_eq _ _ _ hf] at hy
  exact (LinearMap.mem_ker.mp hy).trans (map_zero m).symm

lemma adjustment (z : ZMod p.val) :
    ∃ v w, C.P.eP p.val v w + C.P.eP p.val v w = z := by
  have := short_nontrivial p A C.dim
  obtain ⟨v,hv⟩ := exists_ne (0 : A.Short p.val)
  have ne : C.P.eP p.val v ≠ 0 := fun e => hv (C.ground.perfect.1 v (by simp [e]))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_ne_zero ne (z/2)
  exact ⟨v,w,by rw [hw, ← two_mul,mul_div_cancel₀ _ (two_ne C.ground.odd)]⟩

open scoped commutatorElement

lemma shifted (a b : (A.ρₙ p.val).ker) (hs : f ∈ split p)
    (h : Module.finrank (ZMod p.val) (A.Coin p.val L) = 0)
    (hf : A.ρₙ p.val f = L) :
    C.t.Wins (⁅a.val,b.val⁆ * f) ↔
      let z := C.P.eP p.val (A.translation p.val a x) (A.translation p.val b x)
      C.t.c f x x + (z+z) ≠ 0 := by
  have k : ⁅a.val,b.val⁆ ∈ (A.ρₙ p.val).ker := (⁅a,b⁆).prop
  have w : A.ρₙ p.val (f * ⁅a.val,b.val⁆) = L := by
    rw [map_mul,MonoidHom.mem_ker.mp k,mul_one,hf]
  have u := ker_split (short_nontrivial p A C.dim) C.ground.perfect
  have hx := (rels h hf).2 x
  rw [← C.t.wins_conj f, show f * (⁅a.val,b.val⁆ * f) * f⁻¹ = f * ⁅a.val,b.val⁆ by group,
    C.contact h w, C.t.shift a b ((mem_split ..).mp hs)
      ((mem_split ..).mp (u a)) ((mem_split ..).mp (u b)) hx hx]

end Contest

/-- Can realize arbitrary simultaneous translations in a subgroup. -/
@[expose] def Free (A : ι → AV ℚ) (x : ∀ i, (A i).ShortMW p.val)
    (H : Subgroup (GalAbs ℚ)) : Prop :=
  ∀ v : ∀ i, (A i).Short p.val,
    ∃ a ∈ H, ∀ i, ∃ h : a ∈ ((A i).ρₙ p.val).ker,
      (A i).translation p.val ⟨a,h⟩ (x i) = v i

open scoped commutatorElement

omit [Finite ι] in
lemma shuffle {A : ι → AV ℚ} {x : ∀ i, (A i).ShortMW p.val}
    (C : ∀ i, Contest (A i) p (x i))
    {T : Set (GalAbs ℚ)} (hs : T ⊆ split p)
    {H : Subgroup (GalAbs ℚ)} (stab : ∀ a ∈ H, ∀ f, a*f ∈ T ↔ f ∈ T)
    (free : Free A x H)
    {L : ∀ i, (A i).Short p.val ≃ₗ[ZMod p.val] (A i).Short p.val}
    (hl : ∀ f ∈ T, ∀ i, (A i).ρₙ p.val f = L i)
    (d : ℕ) (one : d ≤ 1)
    (dim : ∀ i, Module.finrank (ZMod p.val) ((A i).Coin p.val (L i)) = d) :
    Shuffle p (fun i => (C i).t.Wins) T := by
  choose a ha move using free
  interval_cases d
  · choose v w vw using fun (b : ι → ZMod p.val) i => (C i).adjustment (b i)
    refine ⟨fun b => ⁅a (v b),a (w b)⁆, fun b => stab _ ?_, fun f hf =>
      ⟨fun i => (C i).t.c f (x i) (x i), fun b i => ?_⟩⟩
    · exact (⁅(⟨_,ha (v b)⟩ : H),(⟨_,ha (w b)⟩ : H)⁆).prop
    obtain ⟨hv,ev⟩ := move (v b) i
    obtain ⟨hw,ew⟩ := move (w b) i
    simpa only [ev,ew,vw b i] using
      (C i).shifted ⟨_,hv⟩ ⟨_,hw⟩ (hs hf) (dim i) (hl f hf i)
  · let e (i) : ((A i).Coin p.val (L i)) ≃ₗ[ZMod p.val] ZMod p.val :=
      LinearEquiv.ofFinrankEq _ _ ((dim i).trans (Module.finrank_self _).symm)
    choose v ev using fun (b : ι → ZMod p.val) i =>
      ((e i).surjective.comp (show Surjective ((A i).coinMk p.val (L i)) from
        Submodule.mkQ_surjective _)) (b i)
    refine ⟨fun b => a (v b),fun b => stab _ (ha _),
      fun f hf => ⟨fun i => e i ((A i).locMap p.val _ _ (hl f hf i) (x i)),fun b i => ?_⟩⟩
    obtain ⟨hv,mv⟩ := move (v b) i
    dsimp only
    rw [(C i).locale (dim i) (hl _ ((stab _ (ha (v b)) f).mpr hf) i)]
    have e' := (A i).locMap_shift _ _ _ (hl f hf i) ⟨_,hv⟩
    dsimp only at e'
    simp only [Function.comp_apply] at ev
    rw [← map_ne_zero_iff (e i) (e i).injective,
      e', LinearMap.add_apply, LinearMap.comp_apply,mv,map_add,ev]

theorem independent {A : ι → AV ℚ} {x : ∀ i, (A i).ShortMW p.val}
    (C : ∀ i, Contest (A i) p (x i))
    {S : Set (GalAbs ℚ)} {Q : Set Nat.Primes}
    (rep : Represents S Q) (hs : S ⊆ split p)
    {w : ι → Nat.Primes → Prop} (test : ∀ q ∈ Q, ∀ i,
      q ∈ eligible (A i).spec p ∧ (w i q ↔ Minimal (A i).spec p q))
    {H : Subgroup (GalAbs ℚ)} (stab : ∀ a ∈ H, ∀ f, a*f ∈ S ↔ f ∈ S)
    (ker : ∀ i, H ≤ ((A i).ρₙ p.val).ker)
    (free : Free A x H)
    (same : ∀ f ∈ S, ∃ d ≤ 1, ∀ i,
      Module.finrank (ZMod p.val) ((A i).Coin p.val ((A i).ρₙ p.val f)) = d)
    (s : Set ι) :
    HasConditionalDensity Q {q | ∀ i, w i q ↔ i ∈ s}
      ((1 - (p.val : ℝ)⁻¹) ^ s.ncard * (p.val : ℝ)⁻¹ ^ (sᶜ).ncard) := by
  have fin (i) : Finite ((A i).Short p.val ≃ₗ[ZMod p.val] (A i).Short p.val) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine pattern_density rep (fun i => (C i).t.lc_wins) (fun i => (C i).t.wins_conj)
    (fun q hq i => (test q hq i).2.trans ((C i).rules.minimal q (test q hq i).1))
    (fun f i => (A i).ρₙ p.val f) ?_ ?_ s
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun f => ?_
    simpa only [funext_iff,eventually_all] using fun i => ((A i).lc_ρₙ p.val).eventually_eq f
  intro f hf
  obtain ⟨d,hd,dim⟩ := same f hf
  refine shuffle C (inter_subset_left.trans hs) ?_ free
    (L := fun i => (A i).ρₙ p.val f) (fun g hg i => congrFun hg.2 i) d hd dim
  intro a ha g
  have e (i) : (A i).ρₙ p.val a = 1 := ker i ha
  simp only [mem_inter_iff,_root_.Set.mem_ofPred,stab a ha,map_mul,e,one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
