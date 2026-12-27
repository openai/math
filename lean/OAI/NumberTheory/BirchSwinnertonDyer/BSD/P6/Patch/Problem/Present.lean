module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.TestsBasic

/-!
# Choosing reads by finite counts

If test-finite solution counts of a problem equal kernel counts for a
matrix, then that matrix, equipped with suitable reads, can represent the
problem on all finite modules (`Matches.realize`).

And, by finite picking, a testable problem always admits such a
matrix (`Testable.counts_matrix`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Patch.Problem

variable {R U V : Type} [CommRing R] {P : Problem R U} {Q : Problem R V}
  (M : Type) [AddCommGroup M] [Module R M]

/-! ## Full solutions

From equality of test-finite solution counts, deduce equality of
test-finite **full** solution counts. -/

variable (P) in
abbrev Fiber (S : Submodule R M) := {x : P.Solutions M // hull R x.val = S}

section

variable [Finite M]

lemma Testable.count_fiber (h : P.Testable) (S : Submodule R M) :
    Nat.card (P.Fiber M S) = Nat.card (P.Fiber S ⊤) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨⟨restrictTo S x.val.val x.2.le, h.restrict x.val.2 S _⟩, restrict_full _ _ x.2⟩
      invFun := fun x => ⟨h.push S.subtype x.val, (hull_top_iff _).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma Testable.count [Fintype (Submodule R M)] (h : P.Testable) :
    Nat.card (P.Solutions M) = ∑ S, Nat.card (P.Fiber M S) := by
  have := h.finite M
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv _).symm

variable {M} in
lemma card_submodule {S : Submodule R M} (h : S ≠ ⊤) : Nat.card S < Nat.card M := by
  apply lt_of_le_of_ne (Nat.card_le_card_of_injective _ S.subtype_injective)
  intro e
  refine h (Submodule.eq_top_iff'.mpr fun m => ?_)
  obtain ⟨x, rfl⟩ := ((Nat.bijective_iff_injective_and_card _).mpr ⟨S.subtype_injective, e⟩).2 m
  exact x.2

lemma Matches.count_full (e : P.Matches Q) (hp : P.Testable) (hq : Q.Testable) :
    Nat.card (P.Fiber M ⊤) = Nat.card (Q.Fiber M ⊤) := by
  classical
  induction hn : Nat.card M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    let := Fintype.ofFinite (Submodule R M)
    have h := e M
    rw [hp.count M, hq.count M, ← Finset.sum_erase_add _ _ (Finset.mem_univ ⊤),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ ⊤)] at h
    have hS (S : Submodule R M) (hne : S ≠ ⊤) :
        Nat.card (P.Fiber M S) = Nat.card (Q.Fiber M S) := by
      rw [hp.count_fiber M, hq.count_fiber M]
      exact ih _ (by rw [← hn]; exact card_submodule hne) _ rfl
    exact add_left_cancel ((congrArg (· + _) (Finset.sum_congr rfl
      (fun S h => hS S (Finset.mem_erase.mp h).1))).symm.trans h)

end

lemma Matches.exists_full (e : P.Matches Q) (hp : P.Testable) (hq : Q.Testable)
    (a : Q.Packet) :
    ∃ y : U → a.Carrier, P.Good y ∧ hull R y = ⊤ := by
  have := hq.finite a.Carrier
  have : Nonempty (Q.Fiber a.Carrier ⊤) := ⟨⟨⟨a.x, a.good⟩, a.full⟩⟩
  have h : 0 < Nat.card (P.Fiber a.Carrier ⊤) := by
    rw [e.count_full _ hp hq]
    exact Nat.card_pos
  obtain ⟨⟨⟨y,hy⟩,hf⟩⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨y,hy,hf⟩

/-! ## Choosing reads

Here `V` finite and we're seeking a matrix read that maps
solutions of `Q` bijectively to solutions of `P`.
-/

variable {M} [Fintype V]

variable (P) in
def box (a : Q.Packet) : Set (U → V → R) :=
  {F | P.Good (act (Matrix.of F) a.x) ∧ hull R (act (Matrix.of F) a.x) = ⊤}

lemma bill_surjective {x : V → M} (h : hull R x = ⊤) (y : M) :
    ∃ w : V → R, bill w x = y :=
  (Submodule.mem_span_range_iff_exists_fun R).mp (h.ge (Submodule.mem_top (x := y)))

lemma Matches.box_nonempty (e : P.Matches Q) (hp : P.Testable) (hq : Q.Testable)
    (a : Q.Packet) : (P.box a).Nonempty := by
  obtain ⟨y,hy,hf⟩ := e.exists_full hp hq a
  choose F h using fun u => bill_surjective a.full (y u)
  have : act (Matrix.of F) a.x = y := funext h
  exact ⟨F, this.symm ▸ hy, this.symm ▸ hf⟩

lemma Testable.of_box (hp : P.Testable) {a : Q.Packet} {F : U → V → R} (h : F ∈ P.box a)
    [Finite M] {x : V → M} (hx : a.Covers x) :
    P.Good (act (Matrix.of F) x) ∧ hull R (act (Matrix.of F) x) = hull R x := by
  obtain ⟨f, rfl⟩ := hx
  rw [← map_act]
  exact ⟨hp.map f h.1, by rw [← hull_map, ← hull_map, h.2, a.full]⟩

variable [TopologicalSpace R] [Tight R]

lemma Testable.box_closed (hp : P.Testable) (a : Q.Packet) : IsClosed (P.box a) := by
  let : TopologicalSpace a.Carrier := ⊥
  have : DiscreteTopology a.Carrier := ⟨rfl⟩
  have := Tight.continuousSMul_finite R a.Carrier
  have := hp.finite a.Carrier
  have h : Set.Finite {x : U → a.Carrier | P.Good x ∧ hull R x = ⊤} :=
    (show Set.Finite {x : U → a.Carrier | P.Good x} from this).subset (fun _ h => h.1)
  apply h.isClosed.preimage (f := fun F => act (Matrix.of F) a.x)
  simp only [continuous_pi_iff, act_apply, bill, Matrix.of_apply]
  fun_prop

lemma Matches.reads (e : P.Matches Q) (hp : P.Testable) (hq : Q.Testable) :
    ∃ F : Matrix U V R, ∀ {M : Type} [AddCommGroup M] [Module R M] [Finite M] {x : V → M},
      Q.Good x → P.Good (act F x) ∧ hull R (act F x) = hull R x := by
  have := hq.packet
  have hc := hp.box_closed (Q := Q)
  have hd : Directed (· ⊇ ·) (fun a : Q.Packet => P.box a) := hq.directed _ fun _ b h _ hf =>
    ⟨(hp.of_box hf h).1, (hp.of_box hf h).2.trans b.full⟩
  obtain ⟨F,hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    hd (e.box_nonempty hp hq) (fun a => (hc a).isCompact) hc
  refine ⟨Matrix.of F, ?_⟩
  intro M _ _ _ x hx
  obtain ⟨a,ha⟩ := hq.cover hx
  exact hp.of_box (Set.mem_iInter.mp hF a) ha

/-! ## From reads to screen -/

variable {I : Type} {D : Matrix I V R} {F : Matrix U V R}

lemma detects_of_finite
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] [Finite M] (x : V → M),
      act D x = 0 → act F x = 0 → x = 0) :
    Detects D F := by
  intro M _ _ x hx k
  let S := hull R x
  have : Module.Finite R S := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  let y := restrictTo S x le_rfl
  have key {A : Type} (B : Matrix A V R) (hb : act B x = 0) :
      act B y = 0 :=
    funext fun i => Subtype.ext (congrFun ((map_act S.subtype B y).trans hb) i)
  suffices y = 0 from funext fun v => congrArg Subtype.val (congrFun this v)
  exact funext fun v => Tight.separate R S fun f =>
    congrFun (h (f ∘ y)
      (by rw [← map_act, key D hx]; exact funext fun _ => map_zero f)
      (by rw [← map_act, key F k]; exact funext fun _ => map_zero f)) v

variable [Fintype I]

omit [TopologicalSpace R] [Tight R] in
lemma realizesFinite_of_matches {S : Screen R U} (e : P.Matches (eqns S.D)) (hp : P.Testable)
    (h : ∀ {M : Type} [AddCommGroup M] [Module R M] [Finite M] {x : U → M},
      S.Accepts x → P.Good x) :
    S.RealizesFinite P := by
  intro M _ _ _ x
  have := hp.finite M
  let f : S.space M → P.Solutions M := fun x => ⟨x.val, h x.2⟩
  have hf : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ g => Subtype.ext (congrArg (fun x : P.Solutions M => x.val) g),
       (Nat.card_congr (S.spaceEquiv M).symm.toEquiv).trans (e M).symm⟩
  refine ⟨h, fun hx => ?_⟩
  obtain ⟨y,hy⟩ := hf.2 ⟨x,hx⟩
  have he : y.val = x := congrArg Subtype.val hy
  exact he ▸ y.2

lemma Matches.realize (e : P.Matches (eqns D)) (hp : P.Testable) :
    ∃ F d, (⟨I,V,D,F,d⟩ : Screen R U).RealizesFinite P := by
  obtain ⟨F,h⟩ := e.reads hp (testable_eqns D)
  have hd : Detects D F := by
    apply detects_of_finite
    intro M _ _ _ x hx k
    have h0 : hull R x ≤ ⊥ := by
      rw [← (h hx).2, k, hull, Submodule.span_le]
      rintro _ ⟨_,rfl⟩
      exact (⊥ : Submodule R M).zero_mem
    exact funext fun v => h0 (mem_hull R x v)
  refine ⟨F, hd, realizesFinite_of_matches e hp ?_⟩
  rintro _ _ _ _ _ ⟨x,hx,rfl⟩
  exact (h hx).1

/-! ## Finite picking

Choose finitely many coordinates, detecting residual solutions. Then
in every packet, these coordinates generate the carrier.
-/

open IsLocalRing

variable (P) in
def Picks (pick : V → U) : Prop := ∀ a : P.Packet, hull R (a.x ∘ pick) = ⊤

lemma Testable.picks (hp : P.Testable) :
    ∃ (J : Type) (_ : Fintype J) (pick : J → U), P.Picks pick := by
  let k := R ⧸ maximalIdeal R
  have : Finite k := by unfold k; infer_instance
  have := hp.finite k
  let J := {x : P.Solutions k // x.val ≠ 0}
  choose pick h using fun j : J => Function.ne_iff.mp j.2
  refine ⟨J, Fintype.ofFinite _, pick, fun a => ?_⟩
  refine (eq_top_or_exists_le_coatom _).resolve_right ?_
  rintro ⟨S,hS,le⟩
  obtain ⟨m,hm,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hS)
  obtain rfl := eq_maximalIdeal hm
  let f : a.Carrier →ₗ[R] k := e.toLinearMap.comp S.mkQ
  have ne : f ∘ a.x ≠ 0 := by
    intro he
    have surj : Function.Surjective f := e.surjective.comp S.mkQ_surjective
    obtain ⟨x,hx⟩ := surj 1
    rw [map_zero_of_hull a.full he, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  let j : J := ⟨⟨_, hp.map f a.good⟩, ne⟩
  have hz : S.mkQ (a.x (pick j)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (le (mem_hull R (a.x ∘ pick) j))
  exact h j ((congrArg e hz).trans (map_zero e))

variable {pick : V → U}

omit [TopologicalSpace R] [Tight R] [Fintype V] in
lemma Picks.inj (h : P.Picks pick) (hp : P.Testable)
    [Finite M] {x y : U → M} (hx : P.Good x) (hy : P.Good y)
    (e : x ∘ pick = y ∘ pick) : x = y := by
  obtain ⟨a,f,hf⟩ := hp.cover (hp.sub hx hy)
  have hz : f ∘ a.x ∘ pick = 0 := by
    rw [← Function.comp_assoc, hf]
    exact funext fun v => sub_eq_zero.mpr (congrFun e v)
  exact sub_eq_zero.mp (by rw [← hf, map_zero_of_hull (h a) hz]; rfl)

/-! ## Relations

Take all linear relations valid among picked coordinates of
test-finite solutions. Then a test-finite solution with specified
picked coordinates exists iff these coordinates satisfy all relations.
This uses compactness.
-/

variable (R) in
noncomputable def rel (x : V → M) : Submodule R (V → R) :=
  LinearMap.ker ((billL M).flip x)

section
variable {N : Type} [AddCommGroup N] [Module R N]
omit [TopologicalSpace R] [Tight R]

lemma rel_map (x : V → M) (f : M →ₗ[R] N) :
    rel R x ≤ rel R (f ∘ x) := by
  intro w hw
  change bill w (f ∘ x) = 0
  rw [← map_bill, show bill w x = 0 from hw, map_zero]

lemma factor_of_rel {x : V → M} {y : V → N}
    (hx : hull R x = ⊤) (hy : rel R x ≤ rel R y) :
    ∃ f : M →ₗ[R] N, f ∘ x = y := by
  classical
  let e := ((billL (R := R) M).flip x).quotKerEquivOfSurjective (bill_surjective hx)
  let g := (rel R x).liftQ ((billL N).flip y) hy
  have he (w : V → R) : g (e.symm (bill w x)) = bill w y := by
    rw [show bill w x = e (Submodule.Quotient.mk w) from rfl, e.symm_apply_apply]
    rfl
  refine ⟨g.comp e.symm.toLinearMap, funext fun v => ?_⟩
  change g (e.symm (x v)) = y v
  simpa only [single_bill, one_smul] using he (Pi.single v 1)

end

variable (P) in
noncomputable def relAll (pick : V → U) : Submodule R (V → R) :=
  ⨅ a : P.Packet, rel R (a.x ∘ pick)

lemma Picks.rel_iff (h : P.Picks pick) (hp : P.Testable)
    [Finite M] (y : V → M) :
    P.relAll pick ≤ rel R y ↔ ∃ x : U → M, P.Good x ∧ x ∘ pick = y := by
  constructor
  · intro le
    have := hp.packet
    obtain ⟨a,ha⟩ := Tight.compact_directed
      (fun a : P.Packet => (rel R (a.x ∘ pick) : Set (V → R)))
      (fun _ => Tight.closed_submodule R _ _)
      (hp.directed _ (by
        rintro a b ⟨f,hf⟩
        rw [← hf]
        exact rel_map (a.x ∘ pick) f))
      (Tight.ker_open R _ ((billL M).flip y))
      (fun w hw => le ((Submodule.mem_iInf _).mpr hw))
    obtain ⟨f,hf⟩ := factor_of_rel (h a) (show _ ≤ rel R y from ha)
    exact ⟨f ∘ a.x, hp.map f a.good, hf⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,f,rfl⟩ := hp.cover hx
    exact iInf_le_of_le a (rel_map (a.x ∘ pick) f)

omit [Fintype I] [TopologicalSpace R] [Tight R] in
lemma rowMod_le_rel (y : V → M) : rowMod D ≤ rel R y ↔ (eqns D).Good y := by
  rw [rowMod, Submodule.span_le]
  refine ⟨fun h => funext fun i => h ⟨i,rfl⟩, fun h => ?_⟩
  rintro _ ⟨i,rfl⟩
  exact congrFun h i

omit [Fintype I] in
lemma Picks.count (h : P.Picks pick) (hp : P.Testable)
    (he : rowMod D = P.relAll pick) : P.Matches (eqns D) := by
  intro M _ _ _
  have key (y : V → M) : (eqns D).Good y ↔ ∃ x : U → M, P.Good x ∧ x ∘ pick = y := by
    rw [← rowMod_le_rel, he, h.rel_iff hp]
  let f (x : P.Solutions M) : (eqns D).Solutions M :=
    ⟨x.val ∘ pick, (key _).mpr ⟨_,x.2,rfl⟩⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y e
    exact Subtype.ext (h.inj hp x.2 y.2 (congrArg Subtype.val e))
  · intro y
    obtain ⟨x,hx,k⟩ := (key _).mp y.2
    exact ⟨⟨x,hx⟩, Subtype.ext k⟩

lemma Testable.counts_matrix (hp : P.Testable) :
    ∃ (K J : Type) (_ : Fintype K) (_ : Fintype J) (A : Matrix K J R),
      P.Matches (eqns A) ∧ Fintype.card J ≤ Fintype.card K := by
  obtain ⟨J,f,p,h⟩ := hp.picks
  obtain ⟨n,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (P.relAll p))
  refine ⟨Fin n ⊕ J,J,inferInstance,f,Matrix.of (Sum.elim s (fun _ => 0)), h.count hp ?_, by simp⟩
  rw [← hs, rowMod]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i|i,rfl⟩
    · exact Submodule.subset_span ⟨i,rfl⟩
    · exact (Submodule.span R _).zero_mem
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩

end BSD.P6.Patch.Problem

/-!
## Shape from counts

Proves existence of a matrix representing the test-finite problem such
that columns minus rows equals prescribed defect, and such that the transpose
represents the dual problem.
-/

noncomputable section

namespace BSD.P6.Patch.Problem

open Matrix

variable {R I J U V : Type} [CommRing R] [Fintype I] [Fintype J]
    (M : Type) [AddCommGroup M] [Module R M]

/-! ## Finite character counts -/

section
open CharacterModule

variable {M} {N : Type} [AddCommGroup N] [Module R N]

lemma ker_count (f : M →ₗ[R] N) :
    Nat.card M = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := by
  rw [← Nat.card_congr f.quotKerEquivRange.toEquiv]
  exact Submodule.card_eq_card_quotient_mul_card _

lemma dual_ker_count [Finite N] (f : M →ₗ[R] N) :
    Nat.card N = Nat.card (LinearMap.ker (dual f)) * Nat.card (LinearMap.range f) := by
  let g := dual (LinearMap.range f).subtype
  have surj : Function.Surjective g :=
    dual_surjective_of_injective _ (Submodule.subtype_injective _)
  have ker : LinearMap.ker (dual f) = LinearMap.ker g := by
    have h := dual_injective_of_surjective f.rangeRestrict (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    rw [show dual f = (dual f.rangeRestrict).comp g from rfl]
    exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr h)
  have e := (LinearMap.ker g).card_eq_card_quotient_mul_card
  rw [Nat.card_congr (g.quotKerEquivOfSurjective surj).toEquiv,
    card_characterModule, card_characterModule] at e
  rwa [ker]

def pairing (x : J → CharacterModule M) : CharacterModule (J → M) :=
  { toFun := fun v => ∑ j, x j (v j)
    map_zero' := by simp
    map_add' := by simp [Finset.sum_add_distrib] }

lemma pairing_apply (x : J → CharacterModule M) (v : J → M) :
    pairing x v = ∑ j, x j (v j) := rfl

lemma pairing_inj : Function.Injective (pairing (J := J) (M := M)) := by
  classical
  intro x y e
  ext j m
  have := DFunLike.congr_fun e (Pi.single j m)
  simpa [pairing_apply, Pi.single_apply, apply_ite] using this

lemma pairing_bij [Finite M] : Function.Bijective (pairing (J := J) (M := M)) :=
  (Nat.bijective_iff_injective_and_card _).mpr
    ⟨pairing_inj, by simp_rw [card_characterModule, Nat.card_fun, card_characterModule]⟩

lemma apply_sum (x : J → CharacterModule M) (m : M) :
    (∑ j, x j) m = ∑ j, x j m :=
  AddMonoidHom.finsetSum_apply x _ _

lemma pairing_act (D : Matrix I J R) (x : J → CharacterModule M) :
    dual (actL M Dᵀ) (pairing x) = pairing (act D x) := by
  ext v
  change pairing x (act Dᵀ v) = _
  simp_rw [pairing_apply, act_apply, bill, map_sum, apply_sum, CharacterModule.smul_apply, transpose_apply]
  exact Finset.sum_comm

lemma pairing_zero : pairing (0 : J → CharacterModule M) = 0 := by
  ext v
  change ∑ _ : J, (0 : AddCircle (1 : ℚ)) = 0
  simp

variable (M) [Finite M]

lemma count_transpose (D : Matrix I J R) :
    Nat.card ((eqns Dᵀ).Solutions M) * Nat.card M ^ Fintype.card J =
    Nat.card ((eqns D).Solutions (CharacterModule M)) * Nat.card M ^ Fintype.card I := by
  let f := actL M Dᵀ
  have hc : Nat.card ((eqns D).Solutions (CharacterModule M)) =
      Nat.card (LinearMap.ker (dual f)) := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ pairing_bij) ?_)
    intro x
    change act D x = 0 ↔ dual f (pairing x) = 0
    rw [pairing_act, ← pairing_zero, pairing_inj.eq_iff]
  rw [hc, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_fun,
    ← Nat.card_fun, ker_count f, dual_ker_count f]
  exact mul_left_comm _ _ _

end

variable {P : Problem R U} {Q : Problem R V} {d k : ℕ} {D : Matrix I J R}

/-- The key consequence of the Greenberg–Wiles numerical identity. -/
lemma Counts.law [Finite M] (c : P.Counts Q d) (h : P.Matches (eqns D))
    (sz : d + Fintype.card I = k + Fintype.card J) :
    Nat.card ((eqns Dᵀ).Solutions M) = Nat.card (Q.Solutions M) * Nat.card M ^ k := by
  have e := count_transpose M D
  rw [← h _, c M, mul_comm (_^d), mul_assoc, ← pow_add, sz, pow_add, ← mul_assoc] at e
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) e

/-! ## If too many rows, one is redundant -/

lemma Counts.strict [Finite M] (c : P.Counts Q d) (h : P.Matches (eqns D))
    (sz : d + Fintype.card I = k+1 + Fintype.card J) (hq : Q.Testable)
    (S : Submodule R M)
    (g : ∀ x : I → M, act Dᵀ x = 0 → ∀ i, x i ∈ S) : S = ⊤ := by
  by_contra ne
  have le : Nat.card ((eqns Dᵀ).Solutions M) ≤ Nat.card ((eqns Dᵀ).Solutions S) := by
    have t := testable_eqns Dᵀ
    apply Nat.card_le_card_of_surjective (t.push S.subtype)
    rintro ⟨x,hx⟩
    exact ⟨⟨fun i => ⟨x i, g x hx i⟩, t.reflect _ S.subtype_injective hx⟩, rfl⟩
  rw [c.law M h sz, c.law S h sz] at le
  apply not_lt_of_ge le
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (card_submodule ne) (Nat.succ_ne_zero k)) hq.card_pos)
    (Nat.mul_le_mul_right _ (hq.card_le S.subtype_injective))

open IsLocalRing

section
variable [TopologicalSpace R] [Tight R]

lemma Counts.primitive (c : P.Counts Q d) (h : P.Matches (eqns D))
    (sz : d + Fintype.card I = k+1 + Fintype.card J) (hq : Q.Testable) :
    ∃ x : I → R, act Dᵀ x = 0 ∧ ∃ i, IsUnit (x i) := by
  by_contra! bad
  have o : IsOpen {x : I → R | ∀ i, x i ∈ maximalIdeal R} := by
    rw [_root_.Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => (isOpen_maximalIdeal R).preimage (continuous_apply i))
  let s (n : ℕ) := {x : I → R | ∀ j, act Dᵀ x j ∈ Tight.layer R R n}
  have cl (n) : IsClosed (s n) := by
    rw [show s n = _ from _root_.Set.ofPred_forall _]
    refine isClosed_iInter fun j => (Tight.closed_submodule R R _).preimage (f := fun x => act Dᵀ x j) ?_
    unfold act bill
    fun_prop
  have dec : Antitone s := fun _ _ le _ hx j => Tight.layer_antitone R R le (hx j)
  obtain ⟨n,hn⟩ := Tight.compact_directed s cl dec.directed_ge o (fun x hx =>
    bad x (funext fun j => Tight.zero_of_mem R R (fun n => hx n j)))
  let p := Tight.layer R R (n+1)
  have pm : p ≤ maximalIdeal R := by
    rw [show p = _ from Tight.layer_self R _]
    exact Ideal.pow_le_self (Nat.succ_ne_zero _)
  have := Tight.finite_layer R R (n+1)
  have e : Submodule.map p.mkQ (maximalIdeal R) = ⊤ := by
    apply c.strict _ h sz hq
    intro y hy i
    choose x hx using fun i => p.mkQ_surjective (y i)
    rw [← show p.mkQ ∘ x = y from funext hx, ← map_act] at hy
    have : x ∈ s (n+1) := fun j => (Submodule.Quotient.mk_eq_zero p).mp (congrFun hy j)
    exact ⟨_,hn (dec (Nat.le_succ n) this) i,hx i⟩
  rw [Submodule.map_mkQ_eq_top, sup_eq_right.mpr pm] at e
  exact Ideal.IsMaximal.ne_top inferInstance e

end

lemma drop_match {x : I → R} (hx : act Dᵀ x = 0) (i : I) (hi : IsUnit (x i)) :
    (eqns D).Matches (eqns (of fun j : {j // j ≠ i} => D j.val)) := by
  intro M _ _ _
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ⟨?_,?_⟩)
  · intro h
    exact funext fun j => congrFun h j.val
  · intro h
    have g (j : I) (hj : j ≠ i) : act D y j = 0 := congrFun h ⟨j,hj⟩
    rw [act_eq, mulVec_transpose] at hx
    have e : bill x (act D y) = 0 := by rw [← vecMul_bill, hx, zero_bill]
    rw [bill, Finset.sum_eq_single i (fun j _ hj => by rw [g j hj, smul_zero]) (by simp)] at e
    exact funext fun j => (eq_or_ne j i).elim (fun hj => hj.symm ▸ hi.smul_eq_zero.mp e) (g j)

variable [TopologicalSpace R] [Tight R]

lemma Counts.reduce (c : P.Counts Q d) (hp : P.Testable) (hq : Q.Testable)
    (h : P.Matches (eqns D)) (sz : d + Fintype.card I = k + Fintype.card J) :
    ∃ S : Screen R U, S.Size d ∧ S.RealizesFinite P := by
  classical
  induction k generalizing I with
  | zero =>
    obtain ⟨F,d',h⟩ := h.realize hp
    exact ⟨⟨I,J,D,F,d'⟩, show Fintype.card J = d + Fintype.card I by omega, h⟩
  | succ k ih =>
    obtain ⟨x,hx,i,hi⟩ := c.primitive h sz hq
    apply ih (h.trans (drop_match hx i hi))
    have pos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    have : Fintype.card {j // j ≠ i} = Fintype.card I - 1 := by
      simp
    omega

public lemma Counts.screen_impl (c : P.Counts Q d) (hp : P.Testable) (hq : Q.Testable) :
    ∃ S : Screen R U, S.Size d ∧ S.RealizesFinite P := by
  obtain ⟨I,J,_,_,D,h,le⟩ := hp.counts_matrix
  apply c.reduce (k := d + Fintype.card I - Fintype.card J) hp hq h
  omega

public lemma Counts.transpose_impl (c : P.Counts Q d) (hq : Q.Testable)
    {S : Screen R U} (hz : S.Size d) (h : S.RealizesFinite P) :
    ∃ G hG, (S.transpose G hG).RealizesFinite Q := by
  have e : Q.Matches (eqns S.Dᵀ) := by
    intro M _ _ _
    rw [c.law (k := 0) M h.matches_eqns (by rw [zero_add]; exact hz.symm), pow_zero, mul_one]
  exact e.realize hq

end BSD.P6.Patch.Problem

end
end OAI.NumberTheory.BirchSwinnertonDyer
