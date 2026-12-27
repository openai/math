module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef.Hoist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Warp

/-!
# Local evaluation of the symbol list

For any function-field embedding into Ω, pass to
a bounded-degree extension splitting the complex fibre
and containing also the auxiliary elements used for Bass
elimination. Evaluate with the doubled Hilbert symbol.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef
open _root_.CategoryTheory CategoryTheory AlgebraicGeometry Plate Common Spray Sing Esis
open scoped Common.Analytic

variable {U X : QP ℚ} {E : EC ℚ}
variable {i : U ⟶ E.qp} {f : X ⟶ U} {a b : X ⟶ QP.gm ℚ}

open Filter _root_.Topology Topology
open scoped LocalNorm Bay

variable {q : Nat.Primes}

def beam (q : Nat.Primes) : Ω q ≃+* ℂ := (Classical.arbitrary (Warp q)).iso

lemma compat (z : AlgebraicClosure ℚ) :
    beam q ((ratPlace q).prolong z) = qbarComplex z :=
  Warp.compat _ z

def wheel : GalAbs ℚ_[q] →* Knob where
  toFun g := lift (((beam q).symm.trans g.toRingEquiv).trans (beam q))
  map_one' := by
    apply Subtype.ext
    ext z
    exact (beam q).apply_symm_apply _
  map_mul' g h := by
    apply Subtype.ext
    ext z
    change beam q (g (h _)) = beam q (g ((beam q).symm (beam q (h _))))
    rw [RingEquiv.symm_apply_apply]

lemma turn (g : GalAbs ℚ_[q]) (z) :
    (wheel g).ring (beam q z) = beam q (g z) :=
  congrArg (fun y ↦ beam q (g y)) ((beam q).symm_apply_apply z)

lemma wheel_lc (z) :
    IsLocallyConstant (fun g : GalAbs ℚ_[q] ↦ (wheel g).ring z) :=
  (Vista.lc_res ((beam q).symm z)).comp _

lemma wheel_res (g : GalAbs ℚ_[q]) :
    (wheel g).res = (ratPlace q).loc g := by
  ext z
  apply Vista.qq.inc.injective
  rw [Vista.Turn.inc_res]
  change (wheel g).ring (qbarComplex z) = qbarComplex _
  rw [← compat (q := q), turn, ← compat (q := q)]
  exact congrArg (beam q) (GalAbs.restrict_apply _ g z).symm
-- Same argument as Vista.lc_turn_on, here with the base still ℚ.
lemma spin_lc (x : X.pt here) :
    IsLocallyConstant (fun g : GalAbs ℚ_[q] ↦ (wheel g).on X x) := by
  obtain ⟨I, _, j, _⟩ := X.qp
  let y : PS.Point I ℂ := j.app _ x
  obtain ⟨i, hi⟩ := y.exists_inChart
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [eventually_all.mpr (fun i ↦ (wheel_lc (hi.normed i)).eventually_eq g)]
    with g' h'
  apply j.app_injective_of_mono Vista.qq.emb
  rw [Vista.Turn.«on», Vista.Turn.«on», j.naturality, j.naturality]
  apply (hi.coords.map (wheel g').ring).unique
  simp_rw [h']
  exact hi.coords.map (wheel g).ring

abbrev FGr (L : Bay q) := L.fixingSubgroup

private lemma pos (K E : Type) [Field K] [AddCommGroup E] [Nontrivial E]
    [Module K E] [FiniteDimensional K E] : 0 < Module.finrank K E :=
  Module.finrank_pos

private lemma tiny (L : Bay q) [L.Small] {I : Type} [Finite I]
    (w : (FGr L) → I → I) (one : ∀ z, w 1 z = z)
    (mul : ∀ g h z, w (g*h) z = w g (w h z))
    (lc : ∀ z, IsLocallyConstant (fun g ↦ w g z)) :
    ∃ (M : Bay q) (l : L ≤ M), M.Small ∧ Bay.deg l ≤ (Nat.card I).factorial ∧
      ∀ g : FGr L, g.val ∈ FGr M → ∀ z, w g z = z := by
  let ρ : FGr L →* Equiv.Perm I :=
    { toFun g := ⟨w g, w g⁻¹,
        fun z ↦ by rw [← mul, inv_mul_cancel, one],
        fun z ↦ by rw [← mul, mul_inv_cancel, one]⟩
      map_one' := Equiv.ext one
      map_mul' g h := Equiv.ext (mul g h) }
  have ck : IsClosed (ρ.ker : Set (FGr L)) := by
    have cl : IsLocallyConstant ρ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [eventually_all.mpr (fun z ↦ (lc z).eventually_eq g)] with h e
      exact Equiv.ext e
    exact (cl.isClopen_fiber 1).isClosed
  let H : ClosedSubgroup (GalAbs ℚ_[q]) := ⟨ρ.ker.map (FGr L).subtype,
    (IsClosedEmbedding.subtypeVal L.fixingSubgroup_isClosed).isClosedMap _ ck⟩
  let M : Bay q := IntermediateField.fixedField H.1
  have hm : M.fixingSubgroup = ρ.ker.map (FGr L).subtype :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have l : L ≤ M := by
    intro x hx
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    rintro _ ⟨g, -, rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property x hx
  have e : Bay.deg l = Nat.card ρ.range := by
    apply Nat.eq_of_mul_eq_mul_left (pos ℚ_[q] L)
    rw [Bay.mul_deg, M.finrank_eq_fixingSubgroup_index, hm, Subgroup.index_map_subtype,
      Subgroup.index_ker, L.finrank_eq_fixingSubgroup_index, mul_comm]
  refine ⟨M, l, ?_, ?_, fun g hg z ↦ ?_⟩
  · refine FiniteDimensional.of_finrank_pos ?_
    rw [← Bay.mul_deg l, e]
    exact Nat.mul_pos (pos _ _) Nat.card_pos
  · rw [e]
    refine le_trans (Nat.card_le_card_of_injective _ Subtype.val_injective) ?_
    classical
    let := Fintype.ofFinite I
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  · unfold FGr at hg
    rw [hm] at hg
    obtain ⟨h, hh, eh⟩ := hg
    rw [← show h = g from Subtype.ext eh]
    exact DFunLike.congr_fun (show ρ h = 1 from hh) z

structure Touch (i : U ⟶ E.qp) (f : X ⟶ U) (a b : X ⟶ QP.gm ℚ)
    (σ : Letters (FF E)) (k : FF E →+* Ω q) (L : Bay q)
    (x : U.pt here) (S : Set ℂ) : Prop
    extends Rig i f a b σ ((beam q).toRingHom.comp k) x S where
  base : ∀ g ∈ FGr L, (wheel g).on U x = x
  points : ∀ g ∈ FGr L, ∀ t : Fib f x, (wheel g).on X t.1 = t.1
  aux : ∀ g ∈ FGr L, ∀ z ∈ S, (wheel g).ring z = z

variable {σ : Letters (FF E)} {c : ℕ}

theorem Hoist.touch (h : Hoist i f a b σ c) (hf : f.IsEtCover)
    (L : Bay q) [L.Small] (k : FF E →+* Ω q) (hk : ∀ z, k z ∈ L) :
    ∃ (M : Bay q) (l : L ≤ M), M.Small ∧ Bay.deg l ≤ c.factorial ∧
      ∃ x S, Touch i f a b σ k M x S := by
  obtain ⟨x, S, r, eq⟩ := h ((beam q).toRingHom.comp k)
  have := fin hf x
  have := r.finite.to_subtype
  let t (g : FGr L) := r.stable (wheel g.1) (fun z ↦ (turn g.1 (k z)).trans
    (congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2 _ (hk z))))
  let w (g : FGr L) : Fib f x ⊕ S → _ :=
    Sum.map (turnFib _ (t g).1) (Set.MapsTo.restrict _ _ _ (t g).2)
  refine (tiny L w ?_ ?_ ?_).imp ?_
  rotate_left 3
  · rintro M ⟨l, sm, le, p⟩
    refine ⟨l, sm, eq ▸ le, x, S, r, fun g hg ↦
      (t ⟨g, IntermediateField.fixingSubgroup_le l hg⟩).1, ?_, ?_⟩
    · intro g hg z
      exact congrArg Subtype.val (Sum.inl.inj
        (p ⟨g, IntermediateField.fixingSubgroup_le l hg⟩ hg (.inl z)))
    · intro g hg z hz
      exact congrArg Subtype.val (Sum.inr.inj
        (p ⟨g, IntermediateField.fixingSubgroup_le l hg⟩ hg (.inr ⟨z, hz⟩)))
  · rintro (z | z)
    · exact congrArg Sum.inl (Subtype.ext (show (wheel (q := q) 1).on X z.1 = _ by simp))
    · exact congrArg Sum.inr (Subtype.ext (show (wheel (q := q) 1).ring z = _ by simp))
  · rintro g h (z | z)
    · exact congrArg Sum.inl (Subtype.ext (show
        (wheel (g.1*h.1)).on X z.1 = (wheel g.1).on X ((wheel h.1).on X z.1)
        by rw [map_mul, Vista.Turn.mul_on]))
    · exact congrArg Sum.inr (Subtype.ext (show
        (wheel (g.1*h.1)).ring z = (wheel g.1).ring ((wheel h.1).ring z)
        by rw [map_mul, Vista.Turn.mul_ring]))
  · intro z
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    cases z with
    | inl z =>
      exact ((continuous_subtype_val.tendsto g).eventually ((spin_lc z.1).eventually_eq g.1)).mono
        (fun _ e ↦ congrArg Sum.inl (Subtype.ext e))
    | inr z =>
      exact ((continuous_subtype_val.tendsto g).eventually ((wheel_lc z).eventually_eq g.1)).mono
        (fun _ e ↦ congrArg Sum.inr (Subtype.ext e))

variable {L M : Bay q} {x : U.pt here} {S : Set ℂ} {k : FF E →+* Ω q}
variable {N : ℕ} [NeZero N]

lemma Touch.mono (t : Touch i f a b σ k L x S) (l : L ≤ M) :
    Touch i f a b σ k M x S :=
  ⟨t.toRig, fun _ hg ↦ t.base _ (IntermediateField.fixingSubgroup_le l hg),
    fun _ hg ↦ t.points _ (IntermediateField.fixingSubgroup_le l hg),
    fun _ hg ↦ t.aux _ (IntermediateField.fixingSubgroup_le l hg)⟩

private lemma doubled (w : L.μ N) :
    Bass.Sym L.toSubfield (fun x y ↦ (2 : ℕ) • L.hail N x y) := by
  have t {x} (h : Bass.Has L.toSubfield x) : L.Has x := ⟨h.1, h.2⟩
  constructor
  · intro x y z a b c
    rw [w.mul (t a) (t b) (t c), smul_add]
  · intro x y z a b c
    rw [w.skew (t a) ((t b).mul (t c)), w.mul (t b) (t c) (t a),
      w.skew (t a) (t b), w.skew (t a) (t c), neg_add, smul_add]
  · intro x a
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (w.skew (t a) (t a))
  · intro x y a b e
    obtain rfl : y = 1-x := eq_sub_of_add_eq' e
    rw [w.stein (t a) (t b), smul_zero]

lemma act_mem (g : GalAbs L) : L.act g ∈ FGr L :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun _ ↦ L.act_fix _

private lemma beam_mem {z : ℂ} (h : ∀ g ∈ FGr L, (wheel g).ring z = z) :
    (beam q).symm z ∈ L := by
  refine (L.mem_iff _).mpr fun g ↦ (beam q).injective ?_
  rw [← turn, RingEquiv.apply_symm_apply, h _ (act_mem g)]

lemma Touch.has (t : Touch i f a b σ k L x S) (a : X ⟶ QP.gm ℚ) (z : Fib f x) :
    L.Has ((beam q).symm (pointVal a z)) :=
  ⟨beam_mem (fun g hg ↦ by rw [val_on, t.points g hg z]),
    (map_ne_zero _).mpr (Units.ne_zero _)⟩

def sounding (L : Bay q) (N : ℕ) [NeZero N] (f : X ⟶ U) (a b : X ⟶ QP.gm ℚ) (x : U.pt here) :=
  ∑ᶠ z : Fib f x, L.hail N ((beam q).symm (pointVal a z)) ((beam q).symm (pointVal b z))

lemma Touch.eval (t : Touch i f a b σ k L x S) (hf : f.IsEtCover) (w : L.μ N) :
    (2 : ℕ) • ringOut σ L N k = (2 : ℕ) • sounding L N f a b x := by
  have := fin hf x
  let := Fintype.ofFinite (Fib f x)
  rw [ringOut, sounding, List.smul_sum, List.map_map, finsum_eq_sum_of_fintype, Finset.smul_sum]
  have cancel z : (beam q).symm.toRingHom ((beam q).toRingHom z) = z :=
    (beam q).symm_apply_apply z
  simpa only [RingHom.comp_apply, cancel,
    finsum_eq_sum_of_fintype] using! t.formula (pull (beam q).symm.toRingHom (doubled w))
    (fun _ hz ↦ beam_mem (fun g hg ↦ t.aux g hg _ hz))
    (fun z ↦ (t.has a z).mem) (fun z ↦ (t.has b z).mem)

theorem Hoist.pair (h : Hoist i f a b σ c) (hf : f.IsEtCover)
    (L : Bay q) [L.Small] (j k : FF E →+* Ω q) (hj : ∀ z, j z ∈ L) (hk : ∀ z, k z ∈ L) :
    ∃ (M : Bay q) (l : L ≤ M), M.Small ∧ Bay.deg l ≤ c.factorial ^ 2 ∧
      ∃ x y S T, Touch i f a b σ j M x S ∧ Touch i f a b σ k M y T := by
  obtain ⟨P, e, sm, le, x, S, t⟩ := h.touch hf L j hj
  obtain ⟨M, l, sm', le', y, T, u⟩ := h.touch hf P k (fun z ↦ e (hk z))
  refine ⟨M, e.trans l, sm', ?_, x, y, S, T, t.mono l, u⟩
  rw [sq]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul le le')
  apply Nat.eq_of_mul_eq_mul_left (pos ℚ_[q] L)
  rw [← mul_assoc, Bay.mul_deg, Bay.mul_deg, Bay.mul_deg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef
