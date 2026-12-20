module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Coil
public import OAI.NumberTheory.RankCircuits.WAction

/-! # Projections on unilateral ghosts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
namespace Coil
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes}
local notation "q" => (p.val : ℝ)

variable (M : Model S (Cp p)) (F : Frame S) {U U' : Set F.M}
variable {k : ℕ} {c : ℝ}

@[simps] def seg (U : Set F.M) : (ℕ → M.A) →ₗ[Cp p] (ℕ → M.A) where
  toFun x n := M.act.e F (q^n • U) (x n)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma seg_head (U : Set F.M) (x) : seg M F U x 0 = M.act.e F U (x 0) := by simp

lemma seg_sube (h : IsCell U) (h' : IsCell U') (sub : U ⊆ U') (x) :
    seg M F U (seg M F U' x) = seg M F U x := by
  funext n
  have hp := pow_pos (W.q_pos p) n
  rw [seg_apply,seg_apply,seg_apply, M.act.inter F (h.smul hp) (h'.smul hp),
    ← Set.smul_set_inter₀ hp.ne', Set.inter_eq_left.mpr sub]

lemma seg_strip (U : Set F.M) (x) :
    seg M F (q • U) (strip p x) = strip p (seg M F U x) := by
  ext; rw [seg_apply, strip_apply, strip_apply, seg_apply, map_smul, smul_smul,pow_succ]


lemma seg_tick (h : IsCell U) {a} (ha : M.act.e F U a = a) :
    seg M F U (tick p a) = tick p a := by
  funext n
  simpa only [seg_apply,tick,Nat.cast_pow] using
    M.act.pow_support F h ha (p.val^n) (pow_ne_zero _ p.prop.ne_zero)

lemma seg_disj (h : IsCell U) (h' : IsCell U') (d : Disjoint U U')
    {x} (hx : seg M F U' x = x) : seg M F U x = 0 := by
  rw [← hx]
  funext n
  have hp := pow_pos (W.q_pos p) n
  rw [seg_apply, seg_apply, M.act.inter F (h.smul hp) (h'.smul hp),
    ← Set.smul_set_inter₀ hp.ne', d.inter_eq, Set.smul_set_empty, M.act.empty]
  rfl

lemma seg_ghosts (h : IsCell U) (a) (j : ℤ) :
    seg M F (q^j • U) (ghosts j a) = ghosts j (M.wact.e F U a) := by
  funext n
  rw [seg_apply,ghosts,ghosts,M.ghost_e F h,zpow_add₀ (W.q_pos p).ne',
    zpow_natCast,smul_smul,mul_comm]


lemma seg_next {x : ℕ → M.A} {a b} (e : x 0 = a+b)
    (ha : Prec p Height (k+1) c (seg M F U (tick p a)))
    (hb : Prec p Height (k+1) c (seg M F U (tick p b))) :
    Prec p Height k (q*c) (seg M F (q • U) (nextSeq p x a b)) ↔
      Prec p Height (k+1) c (seg M F U x) := by
  rw [nextSeq, seg_strip, layers_deep.prec_strip (by simp [e]), map_sub,map_add]
  constructor
  · intro h
    simpa using (layers_deep.prec ..).add h ((layers_deep.prec ..).add ha hb)
  · intro h
    exact (layers_deep.prec ..).sub h ((layers_deep.prec ..).add ha hb)

lemma prec_seg (h : IsCell U) {x} (hx : Prec p Height k c x) :
    Prec p Height k c (seg M F U x) := by
  induction k generalizing U c x with
  | zero => trivial
  | succ k ih =>
    induction h with
    | univ =>
      have e : seg M F Set.univ x = x := by
        funext n
        rw [seg_apply, Set.smul_set_univ₀ (pow_pos (W.q_pos p) n).ne',M.act.univ]
      exact e.symm ▸ hx
    | empty =>
      rw [show seg M F ∅ x = 0 by ext; simp [M.act.empty]]
      exact (layers_deep.prec ..).zero _

    | @cut U h w d hw hd hp =>
      have cut : IsCut U w d := ⟨h,hw,hd⟩
      let a := M.act.e F (U ∩ half w d) (x 0)
      let b := M.act.e F (U ∩ half (-w) (-d)) (x 0)
      have e : seg M F U x 0 = a + b :=
        (seg_head ..).trans (M.act.cut F cut _).symm
      have ha : Height c a := (M.contraction F cut.left _).trans hx.head
      have hb : Height c b := (M.contraction F cut.flip.left _).trans hx.head
      rw [← seg_sube M F cut.left h Set.inter_subset_left]
      refine (seg_next M F e ?_ ?_).mp
        (ih (cut.left.smul (W.q_pos p)) (layers_deep.prec_next e hp ha hb))
      · rw [seg_tick M F cut.left (M.act.idempotent F cut.left _)]
        exact layers_deep.prec_tick _ _ ha
      · have dis : Disjoint (U ∩ half w d) (U ∩ half (-w) (-d)) := by
          rw [Set.disjoint_left]; simp; exact fun _ _ h _ => h.le
        rw [seg_disj M F cut.left cut.flip.left dis
          (seg_tick M F cut.flip.left (M.act.idempotent F cut.flip.left _))]
        exact (layers_deep.prec ..).zero _


lemma step_seg_support (h : IsCell U) {x} (hx : seg M F U x = x) :
    seg M F (q • U) (step p x) = step p x := by
  have fix (n : ℕ) : M.act.e F (q^n • U) (x n) = x n := congrFun hx n
  funext n
  have a := M.act.pow_support F (h.smul (pow_pos (W.q_pos p) n))
    (fix n) _ p.prop.ne_zero
  rw [smul_smul, ← pow_succ'] at a
  rw [seg_apply, step_apply, map_smul, map_sub,
    smul_smul, ← pow_succ, fix, a]


/-- Tent precision predicate (profile given by two lines). -/
def Crest (k : ℕ) (w : F.M) (a b : ℝ) (x : ℕ → M.A) :=
  ∀ U, IsCell U → ∀ d : ℝ, 0 < d →
    (∀ z ∈ U, d ≤ min (-a + ⟪w,z⟫) (b - ⟪w,z⟫)) →
    Prec p Height k d (seg M F U x)

variable {w : F.M} {a b : ℝ}

lemma crest_zero (x) : Crest M F 0 w a b x :=
  fun _ _ _ _ _ => trivial

lemma crest_smul (x) {t : ℝ} (ht : 0 < t) :
    Crest M F k w (t*a) (t*b) x ↔
      ∀ U, IsCell U → ∀ d : ℝ, 0 < d →
        (∀ z ∈ U, d ≤ min (-a+⟪w,z⟫) (b-⟪w,z⟫)) →
        Prec p Height k (t*d) (seg M F (t • U) x) := by
  have m (d : ℝ) (z : F.M) :
      (t*d ≤ min (-(t*a)+⟪w,t • z⟫) (t*b-⟪w,t • z⟫)) ↔
      (d ≤ min (-a+⟪w,z⟫) (b-⟪w,z⟫)) := by
    rw [real_inner_smul_right,← mul_neg, ← mul_add, ← mul_sub,
      ← mul_min_of_nonneg _ _ ht.le,mul_le_mul_iff_right₀ ht]
  constructor
  · intro hx U hu d hd dom
    refine hx _ (hu.smul ht) _ (mul_pos ht hd) ?_
    rintro _ ⟨z,hz,rfl⟩; exact (m ..).mpr (dom _ hz)
  · intro hx U hu d hd dom
    obtain ⟨U,rfl⟩ : ∃ V, U = t • V := ⟨t⁻¹ • U, (smul_inv_smul₀ ht.ne' _).symm⟩
    obtain ⟨d,rfl⟩ : ∃ b, d = t*b := ⟨t⁻¹*d,(mul_inv_cancel_left₀ ht.ne' _).symm⟩
    refine hx U ?_ d (pos_of_mul_pos_right hd ht.le)
      (fun z hz => (m d z).mp (dom _ ⟨z,hz,rfl⟩))
    simpa only [inv_smul_smul₀ ht.ne'] using hu.smul (inv_pos.mpr ht)

lemma crest_next {x : ℕ → M.A} {l r} (e : x 0 = l+r)
    (hl : Crest M F (k+1) w a b (tick p l))
    (hr : Crest M F (k+1) w a b (tick p r)) :
    Crest M F k w (q*a) (q*b) (nextSeq p x l r) ↔ Crest M F (k+1) w a b x := by
  rw [crest_smul M F _ (W.q_pos p), Crest]
  refine forall_congr' fun U => forall_congr' fun hu => forall_congr' fun d =>
    forall_congr' fun hd => forall_congr' fun dom => ?_
  exact seg_next M F e (hl U hu d hd dom) (hr U hu d hd dom)

lemma crest_ghosts (j : ℤ) (x)
    (hj : ∀ i : ℕ, i < k → q^(j+i)*((b-a)/2) ≤ Real.log q) :
    Crest M F k w (q^j*a) (q^j*b) (ghosts j x) ↔
      ∀ U, IsCell U → ∀ d : ℝ, 0 < d →
        (∀ z ∈ U, d ≤ min (-a+⟪w,z⟫) (b-⟪w,z⟫)) →
        W.Deep k d (M.wact.e F U x) := by
  rw [crest_smul M F _ (W.qpow_pos p j)]
  refine forall_congr' fun U => forall_congr' fun hu => forall_congr' fun d =>
    forall_congr' fun _ => forall_congr' fun dom => ?_
  rcases Set.eq_empty_or_nonempty U with e|⟨z,hz⟩
  · rw [e,Set.smul_set_empty,M.wact.empty,
      show seg M F ∅ _ = 0 by ext; simp [M.act.empty]]
    exact iff_of_true ((layers_deep.prec ..).zero _) W.deep_zero
  rw [seg_ghosts M F hu]
  exact precise_ghosts (fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (show d ≤ (b-a)/2 by
      obtain ⟨l,r⟩ := le_min_iff.mp (dom z hz); linarith) (W.qpow_pos ..).le)
    (hj _ hi))
