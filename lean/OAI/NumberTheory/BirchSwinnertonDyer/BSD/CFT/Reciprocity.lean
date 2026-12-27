module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.GChar.Upper

/-!
# Recognizing the norm kernel

If a class character matches Frobenius almost everywhere for a
Galois character, its kernel is precisely the norm subgroup on classes.
This will be used for cyclotomic characters in proving BHN.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open scoped FiberAlg
variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

lemma normIde_cont : Continuous (normIde K (L := L)) := by
  refine continuous_of_continuousAt_one _ (RP.tendsto U_open ?_ (eventually_true _) ?_)
  · intro v
    have : Continuous (normBlock v (L := L)) := by
      refine continuous_finsetProd _ (fun w _ => ?_)
      apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      exact (tower_norm_cont (fiberTower w)).comp
        (Units.continuous_val.comp (continuous_eval w.1))
    exact this.tendsto _
  · have : RP.box (fun w => U w) ∈ 𝓝 (1 : Ide L) :=
      RP.box_nhds U_open (fun w => (U_open w).mem_nhds (U w).one_mem)
        (Eventually.of_forall fun _ => Set.Subset.rfl)
    filter_upwards [this] with y hy v _
    exact normBlock_U _ _ (fun _ => hy _)

variable (K) in
def normClass : Classes L →* Classes K :=
  QuotientGroup.lift _ (q.comp (normIde K)) (by
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, normIde_principal, q_one])

lemma normClass_cont : Continuous (normClass K (L := L)) :=
  open_q.isQuotientMap.continuous_iff.mpr (open_q.continuous.comp normIde_cont)

def lip (v : Place K) : v.Completionˣ →* Classes K := q.comp (inject v)

lemma normClass_lip {v : Place K} (w : Fiber L v) (x : w.1.Completionˣ) :
    normClass K (lip w.1 x) = lip v (normTo v.Completion x) := congrArg q (normIde_inject w x)

lemma continuous_lip (v : Place K) : Continuous (lip v) :=
  open_q.continuous.comp (continuous_inject v)

lemma q_mem_of_lip {H : Subgroup (Classes K)} (ho : IsOpen (H : Set (Classes K))) (y : Ide K)
    (h : ∀ v, lip v (y v) ∈ H) : q y ∈ H :=
  (H.isClosed_of_isOpen ho).mem_of_tendsto ((hasProd_inject y).map q open_q.continuous)
    (Eventually.of_forall (fun s => Subgroup.prod_mem (G := Classes K) H
      (t := s) (f := fun v => lip v (y v)) (fun v _ => h v)))

private lemma weak {s : Set (Place K)} (hs : s.Finite) (y : Ide K)
    (P : ∀ v : Place K, Set v.Completionˣ)
    (h : ∀ v, P v ∈ 𝓝 (y v)) : ∃ x : Kˣ, ∀ v ∈ s, atPlace v x ∈ P v := by
  rcases s.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · exact ⟨1, by simp⟩
  let := hs.fintype
  have : ∀ᶠ z in 𝓝 (fun w : s => (y w : w.1.Completion)), ∀ w : s, z w ∈ Units.val '' P w :=
    eventually_all.mpr fun w => (tendsto_pi_nhds.mp tendsto_id w)
      (Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds (h w))
  obtain ⟨x,hx⟩ := (Place.denseRange_pi _ Subtype.val_injective).mem_nhds this
  have nz : x ≠ 0 := by
    rintro rfl
    obtain ⟨u,_,hu⟩ := hx ⟨v,hv⟩
    simp at hu
  refine ⟨Units.mk0 x nz, fun w hw => ?_⟩
  obtain ⟨u,hu,e⟩ := hx ⟨w,hw⟩
  rwa [show atPlace w (Units.mk0 x nz) = u from Units.ext e.symm]

lemma top_of_tail (H : Subgroup (Classes K)) (ho : IsOpen (H : Set (Classes K)))
    (h : ∀ᶠ v in cofinite, ∀ x, lip v x ∈ H) : H = ⊤ := by
  refine top_unique (fun z _ => ?_)
  obtain ⟨y,rfl⟩ := open_q.surjective z
  let s := {v | ¬ ∀ x, lip v x ∈ H}
  obtain ⟨a,ha⟩ := weak (s:=s) h y (fun v => {x | lip v (y v / x) ∈ H}) (fun v =>
    ((continuous_lip v).comp (continuous_const.div' continuous_id)).tendsto _
      (ho.mem_nhds (by simp)))
  have : q (y / principal K a) ∈ H := by
    refine q_mem_of_lip ho _ (fun v => ?_)
    by_cases hv : ∀ x, lip v x ∈ H
    · exact hv _
    · exact ha v hv
  rwa [map_div, q_one, div_one] at this

namespace GChar

variable (m : GChar K)

theorem frob_detect (h : ∀ᶠ v : FPlace K in cofinite, m.χ v.arithFrob = 1)
    (σ) : m.χ σ = 1 := by
  have H : m.classNorm = ⊤ := by
    refine top_of_tail _ m.classNorm_open (Place.eventually_cofinite_iff.mpr ?_)
    filter_upwards [m.tail, h] with v hv he x
    exact m.inject_N _ ((m.frob_test hv x).mpr (by rw [he, one_zpow]))
  simpa [← m.classNorm_index, H] using m.pow_order σ

omit [Places K] in
lemma order_dvd (n : ℕ) (h : ∀ σ, m.χ σ ^ n = 1) : m.order ∣ n := by
  have : Finite m.χ.range := Nat.finite_of_card_ne_zero m.pos.ne'
  have : IsCyclic m.χ.range := isCyclic_of_injective_ringHom (QZ.e.comp m.χ.range.subtype)
    (QZ.inj.comp Subtype.val_injective)
  obtain ⟨⟨_, σ, rfl⟩, e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := m.χ.range)
  rw [order, ← e]
  exact orderOf_dvd_of_pow_eq_one (Subtype.ext (h σ))

theorem frob_order_dvd (n : ℕ) (h : ∀ᶠ v : FPlace K in cofinite, m.χ v.arithFrob ^ n = 1) :
    m.order ∣ n := by
  let t : GChar K := ⟨(powMonoidHom n).comp m.χ,
    Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (m.small.mem_nhds m.χ.ker.one_mem)
      fun σ (h : m.χ σ = 1) => show m.χ σ ^ n = 1 by rw [h, one_pow])⟩
  exact m.order_dvd n (t.frob_detect h)

/-- Compatibility at an unramified place. -/
def Match (f : Classes K →* QZ) (v : FPlace K) :=
  m.unr v ∧ ∀ x, f (lip (.finite v) x) = m.χ v.arithFrob ^ DVR.ord v x

lemma norm_le {H : Subgroup (Classes K)} (ho : IsOpen (H : Set (Classes K)))
    (tail : ∀ᶠ v in cofinite, ∀ x ∈ m.N v, lip v x ∈ H) : m.classNorm ≤ H := by
  apply m.with_extension
  intro L _ _ _ _ _ t
  have top : H.comap (normClass K (L := L)) = ⊤ := by
    refine top_of_tail _ (ho.preimage normClass_cont) ?_
    filter_upwards [(Place.tendsto_below K L).eventually tail] with w hw x
    let w' : Fiber L (w.below K) := ⟨w,rfl⟩
    rw [Subgroup.mem_comap, normClass_lip w']
    let := w.completionAlg (K:=K) rfl
    exact hw _ (by rw [t.N_eq (fiberTower w')]; exact ⟨x,rfl⟩)
  rintro _ ⟨y,hy,rfl⟩
  refine q_mem_of_lip ho y (fun v => ?_)
  obtain ⟨w, hw⟩ := Place.below_surjective K L v
  let w' : Fiber L v := ⟨w,hw⟩
  have := hy v
  let alg := w.completionAlg hw
  rw [t.N_eq (fiberTower w')] at this
  obtain ⟨x,hx⟩ := this
  change normTo v.Completion x = y v at hx
  rw [← hx, ← normClass_lip w', ← Subgroup.mem_comap, top]
  exact trivial

theorem reciprocity (f : Classes K →* QZ) (o : IsOpen (f.ker : Set (Classes K)))
    (h : ∀ᶠ v in cofinite, m.Match f v) : m.classNorm = f.ker := by
  have le : m.classNorm ≤ f.ker := by
    refine m.norm_le o (Place.eventually_cofinite_iff.mpr ?_)
    filter_upwards [h] with v hv x hx
    rwa [MonoidHom.mem_ker, hv.2, ← m.frob_test hv.1]
  have dvd : m.order ∣ f.ker.index := by
    apply m.frob_order_dvd
    filter_upwards [h] with v hv
    have e := hv.2 (DVR.π v)
    rw [DVR.ord_pi, zpow_one] at e
    rw [← e, ← map_pow]
    exact f.ker.pow_index_mem _
  have e := Subgroup.relIndex_mul_index le
  rw [m.classNorm_index] at e
  have eq : m.order = f.ker.index := Nat.dvd_antisymm dvd ⟨_, e.symm.trans (mul_comm ..)⟩
  refine le_antisymm le (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right m.pos ?_))
  rw [← eq] at e
  rw [one_mul]
  exact e

lemma mem_classNorm (y : Ide K) :
    q y ∈ m.classNorm ↔ ∃ x : Kˣ, y / principal K x ∈ m.locNorm := by
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨x,hx⟩ := QuotientGroup.eq_iff_div_mem.mp e.symm
    exact ⟨x, by rwa [hx, div_div_cancel]⟩
  · rintro ⟨x,hx⟩
    exact ⟨_, hx, by rw [map_div, q_one, div_one]⟩

lemma auxiliary {S : Finset (FPlace K)} {n : ℕ}
    (f : Classes K →* QZ) (o : IsOpen (f.ker : Set (Classes K)))
    (h : ∀ᶠ v in cofinite, m.Match f v)
    (hs : ∀ v ∈ S, m.Match f v)
    (high : ∀ v ∈ S, n ∣ orderOf (m.χ v.arithFrob))
    (odd : ∀ v : IPlace K, v.localDegree = 1 → f (lip (.infinite v) (-1)) ≠ 1) :
    Nonempty (CyclicAux S n) := by
  have E := m.reciprocity f o h
  refine ⟨⟨m.χ, fun v => f.comp (lip v), m.small, fun v hv => (hs v hv).1, high, ?_, odd, ?_, ?_⟩⟩
  · intro v hv x k hk
    have : DVR.ord v x = k := by
      apply neg_injective
      apply (zpow_right_strictMono₀ (show 1 < (v.q:ℝ) by exact_mod_cast v.one_lt_q)).injective
      exact (DVR.mod v x).symm.trans hk
    exact this ▸ (hs v hv).2 x
  · intro v hv e
    apply odd v hv
    rw [← MonoidHom.mem_ker, ← E]
    exact m.inject_N _ ((m.arch_minus v).mpr (DFunLike.congr_fun e v.localConj))
  · intro y hy
    have fin : ∀ᶠ v in cofinite, y v = 1 := hy
    let z : Ide K := ⟨y, fin.mono (fun v e => e ▸ (U v).one_mem)⟩
    have s : Function.HasFiniteMulSupport (fun v => inject v (z v)) :=
      fin.mono (fun v (e : z v = 1) => by simp only [e, map_one])
    have r := (hasProd_inject z).tprod_eq
    rw [tprod_eq_finprod s] at r
    have : f (q z) = ∏ᶠ v, (f.comp (lip v)) (y v) :=
      (congrArg (f.comp q) r.symm).trans (map_finprod _ s)
    rw [← this, ← MonoidHom.mem_ker, ← E]
    exact (m.mem_classNorm z).symm

end GChar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
