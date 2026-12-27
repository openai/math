module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.TateMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.UnitExt

/-! # Inflation and edge from a positive cochain system -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function Cord
open scoped TensorProduct

namespace Cord

variable {G : Mesh} (P : Cord G)
variable (μ : ∀ v, P v →ₗ[ℚ] P v →ₗ[ℚ] P v)

/-- All vertices accessible from some vertex. -/
def Hub (G : Mesh) : Prop :=
  ∃ v, ∀ w, Nonempty (G.E v w)

theorem core_mixed (hub : Hub G) :
    (P.quot _ (stable_core P μ)).TateMixed := by
  classical
  obtain ⟨v,h⟩ := hub
  let d (t : P.TateTest μ) := Module.finrank ℚ (t.f v).ker
  have ex : ∃ n, ∃ t : P.TateTest μ, d t = n :=
    ⟨_,⟨_, .unit_mem, _, hom_zero .., fun _ _ _ _ => ⟨rfl,rfl⟩⟩, rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec ex
  have le (w) : P.core μ w ≤ (t.f w).ker :=
    iInf_le (fun t : P.TateTest μ => (t.f w).ker) t
  have eq : P.core μ v = (t.f v).ker := by
    refine le_antisymm (le v) (le_iInf fun s => ?_)
    let u : P.TateTest μ :=
      ⟨_, t.mixed.prod s.mixed, _, t.hom.prod s.hom, fun v a b hb => by
        obtain ⟨l,r⟩ := t.ideal v a b (congrArg Prod.fst hb)
        obtain ⟨k,q⟩ := s.ideal v a b (congrArg Prod.snd hb)
        exact ⟨Prod.ext l k, Prod.ext r q⟩⟩
    have : (u.f v).ker = (t.f v).ker :=
      Submodule.eq_of_le_of_finrank_le (fun _ h => congrArg Prod.fst h)
        (ht.trans_le (Nat.find_min' ex ⟨u,rfl⟩))
    rw [← this]
    exact fun _ h => congrArg Prod.snd h
  refine t.mixed.mono (t.hom.liftQ (stable_core P μ) le) ?_
  intro w
  obtain ⟨g⟩ := h w
  have : P.core μ w = (t.f w).ker := by
    apply BC.bc_injective ℂ
    beta_reduce
    rw [← (stable_core P μ).map_fly g, eq, t.hom.ker.map_fly]
  exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ this.ge)

/-- If a 1-cochain descends in differential, it descends. Key rigidity
step: no additional Tate quotient of the core with ideal kernel. -/
theorem core_rigid (hub : Hub G) {Y : Cord G} (hy : Y.TateMixed)
    (f : ∀ v, P v →ₗ[ℚ] Y v)
    (hf : (P.Core μ).Hom Y (fun v => f v ∘ₗ (P.core μ v).subtype))
    (hm : ∀ v x y, y ∈ P.core μ v → f v y = 0 →
      f v (μ v x y) = 0 ∧ f v (μ v y x) = 0) :
    ∀ v y, y ∈ P.core μ v → f v y = 0 := by
  let t := (stable_core P μ).seq
  obtain ⟨W,i,q,s,hs⟩ := (hf.push t.cls).exists_seq
  obtain ⟨b,hb,l,r⟩ := (t.push_eq_cls_iff s hf).mp hs
  have mix := TateMixed.mid hy (P.core_mixed μ hub) s.left s.right s.ex
  have iff (v y) : b v y = 0 ↔ y ∈ P.core μ v ∧ f v y = 0 := by
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := (t.ex v y).mp (by rw [← r, h, map_zero])
      rw [l] at h
      exact ⟨z.property, s.inj v (h.trans (map_zero _).symm)⟩
    · rintro ⟨hy,hf⟩
      exact (l v ⟨y,hy⟩).trans ((congrArg (i v) hf).trans (map_zero _))
  refine fun v y h => ((iff v y).mp (hb.core_zero mix ?_ v y h)).2
  intro v x y e
  obtain ⟨a,d⟩ := (iff v y).mp e
  obtain ⟨l,r⟩ := P.bi_core μ _ x _ a
  obtain ⟨i,j⟩ := hm v x y a d
  exact ⟨(iff ..).mpr ⟨l,i⟩, (iff ..).mpr ⟨r,j⟩⟩

end Cord

namespace Drum

open BSD.P6.PathMark Rig
open scoped Classical

variable {G : Mesh} {m : ℤ} {b : Beat m} {P : Cord G}

/-- Algebra with a mixed Tate core to test against. -/
structure Loop (P : Cord G) where
  μ : ∀ v, P v →ₗ[ℚ] P v →ₗ[ℚ] P v
  ε : ∀ v, P v →ₗ[ℚ] ℚ
  aug : ∀ v p, p ∈ P.core μ v → ε v p = 0
  hub : Hub G

variable (l : Loop P)

abbrev Loop.diff : Dimple P := fun v p q =>
  l.μ v p q - (l.ε v p : ℚ) • q - (l.ε v q : ℚ) • p

/-- Geometric component descends through core quotient; arithmetic is unchanged. -/
def Inflates (a : Note P) : Prop :=
  ∀ v p, p ∈ P.core l.μ v → a.geo v p = 0

abbrev K := P.Core l.μ

abbrev sub (v) := (P.core l.μ v).subtype

abbrev subC (v) := (sub l v).baseChange ℂ

open ExtQ

lemma aug_fly {v w} (g : G.E v w) (i : ℤ) (x) :
    aug ℂ ((tate G i).fly g x) = χ g i * aug ℂ x := by
  rw [twist_fly, map_smul, χ, Units.val_zpow_eq_zpow_val]
  rfl

variable {l}

lemma Inflates.complex {a : Note P} (ha : Inflates l a) (v p) :
    a.gC v (subC l v p) = 0 := by
  have : a.geo v ∘ₗ sub l v = 0 := LinearMap.ext fun q => ha _ _ q.property
  change aug ℂ ((a.geo v).baseChange ℂ ((sub l v).baseChange ℂ p)) = 0
  simp only [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, this]
  simp

/-- Chain-level 1-isomorphism principle: if a one-cochain's
differential descends, so does the cochain. -/
lemma inflates_of_diff (a : Note P) (i : ℤ)
    (hg : ∀ v p q, p ∈ P.core l.μ v ∨ q ∈ P.core l.μ v →
      a.geo v (l.diff v p q) = 0)
    (ha : ∀ {v w} (g : G.E v w) p, diff11 i a g (subC l v p) = 0) :
    Inflates l a := by
  apply P.core_rigid l.μ l.hub (.line i) a.geo
  · constructor
    intro v w g p
    apply (aug ℂ).injective
    rw [aug_fly, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
      (hom_core ..).comm]
    exact sub_eq_zero.mp (ha g p)
  · intro v p q h hq
    change a.geo v q = (0 : ℚ) at hq
    change a.geo v (l.μ v p q) = (0 : ℚ) ∧ a.geo v (l.μ v q p) = (0 : ℚ)
    constructor
    · simpa [Loop.diff, l.aug _ _ h, hq] using hg _ p q (.inr h)
    · simpa [Loop.diff, l.aug _ _ h, hq] using hg _ q p (.inl h)

variable {s : Hue P} {η : Score b P} (t : ∀ x, Tuned η l.diff s x)
include t

/-- Once the earlier weight evaluations descend, so do the
quadratic combinations forming a differential or top cycle. -/
lemma product_inflates (x : b.X)
    (ih : ∀ y, b.wt y < b.wt x → Inflates l (η y)) :
    (∀ v p q, p ∈ P.core l.μ v ∨ q ∈ P.core l.μ v →
      (η x).geo v (l.diff v p q) = 0) ∧
    (∀ {v w} (g : G.E v w) p, diff11 (b.wt x) (η x) g (subC l v p) +
      (if x = b.star then s g (subC l v p) else 0) = 0) := by
  have both {y z} (h : b.q x y z ≠ 0) :
      Inflates l (η y) ∧ Inflates l (η z) := by
    have := b.weight h
    have := b.pos y
    have := b.pos z
    exact ⟨ih y (by omega), ih z (by omega)⟩
  constructor
  · intro v p q h
    rw [(t _).GG]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases k : b.q x y z = 0
    · rw [k, zero_mul]
    rcases h with hp | hq
    · rw [(both k).1 _ _ hp, mul_zero, mul_zero]
    · rw [(both k).2 _ _ hq, zero_mul, mul_zero]
  · intro v w g p
    rw [(t _).AG]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases k : b.q x y z = 0
    · rw [k, Rat.cast_zero, zero_mul]
    rw [mul11, show P.fly g (subC l v p) = subC l w ((K l).fly g p) from
      ((hom_core ..).comm ..).symm]
    rw [(both k).1.complex, (both k).2.complex]
    ring

/-- Positive-system inflation by successive generators. -/
theorem lower_inflates : ∀ x, b.wt x < m → Inflates l (η x) := by
  intro x
  induction x using (measure fun x => (b.wt x).toNat).wf.induction
  rename_i x ih
  intro hx
  have ne : x ≠ b.star := fun e => hx.ne ((congrArg b.wt e).trans b.top)
  obtain ⟨hg,ha⟩ := product_inflates t x (fun y hy => ih y (by
    have := b.pos y
    change (b.wt y).toNat < (b.wt x).toNat
    omega) (hy.trans hx))
  exact inflates_of_diff (i := b.wt x) _ hg fun g p => by simpa [ne] using ha g p

/-- Restrict to the core. Product inflation gives vanishing,
hence an edge primitive. In particular it kills products
of two core elements. -/
theorem primitive :
    (∀ v p q, p ∈ P.core l.μ v → q ∈ P.core l.μ v →
      (η b.star).geo v (l.μ v p q) = 0) ∧
    (∀ {v w} (g : G.E v w) p,
      χ g m * (η b.star).gC v (subC l v p) -
        (η b.star).gC w (subC l w ((K l).fly g p)) = s g (subC l v p)) := by
  obtain ⟨hg,ha⟩ := product_inflates t b.star (b.top.symm ▸ lower_inflates t)
  constructor
  · intro v p q hp hq
    simpa [Loop.diff, l.aug _ _ hp, l.aug _ _ hq] using hg v p q (.inl hp)
  · intro v w g p
    specialize ha g p
    rw [diff11, show P.fly g (subC l v p) = _ from ((hom_core ..).comm ..).symm, _root_.ite_eq_left rfl, b.top] at ha
    rw [← neg_eq_of_add_eq_zero_right ha, neg_sub]
    rfl

omit t
variable {H U : Cord G} {i π} (e : H.Seq U (unit G) i π)

/-- Use a rational splitting to read the cocycle. -/
def mark : Rig.Split (H := H) (U := U) i π where
  sec v := e.s v (1 : ℚ)
  block g := e.rep g (emb ℂ (1 : ℚ))
  proj v := e.ps v (1 : ℚ)
  left g := (e.rep_fly g (emb ℂ (1 : ℚ))).trans (by
    rw [baseChange_emb]; change _ - (e.s _).baseChange ℂ (emb ℂ _) = _
    rw [baseChange_emb])

/-- Supply a primitive value on that splitting. -/
abbrev reply (l : Loop P) (a : Note P) (k : ℚ) (v) : K l v →ₗ[ℚ] ℚ :=
  k⁻¹ • (a.geo v ∘ₗ sub l v)

lemma reply_bc (l : Loop P) (a : Note P) (k : ℚ) (v p) :
    aug ℂ ((reply l a k v).baseChange ℂ p) = (k : ℂ)⁻¹ * a.gC v (subC l v p) := by
  rw [reply, LinearMap.baseChange_smul, LinearMap.baseChange_comp, LinearMap.smul_apply, map_rat_smul,
    ← Rat.cast_inv, ← smul_eq_mul, Rat.cast_smul_eq_qsmul]
  rfl

variable {test : FForm H P} {k : ℚ}

/-- The primitive gives the equivariant lift, over the test pairing. -/
theorem lift (pair : H.Pair P (tate G m) test) (ne : k ≠ 0)
    (tn : ∀ x, Tuned η l.diff ((mark e).hue test k) x) :
    ∃ c, U.Pair (K l) (tate G m) c ∧
      (∀ v z p, c v (i v z) p = test v z p.val) ∧
      (∀ v, c v ((mark e).sec v) = reply l (η b.star) k v) := by
  let f : ∀ v, ℚ →ₗ[ℚ] ((K l).homObj (tate G m)) v := fun v =>
    LinearMap.toSpanSingleton ℚ _ (reply l (η b.star) k v)
  have f1 (v) : f v (1 : ℚ) = reply l (η b.star) k v := one_smul ℚ _
  have corePair : H.Pair (K l) (tate G m) (fun v => (test v).compl₂ (sub l v)) :=
    pair.compl₂ (hom_core ..)
  have iff := e.extend_iff corePair.curry f
  refine (iff.mpr ?_).imp fun c ⟨hc,i,p⟩ =>
    ⟨hc.uncurry, fun v z => DFunLike.congr_fun (F := K l v →ₗ[ℚ] ℚ) (i v z),
      fun v => (p v _).trans (f1 v)⟩
  apply Edge.note_injective
  funext v w g
  rw [Edge.note_post, Edge.note_delta, f1 v, f1 w]
  apply (arrows ℂ ((K l) w) ((tate G m) w)).injective
  refine LinearMap.ext fun q => ?_
  obtain ⟨p, rfl⟩ := ((K l).fly g).surjective q
  erw [arrows_bc, map_sub, LinearMap.sub_apply, homObj_fly_apply (K l) (tate G m),
    arrows_emb, arrows_emb]
  apply (aug ℂ).injective
  conv_rhs =>
    erw [map_sub, aug_fly g m, reply_bc l (η b.star) k v p,
      reply_bc l (η b.star) k w ((K l).fly g p), mul_left_comm (χ g m),
      ← mul_sub, (primitive tn).2 g p, Split.hue,
      inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr ne)]
  rw [show P.fly g (subC l v p) = _ from ((hom_core ..).comm ..).symm]
  apply congrArg (aug ℂ)
  simpa only [LinearMap.baseChange_id, LinearMap.id_apply] using!
    ext₂_nat ((test w).compl₂ (sub l w)) (test w) LinearMap.id (sub l w) LinearMap.id
      (fun _ _ => rfl) ((mark e).block g) (((K l).fly g) p)

end Drum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
