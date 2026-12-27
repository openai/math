module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Pair

/-!
# Two-score events

The (possibly zero-weight) grid of pairs of jumps. A cut represents an
event if it has corner bounds from both sides. This characterization is
elementary and stable under taking lattice operations.
Uniqueness in a modular lattice via associated-graded along one axis.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable (f g : SimpleScore L)

/-- Cut sandwiched by product-grid corners. -/
structure Event (u : L) (P : ℝ × ℝ → Prop) : Prop where
  low : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, P (x,y) → f.level x ⊓ g.level y ≤ u
  high : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, ¬ P (x,y) → u ≤ f.strict x ⊔ g.strict y

namespace Event
variable {f g} {u v : L} {P Q : ℝ × ℝ → Prop}

lemma congr (hu : Event f g u P)
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, P (x,y) ↔ Q (x,y)) :
    Event f g u Q where
  low x hx y hy hQ := hu.low x hx y hy ((h x hx y hy).mpr hQ)
  high x hx y hy hQ := hu.high x hx y hy (fun hp => hQ ((h x hx y hy).mp hp))

lemma swap (hu : Event f g u P) : Event g f u (fun z => P (z.2,z.1)) where
  low x hx y hy h := by rw [inf_comm]; exact hu.low y hy x hx h
  high x hx y hy h := by rw [sup_comm]; exact hu.high y hy x hx h

lemma top : Event f g ⊤ (fun _ => True) :=
  ⟨fun _ _ _ _ _ => le_top, fun _ _ _ _ h => (h trivial).elim⟩

lemma bot : Event f g ⊥ (fun _ => False) :=
  ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ => bot_le⟩

lemma level_left (a) : Event f g (f.level a) (fun z => a ≤ z.1) where
  low _ _ _ _ h := inf_le_left.trans (f.antitone h)
  high _ _ _ _ h := (f.level_le_strict (lt_of_not_ge h)).trans le_sup_left

lemma level_right (a) : Event f g (g.level a) (fun z => a ≤ z.2) :=
  (level_left a).swap

lemma strict_left (a) : Event f g (f.strict a) (fun z => a < z.1) where
  low _ _ _ _ h := inf_le_left.trans (f.level_le_strict h)
  high _ _ _ _ h := (f.antitone_strict (le_of_not_gt h)).trans le_sup_left

lemma strict_right (a) : Event f g (g.strict a) (fun z => a < z.2) :=
  (strict_left a).swap

lemma inf (hu : Event f g u P) (hv : Event f g v Q) :
    Event f g (u ⊓ v) (fun z => P z ∧ Q z) where
  low _ hx _ hy h := le_inf (hu.low _ hx _ hy h.1) (hv.low _ hx _ hy h.2)
  high x hx y hy h := by
    by_cases hp : P (x,y)
    · exact inf_le_right.trans (hv.high _ hx _ hy fun hq => h ⟨hp,hq⟩)
    · exact inf_le_left.trans (hu.high _ hx _ hy hp)

lemma sup (hu : Event f g u P) (hv : Event f g v Q) :
    Event f g (u ⊔ v) (fun z => P z ∨ Q z) where
  low _ hx _ hy h := h.elim (fun hp => (hu.low _ hx _ hy hp).trans le_sup_left)
    (fun hq => (hv.low _ hx _ hy hq).trans le_sup_right)
  high _ hx _ hy h := sup_le (hu.high _ hx _ hy fun hp => h (.inl hp))
    (hv.high _ hx _ hy fun hq => h (.inr hq))

lemma pushL (hu : Event f g u P) (i : BoundedLatticeHom L K) :
    Event (f.pushL i) (g.pushL i) (i u) P where
  low x hx y hy hp := by
    rw [level_pushL,level_pushL,← map_inf]
    exact OrderHomClass.monotone i (hu.low _ (f.jumps_pushL i hx) _ (g.jumps_pushL i hy) hp)
  high x hx y hy hp := by
    rw [strict_pushL,strict_pushL,← map_sup]
    exact OrderHomClass.monotone i (hu.high _ (f.jumps_pushL i hx) _ (g.jumps_pushL i hy) hp)

lemma exists_event (P : ℝ × ℝ → Prop) (hp : Monotone P) :
    ∃ u, Event f g u P := by
  let s := (f.jumps ×ˢ g.jumps).filter P
  let corner (z : ℝ × ℝ) := f.level z.1 ⊓ g.level z.2
  exact ⟨s.sup corner, fun x hx y hy h => Finset.le_sup (f := corner)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, h⟩),
    fun x _ y _ h => Finset.sup_le fun z hz => by
      rcases lt_or_ge x z.1 with hx|hx
      · exact inf_le_left.trans ((f.level_le_strict hx).trans le_sup_left)
      rcases lt_or_ge y z.2 with hy|hy
      · exact inf_le_right.trans ((g.level_le_strict hy).trans le_sup_right)
      · exact (h (hp (show z ≤ (x,y) from ⟨hx,hy⟩) (Finset.mem_filter.mp hz).2)).elim⟩

variable [IsModularLattice L]

private def sect (f : SimpleScore L) (x : ℝ) (z : L) :=
  f.strict x ⊔ (z ⊓ f.level x)

omit [IsModularLattice L] in
private lemma sect_mono (x : ℝ) : Monotone (sect f x) :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf h le_rfl)

/-- Section identity for *any* cut function. The section is at or
above its y-grid neighbors marked P; at or below those not marked. -/
private lemma sect_sum (hu : Event f g u P) (b : L → ℝ) (x : ℝ)
    (hx : x ∈ f.jumps) [DecidablePred P] :
    b (sect f x u) - b (f.strict x) =
      g.law (fun z => b (sect f x z)) (fun y => if P (x,y) then 1 else 0) := by
  let d z := b (sect f x u ⊓ sect f x z)
  have dt : d ⊤ = b (sect f x u) := congrArg b
    (inf_eq_left.mpr (sect_mono _ le_top))
  have db : d ⊥ = b (f.strict x) := by
    dsimp [d]
    rw [inf_eq_right.mpr (sect_mono _ bot_le)]
    simp [sect]
  rw [← dt,← db,← g.sum_jump d g.jumps_grid,g.law_eval _ g.jumps_grid]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h : sect f x (g.strict y) ≤ sect f x (g.level y) :=
    sect_mono _ (g.strict_le_level _)
  by_cases hp : P (x,y)
  · have h₁ : sect f x (g.level y) ≤ sect f x u :=
      sup_le_sup le_rfl (le_inf (by rw [inf_comm]; exact hu.low x hx y hy hp) inf_le_right)
    rw [_root_.ite_eq_left hp,mul_one]
    simp only [jump,d,inf_eq_right.mpr h₁,inf_eq_right.mpr (h.trans h₁)]
  · have h₁ : sect f x u ≤ sect f x (g.strict y) := by
      refine sup_le le_sup_left ?_
      rw [sect,← sup_inf_assoc_of_le _ (f.strict_le_level x)]
      exact inf_le_inf (hu.high x hx y hy hp) le_rfl
    rw [_root_.ite_eq_right hp,mul_zero]
    simp only [jump,d,inf_eq_left.mpr h₁,inf_eq_left.mpr (h₁.trans h),sub_self]

private lemma sect_unique (hu : Event f g u P) (hv : Event f g v P)
    (x) (hx : x ∈ f.jumps) : sect f x u = sect f x v := by
  let b (z : L) := if z = sect f x v then (0 : ℝ) else 1
  have h := sub_left_inj.mp ((hu.sect_sum b x hx).trans (hv.sect_sum b x hx).symm)
  by_contra hn
  simp [b,hn] at h

private lemma comparable_unique (hu : Event f g u P) (hv : Event f g v P)
    (hle : u ≤ v) : u = v := by
  let d (z : L) := if v ⊓ z ≤ u then (1 : ℝ) else 0
  have ht : d ⊤ - d ⊥ = 0 := by
    rw [← f.sum_jump d f.jumps_grid]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [jump,sub_eq_zero]
    dsimp only [d]
    refine if_congr ⟨fun h => (inf_le_inf le_rfl (f.strict_le_level x)).trans h,fun h => ?_⟩ rfl rfl
    let A := v ⊓ f.level x
    calc
      A ≤ sect f x u ⊓ A := by
        rw [hu.sect_unique hv x hx]
        exact le_inf le_sup_right le_rfl
      _ = u ⊓ f.level x ⊔ f.strict x ⊓ A := by
        rw [sect,sup_comm (f.strict x),sup_inf_assoc_of_le _ (inf_le_inf hle le_rfl)]
      _ ≤ u := sup_le inf_le_left
        ((le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans h)
  apply le_antisymm hle
  by_contra hn
  simp [d,hn] at ht

lemma le (hu : Event f g u P) (hv : Event f g v Q)
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, P (x,y) → Q (x,y)) : u ≤ v :=
  inf_eq_left.mp (((hu.inf hv).congr (fun x hx y hy =>
    and_iff_left_iff_imp.mpr (h x hx y hy))).comparable_unique hu inf_le_left)

lemma unique (hu : Event f g u P) (hv : Event f g v P) : u = v :=
  le_antisymm (hu.le hv (fun _ _ _ _ => id)) (hv.le hu (fun _ _ _ _ => id))

lemma mass (hu : Event f g u P) {b : L → ℝ} (hb : IsMod b)
    [DecidablePred P] :
    b u - b ⊥ = f.pair g b (fun z => if P z then 1 else 0) := by
  rw [pair_eval_left _ _ _ f.jumps_grid, ← sum_slab f b f.jumps_grid u]
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : f.slab b x = fun z => b (sect f x z) - b (f.strict x) :=
    funext fun _ => slab_eq _ _ hb _ _
  rw [he,law_sub_fn,law_const_fn,sub_zero]
  exact hu.sect_sum b x hx

lemma localLaw_left (hu : Event f g u P) {b : L → ℝ} (hb : IsMod b)
    [DecidablePred P] (φ : ℝ → ℝ) :
    f.localLaw b u φ = f.pair g b (fun z => if P z then φ z.1 else 0) := by
  rw [localLaw,f.law_eval _ f.jumps_grid,pair_eval_left _ _ _ f.jumps_grid]
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : f.slab b x = fun z => b (sect f x z) - b (f.strict x) :=
    funext fun _ => slab_eq _ _ hb _ _
  have hj : f.jump (fun w => b (w ⊓ u)) x = f.slab b x u := by simp [jump,slab,inf_comm]
  rw [hj,he,law_sub_fn,law_const_fn,sub_zero]
  dsimp only
  rw [hu.sect_sum b x hx,
    ← FiniteLaw.eval_mul_const]
  exact FiniteLaw.eval_congr _ fun y => by by_cases h : P (x,y) <;> simp [h]

lemma localLaw_right (hu : Event f g u P) {b : L → ℝ} (hb : IsMod b)
    [DecidablePred P] (φ : ℝ → ℝ) :
    g.localLaw b u φ = f.pair g b (fun z => if P z then φ z.2 else 0) := by
  rw [pair_swap_eval]
  exact hu.swap.localLaw_left hb φ

end Event

/-- Representation on a grid. -/
structure Reads (u : SimpleScore L) (φ : ℝ × ℝ → ℝ) : Prop where
  low : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, f.level x ⊓ g.level y ≤ u.level (φ (x,y))
  high : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, u.strict (φ (x,y)) ≤ f.strict x ⊔ g.strict y

namespace Reads
variable {f g} {u v : SimpleScore L} {φ ψ : ℝ × ℝ → ℝ}

lemma level (h : Reads f g u φ) (a) :
    Event f g (u.level a) (fun z => a ≤ φ z) where
  low x hx y hy hle := (h.low x hx y hy).trans (u.antitone hle)
  high x hx y hy hlt := (u.level_le_strict (lt_of_not_ge hlt)).trans (h.high x hx y hy)

lemma strict (h : Reads f g u φ) (a) :
    Event f g (u.strict a) (fun z => a < φ z) where
  low x hx y hy hlt := (h.low x hx y hy).trans (u.level_le_strict hlt)
  high x hx y hy hle := (u.antitone_strict (le_of_not_gt hle)).trans (h.high x hx y hy)

lemma of_level (h : ∀ a, Event f g (u.level a) (fun z => a ≤ φ z)) :
    Reads f g u φ where
  low x hx y hy := (h _).low x hx y hy le_rfl
  high x hx y hy := (u.strict_le_iff ..).mpr fun a ha => (h a).high x hx y hy ha.not_ge

lemma congr (h : Reads f g u φ)
    (he : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, φ (x,y) = ψ (x,y)) :
    Reads f g u ψ :=
  of_level fun a => (h.level a).congr fun x hx y hy => by rw [he x hx y hy]

lemma swap (h : Reads f g u φ) : Reads g f u (fun z => φ (z.2,z.1)) :=
  of_level fun a => (h.level a).swap

lemma fst : Reads f g f Prod.fst := of_level Event.level_left
lemma snd : Reads f g g Prod.snd := of_level Event.level_right

lemma const (c) : Reads f g (const c) (fun _ => c) where
  low _ _ _ _ := by simp
  high _ _ _ _ := by simp

lemma zero : Reads f g 0 (fun _ => 0) := const _

lemma inf (h : Reads f g u φ) (k : Reads f g v ψ) :
    Reads f g (u ⊓ v) (fun z => min (φ z) (ψ z)) := by
  apply of_level
  intro a
  rw [level_inf]
  exact ((h.level a).inf (k.level a)).congr fun _ _ _ _ => le_min_iff.symm

lemma sup (h : Reads f g u φ) (k : Reads f g v ψ) :
    Reads f g (u ⊔ v) (fun z => max (φ z) (ψ z)) := by
  apply of_level
  intro a
  rw [level_sup]
  exact ((h.level a).sup (k.level a)).congr fun _ _ _ _ => le_max_iff.symm

lemma add (h : Reads f g u φ) (k : Reads f g v ψ) :
    Reads f g (u + v) (fun z => φ z + ψ z) where
  low x hx y hy :=
    (le_inf (h.low x hx y hy) (k.low x hx y hy)).trans (inf_le_level_add le_rfl)
  high x hx y hy :=
    (strict_add_le_sup le_rfl).trans (sup_le (h.high x hx y hy) (k.high x hx y hy))

lemma shift (h : Reads f g u φ) (c) : Reads f g (u.shift c) (fun z => φ z + c) := by
  rw [← add_const]
  exact h.add (const c)

lemma scale (h : Reads f g u φ) {c} (hc : 0 ≤ c) :
    Reads f g (u.scale c) (fun z => c * φ z) := by
  rcases hc.eq_or_lt with rfl|hc
  · simp only [scale_zero,zero_mul]; exact zero
  apply of_level
  intro a
  rw [level_scale _ hc]
  exact (h.level _).congr fun _ _ _ _ => div_le_iff₀' hc

lemma pushL (h : Reads f g u φ) (i : BoundedLatticeHom L K) :
    Reads (f.pushL i) (g.pushL i) (u.pushL i) φ :=
  of_level fun a => (h.level a).pushL i

variable [IsModularLattice L]

lemma le (h : Reads f g u φ) (k : Reads f g v ψ)
    (he : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, φ (x,y) ≤ ψ (x,y)) : u ≤ v :=
  fun a => (h.level a).le (k.level a) fun x hx y hy ha => ha.trans (he x hx y hy)

lemma eq (h : Reads f g u φ) (k : Reads f g v ψ)
    (he : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, φ (x,y) = ψ (x,y)) : u = v :=
  ext fun a => ((h.congr he).level a).unique (k.level a)

lemma unique (h : Reads f g u φ) (k : Reads f g v φ) : u = v :=
  h.eq k fun _ _ _ _ => rfl

variable {b : L → ℝ}

lemma pair (h : Reads f g u φ) (k : Reads f g v ψ) (hb : IsMod b) :
    u.pair v b = (f.pair g b).map fun z => (φ z, ψ z) := by
  apply FiniteLaw.ext_rect
  intro x y
  rw [pair_rect, FiniteLaw.map_apply]
  exact ((h.level x).inf (k.level y)).mass hb

lemma law (h : Reads f g u φ) (hb : IsMod b) :
    u.law b = (f.pair g b).map φ := by
  apply FiniteLaw.ext_tail
  intro x
  rw [law_tail,FiniteLaw.map_apply]
  exact (h.level x).mass hb

lemma lovasz (h : Reads f g u φ) (hb : IsMod b) :
    u.lovasz b = f.pair g b φ := by rw [← law_id,h.law hb,FiniteLaw.map_apply]

lemma inner (h : Reads f g u φ) (k : Reads f g v ψ) (hb : IsMod b) :
    u.inner v b = f.pair g b (fun z => φ z*ψ z) := by
  rw [SimpleScore.inner,h.pair k hb,FiniteLaw.map_apply]

lemma sq (h : Reads f g u φ) (hb : IsMod b) :
    u.sq b = f.pair g b (fun z => (φ z)^2) := by
  rw [SimpleScore.sq,h.law hb,FiniteLaw.map_apply]

lemma dsq (h : Reads f g u φ) (k : Reads f g v ψ) (hb : IsMod b) :
    u.dsq v b = f.pair g b (fun z => (φ z - ψ z)^2) := by
  rw [SimpleScore.dsq,h.pair k hb,FiniteLaw.map_apply]

end Reads

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
