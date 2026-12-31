module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Chord

/-!
# Spokes of a cutting target

Indexing the sectors on which the transition TT response needs control in
the burner (ADS `dann`, F.D10). With knots active, in a pure secular mode,
a single cutting target supplies the G charge with a scalar knot, scalar
tick and scalar mask harmonic. Conversely any such spoke with nonzero
knot is pure secular (subject to a separate budget check).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Target

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc G.Head

variable [Request] [Design] [Forecast] [Zoom]
variable {m : Menu} (t : Target m)

open Classical in
/-- Knot, tick and mask in a single cutting target. -/
def spoke (k T j : K) : Score m K :=
  Pi.single t.hue ((t.embed k, t.embed T), j)

open Classical
section
variable (k T j : K)

theorem spoke_apply (h : G.Hue m) :
    t.spoke k T j h = if h = t.hue then ((t.embed k, t.embed T), j) else 0 :=
  Pi.single_apply ..

theorem spoke_hue :
    t.spoke k T j t.hue = ((t.embed k, t.embed T), j) :=
  (spoke_apply ..).trans (ite_eq_left rfl)

theorem spoke_other {h} (ne : h ≠ t.hue) :
    t.spoke k T j h = 0 :=
  (spoke_apply ..).trans (ite_eq_right ne)

theorem embed_apply (p) :
    t.embed k p = if p = t.pool then Label.single t.vertex k else 0 :=
  Pi.single_apply t.pool (Label.single t.vertex k) p

theorem embed_pool :
    t.embed k t.pool = Label.single t.vertex k :=
  (embed_apply ..).trans (ite_eq_left rfl)

theorem embed_injective : Function.Injective t.embed := by
  intro x y e
  have h := congrFun e t.pool
  rw [embed_pool, embed_pool] at h
  have hx := Label.fill_single x t.vertex t.vertex
  rw [h, Label.fill_single, ite_eq_left rfl, ite_eq_left rfl] at hx
  exact hx.symm

theorem spoke_copy (x : Chit m K) :
    t.spoke (x (0,.knot)) (x (0,.tick)) (∑ γ, x (0,.foil γ)) =
      Pi.single t.hue (t.copy x) :=
  rfl

theorem spoke_zero : t.spoke 0 0 0 = 0 := by
  unfold spoke
  rw [map_zero]
  exact Pi.single_zero ..

theorem spoke_add (k' T' j' : K) :
    t.spoke (k+k') (T+T') (j+j') = t.spoke k T j + t.spoke k' T' j' := by
  unfold spoke
  rw [map_add, map_add, ← Pi.single_add]
  rfl

theorem spoke_neg :
    t.spoke (-k) (-T) (-j) = -t.spoke k T j :=
  eq_neg_of_add_eq_zero_left (by rw [← spoke_add]; simp [spoke_zero])

theorem spoke_sub (k' T' j' : K) :
    t.spoke (k-k') (T-T') (j-j') = t.spoke k T j - t.spoke k' T' j' := by
  simp only [sub_eq_add_neg, spoke_add, spoke_neg]

theorem spoke_mul (n : K) :
    t.spoke (n*k) (n*T) (n*j) = n • t.spoke k T j := by
  funext h
  simp only [spoke_apply, Pi.smul_apply]
  split
  · rw [← smul_eq_mul n k, ← smul_eq_mul n T, map_smul, map_smul]
    rfl
  · rw [smul_zero]

def radial : K × K × K →ₗ[K] Score m K where
  toFun z := t.spoke z.1 z.2.1 z.2.2
  map_add' _ _ := t.spoke_add ..
  map_smul' _ _ := t.spoke_mul ..

theorem lifts_spoke : Lifts (fun z : K × K × K => t.spoke z.1 z.2.1 z.2.2) :=
  LiftsOn.id.linear t.radial

end

/-! ## Lattice -/

section

variable {k T j : K}

omit [Request] [Design] [Forecast] in
private theorem int_single_iff (i : Fin 24) :
    CartInt (Label.single i k) ↔ IntK k := by
  cases i using Fin.lastCases with
  | last =>
    change CartInt (Label.single 23 k) ↔ _
    constructor
    · intro h
      have : IntK (Label.single 23 k 0) := h ⟨0,()⟩
      rw [Label.single_last] at this
      exact neg_neg k ▸ this.neg
    · rintro h ⟨i,_⟩
      change IntK (Label.single 23 k i)
      rw [Label.single_last]
      exact h.neg
  | cast i =>
    constructor
    · intro h
      have : IntK (Label.single i.castSucc k i) := h ⟨i,()⟩
      rwa [Label.single_castSucc, ite_eq_left rfl] at this
    · rintro h ⟨j,_⟩
      change IntK (Label.single i.castSucc k j)
      rw [Label.single_castSucc]
      split
      · exact h
      · exact IntK.zero

theorem cartInt_embed :
    CartInt (t.embed k) ↔ IntK k := by
  rw [← int_single_iff t.vertex]
  constructor
  · intro h
    rw [← t.embed_pool]
    exact fun i => h ⟨_,i⟩
  · rintro h ⟨p,i⟩
    suffices hz : CartInt (t.embed k p) from hz i
    rw [embed_apply]
    split
    · exact h
    · exact .zero

theorem cartInt_spoke :
    CartInt (t.spoke k T j) ↔ IntK k ∧ IntK T ∧ IntK j := by
  rw [← t.cartInt_embed, ← t.cartInt_embed (k := T)]
  constructor
  · intro h
    have h' : CartInt (t.spoke k T j t.hue) := fun i => h ⟨_,i⟩
    rw [spoke_hue] at h'
    exact ⟨fun i => h' (.inl (.inl i)), fun i => h' (.inl (.inr i)), h' (.inr ())⟩
  · rintro ⟨hk, ht, hj⟩ ⟨h,i⟩
    suffices hz : CartInt (t.spoke k T j h) from hz i
    rw [spoke_apply]
    split
    · rintro ((i'|i')|_)
      · exact hk i'
      · exact ht i'
      · exact hj
    · exact .zero

end

/-! ## Spokes and strums -/

section
variable (k σ : K)

theorem strum_eq :
    Hard.strum t.pool t.vertex k σ = (t.embed k, t.embed (σ*k)) := by
  rw [Hard.strum]
  have knot : (Hard.strike t.pool (Label.single t.vertex k) σ).knot = t.embed k := by
    funext p
    rw [embed_apply]
    split
    · subst p; rw [Hard.knot_strike]
    · rw [Hard.knot_strike' _ _ _ ‹_›]
  refine Prod.ext knot ?_
  change σ • (Hard.strike _ _ σ).knot = t.embed (σ • k)
  rw [knot, map_smul]

end

section
variable {k : K} (hne : k ≠ 0) (T j : K)
include hne

theorem hard_eq_strum :
    (t.spoke k T j).hard t.hue =
      Hard.strum t.pool t.vertex k (T/k) := by
  rw [strum_eq, div_mul_cancel₀ _ hne, Score.hard, spoke_hue]

private theorem hard_spec :
    let d := (t.spoke k T j).hard t.hue
    d.pool = t.pool ∧ d.slot = T/k ∧ d.sec ∧ d.vertex = t.vertex ∧ d.count = k := by
  rw [t.hard_eq_strum hne]
  exact Hard.strum_spec _ _ hne _

theorem hard_sec_spoke :
    ((t.spoke k T j).hard t.hue).sec :=
  (t.hard_spec hne T j).2.2.1

theorem pool_spoke :
    ((t.spoke k T j).hard t.hue).pool = t.pool :=
  (t.hard_spec hne T j).1

theorem vertex_spoke :
    ((t.spoke k T j).hard t.hue).vertex = t.vertex :=
  (t.hard_spec hne T j).2.2.2.1

theorem count_spoke :
    ((t.spoke k T j).hard t.hue).count = k :=
  (t.hard_spec hne T j).2.2.2.2

theorem slot_spoke :
    ((t.spoke k T j).hard t.hue).slot = T/k :=
  (t.hard_spec hne T j).2.1

theorem pegs_spoke :
    (t.spoke k T j).pegs = {t.hue} := by
  ext h
  rw [Score.mem_pegs, Finset.mem_singleton]
  constructor
  · intro play
    by_contra ne
    rw [Score.hard, spoke_other _ _ _ _ ne] at play
    exact Hard.play_iff.mp play rfl
  · rintro rfl
    exact Hard.play_of_sec (t.hard_sec_spoke hne T j)

theorem anchor_spoke :
    (t.spoke k T j).anchor = t.hue :=
  Score.anchor_of_singleton (t.pegs_spoke hne T j)

theorem sec_spoke :
    (t.spoke k T j).sec := by
  rw [Score.sec_iff, Score.single_iff, t.anchor_spoke hne]
  exact ⟨t.pegs_spoke hne T j, t.hard_sec_spoke hne T j⟩

theorem driver_spoke :
    (t.spoke k T j).driver = none := by
  rw [Score.driver_none_iff, t.anchor_spoke hne]
  intro h mem
  by_contra ne
  apply Score.mem_masks.mp mem
  rw [Score.mask, spoke_other _ _ _ _ ne]
  rfl

theorem unison_spoke (h) :
    ((t.spoke k T j).hard h).Unison := by
  by_cases e : h = t.hue
  · rw [e, t.hard_eq_strum hne]
    exact Hard.unison_strum t.2.2.property ..
  · rw [Score.hard, spoke_other _ _ _ _ e]
    exact Hard.unison_zero

end

/-! ## Classification and uniqueness -/

theorem spoke_inj {k T j k' T' j' : K}
    (eq : t.spoke k T j = t.spoke k' T' j') :
    k = k' ∧ T = T' ∧ j = j' := by
  have h := congrFun eq t.hue
  rw [spoke_hue, spoke_hue, Prod.mk.injEq, Prod.mk.injEq] at h
  exact ⟨t.embed_injective h.1.1, t.embed_injective h.1.2, h.2⟩

omit [Zoom] in
private theorem target_eq {t t' : Target m}
    (hh : t.hue = t'.hue) (hp : t.pool = t'.pool)
    (hv : t.vertex = t'.vertex) : t = t' := by
  obtain ⟨_, _, _, _⟩ := t
  obtain ⟨_, _, _, _⟩ := t'
  cases hh; cases hp; cases hv; rfl

theorem unique_spoke {t' : Target m} {k T j k' T' j' : K}
    (ne : k ≠ 0) (ne' : k' ≠ 0)
    (eq : t.spoke k T j = t'.spoke k' T' j') :
    t = t' ∧ k = k' ∧ T = T' ∧ j = j' := by
  have hh : t.hue = t'.hue := by
    rw [← t.anchor_spoke ne T j, eq, t'.anchor_spoke ne']
  have : t = t' := by
    apply target_eq hh
    · rw [← t.pool_spoke ne T j, eq, hh, t'.pool_spoke ne']
    · rw [← t.vertex_spoke ne T j, eq, hh, t'.vertex_spoke ne']
  subst t'
  exact ⟨rfl, t.spoke_inj eq⟩

/-- Every pure secular G label, unison per hue, occupies a spoke.
In particular this applies at played modes (`Roll.Range`). -/
theorem exists_spoke {g : Score m K} (u : ∀ h, (g.hard h).Unison)
    (sec : g.sec) (driver : g.driver = none) :
    ∃ (t : Target m) (k T j : K), k ≠ 0 ∧ g = t.spoke k T j := by
  let d := g.hard g.anchor
  have hs : d.sec := (Score.sec_iff.mp sec).2
  let t : Target m := (g.anchor, ⟨d.pool, d.vertex,
    Hard.vertex_mem (u _).teeth (Hard.play_of_sec hs)⟩)
  refine ⟨t, d.count, d.slot * d.count, g.mask g.anchor, Hard.count_ne hs, ?_⟩
  funext h
  by_cases e : h = t.hue
  · rw [e, spoke_hue, ← strum_eq]
    exact Prod.ext ((u _).eq_strum hs) rfl
  · rw [spoke_other _ _ _ _ e]
    have hp : g.pegs = {g.anchor} :=
      Score.single_iff.mp (Score.sec_iff.mp sec).1
    have mute : (g.hard h).play = false := by
      rw [Bool.eq_false_iff, Ne, ← Score.mem_pegs, hp, Finset.mem_singleton]
      exact e
    have mask : g.mask h = 0 := by
      by_contra H
      exact e (Score.driver_none_iff.mp driver h (Score.mem_masks.mpr H))
    exact Prod.ext ((u h).mute mute) mask

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Target
