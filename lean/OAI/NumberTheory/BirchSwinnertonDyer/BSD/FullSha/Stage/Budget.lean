module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Brush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Links
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Depth budgets for contact

For drag duration (at stage `s`, seed K, layer L), group the post
depths: `charge` here, `reserve` sum elsewhere.

For a branch pair and an age step `δ`, set `rate` at level K:
`δ * (4/s.P)` times the brush weight. This gives a depth `ask`;
express too as sum over posts at L. It fits in δ times the drag,
and row sum is still affordable. For pairs leaving an orbit at a
post, it is coprime to the charge there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {K₀ K L : Level}
variable {h : K₀ ≤ K} {h' : K ≤ L}
variable (s : Stage k) (A : Arith) [Shifts A]

namespace Stage

variable (u : posts K L)

/-- The depth budget at one post. -/
abbrev charge := A.shiftAt L u.val (s.drag K u.val)

/-- All the other budgets. -/
def reserve : Depth A := ∑ v ∈ Finset.univ.erase u, s.charge A v

lemma postDepth_sum :
    s.postDepth A K L = ∑ v : posts K L, s.charge A v :=
  (Finset.sum_attach (posts K L) (fun v => A.shiftAt L v (s.drag K v))).symm

lemma charge_coprime {u v : posts K L} (hne : u ≠ v) :
    (s.charge A u).Coprm (s.charge A v) :=
  A.shiftAt_coprm L (fun he => hne (Subtype.ext he)) _ _

lemma charge_reserve :
    s.reserve A u + s.charge A u = s.postDepth A K L := by
  rw [postDepth_sum, reserve, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

lemma reserve_coprime : (s.charge A u).Coprm (s.reserve A u) :=
  Depth.coprm_sum_right fun _ hv => s.charge_coprime A (Finset.mem_erase.mp hv).1.symm

lemma charge_le_reserve (v : posts K L) (hne : u ≠ v) :
    s.charge A v ≤ s.reserve A u :=
  Finset.single_le_sum (f := s.charge A) (fun _ _ => Depth.nonneg _)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)

variable (σ τ : Branch h) (δ : unitInterval)

def rate (v : Place K) : ℝ :=
  δ.val * (4/s.P) * brush v (σ.1 * τ.1⁻¹)

lemma rate_nonneg (v) : 0 ≤ s.rate σ τ δ v :=
  mul_nonneg (mul_nonneg δ.property.1 (by positivity)) (brush_nonneg ..)

lemma rate_row (b : Finset (Branch h)) (v) :
    ∑ τ ∈ b, s.rate σ τ δ v ≤ δ.val * s.drag K v := by
  rw [drag, ← mul_assoc]
  simp only [rate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg δ.property.1 (by positivity))
  have he : ∑ g : K.G, brush v g = resource K v := by
    cases v
    · exact sum_brush_finite _
    · exact sum_brush_infinite _
  rw [← he]
  let g (τ : Branch h) := σ.1 * τ.1⁻¹
  have hi : Function.Injective g :=
    fun _ _ he => Subtype.ext (inv_injective (mul_left_cancel he))
  have le := Finset.sum_le_univ_sum_of_nonneg (s := b.image g) (brush_nonneg v)
  rwa [Finset.sum_image hi.injOn] at le

lemma rate_le (v) :
    s.rate σ τ δ v ≤ δ.val * s.drag K v := by simpa using s.rate_row σ δ {τ} v

lemma rate_off (v) (hv : ¬ 0 < resource K v) : s.rate σ τ δ v = 0 := by
  apply le_antisymm _ (s.rate_nonneg σ τ δ v)
  simpa [drag, le_antisymm (not_lt.mp hv) (resource_nonneg ..)] using s.rate_le σ τ δ v

lemma rate_unlinked (v : Place L) (hne : ¬ Linked h' v σ τ) :
    s.rate σ τ δ (Level.below h' v) = 0 := by
  rw [rate]
  suffices h : brush (Level.below h' v) (σ.1 * τ.1⁻¹) = 0 by rw [h, mul_zero]
  by_contra hn
  apply hne
  unfold Linked
  revert hn
  cases Level.below h' v
  · exact mem_inertia_of_brush_ne
  · exact fun _ => Subgroup.mem_top _

def toll : Pole := ∑ v ∈ posts K K, s.rate σ τ δ v • (Cell.place K v).pole

lemma toll_nonneg : 0 ≤ s.toll σ τ δ :=
  Finset.sum_nonneg fun _ _ => smul_nonneg (s.rate_nonneg ..) (Cell.pole_nonneg _)

lemma toll_pin : (s.toll σ τ δ).IsPin :=
  Pole.IsPin.sum fun _ _ => (Cell.isPin_place _ _).smul _

lemma toll_level : (s.toll σ τ δ).AtLevel K :=
  Pole.AtLevel.sum fun _ _ => (Cell.atLevel _).smul _

lemma toll_down (v) : (s.toll σ τ δ).down K v = s.rate σ τ δ v := by
  simp [toll,Pole.down_place, mem_posts]
  exact fun h => (s.rate_off σ τ δ v (not_lt.mpr h)).symm

lemma toll_below (h' : K ≤ L) (v) :
    (s.toll σ τ δ).down L v = s.rate σ τ δ (Level.below h' v) := by
  rw [(s.toll_level σ τ δ).down_of_le h', toll_down]

def ask : Depth A := A.depth (s.toll σ τ δ)

lemma ask_sum (h' : K ≤ L) :
    s.ask A σ τ δ = ∑ v : posts K L,
      A.shiftAt L v.val (s.rate σ τ δ (Level.below h' v.val)) := by
  rw [ask, A.depth_eq_sum (s.toll_nonneg σ τ δ) (s.toll_pin σ τ δ)
    ((s.toll_level σ τ δ).mono h') (posts K L), ← Finset.sum_attach]
  · simp only [s.toll_below σ τ δ h']; rfl
  intro v hv
  rw [s.toll_below σ τ δ h']
  apply rate_off
  rwa [resource_below, ← mem_posts]

lemma ask_coprime (hne : ¬ Linked h' u.val σ τ) :
    (s.charge A u).Coprm (s.ask A σ τ δ) := by
  apply A.shiftAt_coprm_depth (s.toll_nonneg σ τ δ) (s.toll_pin σ τ δ) ((s.toll_level σ τ δ).mono h')
  rw [s.toll_below σ τ δ h', s.rate_unlinked σ τ δ _ hne]

lemma drag_below (h' : K ≤ L) (v) :
    s.drag K (Level.below h' v) = s.drag K v := by
  simp [drag, resource_below]

lemma ask_le (h' : K ≤ L) :
    s.ask A σ τ δ ≤ s.reserve A u + A.shiftAt L u.val (δ.val * s.drag K u.val) := by
  have hv (v : posts K L) := s.rate_le σ τ δ (Level.below h' v.val)
  simp only [drag_below] at hv
  rw [s.ask_sum A σ τ δ h', ← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  refine add_le_add (Finset.sum_le_sum fun v _ => ?_) (Shift.monotone _ (hv u))
  apply Shift.monotone
  exact (hv v).trans (mul_le_of_le_one_left (s.drag_nonneg ..) δ.property.2)

lemma ask_row (h' : K ≤ L) (b : Finset (Branch h)) :
    ∑ τ ∈ b, s.ask A σ τ 1 ≤ s.postDepth A K L := by
  simp_rw [fun τ => s.ask_sum A σ τ 1 h']
  rw [Finset.sum_comm, postDepth_sum]
  apply Finset.sum_le_sum
  intro v _
  let f τ := s.rate σ τ 1 (Level.below h' v.val)
  have e : A.shiftAt L v.val (∑ τ ∈ b, f τ) = ∑ τ ∈ b, A.shiftAt L v.val (f τ) := by
    induction b using Finset.induction_on with
    | empty => simp
    | insert _ _ hb he => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← he, Shift.map_add _
        (s.rate_nonneg ..) (Finset.sum_nonneg fun _ _ => s.rate_nonneg ..)]
  rw [← e]
  apply Shift.monotone
  simpa [drag_below] using s.rate_row σ 1 b (Level.below h' v.val)

/-- Cost for two disjoint sets of branches. -/
def bill (a b : Finset (Branch h)) : Depth A :=
  ∑ σ ∈ a, ∑ τ ∈ b, s.ask A σ τ 1

lemma bill_singleton (b) : s.bill A {σ} b = ∑ τ ∈ b, s.ask A σ τ 1 := Finset.sum_singleton ..

lemma bill_le (h' : K ≤ L) (b) : s.bill A {σ} b ≤ s.postDepth A K L := by
  rw [bill_singleton]
  exact s.ask_row A σ h' b

lemma bill_coprime (o : LinkSet h h' u.val) :
    (s.charge A u).Coprm (s.bill A o.val o.valᶜ) := by
  refine Depth.coprm_sum_right fun σ hs => Depth.coprm_sum_right fun τ ht => ?_
  exact s.ask_coprime A u σ τ _ (fun he => Finset.mem_compl.mp ht (o.mem_of_linked hs he))

/-! ### CRT for the post depths -/

variable (X : A.C) (kill : (s.postDepth A K L).Kills X)

/-- Part at one post. -/
abbrev tray := (s.charge A u).red X

abbrev read : X ⟶ s.tray A u X := (s.charge A u).π X

def accept : ((s.reserve A u).down X : A.C) ⟶ s.tray A u X :=
  ((s.reserve A u).down X).arrow ≫ s.read A u X

include kill

open Subobject

lemma accept_iso : IsIso (s.accept A u X) := by
  unfold accept read
  refine @isIso_of_mono_of_epi _ _ _ _ _ _ ?_ ?_
  · rw [← kernel_eq_bot_iff, kernel_comp, Depth.kernel_π]
    apply push_injective ((s.reserve A u).down X).arrow
    rw [push_pull, push_bot, imageSubobject_mono, mk_arrow,
      ← (s.reserve_coprime A u).symm.down_inf, charge_reserve]
    exact (Depth.kills_iff_down _).mp kill
  · rw [← image_eq_top_iff, image_comp, imageSubobject_mono, mk_arrow]
    apply pull_injective ((s.charge A u).π X)
    rw [pull_push, pull_top, Depth.kernel_π, (s.reserve_coprime A u).down_sup]

lemma read_ext (f g : X ⟶ X)
    (he : ∀ v : posts K L, f ≫ s.read A v X = g ≫ s.read A v X) : f = g := by
  rw [← sub_eq_zero, ← image_eq_bot_iff, ← le_bot_iff,
    ← (Depth.kills_iff_down _).mp kill, postDepth_sum,
    Depth.down_finset_sum (fun _ _ _ _ hn => s.charge_coprime A hn)]
  apply Finset.le_inf
  intro v _
  rw [← Depth.kernel_π, image_le_kernel_iff, Preadditive.sub_comp]
  exact sub_eq_zero.mpr (he v)

/-- CRT decomposition along the post depths. -/
def file : Parts (fun v : posts K L => s.tray A v X) X := by
  letI hi (v : posts K L) := s.accept_iso A v X kill
  refine Parts.ofMono (fun v => inv (s.accept A v X) ≫ ((s.reserve A v).down X).arrow)
    (fun v => s.read A v X) ?_ ?_ .finite (s.read_ext A X kill)
  · intro v
    rw [Category.assoc, ← accept, IsIso.inv_hom_id]
  intro v w hn
  have hz : ((s.reserve A v).down X).arrow ≫ s.read A w X = 0 := by
    rw [← le_kernel_iff, read, Depth.kernel_π]
    exact Depth.down_mono (s.charge_le_reserve A v w hn) _
  rw [Category.assoc, hz, comp_zero]

lemma file_π : (s.file A X kill).π u = s.read A u X := rfl

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
