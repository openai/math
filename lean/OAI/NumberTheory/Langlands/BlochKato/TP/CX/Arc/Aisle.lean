module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Encore

/-!
# Separation by auxiliary edges

Produces supply just from low cost after restriction of the leaf
reading to thin seams. We only need seams with root mass
small (but leaf mass supercritical for restriction).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}
open Gazette

variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {b : Band s S} {v : s.g.Medium I} {t : s.g.Medium MonoT}
  {J : Finset ℕ}

/-- We will have two distinct vertices available in J. The leaf
is standardized in width. -/
structure Aisle (s : Theater K p) (J : Finset ℕ) (x y z : ℕ) : Prop where
  root : x ∈ J
  leaf : y ∈ J
  ne : x ≠ y
  spare : z ∉ J
  width : s.A.b y = 1

structure Concert (b : Band s S) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (v : s.g.Medium I) (t : s.g.Medium MonoT) : Prop extends b.Encore ρ t where
  tarnish : s.g.Tarnish ρ v

namespace Concert
variable (h : Concert b ρ v t)
include h

theorem move {a ax cx ay cy l k r fee}
    (pr : b.coat.Price s.D x y a ax cx ay cy l k r fee)
    (ha : Postcard a) {d d'} (pay : d + fee ≤ d') :
    ∀ᶠ n in uf.f,
      Trail (b.hall y ay cy) (b.hall x ax cx)
        (((b.staff.move x y a ax cx ay cy fee).op (height p n)).map pay)
        (s.g.voice v x y a n) :=
  (h.tarnish x y pr.ne a ha).mono fun n hn =>
    (h.toPlays.move_view pr (toll_nonneg s.D x n) rfl hn).trail pay

open Real _root_.MeasureTheory in
omit h in
private lemma low {a : Seam K} {l c C} (h : Air a l c C) (hC : 1024 ≤ C) :
    a.mass ≤ c := by
  have step : a.mass ≤ exp (-l) * a.flip.mass := by
    conv_lhs => rw [← a.flip_flip, Seam.flip_mass]
    rw [Seam.mass_def, ← integral_const_mul]
    have nn := Seam.flip_nonneg.mpr h.nn
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun z => mul_nonneg (exp_pos _).le (nn z))
      (a.flip.integrable.const_mul _) (Eventually.of_forall fun z => ?_)
    by_cases hz : a.flip z = 0
    · simp [hz]
    rw [Seam.flip_apply, ← Ne.eq_def,mul_ne_zero_iff] at hz
    have m := (h.ray _ hz.2).1
    simp at m
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (nn z)
  rw [h.mass] at step
  exact step.trans (by linarith [exp_pos (-l),h.near,mul_le_mul_of_nonneg_left hC (exp_pos (-l)).le])

theorem supply [ForestTheorem] (j : Aisle s J x y z)
    {C} (hC : 1024 ≤ C) {test : NNReal → Type}
    [∀ D, AddCommGroup (test D)] [∀ D, Module s.T.target.R (test D)]
    {charge : ∀ D, s.g.Issue s.T I →ₗ[s.T.target.R] test D}
    (rd : ∀ u : ℝ, 0 < u → ∃ m : ℝ, 0 < m ∧
      ∀ a : Seam K, Postcard a → a.mass ≤ m →
      ∀ᶠ (D : NNReal) in atTop, Offers s.T.target (s.g.Valid s.T J z v t)
        (s.g.postDesk s.T (b.hall y C C) (s.g.line y D 0) {seam x y a})
        (charge D) (ENNReal.ofReal u)) :
    s.g.Supplies s.T J x z v t charge := by
  apply Gazette.supply h.pin h.arch (h.loaf.pow I) (h.climate I _)
  intro δ hδ u u_pos
  obtain ⟨m,m_pos,win⟩ := rd u u_pos
  have hu := h.crew.pos
  have hl : 0 < Real.log p := timer_pos
  let k := 1 + b.coat.c/4 + b.coat.c*2*Real.log p
  have hk : 0 < k := by unfold k; positivity
  let c := min m (δ/k)
  have hc : 0 < c := lt_min m_pos (div_pos hδ hk)
  have hc2 : 0 ≤ 2*c := by positivity
  let e := -(b.coat.c*(c/4))
  have he : e ≤ c := le_trans (neg_nonpos.mpr (by positivity)) hc.le
  let B := b.hall x (2*c) 0
  refine ⟨B,c,e,h.toPlays.lit ..,⟨_,h.toPlays.rise_view x
    ⟨fun _ => hc2,fun _ => le_rfl⟩⟩,hc,he,?_,?_⟩
  · calc
      _ ≤ c - e + b.coat.c * (2*c) * Real.log p :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.toPlays.rent x hc2 le_rfl hc2) hl.le)
      _ = c * k := by unfold e k; ring
      _ ≤ δ := (le_div_iff₀ hk).mp (min_le_right ..)
  obtain ⟨a,l,edge⟩ := exists_air K hc hC
  obtain ⟨r,rep⟩ := h.repair x (2*c) 0
  filter_upwards [edge.injects (B := B) j.ne h.pin h.pos j.width rep e,
    eventually_ge_atTop 0] with d inj hd
  have moves := edge.price b.coat s.D j.ne hc (by linarith) rep.loom
    (h.chord _ _ _) hu.le hd
  have ha := edge.postcard hc
  have small : a.mass ≤ m := (low edge hC).trans (min_le_left ..)
  filter_upwards [win a ha small,(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually moves]
    with D read pr
  have xz : x ≠ z := ne_of_mem_of_not_mem j.root j.spare
  have yz : y ≠ z := ne_of_mem_of_not_mem j.leaf j.spare
  intro _ _ _ s0
  refine Gazette.cross (bill := charge D) h.pin j.root j.leaf j.ne ha
    (h.seat (balcony j.ne xz yz ha) _ _) (h.toEncore.seat_right j.ne xz yz ha _ _)
    ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ inj ?_ read s0
  exact (h.move pr ha (add_sub_cancel ..).le).mono fun _ m => ⟨_,m⟩

end Concert

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
