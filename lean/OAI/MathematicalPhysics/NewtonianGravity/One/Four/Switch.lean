module

public import OAI.MathematicalPhysics.NewtonianGravity.SiteDynamics
public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Sampling
public import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Switches

Paper I X.2. On a fast four-body segment, two additional boosts in radial speed
force a switch (`Trail.Boosts.find`): a spell of three-site motion with differing
short edges at its two ends. Moreover we can ensure a coherent partition into two
groups prior to departure (as soon as the radius far exceeds the starting radius).

## Three sites

We call the sites A, B, C, adopting the convention of `Sites` (cf. `Bounds.Sites`).
One of them represents the binary (a closest pair when in use). Y points from A to B;
X from their center to C. This swaps A and B compared to Paper I X, so that in a switch
B is the traveler: AB short at departure, BC short at arrival.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

open Ul Site
open scoped Gauge Superscripts

@[expose] public section

abbrev C : Site Unit := out ()

@[elab_as_elim]
lemma cases3 {motive : Site Unit → Prop} (i : Site Unit)
    (a : motive A) (b : motive B) (c : motive C) : motive i :=
  i.cases a b (fun _ => c)

abbrev Layout (m : Mass (Fin 4)) := Sites m Unit

namespace Layout

variable {m : Mass (Fin 4)} {d : ℕ} (s : Layout m)

lemma disjC : Disjoint s.sib (s.part C) := by
  rw [s.sib_eq, Finset.disjoint_union_left]
  exact ⟨s.disj A_ne_out, s.disj B_ne_out⟩

lemma unionC : s.sib ∪ s.part C = Finset.univ := by
  refine Finset.eq_univ_of_forall fun p => ?_
  rw [Finset.mem_union, s.mem_sib]
  obtain ⟨i, hp⟩ := s.cover p
  cases i using cases3
  · exact .inl (.inl hp)
  · exact .inl (.inr hp)
  · exact .inr hp

lemma complC : s.sibᶜ = s.part C :=
  (IsCompl.of_eq s.disjC.eq_bot s.unionC).compl_eq

/-- Reduced masses. -/
private def μX := m.weight s.sib * s.wt C / (m.weight s.sib + s.wt C)
private def μY := s.reduced A B
private def μQ := m s.fst * m s.snd / (m s.fst + m s.snd)

private lemma μX_pos : 0 < s.μX :=
  have h := s.hm.weight_pos s.sib_nonempty
  div_pos (mul_pos h (s.wt_pos C)) (add_pos h (s.wt_pos C))

open scoped FastNormed in
open Finset in
private lemma jacobi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V d →L[ℝ] V d →L[ℝ] F) (x y : Config (Fin 4) d)
    (h : m.center univ x = 0) :
    m.form L x y =
      s.μQ • L (s.x x) (s.x y) +
      s.μY • L (s.Y x) (s.Y y) +
      s.μX • L (s.X x ()) (s.X y ()) := by
  let g S := (m.inMass S).form L (m.rel S x) (m.rel S y)
  have one i : g {i} = 0 := by
    unfold g
    rw [Mass.inMass_form, sum_singleton, m.rel_apply, s.hm.center_singleton, sub_self,
      L.map_zero, zero_apply, smul_zero]
  have two : ∑ i, g (s.part i) = s.μQ • L (s.x x) (s.x y) := by
    rw [sum_eq_single_of_mem _ (mem_univ s.bin), s.part_bin]
    · unfold g at *
      rw [← Finset.singleton_union,
        s.hm.form_rel_union L (Finset.disjoint_singleton.mpr s.ne),
        one, one, zero_add, zero_add]
      simp only [s.hm.center_singleton, m.weight_singleton]
      rfl
    · intro i _ ne
      obtain ⟨p, hp⟩ := s.exists_singleton ne
      rw [hp, one]
  rw [Site.sum, Fintype.sum_unique] at two
  have sib : g s.sib = g (s.part A) + g (s.part B) + s.μY • L (s.Y x) (s.Y y) := by
    rw [s.sib_eq]
    exact s.hm.form_rel_union L (s.disj A_ne_B) x y
  have all : g univ = g s.sib + g (s.part C) + s.μX • L (s.X x ()) (s.X y ()) := by
    rw [← s.unionC]
    exact s.hm.form_rel_union L s.disjC x y
  have root : g univ = m.form L x y := by
    have e : m.rel univ x = x := funext fun _ => by rw [m.rel_apply, h, sub_zero]
    unfold g
    rw [s.hm.form_rel_right, m.inMass_univ, e]
  rw [← root, all, sib, add_right_comm _ _ (g (s.part C)), two]

variable [World]

@[ultra] def outer (q : Ul (Config (Fin 4) d)) := s.upos C q - s.ubase q

@[ultra] def β : R := std (s.coeff B)
@[ultra] def γ : R := std (-s.coeff A)

private lemma split_vir (z : Ul (Phase (Fin 4) d)) (hq : m.uc Finset.univ z.fst = 0) :
    m.uRS z = (
      std s.μQ * inn (s.ux z.fst) (s.ux z.snd) +
      std s.μY * inn (s.uY z.fst) (s.uY z.snd) +
      std s.μX * inn (s.outer z.fst) (s.outer z.snd)
    ) / m.uR z.fst := by
  transfer [hq]
  intro hq
  exact congrArg (· / _) (s.jacobi (innerSL ℝ) _ _ hq)

private lemma split_J (z : Ul (Phase (Fin 4) d)) (hq : m.uc Finset.univ z.fst = 0) :
    m.uJ z =
      std s.μQ • uwedge (s.ux z.fst) (s.ux z.snd) +
      std s.μY • uwedge (s.uY z.fst) (s.uY z.snd) +
      std s.μX • uwedge (s.outer z.fst) (s.outer z.snd) := by
  transfer [hq]
  exact s.jacobi wedge _ _

lemma edgeAC (q : Ul (Config (Fin 4) d)) :
    s.uedge A C q = s.outer q + s.γ • s.uY q := by
  have h : s.upos A q - s.ubase q = -(s.γ • s.uY q) := by
    transfer
    rename_i i
    have h := s.pos_sub_base (q.rep i) A
    rw [root_A, Sites.embed_none, zero_add] at h
    rw [neg_smul, neg_neg]
    exact h
  rw [outer, ← neg_neg (s.γ • _), ← h, neg_sub, sub_add_sub_cancel]
  rfl

lemma edgeBC (q : Ul (Config (Fin 4) d)) :
    s.uedge B C q = s.outer q - s.β • s.uY q := by
  have h : s.upos B q - s.ubase q = s.β • s.uY q := by
    transfer
    rename_i i
    have h := s.pos_sub_base (q.rep i) B
    rw [root_B, Sites.embed_none, zero_add] at h
    exact h
  rw [outer, ← h, sub_sub_sub_cancel_right]
  rfl

lemma β_pos : 0 < s.β := by
  transfer
  exact div_pos (s.wt_pos _) (add_pos (s.wt_pos _) (s.wt_pos _))

lemma γ_pos : 0 < s.γ := by
  transfer
  change 0 < - -(_ / _)
  rw [neg_neg]
  exact div_pos (s.wt_pos _) (add_pos (s.wt_pos _) (s.wt_pos _))

@[scoped trop_rule]
lemma β_rule : Trop.Rule s.β (0 < s.β ∧ s.β ≍₀ 1) := by
  refine ⟨s.β_pos, ?_⟩
  utrop <β> [s.β_pos]

@[scoped trop_rule]
lemma γ_rule : Trop.Rule s.γ (0 < s.γ ∧ s.γ ≍₀ 1) := by
  refine ⟨s.γ_pos, ?_⟩
  utrop <γ> [s.γ_pos]

/-- Maximum relative site speed (or diameter of sites). -/
@[ultra] def W (q : Ul (Config (Fin 4) d)) :=
  max (un (s.uY q)) (max (un (s.uedge A C q)) (un (s.uedge B C q)))

attribute [scoped utrop] Sites.uY

lemma Y_le (q : Ul (Config (Fin 4) d)) : un (s.uY q) ≤ s.W q := le_max_left ..

lemma W_nonneg (q : Ul (Config (Fin 4) d)) : 0 ≤ s.W q :=
  (un_nonneg _).trans (s.Y_le q)

omit [World] in
lemma edges {P : Site Unit → Site Unit → Prop}
    (sym : ∀ i j, P i j → P j i)
    (ab : P A B) (ac : P A C) (bc : P B C) {i j} (ne : i ≠ j) : P i j := by
  cases i using cases3 <;> cases j using cases3
  · exact absurd rfl ne
  · exact ab
  · exact ac
  · exact sym _ _ ab
  · exact absurd rfl ne
  · exact bc
  · exact sym _ _ ac
  · exact sym _ _ bc
  · exact absurd rfl ne

lemma edge_le (q : Ul (Config (Fin 4) d)) (i j) : un (s.uedge i j q) ≤ s.W q := by
  by_cases h : i = j
  · rw [Sites.uedge, h, sub_self, un_zero]
    exact s.W_nonneg q
  refine edges (P := fun i j => un (s.uedge i j q) ≤ s.W q) (fun i j h => ?_) (s.Y_le q) ?_ ?_ h
  · rwa [s.uedge_swap q i j, un_neg]
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

lemma fastest (q : Ul (Config (Fin 4) d)) :
    ∃ i j, s.W q = un (s.uedge i j q) := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max (fun p : Site Unit × Site Unit => un (s.uedge p.1 p.2 q))
  exact ⟨i, j, le_antisymm
    (max_le (h (A, B)) (max_le (h (A, C)) (h (B, C)))) (s.edge_le q i j)⟩

lemma W_bound (q : Ul (Config (Fin 4) d)) : s.W q ≼₀ un q := by
  obtain ⟨i, j, e⟩ := s.fastest q
  trop [e, s.uedge_bound i j q]

lemma W_split (q : Ul (Config (Fin 4) d)) : s.W q ≍₀ un (s.outer q) + un (s.uY q) := by
  unfold W
  rw [s.edgeAC, s.edgeBC]
  trop

lemma X_bound (q : Ul (Config (Fin 4) d)) : un (s.outer q) ≼₀ s.W q := by trop [s.W_split q]

end Layout

/-!
## Statics on a fast segment
-/

open Set
open scoped Layout

variable [World]

/-- An internal segment with unlimited radial speed, starting at a radius checkpoint `P`.
`D` plays the role of the large contact constant D₀. Speeds are huge
even in gauge `G`, which absorbs `D`. -/
structure Trail (m : Mass (Fin 4)) (d : ℕ) extends UArc m d where
  D : R
  G : Gauge (Ul ℝ)
  slack : 0 < D ∧ 1 ≺₀ D ∧ D ≼⟦G⟧ 1
  centered : toUArc.Centered
  bounded : energy ≼₀ 1
  angular ⦃t⦄ : t ∈ toUArc.I → un (m.uJ (z t)) ≼₀ 1
  large : 1 ≺₀ toUArc.R lo
  fast ⦃t⦄ : t ∈ toUArc.I → 0 < m.uRS (z t) ∧ 1 ≺⟦G⟧ m.uRS (z t)

namespace Trail

variable {m : Mass (Fin 4)} {d : ℕ} (T : Trail m d)

@[ultra] def P := T.R T.lo
@[ultra] def speed (t : R) := m.uRS (T.z t)

@[scoped trop_rule]
lemma D_rule : Trop.Rule T.D (0 < T.D ∧ 1 ≺₀ T.D ∧ T.D ≼⟦T.G⟧ 1) := T.slack

@[scoped trop_rule]
lemma P_rule : Trop.Rule T.P (0 < T.P ∧ 1 ≺₀ T.P) :=
  ⟨T.R_pos T.lo_mem, T.large⟩

lemma mono : MonotoneOn T.R T.I :=
  T.monotoneOn_R (fun _ ht => (T.fast ht).1.le)

variable {t : R}

lemma lower (ht : t ∈ T.I) : T.P ≤ T.R t := T.mono T.lo_mem ht ht.1

lemma speed_bound (t : R) : T.speed t ≼₀ un (T.v t) := by
  have h : (T.speed t)² ≤ 2 * m.uK (T.v t) := by
    transfer
    exact T.pos.radSpeed_sq_le _
  utrop [h, T.pos.uK_asymp (T.v t)]

attribute [scoped utrop] speed UArc.q UArc.v UArc.R

lemma velocity (ht : t ∈ T.I) :
    uminSep (T.q t) * (un (T.v t))² ≼₀ 1 := by
  utrop [T.speed_bound t, T.fast ht, T.bounded, T.toUArc.speed_bound ht]

/-- Trail in a layout of sites. -/
@[ultra] def X (s : Layout m) (t : R) := s.outer (T.q t)
@[ultra] def Y (s : Layout m) (t : R) := s.uY (T.q t)
@[ultra] def w (s : Layout m) (t : R) := s.outer (T.v t)
@[ultra] def y (s : Layout m) (t : R) := s.uY (T.v t)
@[ultra] def W (s : Layout m) (t : R) := s.W (T.v t)

attribute [scoped utrop] X Y w y W

variable (s : Layout m)

lemma W_nonneg (t : R) : 0 ≤ T.W s t := s.W_nonneg _

lemma X_bound (t : R) : un (T.X s t) ≼₀ T.R t := by
  utrop [s.X_bound (T.q t), s.W_bound (T.q t), T.R_asymp t]

lemma Y_bound (t : R) : un (T.Y s t) ≼₀ T.R t := by
  utrop [s.uY_bound (T.q t), T.R_asymp t]

lemma w_bound (t : R) : un (T.w s t) ≼₀ T.W s t := s.X_bound _

lemma y_bound (t : R) : un (T.y s t) ≤ T.W s t := s.Y_le _

/-- Lay out around a closest pair. -/
structure Near (t : R) : Prop where
  mem : t ∈ T.I
  closest : uminSep (T.q t) = un (s.ux (T.q t))

/-- Contact: two groups of particles, witnessed by a closest pair
and another edge short even on the speed scale of the sites. -/
structure Touch (t : R) : Prop extends T.Near s t where
  short : un (T.Y s t) * (T.W s t)² ≤ T.D

def Contact (t : R) : Prop := ∃ r, T.Touch r t

lemma nearest (ht : t ∈ T.I) : ∃ s, T.Near s t := by
  obtain ⟨i, j, ne, h⟩ := exists_uminSep (T.q t)
  obtain ⟨s, rfl, rfl⟩ := Sites.exists_of_ne (κ := Unit) T.pos (by simp) ne.symm
  exact ⟨s, ht, h⟩

variable {T s}

namespace Near

lemma tiny (n : T.Near s t) : un (s.ux (T.q t)) ≺₀ 1 := by
  utrop [n.closest, T.velocity n.mem, T.speed_bound t, T.fast n.mem]

lemma spin (n : T.Near s t) :
    un (s.ux (T.q t)) * un (s.ux (T.v t)) ≺₀ 1 := by
  utrop [n.closest, n.tiny, T.velocity n.mem, s.ux_bound (T.v t)]

lemma speed (n : T.Near s t) : T.speed t ≼₀ T.W s t := by
  have e := s.split_vir (T.z t) (T.centered t n.mem).1
  utrop [T.X_bound s t, T.Y_bound s t, T.w_bound s t, T.y_bound s t,
    e, n.spin, T.lower n.mem, T.fast n.mem]

lemma fast (n : T.Near s t) : 1 ≺⟦T.G⟧ T.W s t := by utrop [n.speed, T.fast n.mem]

lemma pos (n : T.Near s t) : 0 < T.W s t := by trop [n.fast, T.W_nonneg s t]

lemma binary (n : T.Near s t) :
    un (s.ux (T.q t)) * (T.W s t)² ≼₀ 1 := by
  utrop [T.velocity n.mem, s.W_bound (T.v t), n.closest]

lemma small_spin (n : T.Near s t) :
    un (s.ux (T.q t)) * un (s.ux (T.v t)) ≼₀ (T.W s t)⁻¹ := by
  utrop [n.closest, T.velocity n.mem, s.ux_bound (T.v t), s.W_bound (T.v t), n.fast]

lemma angular (n : T.Near s t) (h : un (uwedge (T.Y s t) (T.y s t)) ≼₀ 1) :
    un (uwedge (T.X s t) (T.w s t)) ≼₀ 1 := by
  have p : 0 < std s.μX := by transfer; exact s.μX_pos
  have j := T.angular n.mem
  rw [s.split_J _ (T.centered t n.mem).1] at j
  utrop [h, n.spin, p, j]

end Near

/-! ### The two-group regime -/

/-- Same unordered partition. -/
def Same (a b : Finset (Fin 4)) : Prop := a = b ∨ a = bᶜ

section
omit [World]

lemma Same.refl (a) : Same a a := .inl rfl

lemma Same.symm {a b} (h : Same a b) : Same b a := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr (compl_compl _).symm

lemma Same.trans {a b c} (h : Same a b) (g : Same b c) : Same a c := by
  rcases h with rfl | rfl
  · exact g
  rcases g with rfl | rfl
  · exact .inr rfl
  · exact .inl (compl_compl _)

end

/-- One tight group. -/
structure Tight (T : Trail m d) (a : Finset (Fin 4)) (t : R) : Prop where
  nonempty : a.Nonempty
  diam : ucDiam a (T.q t) ≺₀ T.R t

/-- Split into two tight groups. -/
structure Split (T : Trail m d) (a : Finset (Fin 4)) (t : R) : Prop where
  mem : t ∈ T.I
  fst : T.Tight a t
  snd : T.Tight aᶜ t

variable {a b : Finset (Fin 4)} {i j : Fin 4}

lemma Tight.pair (h : T.Tight a t) (hi : i ∈ a) (hj : j ∈ a) :
    un ((T.q t).at i - (T.q t).at j) ≺₀ T.R t := by
  trop [le_ucDiam (T.q t) hi hj, h.diam]

lemma Tight.close (h : T.Tight a t) (hi : i ∈ a) :
    un ((T.q t).at i - m.uc a (T.q t)) ≺₀ T.R t := by
  trop [T.pos.uc_close (T.q t) hi, h.diam]

namespace Split

lemma flip (h : T.Split a t) : T.Split aᶜ t :=
  ⟨h.mem, h.snd, by rw [compl_compl]; exact h.fst⟩

lemma same (h : T.Split a t) (g : Same a b) : T.Split b t := by
  rcases g.symm with rfl | rfl
  · exact h
  · exact h.flip

lemma far (h : T.Split a t) (hi : i ∈ a) (hj : j ∉ a) :
    T.R t ≼₀ un ((T.q t).at i - (T.q t).at j) := by
  by_contra! bad
  have tiny k : un ((T.q t).at i - (T.q t).at k) ≺₀ T.R t := by
    by_cases hk : k ∈ a
    · exact h.fst.pair hi hk
    vtrop [bad, h.snd.pair (Finset.mem_compl.mpr hj) (Finset.mem_compl.mpr hk)]
  obtain ⟨k, _, l, _, e⟩ := exists_ucDiam (T.q t) Finset.univ_nonempty
  vtrop [tiny k, tiny l, e, T.R_centered T.centered h.mem]

lemma holds (h : T.Split a t) (hi : i ∈ a) :
    j ∈ a ↔ un ((T.q t).at i - (T.q t).at j) ≺₀ T.R t := by
  refine ⟨h.fst.pair hi, fun tiny => ?_⟩
  by_contra hj
  trop [h.far hi hj, tiny]

lemma unique (h : T.Split a t) (g : T.Split b t) : Same a b := by
  obtain ⟨i, hi⟩ := h.fst.nonempty
  by_cases hj : i ∈ b
  · exact .inl (Finset.ext <| fun _ => (h.holds hi).trans (g.holds hj).symm)
  exact .inr (Finset.ext <| fun _ =>
    (h.holds hi).trans (g.flip.holds (Finset.mem_compl.mpr hj)).symm)

lemma X_size (h : T.Split s.sib t) : un (T.X s t) ≍₀ T.R t := by
  obtain ⟨i, hi⟩ := h.fst.nonempty
  obtain ⟨j, hj⟩ := h.snd.nonempty
  have e := h.snd.close hj
  rw [s.complC] at e
  vtrop <Layout.outer, Sites.upos, Sites.ubase>
    [h.fst.close hi, e, T.X_bound s t, h.far hi (Finset.mem_compl.mp hj)]

lemma Y_tiny (h : T.Split s.sib t) : un (T.Y s t) ≺₀ T.R t := by
  obtain ⟨i, hi, j, hj, e⟩ := T.pos.uc_dist (T.q t) (s.nonempty B) (s.nonempty A)
  utrop <Sites.uedge, Sites.upos>
    [e, h.fst.pair (s.mem_sib.mpr (.inr hi)) (s.mem_sib.mpr (.inl hj))]

lemma accel (h : T.Split a t) :
    un (m.uc a (m.ua (T.q t))) ≼₀ 1 / (T.R t)² :=
  T.pos.uc_accel_bound (T.R_pos h.mem) (fun _ hi _ hj => h.far hi hj)

lemma outer (h : T.Split s.sib t) :
    un (s.outer (m.ua (T.q t))) ≼₀ 1 / (T.R t)² := by
  have g := h.flip.accel
  rw [s.complC] at g
  utrop <Layout.outer, Sites.upos, Sites.ubase> [h.accel, g]

end Split

lemma Same.w {r : Layout m} (h : Same s.sib r.sib) (T : Trail m d) (t : R) :
    un (T.w s t) = un (T.w r t) := by
  simp only [Trail.w, Layout.outer, Sites.upos, Sites.ubase, ← Layout.complC]
  rcases h with e | e
  · rw [e]
  · rw [e, compl_compl, ← neg_sub, un_neg]

lemma deriv_X (T : Trail m d) (s : Layout m) (ht : t ∈ T.I) :
    UDeriv (T.X s) (T.w s t) t :=
  ((T.deriv_q ht).upos s C).sub ((T.deriv_q ht).ubase s)

lemma deriv_w (T : Trail m d) (s : Layout m) (ht : t ∈ T.I) :
    UDeriv (T.w s) (s.outer (m.ua (T.q t))) t :=
  ((T.deriv_v ht).upos s C).sub ((T.deriv_v ht).ubase s)

lemma deriv_Y (T : Trail m d) (s : Layout m) (ht : t ∈ T.I) :
    UDeriv (T.Y s) (T.y s t) t :=
  (T.deriv_q ht).uY s

/-- Group velocity varies infinitesimally over any interval of splitting. -/
lemma slight {x y : R} (g : ∀ t ∈ uIcc x y, T.Split s.sib t) :
    un (T.w s y - T.w s x) ≺₀ 1 := by
  obtain ⟨t, ht, m⟩ := decay (T.w s) T.R x y
  have h := g t ht
  specialize m (T.deriv_w s h.mem) (T.deriv_R h.mem) (T.R_pos h.mem).ne'
  trop [m, h.outer, T.fast h.mem, T.R_pos h.mem,
    T.lower (g x left_mem_uIcc).mem, T.lower (g y right_mem_uIcc).mem]

lemma tight_of (c : Ul (V d)) (ne : a.Nonempty)
    (f : ∀ i ∈ a, un ((T.q t).at i - c) ≺₀ T.R t) : T.Tight a t := by
  obtain ⟨i, hi, j, hj, e⟩ := exists_ucDiam (T.q t) ne
  exact ⟨ne, by vtrop [f i hi, f j hj, e]⟩

lemma Near.split (n : T.Near s t) (y : un (T.Y s t) ≺₀ T.R t) :
    T.Split s.sib t := by
  have h {i} (p) (hp : p ∈ s.part i) :
      un ((T.q t).at p - s.upos i (T.q t)) ≺₀ T.R t := by
    trop [s.particle_close (T.q t) hp, n.tiny, T.lower n.mem]
  refine ⟨n.mem, tight_of (s.upos A (T.q t)) s.sib_nonempty (fun p hp => ?_), ?_⟩
  · rcases s.mem_sib.mp hp with h' | h'
    · exact h p h'
    vtrop <Sites.uedge> [y, h p h']
  rw [s.complC]
  exact tight_of _ (s.nonempty C) h

namespace Touch

lemma contact (h : T.Touch s t) : T.Contact t := ⟨s, h⟩

lemma Y_small (h : T.Touch s t) : un (T.Y s t) ≺₀ 1 := by
  trop [h.short, h.fast]

lemma internal (h : T.Touch s t) :
    un (T.Y s t) * un (T.y s t) ≺₀ 1 := by
  trop [h.short, h.fast, T.y_bound s t]

lemma groups (h : T.Touch s t) : T.Split s.sib t :=
  h.split (by trop [h.Y_small, T.lower h.mem])

lemma radial (h : T.Touch s t) :
    0 < inn (T.X s t) (T.w s t) ∧ inn (T.X s t) (T.w s t) ≍₀ T.R t * T.speed t := by
  have p : 0 < std s.μX := by transfer; exact s.μX_pos
  utrop [s.split_vir (T.z t) (T.centered t h.mem).1, p, T.fast h.mem, T.lower h.mem, h.spin,
    h.internal]

lemma transverse (h : T.Touch s t) : un (uwedge (T.X s t) (T.w s t)) ≼₀ 1 :=
  h.angular (by trop [h.internal])

lemma rate (h : T.Touch s t) : un (T.w s t) ≍₀ T.speed t := by
  utrop [h.transverse, h.radial, h.groups.X_size, T.lower h.mem, T.fast h.mem,
    un_uwedge_sq (T.X s t) (T.w s t)]

end Touch
end Trail

/-!
## Flights

A nondegenerate interval with no contact in its interior is a flight for some labeling.
By this we mean we have a fixed binary and an edge gap, up to both ends,
on a scale large enough that velocity stays steady.
-/

namespace Trail

variable {m : Mass (Fin 4)} {d : ℕ} (T : Trail m d) (s : Layout m)
  {a b t : R}

structure Flight (a b : R) : Prop where
  lt : a < b
  sub : Icc a b ⊆ T.I
  margin : ∃ r, 0 < r ∧ 1 ≺₀ r * (T.W s a)² ∧
    ∀ t ∈ Icc a b, s.Margin r (T.q t) (· ≤ ·)

def Short (T : Trail m d) (s : Layout m) (t : R) (i j) :=
  un (s.uedge i j (T.q t)) * (T.W s t)² ≤ T.D

/-- A switch, with two-group separation from the checkpoint
(as soon as there's a large gap in radii). -/
structure Switch (s : Layout m) (a b : R) : Prop extends T.Flight s a b where
  dep : T.Touch s a
  arr : T.Short s b B C
  prior ⦃t : R⦄ : t ∈ Icc T.lo a → T.P ≺₀ T.R t → T.Split s.sib t

/-- Extra boosts in radial speed on the trail. -/
def Boosts : Prop :=
  ∃ t ∈ T.I, (∀ x ∈ Icc t T.hi, un (T.v T.lo) ≺₀ T.speed x) ∧
    un (T.v t) ≺₀ T.speed T.hi

variable {T s}

lemma edge_variation {r : R} (ha : a ∈ T.I) (hb : b ∈ T.I) (rp : 0 < r)
    (gap : ∀ t ∈ uIcc a b, s.Margin r (T.q t) (· ≤ ·)) (i j) :
    un (s.uedge i j (T.v b) - s.uedge i j (T.v a)) ≼₀ 1 / sqrt r := by
  have v := s.variation T.toUArc ha hb rp gap
  vtrop <Sites.uedge> [v i, v j]

lemma steady_speed {r : R} (ha : a ∈ T.I) (hb : b ∈ T.I) (rp : 0 < r)
    (big : 1 ≺₀ r * (T.W s a)²)
    (gap : ∀ t ∈ uIcc a b, s.Margin r (T.q t) (· ≤ ·)) :
    T.W s b ≍₀ T.W s a := by
  have ev := edge_variation ha hb rp gap
  obtain ⟨i, j, e⟩ := s.fastest (T.v a)
  obtain ⟨k, l, e'⟩ := s.fastest (T.v b)
  utrop [ev i j, ev k l, e, e', s.edge_le (T.v b) i j, s.edge_le (T.v a) k l, big, rp]

namespace Flight

variable (f : T.Flight s a b)
include f

lemma le : a ≤ b := f.lt.le

lemma left : a ∈ Icc a b := left_mem_Icc.mpr f.le
lemma right : b ∈ Icc a b := right_mem_Icc.mpr f.le

lemma clear (ht : t ∈ Icc a b) : s.Clear (T.q t) := by
  obtain ⟨_, _, _, p⟩ := f.margin
  exact (p t ht).clear _ (f.sub ht)

lemma near (ht : t ∈ Icc a b) : T.Near s t :=
  ⟨f.sub ht, (f.clear ht).minSep_eq⟩

lemma start : T.Near s a := f.near f.left
lemma finish : T.Near s b := f.near f.right

lemma gap {i j} (ne : i ≠ j) : 1 ≺₀ un (s.uedge i j (T.q a)) * (T.W s a)² := by
  obtain ⟨_, pos, big, p⟩ := f.margin
  trop [pos, big, (p a f.left).2 i j ne]

lemma steady (ht : t ∈ Icc a b) : T.W s t ≍₀ T.W s a := by
  obtain ⟨_, pos, big, p⟩ := f.margin
  exact steady_speed f.start.mem (f.sub ht) pos big (fun _ h => p _ (uIcc_subset_Icc f.left ht h))

lemma edge_change (ht : t ∈ Icc a b) (i j) :
    un (s.uedge i j (T.v t) - s.uedge i j (T.v a)) ≺₀ T.W s a := by
  obtain ⟨_, pos, big, p⟩ := f.margin
  have ev := edge_variation f.start.mem (f.sub ht) pos
    (fun _ h => p _ (uIcc_subset_Icc f.left ht h)) i j
  trop [ev, pos, big]

lemma binary (ht : t ∈ Icc a b) :
    un (s.ux (T.q t)) ≼₀ 1 / (T.W s a)² := by
  trop [(f.near ht).binary, f.steady ht, f.start.pos]

lemma y_change (ht : t ∈ Icc a b) : un (T.y s t - T.y s a) ≺₀ T.W s a :=
  f.edge_change ht A B

lemma line (ht : t ∈ Icc a b) (i j) :
    ∃ e, e ≺₀ T.W s a ∧
      un (s.uedge i j (T.q t) - (s.uedge i j (T.q a) + (t - a) • s.uedge i j (T.v a))) ≤
        |t - a| * e := by
  obtain ⟨u, hu, m⟩ := affine (fun t => s.uedge i j (T.q t)) a t (s.uedge i j (T.v a))
  have ui := uIcc_subset_Icc f.left ht hu
  exact ⟨_, f.edge_change ui i j, m ((T.deriv_q (f.sub ui)).uedge s i j)⟩

/-- With monotone radius, elapsed time times initial W is at most of order radius.
Just follow an initially fastest edge. -/
lemma travel (ht : t ∈ Icc a b) : (t - a) * T.W s a ≼₀ T.R t := by
  obtain ⟨i, j, e⟩ := s.fastest (T.v a)
  obtain ⟨u, small, lin⟩ := f.line ht i j
  utrop [lin, small, e, T.R_asymp a, T.R_asymp t, T.R_pos f.start.mem,
    T.mono f.start.mem (f.sub ht) ht.1, s.uedge_bound i j (T.q a), s.uedge_bound i j (T.q t)]

lemma end_rate : T.speed b ≼₀ un (T.v a) := by
  utrop [f.finish.speed, f.steady f.right, s.W_bound (T.v a)]

end Flight

/-- Interpolating an edge by small endpoints and velocity variation.
Only velocity variation times the elapsed time needs to be small. -/
lemma interpolate (i j) {r : R} (sub : Icc a b ⊆ T.I) (ht : t ∈ Icc a b)
    (left : un (s.uedge i j (T.q a)) ≺₀ r)
    (right : un (s.uedge i j (T.q b)) ≺₀ r)
    (variation : ∀ u ∈ Icc a b, (t - a) * un (s.uedge i j (T.v u) - s.uedge i j (T.v a)) ≺₀ r) :
    un (s.uedge i j (T.q t)) ≺₀ r := by
  have ab := ht.1.trans ht.2
  let f u := s.uedge i j (T.q u)
  let v := s.uedge i j (T.v a)
  have line u (hu : u ∈ Icc a b) :
      ∃ e, (t - a) * e ≺₀ r ∧ un (f u - (f a + (u - a) • v)) ≤ |u - a| * e := by
    obtain ⟨x, hx, m⟩ := affine f a u v
    have xi := uIcc_subset_Icc (left_mem_Icc.mpr ab) hu hx
    exact ⟨_, variation x xi, m ((T.deriv_q (sub xi)).uedge s i j)⟩
  obtain ⟨e, small, endpt⟩ := line b (right_mem_Icc.mpr ab)
  have slow : (t - a) * un v ≺₀ r := by
    utrop [endpt, small, left, right, sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a]
  obtain ⟨e', small', mid⟩ := line t ht
  utrop [mid, left, slow, small']

end Trail
end -- public section

/-!
## Extraction of a first switch

The argument uses interpolation on returns (also for the possibly
clipped first flight). Cf. X.2; we don't need all of the growth
lemma. Nothing requires internally counting the flights.
-/

open Set
open scoped Layout

variable [World] {m : Mass (Fin 4)} {d : ℕ}

/-! ### Constancy under relabeling -/

namespace Layout
variable (s : Layout m)

lemma W_relabel_le (r : Layout m) (h : ∀ i, ∃ j, s.part i = r.part j)
    (q : Ul (Config (Fin 4) d)) : s.W q ≤ r.W q := by
  obtain ⟨i, j, e⟩ := s.fastest q
  obtain ⟨i', hi⟩ := h i
  obtain ⟨j', hj⟩ := h j
  rw [e, Sites.uedge, Sites.upos, Sites.upos, hi, hj]
  exact r.edge_le q i' j'

abbrev relabel (e : Equiv.Perm (Site Unit)) : Layout m := s.rename e

lemma W_relabel (e : Equiv.Perm (Site Unit)) (q : Ul (Config (Fin 4) d)) :
    (s.relabel e).W q = s.W q :=
  le_antisymm ((s.relabel e).W_relabel_le s (fun i => ⟨e i, rfl⟩) q)
    (s.W_relabel_le (s.relabel e)
      (fun i => ⟨e.symm i, congrArg s.part (e.apply_symm_apply i).symm⟩) q)

omit [World] in
lemma part_inj : Function.Injective s.part := by
  intro i j h
  obtain ⟨p, hp⟩ := s.nonempty i
  exact s.eq_of_mem hp (h ▸ hp)

omit [World] in
lemma binary_parts (r : Layout m) (h : s.part s.bin = r.part r.bin) (i) :
    ∃ j, s.part i = r.part j := by
  by_cases hi : i = s.bin
  · exact ⟨r.bin, hi ▸ h⟩
  obtain ⟨p, hp⟩ := s.nonempty i
  obtain ⟨j, hj⟩ := r.cover p
  have ne : j ≠ r.bin := by
    intro e
    rw [e, ← h] at hj
    exact hi (s.eq_of_mem hp hj)
  exact ⟨j, (s.part_singleton hi hp).trans (r.part_singleton ne hj).symm⟩

lemma clear_binary (r : Layout m) {q : Ul (Config (Fin 4) d)} (h : s.Clear q)
    (ne : uminSep q = un (r.ux q)) : r.part r.bin = s.part s.bin := by
  obtain ⟨i, hi⟩ := s.cover r.fst
  obtain ⟨j, hj⟩ := s.cover r.snd
  have : j = i := by
    by_contra hij
    utrop <Sites.ux> [h.lower hj hi hij, h.far hij, h.minSep_eq, ne, h.pos]
  subst j
  have : i = s.bin := by
    by_contra hin
    rw [s.part_singleton hin hi, Finset.mem_singleton] at hj
    exact r.ne hj.symm
  subst i
  refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
  · exact (r.mem_bin.mp hp).elim (fun e => e ▸ hi) (fun e => e ▸ hj)
  · rw [s.card_bin, r.card_bin]

end Layout

namespace Trail

variable {T : Trail m d} {s : Layout m} {a b t : R}

namespace Near

lemma relabel (n : T.Near s t) (e : Equiv.Perm (Site Unit)) :
    T.Near (s.relabel e) t := ⟨n.mem, n.closest⟩

lemma gap (n : T.Near s t) (no : ¬ T.Contact t) {i j} (ne : i ≠ j) :
    T.D < un (s.uedge i j (T.q t)) * (T.W s t)² := by
  obtain ⟨e, rfl, rfl⟩ := Sites.permAB ne
  by_contra! h
  refine no ⟨s.relabel e, n.relabel e, ?_⟩
  rwa [W, s.W_relabel]

end Near

/-- A contact during a flight gives a short edge in the layout of that flight as well:
the binary must agree. -/
lemma Flight.short (f : T.Flight s a b) (ht : t ∈ Icc a b) (con : T.Contact t) :
    ∃ i j, i ≠ j ∧ T.Short s t i j := by
  obtain ⟨r, g⟩ := con
  have e := s.clear_binary r (f.clear ht) g.closest
  have w : T.W s t = T.W r t :=
    le_antisymm (s.W_relabel_le r (s.binary_parts r e.symm) _)
      (r.W_relabel_le s (r.binary_parts s e) _)
  obtain ⟨i, hi⟩ := r.binary_parts s e A
  obtain ⟨j, hj⟩ := r.binary_parts s e B
  refine ⟨i, j, ?_, ?_⟩
  · rintro rfl
    exact A_ne_B (r.part_inj (hi.trans hj.symm))
  rw [Short, w, Sites.uedge, Sites.upos, Sites.upos, ← hi, ← hj]
  exact g.short

lemma Short.swap {i j} (h : T.Short s t i j) : T.Short s t j i := by
  rw [Short, s.uedge_swap _ i j, un_neg]
  exact h

lemma Short.relabel (e : Equiv.Perm (Site Unit)) {i j} (h : T.Short s t (e i) (e j)) :
    T.Short (s.relabel e) t i j := by
  rw [Short, W, s.W_relabel]
  exact h

lemma Flight.relabel (f : T.Flight s a b) (e : Equiv.Perm (Site Unit)) :
    T.Flight (s.relabel e) a b := by
  obtain ⟨r, rp, big, p⟩ := f.margin
  exact ⟨f.lt, f.sub, r, rp, by rw [W, s.W_relabel]; exact big,
    fun t ht => ⟨(p t ht).1, fun _ _ ne => (p t ht).2 _ _ (e.injective.ne ne)⟩⟩

lemma Flight.at_contact (f : T.Flight s a b) (ht : t ∈ Icc a b) (con : T.Contact t) :
    ∃ r, T.Flight r a b ∧ T.Touch r t := by
  obtain ⟨i, j, ne, h⟩ := f.short ht con
  obtain ⟨e, rfl, rfl⟩ := Sites.permAB ne
  exact ⟨_, f.relabel e, (f.relabel e).near ht, h.relabel e⟩

/-- A flight between contacts in differing partitions can be labeled as AB to BC. -/
lemma Flight.two (f : T.Flight s a b)
    (ca : T.Contact a) (cb : T.Contact b)
    (differ : ∀ r, T.Touch r a → ¬ T.Touch r b) :
    ∃ r, T.Flight r a b ∧ T.Touch r a ∧ T.Short r b B C := by
  obtain ⟨r, g, dep⟩ := f.at_contact f.left ca
  let goal := ∃ r, T.Flight r a b ∧ T.Touch r a ∧ T.Short r b B C
  obtain ⟨i, j, ne, h⟩ := g.short g.right cb
  refine Layout.edges (P := fun i j => T.Short r b i j → goal)
    (fun i j p h => p h.swap) ?_ ?_ (fun k => ⟨_, g, dep, k⟩) ne h
  · exact fun k => (differ r dep ⟨g.finish, k⟩).elim
  intro k
  have d : T.Short r a A B := dep.short
  let e : Equiv.Perm (Site Unit) := Equiv.swap A B
  have images : e A = B ∧ e B = A ∧ e C = C :=
    ⟨Equiv.swap_apply_left .., Equiv.swap_apply_right ..,
     Equiv.swap_apply_of_ne_of_ne out_ne_A out_ne_B⟩
  have d' : T.Short (r.relabel e) a A B := by
    apply Short.relabel
    rw [images.1, images.2.1]
    exact d.swap
  refine ⟨_, g.relabel e, ⟨dep.toNear.relabel e, d'⟩, Short.relabel _ ?_⟩
  rw [images.2.1, images.2.2]
  exact k

/-! ### Contact times are closed -/

variable (T)

@[ultra] def Endpoints (a b : R) (p : R → Prop) : Prop :=
  (∃ t ∈ Icc a b, p t) →
    (∃ t ∈ Icc a b, p t ∧ ∀ u ∈ Icc a b, p u → t ≤ u) ∧
    (∃ t ∈ Icc a b, p t ∧ ∀ u ∈ Icc a b, p u → u ≤ t)

omit [World] in
lemma extrema {κ : Type} [Finite κ] {a b : ℝ} (p : κ → ℝ → Prop)
    (c : ∀ i, IsClosed {t ∈ Icc a b | p i t})
    (ne : ∃ t ∈ Icc a b, ∃ i, p i t) :
    (∃ t ∈ Icc a b, (∃ i, p i t) ∧ ∀ u ∈ Icc a b, (∃ i, p i u) → t ≤ u) ∧
    (∃ t ∈ Icc a b, (∃ i, p i t) ∧ ∀ u ∈ Icc a b, (∃ i, p i u) → u ≤ t) := by
  have g : IsCompact {t ∈ Icc a b | ∃ i, p i t} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1)
    simp only [← exists_and_left, ofPred_exists]
    exact isClosed_iUnion_of_finite c
  obtain ⟨x, hx⟩ := g.exists_isLeast ne
  obtain ⟨y, hy⟩ := g.exists_isGreatest ne
  exact ⟨⟨x, hx.1.1, hx.1.2, fun _ h k => hx.2 ⟨h, k⟩⟩,
    ⟨y, hy.1.1, hy.1.2, fun _ h k => hy.2 ⟨h, k⟩⟩⟩

/-- Endpoints of contact times for any finite family of witnessing layouts. -/
lemma endpoints (sub : Icc a b ⊆ T.I) {κ : Type} [Finite κ] (s : κ → Layout m) :
    Endpoints a b (fun t => ∃ i, T.Touch (s i) t) := by
  have eq r t : T.Touch r t ↔ t ∈ T.I ∧
      uminSep (T.q t) = un (r.ux (T.q t)) ∧ un (T.Y r t) * (T.W r t)² ≤ T.D :=
    ⟨fun h => ⟨h.mem, h.closest, h.short⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  simp only [eq]
  transfer [fun t (ht : t ∈ Icc a b) => T.derivAt (sub ht)]
  intro der
  refine extrema _ (fun i => ?_)
  rename_i j
  have c : ContinuousOn (T.z.rep j) (Icc (a.rep j) (b.rep j)) := fun t h =>
    (der t h).continuousAt.continuousWithinAt
  have inter {S : Set ℝ} {p q : ℝ → Prop}
      (hp : IsClosed {x ∈ S | p x}) (hq : IsClosed {x ∈ S | q x}) :
      IsClosed {x ∈ S | p x ∧ q x} := by
    have e : {x ∈ S | p x} ∩ {x ∈ S | q x} = {x ∈ S | p x ∧ q x} := by
      ext x
      rw [mem_inter_iff, mem_ofPred, mem_ofPred, mem_ofPred, and_and_and_comm, and_self]
    exact e ▸ (hp.inter hq)
  refine inter (isClosed_Icc.inter isClosed_Icc) (inter
    (isClosed_Icc.isClosed_eq (continuous_minSep.comp_continuousOn c.fst)
      (((s i).x).continuous.comp_continuousOn c.fst).norm)
    (isClosed_Icc.isClosed_le ?_ continuousOn_const))
  have ev := fun k l => (((s i).edge k l).continuous.comp_continuousOn c.snd).norm
  exact ((s i).Y.continuous.comp_continuousOn c.fst).norm.mul
    (((ev A B).sup ((ev A C).sup (ev B C))).pow 2)

lemma contacts (sub : Icc a b ⊆ T.I) : Endpoints a b T.Contact :=
  T.endpoints sub id

/-! ### Flight extraction -/

lemma flight (ab : a < b) (sub : Icc a b ⊆ T.I)
    (no : ∀ t ∈ Ioo a b, ¬ T.Contact t) :
    ∃ s, T.Flight s a b := by
  obtain ⟨x, xa, xb⟩ := exists_between ab
  have hx : x ∈ Icc a b := ⟨xa.le, xb.le⟩
  obtain ⟨s, near⟩ := T.nearest (sub hx)
  -- With interior layout and speed, push out a fixed margin: binary
  -- clearance and edge lower bounds together. Until stopped we have
  -- velocity stability; in the interior, no short edge, so no stop.
  let r := sqrt T.D / (T.W s x)²
  have rp : 0 < r := by utrop [near.pos]
  have big : 1 ≺₀ r * (T.W s x)² := by utrop [near.pos]
  have strict t (ht : t ∈ Ioo a b) (n : T.Near s t) (steady : T.W s t ≍₀ T.W s x) :
      s.Margin r (T.q t) (· < ·) :=
    ⟨by trop [n.binary, steady, rp, big], fun _ _ ne => by
      utrop [n.gap (no t ht) ne, steady]⟩
  have start : s.Margin r (T.q x) (· ≤ ·) :=
    have h := strict x ⟨xa, xb⟩ near (by trop)
    ⟨h.1.le, fun i j ne => (h.2 i j ne).le⟩
  have hold y (hy : y ∈ Icc a b) : s.Margin r (T.q y) (· ≤ ·) := by
    obtain ⟨z, hz, p, stop⟩ := (s.fence _ sub r).cut hx hy start
    have zi := sub (uIcc_subset_Icc hx hy hz)
    have ok := p _ right_mem_uIcc
    have vz := steady_speed (sub hx) zi rp big p
    by_cases e : z = y
    · exact e ▸ ok
    refine (e (stop (strict z ?_ ⟨zi, (ok.clear _ zi).minSep_eq⟩ vz))).elim
    rcases mem_uIcc.mp hz with h | h
    · exact ⟨xa.trans_le h.1, (h.2.lt_of_ne e).trans_le hy.2⟩
    · exact ⟨hy.1.trans_lt (h.1.lt_of_ne (Ne.symm e)), h.2.trans_lt xb⟩
  have ha := left_mem_Icc.mpr ab.le
  have va := steady_speed (sub hx) (sub ha) rp big
    (fun t h => hold t (uIcc_subset_Icc hx ha h))
  exact ⟨s, ab, sub, r, rp, by trop [big, va], hold⟩

/-! ### Change of partition -/

/-- From checkpoint through a contact; all contacts are for that partition. -/
structure Quiet (s : Layout m) (b : R) : Prop extends T.Touch s b where
  same ⦃r t⦄ : T.Touch r t → t ≤ b → Same r.sib s.sib

variable {T}

lemma Quiet.at_contact (g : T.Quiet s b) (h : T.Contact t) (tb : t ≤ b) :
    T.Split s.sib t := by
  obtain ⟨r, h⟩ := h
  exact h.groups.same (g.same h tb)

/-- Maintain separation through returns (and through the possibly clipped flight
up to the first contact, if already far out from the checkpoint).
For the flight [x, y] containing t, take the short edge at y. At x this edge was
small compared with the radius at t; by interpolation this remains so at t. -/
lemma Quiet.stretch (g : T.Quiet s b) (ht : t ∈ Icc T.lo b)
    (start : (∃ x ≤ t, T.Contact x) ∨ T.P ≺₀ T.R t) :
    T.Split s.sib t := by
  obtain ⟨y, hy, yc, fy⟩ := (T.contacts (Icc_subset_Icc ht.1 g.mem.2)
    ⟨b, right_mem_Icc.mpr ht.2, g.contact⟩).1
  rcases hy.1.eq_or_lt with e | ty
  · exact g.at_contact (e ▸ yc) ht.2
  obtain ⟨x, hx, xc, fx⟩ : ∃ x ∈ Icc T.lo t, (T.Contact x ∨ T.R x ≺₀ T.R t) ∧
      ∀ u ∈ Icc T.lo t, T.Contact u → u ≤ x := by
    by_cases h : ∃ x ≤ t, T.Contact x
    · obtain ⟨x, xt, r, cx⟩ := h
      obtain ⟨z, hz, zc, fz⟩ := (T.contacts (Icc_subset_Icc le_rfl (ht.2.trans g.mem.2))
        ⟨x, ⟨cx.mem.1, xt⟩, cx.contact⟩).2
      exact ⟨z, hz, .inl zc, fz⟩
    exact ⟨_, left_mem_Icc.mpr ht.1, .inr (start.resolve_left h),
      fun u hu uc => (h ⟨u, hu.2, uc⟩).elim⟩
  have no u (hu : u ∈ Ioo x y) (uc : T.Contact u) : False := by
    rcases le_total u t with l | l
    · exact hu.1.not_ge (fx u ⟨hx.1.trans hu.1.le, l⟩ uc)
    · exact hu.2.not_ge (fy u ⟨l, hu.2.le.trans hy.2⟩ uc)
  obtain ⟨r, f⟩ := T.flight (hx.2.trans_lt ty) (Icc_subset_Icc hx.1 (hy.2.trans g.mem.2)) no
  obtain ⟨p, fl, endp⟩ := f.at_contact f.right yc
  have same := g.same endp hy.2
  have mid : t ∈ Icc x y := ⟨hx.2, hy.1⟩
  have big := T.lower (fl.sub mid)
  apply Split.same _ same
  refine (fl.near mid).split (interpolate A B fl.sub mid ?_ ?_ ?_)
  · rcases xc with xc | xc
    · have sp := (g.at_contact xc (hx.2.trans ht.2)).same same.symm
      utrop [sp.Y_tiny, T.mono fl.start.mem (fl.sub mid) hx.2, T.R_pos fl.start.mem]
    utrop [xc, T.Y_bound p x]
  · utrop [big, endp.Y_small]
  · intro u hu
    utrop [fl.y_change hu, fl.travel mid, big]

/-- Up to the first contact we can't boost speed much. Then the same holds from
contact to contact in the quiet stretch: the outer velocity is almost constant,
by two-group separation, and controls radial speed at contacts. -/
lemma Quiet.speed_limit (g : T.Quiet s b) : T.speed b ≼₀ un (T.v T.lo) := by
  obtain ⟨x, hx, ⟨r, xc⟩, fx⟩ := (T.contacts (Icc_subset_Icc le_rfl g.mem.2)
    ⟨b, right_mem_Icc.mpr g.mem.1, g.contact⟩).1
  have early : T.speed x ≼₀ un (T.v T.lo) := by
    rcases hx.1.eq_or_lt with e | l
    · rw [← e]
      exact T.speed_bound T.lo
    obtain ⟨_, f⟩ := T.flight l (Icc_subset_Icc le_rfl xc.mem.2) (fun t ht c =>
      ht.2.not_ge (fx t ⟨ht.1.le, ht.2.le.trans hx.2⟩ c))
    exact f.end_rate
  have v : un (T.w s b - T.w s x) ≺₀ 1 := by
    apply slight
    rw [uIcc_of_le hx.2]
    exact fun t ht => g.stretch ⟨hx.1.trans ht.1, ht.2⟩ (.inl ⟨x, ht.1, xc.contact⟩)
  utrop [v, (g.same xc hx.2).w T x, xc.rate, early, g.rate, T.fast g.mem]

/-- Second boost forces a contact; first boost means there must have been
a change of partition by then. -/
lemma Boosts.not_quiet (boosts : T.Boosts) :
    ∃ s b, T.Touch s b ∧ ¬ T.Quiet s b := by
  obtain ⟨t, ht, high, last⟩ := boosts
  have l : t < T.hi := by
    rcases ht.2.eq_or_lt with e | l
    · rw [e] at last
      trop [T.speed_bound T.hi, last]
    exact l
  have : ∃ x ∈ Ioo t T.hi, T.Contact x := by
    by_contra! no
    obtain ⟨r, f⟩ := T.flight l (Icc_subset_Icc ht.1 le_rfl) no
    trop [last, f.end_rate]
  obtain ⟨b, hb, s, c⟩ := this
  exact ⟨s, b, c, fun g => by trop [high b ⟨hb.1.le, hb.2.le⟩, g.speed_limit]⟩

/-- With two boosts, we find a switch (including the prior separation). -/
public theorem Boosts.find (boosts : T.Boosts) : ∃ s a b, T.Switch s a b := by
  obtain ⟨r, t, rt, noisy⟩ := boosts.not_quiet
  obtain ⟨x, hx, ⟨s, sx⟩, fx⟩ := (T.contacts (show T.I ⊆ T.I from Subset.rfl)
    ⟨t, rt.mem, rt.contact⟩).1
  let good (r : Layout m) := Same r.sib s.sib
  -- First contact outside the partition of s.
  have outside : ∃ t ∈ T.I, ∃ p : {p // ¬ good p}, T.Touch p.val t := by
    by_contra h
    have all {r t} (c : T.Touch r t) : good r := by
      by_contra bad
      exact h ⟨t, c.mem, ⟨r, bad⟩, c⟩
    exact noisy ⟨rt, fun _ _ c _ => (all c).trans (all rt).symm⟩
  obtain ⟨b, hb, ⟨⟨q, qbad⟩, qb⟩, fb⟩ :=
    (T.endpoints Subset.rfl Subtype.val outside).1
  have before {p t} (c : T.Touch p t) (lt : t < b) : good p := by
    by_contra bad
    exact lt.not_ge (fb t c.mem ⟨⟨p, bad⟩, c⟩)
  -- Last contact in the partition up to b.
  have inside : ∃ y ∈ Icc T.lo b, ∃ p : {p // good p}, T.Touch p.val y :=
    ⟨x, ⟨hx.1, fx b hb qb.contact⟩, ⟨s, Same.refl _⟩, sx⟩
  obtain ⟨a, ha, ⟨⟨p, pg⟩, pa⟩, fa⟩ :=
    (T.endpoints (Icc_subset_Icc le_rfl hb.2) Subtype.val inside).2
  have bad_b {p} (c : T.Touch p b) (g : good p) : False :=
    qbad ((qb.groups.unique c.groups).trans g)
  have ab : a < b := ha.2.lt_of_ne (fun e => bad_b (e ▸ pa) pg)
  -- A flight with differing contacts.
  have no y (hy : y ∈ Ioo a b) (c : T.Contact y) : False := by
    obtain ⟨p, c⟩ := c
    exact hy.1.not_ge (fa y ⟨c.mem.1, hy.2.le⟩ ⟨⟨p, before c hy.2⟩, c⟩)
  obtain ⟨_, f⟩ := T.flight ab (Icc_subset_Icc ha.1 hb.2) no
  obtain ⟨r, g, ca, arr⟩ := f.two pa.contact qb.contact
    (fun _ c c' => bad_b c' (before c ab))
  have quiet : T.Quiet r a := ⟨ca, fun _ _ c le =>
    (before c (le.trans_lt ab)).trans (before ca ab).symm⟩
  exact ⟨r, a, b, g, ca, arr, fun _ ht big => quiet.stretch ht (.inr big)⟩

end Trail
end OAI.MathematicalPhysics.NewtonianGravity.One.Four
