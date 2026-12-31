module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TaylorTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# Boosted jets of ray maps

Propagate positive-order jets through a bay despite caustics on either
side, using virtual seam projections on the two sides of a wave and
inserting the impulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Bichar Ultra Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

section Boost

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def inc (ε : ℝ) (f : E → F) (x : E) (y : E) :=
  ε⁻¹ • (f (x + ε • y) - f x)

lemma inc_zero (ε : ℝ) (f : E → F) (x : E) : inc ε f x 0 = 0 := by
  simp [inc]

lemma inc_comp {ε : ℝ} (h : ε ≠ 0) (f : E → F) (g : F → G) (x y : E) :
    inc ε g (f x) (inc ε f x y) = inc ε (fun z => g (f z)) x y := by
  rw [inc, inc, smul_inv_smul₀ h, add_sub_cancel, inc]

structure Boost (n : ℕ) (ε : Hy ℝ) (f : Hy (E → F)) (x : Hy E) (D : E → F) : Prop where
  ne : Ev (ε ≠ 0)
  jet : TendsJet n uf (fun _ => inc ε f x) (fun _ => 0) D 0

namespace Boost
open SmoothBranching.Extensions

variable {n : ℕ} {ε : Hy ℝ} {f f' : Hy (E → F)} {x : Hy E} {D D' : E → F}

lemma linear {φ : E → F} {a : E} (h : TendsJet n uf @f @x φ a)
    (sm : Near (𝓝 0) ε) (ne : Ev (ε ≠ 0)) :
    Boost n ε f x (fderiv ℝ φ a) :=
  ⟨ne, h.zoom sm ne⟩

lemma of_le (h : Boost n ε f x D) {m : ℕ} (le : m ≤ n) : Boost m ε f x D :=
  ⟨h.ne, h.jet.of_le le⟩

lemma zero (h : Boost n ε f x D) : D 0 = 0 :=
  Near.eq_of_const h.jet.tendsto (.of_forall (inc_zero ..))

lemma congr (h : Boost n ε f x D) (eq : Ev (f =ᶠ[𝓝 x] f')) : Boost n ε f' x D := by
  refine ⟨h.ne, h.jet.congr ?_ .rfl⟩
  filter_upwards [eq] with i hi
  have ht : Tendsto (fun y => x + ε • y) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.add ((tendsto_const_nhds (x := ε)).smul
      (tendsto_id (x := 𝓝 (0 : E))))
  filter_upwards [ht.eventually hi] with y hy
  rw [inc, hy, hi.eq_of_nhds, inc]

lemma congr_point (h : Boost n ε f x D) {y : Hy E} (eq : Ev (x = y)) : Boost n ε f y D := by
  refine ⟨h.ne, h.jet.congr ?_ .rfl⟩
  filter_upwards [eq] with i hi
  rw [hi]

lemma andThen {g : Hy (F → G)} {Dg : F → G}
    (h : Boost n ε f x D) (hg : Boost n ε g (f x) Dg) :
    Boost n ε (fun z => g (f z)) x (fun z => Dg (D z)) := by
  have hh := h.jet.andThen (hg.jet.congr_point
    (.of_forall fun _ => (inc_zero ..).symm) h.zero.symm)
  exact ⟨h.ne, hh.congr (h.ne.mono fun hi => Eventually.of_forall (inc_comp hi _ _ _)) .rfl⟩

lemma pull [CompleteSpace E] {g : Hy (F → G)} {Dg : F → G}
    (h : Boost n ε f x D) (hn : 1 ≤ n) (hd : (fderiv ℝ D 0).IsInvertible)
    (hc : Boost n ε (fun z => g (f z)) x (fun z => Dg (D z))) :
    Boost n ε g (f x) Dg := by
  refine ⟨h.ne, ?_⟩
  refine (h.jet.pull hn hd ?_).congr_point (.of_forall fun _ => inc_zero ..) h.zero
  refine hc.jet.congr ?_ .rfl
  filter_upwards [h.ne] with i hi
  exact Eventually.of_forall fun _ => (inc_comp hi ..).symm

lemma prodMk {g : Hy (E → G)} {Dg : E → G} (h : Boost n ε f x D) (hg : Boost n ε g x Dg) :
    Boost n ε (fun z => (f z, g z)) x (fun z => (D z, Dg z)) :=
  ⟨h.ne, h.jet.prodMk hg.jet⟩

lemma fst {f : Hy (E → F × G)} {D : E → F × G} (h : Boost n ε f x D) :
    Boost n ε (fun z => (f z).1) x (fun z => (D z).1) := ⟨h.ne, h.jet.fst⟩

lemma snd {f : Hy (E → F × G)} {D : E → F × G} (h : Boost n ε f x D) :
    Boost n ε (fun z => (f z).2) x (fun z => (D z).2) := ⟨h.ne, h.jet.snd⟩

lemma affine (ne : Ev (ε ≠ 0)) (L : E →L[ℝ] F) (c : Hy F) :
    Boost n ε (fun z => c + L z) x L := by
  refine ⟨ne, (L.contDiff.contDiffAt.tendsJet tendsto_const_nhds).congr ?_ .rfl⟩
  filter_upwards [ne] with i hi
  exact Eventually.of_forall fun _ => by
    rw [inc, add_sub_add_left_eq_sub, map_add, map_smul, add_sub_cancel_left, inv_smul_smul₀ hi]

lemma id (ne : Ev (ε ≠ 0)) : Boost n ε (fun z => z) x (fun z => z) := by
  simpa only [zero_add] using!
    affine (n := n) (x := x) ne (ContinuousLinearMap.id ℝ E) 0

lemma smul (h : Boost n ε f x D) {r : Hy ℝ} {r₀ : ℝ} (hr : Near (𝓝 r₀) r) :
    Boost n ε (fun z => r • f z) x (fun z => r₀ • D z) := by
  refine ⟨h.ne, ((TendsJet.const hr).smul h.jet).congr ?_ .rfl⟩
  exact .of_forall fun _ => Eventually.of_forall fun _ => by
    simp only [inc]
    rw [← smul_sub, smul_comm]

lemma change_of_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Hy ((ι → ℝ) → F)} {x : Hy (ι → ℝ)} {D D' : (ι → ℝ) → F}
    (h : Boost n ε f x D) (hc : ContDiffAt ℝ n D' 0)
    (he : Taylor.cut n D = Taylor.cut n D') : Boost n ε f x D' :=
  ⟨h.ne, h.jet.congr_cut h.jet.eventually_cd hc (.of_forall fun _ => rfl) he⟩

lemma plus_error (h : Boost n ε f x D)
    (hd : TendsJet n uf (fun _ y => ε⁻¹ • (f' (x + ε • y) - f (x + ε • y)))
      (fun _ => 0) D' 0)
    (hz : D' 0 = 0) : Boost n ε f' x (fun z => D z + D' z) := by
  refine ⟨h.ne, ((h.jet.add hd).sub (TendsJet.const hd.tendsto)).congr ?_ ?_⟩
  · exact .of_forall fun _ => Eventually.of_forall fun _ => by
      simp only [inc, smul_zero, add_zero, ← smul_add, ← smul_sub]
      congr 1
      abel
  · simp only [hz, sub_zero]
    rfl

lemma ev_cd (h : Boost n ε f x D) : Ev (ContDiffAt ℝ n f x) := by
  filter_upwards [h.jet.eventually_cd, h.ne] with i hi he
  have hc : ContDiffAt ℝ n (fun z => inc ε f x (ε⁻¹ • (z - x))) x :=
    ContDiffAt.comp (f := fun z => ε⁻¹ • (z - x)) x (by simpa using hi)
      ((contDiffAt_id.sub contDiffAt_const).const_smul _)
  exact ((hc.const_smul ε).add (contDiffAt_const (c := f x))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => by
      simp only
      rw [inc, smul_inv_smul₀ he, smul_inv_smul₀ he, add_sub_cancel, sub_add_cancel])

lemma fderiv_near (h : Boost n ε f x D) (hn : 1 ≤ n) :
    Near (𝓝 (fderiv ℝ D 0)) (fderiv ℝ f x) := by
  refine Near.congr (h.jet.tendsto_fderiv hn) ?_
  filter_upwards [h.ev_cd, h.ne] with i hi he
  have hf : DifferentiableAt ℝ f (x + ε • 0) := by
    rw [smul_zero, add_zero]
    exact hi.differentiableAt (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))
  have hd := ((hf.hasFDerivAt.comp (f := fun z => x + ε • z) 0
    (((hasFDerivAt_id _).const_smul ε).const_add x)).sub_const (f x)).const_smul ε⁻¹
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, inv_smul_smul₀ he,
    smul_zero, add_zero] at hd
  exact hd.fderiv

lemma ev_inv [CompleteSpace E] (h : Boost n ε f x D) (hn : 1 ≤ n)
    (hd : (fderiv ℝ D 0).IsInvertible) : Ev (fderiv ℝ f x).IsInvertible :=
  (h.fderiv_near hn).open ContinuousLinearEquiv.isOpen hd

end Boost
end Boost

section Ray

variable {J : ℕ} {U hot : Set (V 4)} {ε : Hy ℝ} {g₀ : Met} {g G : Hy Met}
  {s₀ t₀ : ℝ} {s t : Hy ℝ} {e₀ : Phase} {e : Hy Phase}

lemma lives_ev (h : Lite uf @g g₀ U) (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e)
    (ht : Near (𝓝 t₀) t) (hm : Through g₀ U s₀ e₀ t₀) : Ev (Lives g s e t) :=
  (hs.prodMk (he.prodMk ht)).index_pair.ev (h.lives _ hm)

lemma ray_near (h : Lite uf @g g₀ U) (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e)
    (ht : Near (𝓝 t₀) t) (hm : Through g₀ U s₀ e₀ t₀) :
    Near (𝓝 (ray g₀ s₀ e₀ t₀)) (ray g s e t) := by
  have n := (h.flow (s₀, e₀, t₀) hm).near (hs.prodMk (he.prodMk ht))
  exact n

namespace Waves

variable (W : Waves J U hot ε g₀ g G)
include W

lemma ne : Ev (ε ≠ 0) := W.pos.mono fun h => ne_of_gt h

lemma bg_ray (hm : Through g₀ U s₀ e₀ t₀) :
    TendsCAt J uf (fun _ => inputs (ray g)) (inputs (ray g₀)) (s₀, e₀, t₀) := by
  have h := (hm.lives.tends (k := J + 1) (by simp) (by simp)
    (fun u hu => by
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using!
        W.bg _ (hm.mem u hu))
    (fun u hu => W.bg_lite.eventually_regular _ (hm.mem u hu))).1
  exact h.of_le (by simp)

lemma bg_boost (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e)
    (ht : Near (𝓝 t₀) t) (hm : Through g₀ U s₀ e₀ t₀) :
    Boost J ε (fun y => ray g s y t) e (phaseD (ray g₀) s₀ e₀ t₀) :=
  Boost.linear (((TendsJet.const hs).prodMk ((TendsJet.id he).prodMk
    (TendsJet.const ht))).post_family (W.bg_ray hm)) W.small W.ne

lemma away_boost (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e)
    (ht : Near (𝓝 t₀) t) (hm : Through g₀ (U \ hot) s₀ e₀ t₀) :
    Boost J ε (fun y => ray G s y t) e (phaseD (ray g₀) s₀ e₀ t₀) := by
  simpa only [add_zero] using (W.bg_boost hs he ht (hm.mono sdiff_subset)).plus_error
    (f' := fun y => ray G s y t)
    ((W.away_ray hs he ht hm 0).tendsJet tendsto_const_nhds) rfl

end Waves

/-- Linearized flow along one fixed ray, between variable intermediate times. -/
def travel (g : Met) (r : ℝ) (c : Phase) (s t : ℝ) : Phase →L[ℝ] Phase :=
  phaseD (ray g) s (ray g r c s) t

lemma travel_travel {r a b c : ℝ} (ha : Lives g₀ r e₀ a) (hb : Lives g₀ r e₀ b)
    (hc : Lives g₀ r e₀ c) (y : Phase) :
    travel g₀ r e₀ b c (travel g₀ r e₀ a b y) = travel g₀ r e₀ a c y := by
  have h := (ha.changeStart hb).comp_phaseD (ha.changeStart hc)
  rw [ha.comp hb] at h
  exact congrArg (fun L : Phase →L[ℝ] Phase => L y) h

lemma travel_self (g : Met) (r : ℝ) (c : Phase) (s : ℝ) (y : Phase) :
    travel g r c s s y = y := by
  simp [travel, phaseD]

def shear (I : V 3 → V 3) (e : Phase) : Phase :=
  (e.1, e.2 + I e.1)

variable {r : ℝ} {c : Phase}

lemma ray_near_along (h : Lite uf @g g₀ U)
    (ls : Through g₀ U r c s₀) (lt : Through g₀ U r c t₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 (ray g₀ r c s₀)) e) (ht : Near (𝓝 t₀) t) :
    Near (𝓝 (ray g₀ r c t₀)) (ray g s e t) := by
  rw [← ls.lives.comp lt.lives]
  exact ray_near h hs he ht (ls.changeStart lt)

lemma split_ev (h : Lite uf @g g₀ U)
    (ls : Through g₀ U r c s₀) (lt : Through g₀ U r c t₀) {a₀ : ℝ}
    (la : Through g₀ U r c a₀) {a : Hy ℝ}
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 (ray g₀ r c s₀)) e)
    (ht : Near (𝓝 t₀) t) (ha : Near (𝓝 a₀) a) :
    Ev ((fun y => ray g a (ray g s y a) t) =ᶠ[𝓝 e] fun y => ray g s y t) := by
  filter_upwards [lives_ev h hs he ha (ls.changeStart la),
    lives_ev h hs he ht (ls.changeStart lt)] with i ha ht
  filter_upwards [ha.eventually_phase, ht.eventually_phase] with y ha ht using ha.comp ht

lemma clear_along {bad : Set (V 4)}
    (ls : Through g₀ U r c s₀) (lt : Through g₀ U r c t₀)
    (hc : ∀ u ∈ uIcc s₀ t₀, event g₀ r c u ∉ bad) :
    Through g₀ (U \ bad) s₀ (ray g₀ r c s₀) t₀ := by
  have h := ls.changeStart lt
  refine ⟨h.lives, fun u hu => ⟨h.mem u hu, ?_⟩⟩
  rw [ls.lives.comp (ls.trans (h.sub hu)).lives]
  exact hc u hu

lemma continuous_ray {g : Met} (h : Lives g s₀ e₀ t₀) :
    ContinuousAt (fun y => ray g s₀ y t₀) e₀ :=
  (cd_phase h.cd1).continuousAt

variable {a₀ : ℝ} {a : Hy ℝ}

/-- Devirtualize a passage profile. -/
lemma passage_germ (h : Lite uf @G g₀ U) (b : Lite uf @g g₀ U)
    (ls : Through g₀ U r c s₀) (lt : Through g₀ U r c t₀)
    (la : Through g₀ U r c a₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 (ray g₀ r c s₀)) e)
    (ht : Near (𝓝 t₀) t) (ha : Near (𝓝 a₀) a) :
    Ev ((fun y => ray g a (passage g G a s t (ray g s y a)) t)
      =ᶠ[𝓝 e] fun y => ray G s y t) := by
  filter_upwards [lives_ev h hs he ht (ls.changeStart lt),
    lives_ev b hs he ha (ls.changeStart la),
    lives_ev b ht (ray_near_along h ls lt hs he ht) ha (lt.changeStart la)] with i l x y
  filter_upwards [x.eventually_phase, (continuous_ray l).eventually y.eventually_phase]
    with z x y
  rw [passage, x.back, y.back]

lemma Waves.passage_boost (W : Waves J U hot ε g₀ g G)
    (ls : Through g₀ U r c s₀) (lt : Through g₀ U r c t₀)
    (la : Through g₀ U r c a₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 (ray g₀ r c s₀)) e)
    (ht : Near (𝓝 t₀) t) (ha : Near (𝓝 a₀) a)
    {D : Phase → Phase}
    (k : Boost J ε (passage g G a s t) (ray g s e a) D) :
    Boost J ε (fun y => ray G s y t) e
      (fun y => travel g₀ r c a₀ t₀ (D (travel g₀ r c s₀ a₀ y))) := by
  have hin := ray_near_along W.bg_lite ls la hs he ha
  have hout : Near (𝓝 (ray g₀ r c a₀)) (passage g G a s t (ray g s e a)) :=
    ray_near_along W.bg_lite lt la ht (ray_near_along W.lite ls lt hs
      (ray_near_along W.bg_lite la ls ha hin hs) ht) ha
  exact (((W.bg_boost hs he ha (ls.changeStart la)).andThen k).andThen
    (W.bg_boost ha hout ht (la.changeStart lt))).congr
    (passage_germ W.lite W.bg_lite ls lt la hs he ht ha)

lemma half_between {σ : Half} (hl : σ.sign * s₀ < σ.sign * a₀)
    (hr : σ.sign * a₀ < σ.sign * t₀) : a₀ ∈ uIcc s₀ t₀ := by
  cases σ <;> simp [Half.sign] at hl hr <;> rw [mem_uIcc] <;>
    exact (by first | exact Or.inl ⟨hl.le, hr.le⟩ | exact Or.inr ⟨hr.le, hl.le⟩)

/-- The insertion rule for an aimed flight across one pulse.
Take `a₀` the site time and `I` the impulse function. -/
lemma Kick.boost {v₀ : Vertex} {v : Hy Vertex} {φ : V 3 → V 4 → ℝ}
    (k : Kick J U hot ε g₀ g G v₀ v φ)
    (ls : Through g₀ U r c s₀) (lt : Through g₀ U r c t₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 (ray g₀ r c s₀)) e)
    (ht : Near (𝓝 t₀) t)
    (ha : v₀.x 0 = a₀) {σ : Half}
    (hl : σ.sign * s₀ < σ.sign * a₀)
    (hr : σ.sign * a₀ < σ.sign * t₀)
    (hc : ∀ u ∈ uIcc s₀ t₀, event g₀ r c u ∈ hot → event g₀ r c u = v₀.x)
    (aim : Ev ((ray g s e (v.x 0)).1 = sp v.x))
    {μ : ℝ} {n : V 3} (hm : 0 < μ) (hn : rad n = 1)
    (hp : (ray g₀ r c a₀).2 = μ • sp (v₀.k n))
    {I : V 3 → V 3} (heq : impulse v₀ φ σ μ n (some 0) = I) (hz : I 0 = 0) :
    Boost J ε (fun y => ray G s y t) e
      (fun y => travel g₀ r c a₀ t₀ (shear I (travel g₀ r c s₀ a₀ y))) := by
  subst a₀
  have hv := (k.site.map_nhds Vertex.continuous_x.continuousAt).apply 0
  have ha := half_between hl hr
  have la := ls.trans ((ls.changeStart lt).sub ha)
  refine k.toWaves.passage_boost ls lt la hs he ht hv ?_
  have spn : Span g₀ U hot v₀.x σ s₀ t₀ (ray g₀ r c (v₀.x 0)) :=
    ⟨hl, hr,
     clear_along la ls fun u hu h => h.2 (hc u (uIcc_subset_uIcc ha left_mem_uIcc hu) h.1),
     clear_along la lt fun u hu h => h.2 (hc u (uIcc_subset_uIcc_right ha hu) h.1)⟩
  have off : Offset (ε⁻¹ • ((ray g s e (v.x 0)).1 - sp v.x)) (some 0) := by
    refine (Near.const 0).congr ?_
    filter_upwards [aim] with i hi
    rw [hi, sub_self, smul_zero]
  have j := (k.rule hs ht (ray_near_along k.bg_lite ls la hs he hv)
    spn hm hn hp off 0).tendsJet tendsto_const_nhds
  rw [heq] at j
  have hs : shear I = fun y => y + (0, I y.1) :=
    funext fun _ => Prod.ext (add_zero _).symm rfl
  rw [hs]
  exact (Boost.id k.toWaves.ne).plus_error j (Prod.ext rfl hz)

variable {m₀ b₀ : ℝ} {m : Hy ℝ}

lemma Boost.tandem {P Q : Phase → Phase}
    (h : Lite uf @G g₀ U)
    (ls : Through g₀ U r c s₀) (lm : Through g₀ U r c m₀) (lt : Through g₀ U r c t₀)
    (la : Lives g₀ r c a₀) (lb : Lives g₀ r c b₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 (ray g₀ r c s₀)) e)
    (hm : Near (𝓝 m₀) m) (ht : Near (𝓝 t₀) t)
    (hp : Boost J ε (fun y => ray G s y m) e
      (fun y => travel g₀ r c a₀ m₀ (P (travel g₀ r c s₀ a₀ y))))
    (hq : Boost J ε (fun y => ray G m y t) (ray G s e m)
      (fun y => travel g₀ r c b₀ t₀ (Q (travel g₀ r c m₀ b₀ y)))) :
    Boost J ε (fun y => ray G s y t) e
      (fun y => travel g₀ r c b₀ t₀ (Q (travel g₀ r c a₀ b₀ (P (travel g₀ r c s₀ a₀ y))))) := by
  simpa only [travel_travel la lm.lives lb] using
    (hp.andThen hq).congr (split_ev h ls lt lm hs he ht hm)

lemma Waves.cd_away (W : Waves J U hot ε g₀ g G) (hJ : 1 ≤ J) {z : V 4}
    (hz : z ∈ U \ hot) : TendsCAt 1 uf @G g₀ z := by
  rw [← Nat.cast_one]
  have b : TendsCAt (J : ℕ∞ω) uf @g g₀ z :=
    (W.bg z hz.1).of_le (Nat.cast_le.mpr (by omega))
  have c := b.contDiffAt.of_le (Nat.cast_le.mpr hJ)
  refine .of_near_jet c (fun x hx => ?_)
  have B : Boost J ε G x (fderiv ℝ g₀ z) := by
    simpa only [add_zero] using! (Boost.linear (b.tendsJet hx) W.small W.ne).plus_error
      (f' := G) ((W.away_metric hx hz 0).tendsJet tendsto_const_nhds) rfl
  have d : Near (𝓝 (fderiv ℝ g₀ z)) (fderiv ℝ G x) := by
    have d := B.fderiv_near hJ
    erw [ContinuousLinearMap.fderiv] at d
    exact d
  have e := (B.of_le hJ).ev_cd
  have j : TendsJet 1 uf @G @x g₀ z := .succ ((W.lite.metric z hz.1).near hx)
    e c (.zero d (e.mono fun h => h.fderiv_right (by simp)) (c.fderiv_right (by simp)))
  exact ⟨e, fun _ hk => j.iter _ (Nat.cast_le.mp hk)⟩

end Ray

section Graph

variable {n : ℕ} {ε : Hy ℝ} {Y : Hy (V 3 → Phase)} {q : V 3 → V 3}

/-- Output graph, parameterized at boosted scale. `q` is the target spatial
momentum (increment, possibly nonlinear). `Y` parameterizes actual output
states on a slice through the event. -/
structure GraphBoost (n : ℕ) (ε : Hy ℝ) (Y : Hy (V 3 → Phase)) (q : V 3 → V 3) : Prop where
  ord : 1 ≤ n
  cd : ContDiffAt ℝ n q 0
  model : ∃ X : V 3 → V 3, (fderiv ℝ X 0).IsInvertible ∧
    Boost n ε Y 0 (fun y => (X y, q (X y)))

namespace GraphBoost

lemma of_jet {D : V 3 → Phase} (hn : 1 ≤ n) (hc : ContDiffAt ℝ n q 0)
    (B : Boost n ε Y 0 D) (hd : (fderiv ℝ (fun y => (D y).1) 0).IsInvertible)
    (hj : Taylor.cut n (fun y => (D y).2) = Taylor.cut n (fun y => q (D y).1)) :
    GraphBoost n ε Y q := by
  refine ⟨hn, hc, _, hd, B.fst.prodMk (B.snd.change_of_cut ?_ hj)⟩
  exact ContDiffAt.comp (f := fun y => (D y).1) 0 (by simpa [B.zero]) B.fst.jet.cd

variable (h : GraphBoost n ε Y q)
include h

lemma ev_cd : Ev (ContDiffAt ℝ n Y 0) := by
  obtain ⟨_, _, B⟩ := h.model
  exact B.ev_cd

lemma ev_inv : Ev (fderiv ℝ (fun y => (Y y).1) 0).IsInvertible := by
  obtain ⟨_, hd, B⟩ := h.model
  exact B.fst.ev_inv h.ord hd

/-- The phase gradient boost, now as a function of output position. -/
lemma read {p : Hy (V 3 → V 3)} (he : Ev (∀ᶠ y in 𝓝 0, (Y y).2 = p (Y y).1)) :
    Boost n ε p (Y 0).1 q := by
  obtain ⟨_, hd, B⟩ := h.model
  exact B.fst.pull h.ord hd (B.snd.congr he)

/-- Visibility derivative after an additional projection, e.g. after
a flight to horizon crossing. -/
lemma project {p : Hy (Phase → V 3)} {L : Phase →L[ℝ] V 3}
    (b : Boost n ε p (Y 0) L)
    (hi : (L.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ q 0))).IsInvertible) :
    Ev (fderiv ℝ (fun y => p (Y y)) 0).IsInvertible := by
  obtain ⟨X, hd, B⟩ := h.model
  refine (B.andThen b).ev_inv h.ord ?_
  have hn : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt h.ord)
  have q' := (h.cd.differentiableAt hn).hasFDerivAt
  have X' : DifferentiableAt ℝ X 0 := B.fst.jet.cd.differentiableAt hn
  have x0 : X 0 = 0 := B.fst.zero
  have q' : HasFDerivAt q (fderiv ℝ q 0) (X 0) := by rwa [x0]
  have l := L.hasFDerivAt.comp (X 0) ((hasFDerivAt_id _).prodMk q')
  erw [(l.comp 0 X'.hasFDerivAt).fderiv]
  exact hi.comp hd

end GraphBoost
end Graph

section Capture

variable {n : ℕ} {ε : Hy ℝ}

/-- Parametrization of entry states on some absolute slice s, perhaps an
echo of slice 0. The position parameter need not be actual position: for a
virtual seam this is chosen in the background. Keep e.g. pulse scale times
and the slot phase speed inside the parametrization.

For any converging probe parameter in an open cone, we normally know these
properties about entry parametrizations. -/
structure Entry (n : ℕ) (ε : Hy ℝ)
    (A₀ : V 3 → Phase) (A : Hy (V 3 → Phase)) (q₀ : V 3) (q : Hy (V 3)) : Prop where
  values : Near (𝓝 (A₀ q₀)) (A q)
  diff : DifferentiableAt ℝ A₀ q₀
  boost : Boost n ε A q (fderiv ℝ A₀ q₀)

lemma Entry.mk_load {p₀ : V 3 → V 3} {p : Hy (V 3 → V 3)} {q₀ : V 3} {q : Hy (V 3)}
    (hq : Near (𝓝 q₀) q) (hp : Near (𝓝 (p₀ q₀)) (p q))
    (hd : DifferentiableAt ℝ p₀ q₀) (hb : Boost n ε p q (fderiv ℝ p₀ q₀)) :
    Entry n ε (fun z => (z, p₀ z)) (fun z => (z, p z)) q₀ q := by
  have d := (hasFDerivAt_id _).prodMk hd.hasFDerivAt
  refine ⟨hq.prodMk hp, d.differentiableAt, ?_⟩
  erw [d.fderiv]
  exact (Boost.id hb.ne).prodMk hb

variable {A₀ : V 3 → Phase} {A : Hy (V 3 → Phase)}
  {q₀ : V 3} {q : Hy (V 3)}

lemma Entry.rescale (h : Entry n ε A₀ A q₀ q) {r₀ : ℝ} {r : Hy ℝ}
    (hr : Near (𝓝 r₀) r) :
    Entry n ε (fun z => rescale r₀ (A₀ z)) (fun z => rescale r (A z)) q₀ q := by
  have d := h.diff.hasFDerivAt
  have d := d.fst.prodMk (d.snd.const_smul r₀)
  refine ⟨h.values.fst.prodMk (hr.smul h.values.snd), d.differentiableAt, ?_⟩
  erw [d.fderiv]
  exact h.boost.fst.prodMk (h.boost.snd.smul hr)

variable {g₀ : Met} {s₀ t₀ : ℝ}

lemma Entry.background {J : ℕ} {U hot : Set (V 4)} {g G : Hy Met}
    (h : Entry n ε A₀ A q₀ q) (W : Waves J U hot ε g₀ g G) (hn : n ≤ J)
    {s t : Hy ℝ} (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hm : Through g₀ U s₀ (A₀ q₀) t₀) :
    Entry n ε (fun z => ray g₀ s₀ (A₀ z) t₀) (fun z => ray g s (A z) t) q₀ q := by
  have d := (phaseD_deriv hm.lives.cd1).comp _ h.diff.hasFDerivAt
  refine ⟨ray_near W.bg_lite hs h.values ht hm, d.differentiableAt, ?_⟩
  erw [d.fderiv]
  exact h.boost.andThen ((W.bg_boost hs h.values ht hm).of_le hn)

/-- For the limiting Base pointer, suppose varying the desired uncoupled
output position by `y` gives ray with momentum `p y` here, entering with
parameter `Q y`. Precompose entry parametrization with the *linear* change
given by this pointer derivative; this aligns boosts exactly with the output
coordinates of the limiting background. -/
lemma Entry.captured (h : Entry n ε A₀ A q₀ q)
    {c : Phase} {p Q : V 3 → V 3}
    (hp : DifferentiableAt ℝ p 0) (hp0 : p 0 = c.2)
    (hQ : DifferentiableAt ℝ Q 0) (hQ0 : Q 0 = q₀)
    (hl : Lives g₀ t₀ c s₀)
    (hc : ∀ᶠ y in 𝓝 0, A₀ (Q y) = ray g₀ t₀ (c.1 + y, p y) s₀) :
    Boost n ε (fun y => A (q + fderiv ℝ Q 0 y)) 0
      (fun y => travel g₀ t₀ c t₀ s₀ (y, fderiv ℝ p 0 y)) := by
  subst q₀
  have d : HasFDerivAt (fun y => ray g₀ t₀ y s₀)
      (travel g₀ t₀ c t₀ s₀) (c.1 + 0, p 0) := by
    rw [hp0, add_zero, Prod.mk.eta, travel, ray_self]
    exact phaseD_deriv hl.cd1
  have d := d.comp 0 (((hasFDerivAt_id _).const_add _).prodMk hp.hasFDerivAt)
  have he := (d.congr_of_eventuallyEq hc).unique (h.diff.hasFDerivAt.comp 0 hQ.hasFDerivAt)
  have v : (fun y => travel g₀ t₀ c t₀ s₀ (y, fderiv ℝ p 0 y)) =
      (fun y => fderiv ℝ A₀ (Q 0) (fderiv ℝ Q 0 y)) :=
    congrArg (fun L : V 3 →L[ℝ] Phase => (L : V 3 → Phase)) he
  rw [v]
  exact (Boost.affine h.boost.ne _ q).andThen
    (h.boost.congr_point (.of_forall (by simp)))

end Capture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak
