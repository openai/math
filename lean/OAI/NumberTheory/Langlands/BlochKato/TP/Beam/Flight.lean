module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Beam
import OAI.NumberTheory.Langlands.Profile.Margin
import OAI.NumberTheory.Langlands.Profile.Continuous
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Flight of rectangle hooks

A rectangle with both sides of positive mass can be replicated as many times as desired,
taking disjoint translates on the right. Thus if its first side mass covers the coin,
we can pay the coin on the first side for each copy, and the union of the second sides
has arbitrarily large mass. Similarly exchanging sides.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Beam

noncomputable section
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

private theorem shift_nonneg {a : Anchor K} (ha : 0 ≤ a) (z) : 0 ≤ a.right z :=
  fun x => ha (x * z⁻¹)

private theorem loose {a b : Anchor K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z, a.right z ⊔ b = a.right z + b := by
  obtain ⟨A, hA⟩ := a.support_time
  obtain ⟨B, hB⟩ := b.support_time
  let z : TimeGroup K := (Multiplicative.ofAdd (A + B + 1), 1)
  refine ⟨z, Voice.ext (fun x => ?_)⟩
  change a (x * z⁻¹) ⊔ b x = a (x * z⁻¹) + b x
  by_cases h : b x = 0
  · rw [h, add_zero]
    exact sup_eq_left.mpr (ha _)
  have g : a (x * z⁻¹) = 0 := by
    by_contra g
    have l : -A ≤ x.1.toAdd + -(A + B + 1) := (abs_le.mp (hA _ g)).1
    linarith [(abs_le.mp (hB x h)).2]
  rw [g, zero_add]
  exact sup_eq_right.mpr (hb x)

theorem replicate {a : Anchor K} (ha : 0 ≤ a) (wa : 0 < Anchor.width a) (R : ℝ) :
    ∃ (s : Finset (TimeGroup K)) (h : s.Nonempty), R ≤ Anchor.width (s.sup' h a.right) := by
  have aux (n : ℕ) : ∃ (s : Finset (TimeGroup K)) (h : s.Nonempty),
      n * Anchor.width a ≤ Anchor.width (s.sup' h a.right) := by
    induction n with
    | zero =>
        refine ⟨{1}, Finset.singleton_nonempty _, ?_⟩
        simpa using wa.le
    | succ n ih =>
        obtain ⟨s, h, hs⟩ := ih
        have c : 0 ≤ s.sup' h a.right := by
          obtain ⟨z, hz⟩ := h
          exact le_trans (shift_nonneg ha z) (Finset.le_sup' _ hz)
        obtain ⟨z, hz⟩ := loose ha c
        refine ⟨insert z s, Finset.insert_nonempty _ _, ?_⟩
        rw [Finset.sup'_insert h, hz, map_add, Anchor.width_right, Nat.cast_succ]
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (R / Anchor.width a)
  obtain ⟨s, h, hs⟩ := aux n
  exact ⟨s, h, le_trans ((div_lt_iff₀ wa).mp hn).le hs⟩

structure Yard (q : LieQuotient K) where
  p : Profile q.G
  jordan : p.Jordan
  pos : 0 < p.mass

namespace Yard
variable {q : LieQuotient K} (y : Yard q)

def flag : Anchor K :=
  Anchor.ofProfile (y.p.pull q.proj) ((jordan_pull _).mpr y.jordan)
    (pull_onLevel _).cylindrical

theorem nonneg : 0 ≤ y.flag :=
  fun x => (y.p.pull q.proj).nonneg x

theorem width : Anchor.width y.flag = y.p.mass := by
  change (y.p.pull q.proj).mass = y.p.mass
  exact y.p.mass_pull _ q.proj_surjective

theorem wage (z) : Anchor.width (y.flag.right z) = y.p.mass := by
  rw [Anchor.width_right, width]

theorem shift (z) : 0 ≤ y.flag.right z := shift_nonneg y.nonneg z

theorem cost (z x) :
    y.flag.right z x =
    y.p.right (TimeGroup.map q.proj z) (TimeGroup.map q.proj x) := by
  rw [Profile.right_apply]
  change y.p (TimeGroup.map q.proj (x * z⁻¹)) = _
  rw [map_mul, map_inv]

theorem onLevel (z) : OnLevel q (y.flag.right z) := by
  intro x x' e
  rw [cost, cost, e]

theorem descend (z) :
    drop q (Anchor.profile (y.shift z)) = y.p.right (TimeGroup.map q.proj z) :=
  drop_eq (fun x => (y.cost z x).symm)


theorem replicate (R : ℝ) :
    ∃ (s : Finset (TimeGroup K)) (h : s.Nonempty), R ≤ Anchor.width (s.sup' h y.flag.right) :=
  Beam.replicate y.nonneg (y.width.symm ▸ y.pos) R

end Yard

def west : SupHom (Anchor K) (BigPole K) where
  toFun a := Pole.large (Pole.anchor a)
  map_sup' a b := by rw [Pole.anchor_sup, Pole.large_sup]

theorem mass_west (a : Anchor K) : (BigPole.piers K).mass (west a) = Anchor.width a := by
  rw [BigPole.piers_mass]
  exact (BigPole.poles_width_large _).trans (Pole.width_anchor a)

variable {E : GField} {f : Profile (LieQuotient.artin K E).G}

def east (y : Yard (LieQuotient.artin K E)) (z : TimeGroup K) : Shutters K :=
  Shutters.make (y.shift z) (y.onLevel z)

theorem depth_east (y : Yard (LieQuotient.artin K E)) (z : TimeGroup K) :
    Shutters.depth (east y z) = y.flag.right z :=
  Shutters.depth_make ..

def pair (x y : Yard (LieQuotient.artin K E)) (z : TimeGroup K) : BigPole K × Shutters K :=
  (west (x.flag.right z), east y z)

theorem seam {x y : Yard (LieQuotient.artin K E)} (xy : f.Rect x.p y.p) (z) :
    SeamHook _ f (pair x y z) := by
  refine ⟨_, x.shift z, x.onLevel z, rfl, ?_, ?_⟩
  · change OnLevel _ (Shutters.depth (east y z))
    rw [depth_east]
    exact y.onLevel z
  · have e : Anchor.profile (Shutters.nonneg (pair x y z).2) =
        Anchor.profile (y.shift z) := by
      ext t
      exact congrArg (fun a : Anchor K => a t) (depth_east y z)
    rw [e, x.descend, y.descend]
    exact xy.right _

theorem cast_of_rect {δ : ℝ} {a b x y : Yard (LieQuotient.artin K E)}
    (hab : f.Rect a.p b.p) (hxy : f.Rect x.p y.p)
    (ha : δ ≤ a.p.mass) (hy : δ ≤ y.p.mass) (R : ℝ) :
    ∃ h t, Cast (LieQuotient.artin K E) f δ R h t := by
  obtain ⟨s, sn, hs⟩ := b.replicate R
  obtain ⟨u, un, hu⟩ := x.replicate R
  refine ⟨s.image (pair a b), u.image (pair x y), ?_⟩
  constructor
  · rintro p (hp|hp)
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
      exact seam hab _
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
      exact seam hxy _
  · intro p hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    change δ ≤ (BigPole.piers K).mass (west _)
    rwa [mass_west, a.wage]

  · intro p hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    change (Shutters K).width (east y z) ≤ -δ
    rwa [le_neg, ← Shutters.width, depth_east, y.wage]
  · refine ⟨sn.image _, ?_⟩
    rw [le_neg, ← Shutters.width]
    apply le_trans hs
    apply Anchor.width_mono
    apply Finset.sup'_le
    intro z hz
    rw [← depth_east, Shutters.depth_le_depth]
    exact Finset.inf'_le Prod.snd (Finset.mem_image_of_mem (pair a b) hz)
  · refine ⟨un.image _, ?_⟩
    apply le_trans hu
    rw [← mass_west, map_finset_sup']
    apply (BigPole.piers K).mono_mass
    apply Finset.sup'_le
    intro z hz
    exact Finset.le_sup' Prod.fst (Finset.mem_image_of_mem (pair x y) hz)

open TimeGroup Filter _root_.MeasureTheory

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
private theorem triangle {q : LieQuotient K} {f : Profile q.G} (cf : Continuous f)
    {δ : ℝ} (pos : 0 < δ) (h : δ < f.mass) :
    ∃ x y : Yard q, f.Rect x.p y.p ∧ δ ≤ x.p.mass := by
  obtain ⟨p, m, close⟩ := Profile.exists_margin cf.lowerSemicontinuous (sub_pos.mpr h)
  rw [Profile.dist_of_le m.le] at close
  have wp : δ < p.mass := by linarith
  obtain ⟨e, epos, thick⟩ := m.uniform (p := 1) (fun y x => x * y⁻¹)
    (continuous_snd.mul continuous_fst.inv) (by funext; simp)
  obtain ⟨u, hu, op, one⟩ := mem_nhds_iff.mp thick
  obtain ⟨C, cp, lb⟩ := f.hasCompactSupport.exists_forall_le'
    continuous_scale.continuousOn (fun x _ => scale_pos x)
  obtain ⟨b, cb, su, bd, hit⟩ := Profile.exists_bump isCompact_singleton op
    (Set.singleton_subset_iff.mpr one) ⟨e * C, mul_nonneg epos.le cp.le⟩
  have b1 : 0 < b 1 := by
    rw [hit 1 rfl]
    exact mul_pos epos cp
  have bm : 0 < b.mass :=
    integral_pos_of_integrable_nonneg_nonzero cb b.integrable b.nonneg b1.ne'
  have rect : f.Rect p b := by
    intro x y hx hy
    have good : p x + e < f (x * y⁻¹) :=
      hu (su (subset_closure hy.ne')) x (subset_closure hx.ne')
    have fp : 0 < f (x * y⁻¹) := (add_pos hx epos).trans good
    have low : C ≤ scale (x * y⁻¹) := lb _ (subset_closure fp.ne')
    have high : b y ≤ e * scale (x * y⁻¹) :=
      (show b y ≤ e * C from bd y).trans (mul_le_mul_of_nonneg_left low epos.le)
    exact le_trans (add_le_add le_rfl ((div_le_iff₀ (scale_pos _)).mpr high)) good.le
  exact ⟨⟨p, .of_forall fun _ => m.continuous.continuousAt, pos.trans wp⟩,
    ⟨b, .of_forall fun _ => cb.continuousAt, bm⟩, rect, wp.le⟩

variable (K) in
theorem flight : Throw K := by
  intro E f cf δ pos wp mp R
  obtain ⟨a,b,left,ha⟩ := triangle cf pos wp
  have cd : Continuous f.dual := by
    rw [show (f.dual : _ → ℝ) = _ from funext f.dual_apply]
    exact (cf.comp continuous_inv).div continuous_scale (fun x => (scale_pos x).ne')
  rw [← Profile.mass_dual] at mp
  obtain ⟨y,x,right,hy⟩ := triangle cd pos mp
  exact cast_of_rect left (Profile.rect_dual.mp right) ha hy R

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Beam
