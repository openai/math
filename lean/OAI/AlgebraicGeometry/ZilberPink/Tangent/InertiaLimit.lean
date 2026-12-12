module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Rotation

/-!
Cyclotomic conjugacy in the path groupoid limit.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open scoped unitInterval
namespace Edge

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
  {E : Edge R W} {F : Edge R' W'}

open Filter _root_.Topology Site.FPath

variable [Current] [Algebra ℚ R] [IsNoetherianRing R]
  {x y : R →+* ℂ} {u v : W →+* ℂ} {a b : Ray E.A}

omit [Current] in lemma turn_zero (a : Ray W) : a.turn 0 = a := by
  apply Ray.ext
  · rfl
  simp [Ray.turn]

omit [Current] in lemma turn_add (a : Ray W) (k l : ℤ) : (a.turn k).turn l = a.turn (k+l) := by
  apply Ray.ext
  · rfl
  simp [Ray.turn,add_assoc]

omit [Current] [IsNoetherianRing R] in lemma tide_refl : tide (.refl _ : Route x x) = ocean (.id _) := by
  rw [ocean_id,tide,send_refl]

omit [Algebra ℚ R] [IsNoetherianRing R] in lemma up_congr {c d} (h : E.Runs a x u) (j : E.Runs b y v)
    (i : E.Runs c x u) (k : E.Runs d y v) (r : a = c) (s : b = d) (p : Route x y) :
    E.up h j p = E.up i k p := by cases r; cases s; rfl

lemma inertia_shift (h : E.Runs a x u) (k : ℤ) :
    E.up (h.turn k) (h.turn (k+1)) (.refl _) = E.inertia h := by
  have : Nonempty (R →+* ℂ) := ⟨x⟩
  rw [up_congr _ _ (h.turn k) ((h.turn 1).turn k) rfl (by rw [turn_add,add_comm k])]
  exact sound_unique (up_sound (h.pack.turn k) ((h.turn 1).pack.turn k) _)
    (fun e => (up_sound h.pack (h.turn 1).pack _ e).turn tide_refl rfl)

lemma inertia_pow (h : E.Runs a x u) (n : ℕ) :
    E.inertia h ^ n = E.up h (h.turn n) (.refl _) := by
  induction n with
  | zero =>
    rw [up_congr _ _ h h rfl (by rw [Nat.cast_zero,turn_zero]),up_refl,pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ',mul_def,ih,← inertia_shift h (n:ℤ),← up_trans,refl_trans]

omit [Current] in lemma flash_neg (e : ℕ+) (k : ℤ) :
    flash e (-k) = (flash e k)⁻¹ := by simp [flash,Puiseux.q,neg_div,Complex.exp_neg]

omit [Algebra ℚ R] [IsNoetherianRing R] in
private lemma settle [Nonempty (R →+* ℂ)] {T : Type*} {l : Filter T}
    (a b : E.RootDiagram) (p : Route a.x b.x) (r : Route a.u b.u) (f : T → Route b.u b.u)
    (h : ∀ e, ∀ᶠ i in l, Sound e a b p (r.trans (f i))) :
    Tendsto f l (𝓝 (r.symm.trans (E.up a.runs b.runs p))) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro q hq
  apply trans_injective r
  rw [trans_symm_cancel]
  refine sound_unique ?_ (up_sound a b p)
  intro e
  have hc : Continuous (fun w : Route b.u b.u => (p,r.trans w)) :=
    (continuous_const (y := p)).prodMk (continuous_trans.comp
      ((continuous_const (y := r)).prodMk continuous_id))
  exact ((Sound.closed e a b).preimage hc).mem_of_mapClusterPt hq (h e)

theorem inertia_limit {T : Type*} {l : Filter T}
    (h : E.Runs a x u) (j : E.Runs b y v) (p : Route x y)
    {ρ : ℂ →+* ℂ} (hp : tide p = ocean ρ) (n : T → ℕ)
    (hn : ∀ e, ∀ᶠ t in l, ρ (flash e 1) = flash e (n t)) :
    Tendsto (fun t => E.inertia j ^ n t) l
      (𝓝 ((E.up h j p).symm.trans ((E.inertia h).trans (E.up h j p)))) := by
  have : Nonempty (R →+* ℂ) := ⟨x⟩
  have hs : E.inertia h = E.up (h.turn (-1)) h (.refl _) := by
    rw [← inertia_shift h (-1)]
    exact up_congr _ _ _ _ rfl (by rw [neg_add_cancel,turn_zero]) _
  rw [hs,← up_trans,refl_trans]
  refine settle (h.turn (-1)).pack j.pack p (E.up h j p) (fun t => E.inertia j ^ n t) ?_
  intro e
  filter_upwards [hn e] with t ht
  change Sound e (h.turn (-1)).pack j.pack p ((E.up h j p).trans (E.inertia j ^ n t))
  erw [inertia_pow,← E.up_trans h j (j.turn _),trans_refl]
  have swap {d} (k : E.Runs d y v) (eq : d = b) (w : Route u v)
      (hw : Sound e (h.turn (-1)).pack k.pack p w) :
      Sound e (h.turn (-1)).pack j.pack p w := by cases eq; exact hw
  exact swap ((j.turn (n t)).turn (-(n t:ℤ))) (by rw [turn_add,add_neg_cancel,turn_zero]) _
    ((up_sound h.pack (j.turn (n t)).pack p e).turn (k := -1) (l := -(n t:ℤ)) hp
      (by rw [flash_neg,flash_neg,map_inv₀,ht]))

end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
