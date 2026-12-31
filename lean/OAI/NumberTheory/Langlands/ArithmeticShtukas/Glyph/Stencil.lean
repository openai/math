module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Serial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim.Cash
public import OAI.NumberTheory.Langlands.Price.MultiPullAPI
public import OAI.NumberTheory.Langlands.Recording.HasReadPerm.ReadPermAPI
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Abundance

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-!
# Luminous binding

Multipull tariffs and palette Lyres cast on a solvent stage.
-/

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L} {c : Cup r}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

variable {l : Lyre p c} {H : Form c}

lemma form [Price.MultiPullAPI] (c : Cup r) : Nonempty (Form c) :=
  Price.MultiPullAPI.hub ..

/-- Existence of the payment sheet, independent of labels. -/
lemma bind [Price.MultiPullAPI] (H : Form c) (h : c.Clear)
    (d : ∀ t : Zone F, (r.o.price t).DirectComplete) :
    ∃ b : Binder H, b.Embossed := by
  choose pay left right cond using fun t =>
    Price.MultiPullAPI.pull H (h.pin t) (fun _ => h.upgrade t)
  refine ⟨⟨pay⟩,left,right,?_⟩
  exact fun t => cond t (h.completeC t).directComplete
    (fun _ => d t) (fun _ => (h.completeP t).directComplete)

/-- Recharging and playback at the central price. -/
structure Binder.Solvent (b : Binder H) : Prop where
  recharge : Reclaim.Recharge.{0} (r.o.price (hue F I)) (c.priceP (hue F I)) c.d.h
  playback : Reclaim.Playback (c.priceC (hue F I)) (b.pay (hue F I)) H.p.h

omit [Serre.Available] in
lemma reflects {C D : TriCat.{0}} {P : Price C} {Q : Price D} {T : D ⥤ C}
    (h : Reclaim.Playback P Q T) : Bill.Reflects Q P T := by
  rintro f ⟨a,k,m⟩ x y u e ε pos
  obtain ⟨w,⟨g,d⟩,t,r⟩ := h f k a m u (x-ε) x y (y+ε) ε e (by linarith)
    (by linarith) pos
  exact ⟨w, ⟨fun _ lt => Q.high_mono g lt.le,d⟩, r.le,t.le⟩

omit [Serre.Available] in
lemma lighting {X : Bill.Cast} {G : Grid}
    (d : ∀ t, (X.H.P t).Display (X.C.P t) X.left)
    (h : LensLaw G X.C) : X.Light G := by
  refine ⟨h, ?_⟩
  refine ⟨h.integral, fun x y => h.split x y, fun n => ?_, fun n j => ?_,
    fun n _ _ v => h.low n ((d _).low v),
    fun i _ _ v => h.ge i ((d _).ge_iff.mpr v)⟩
  · exact (d I).exact.comp (h.exact n)
  · obtain ⟨k,p,m⟩ := h.mass n j
    refine ⟨k,p,fun v => ?_⟩
    rw [← (d _).mass]
    exact m (X.left.obj v)

lemma divide (a : Fonts c) (h : l.Tuned) (s : Stroke S) :
    Bill.Divisible (a.C.P I) := by
  rintro f ⟨e,k,m⟩ i j u ⟨hi,hj⟩ t pos
  obtain ⟨X,x⟩ := Stock.Sound.avail (W := rainbow p) t pos.le
  let Y := (rainbow p).on X
  have eq : len _ Y = t := ((rainbow p).len_wired Y).trans x
  have good := h.good (a.seat I) (le_max_left 0 k) e (fun v => (m v).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ((a.C.P I).mass_nonneg _)))
  let d := s.tandem U p.κ
  have z := h.projects (a.seat I) d
  refine ⟨(l.reels d) Y u,⟨fun _ lt => z.high _ (hi lt), z.low _ hj⟩,
    (z.mass Y u).trans ?_, (good.scale d Y u).trans ?_⟩ <;> rw [eq]

lemma rectangular (a : Fonts c) (h : l.Tuned) (s : Stroke S) (f) :
    (a.mate l s h f).Rectangular := by
  intro A B
  let d := s.tandem U p.κ
  have eq := (h.projects (a.seat I) d).charge A B.1
  rw [Price.sine_apply, Price.sine_apply]
  exact (congrArg (turnIm f) eq).trans (turnIm_ofReal_mul ..)

lemma pair (a : Fonts c) (h : l.Tuned) (s : Stroke S) (f) (tk : Turnkey p s) :
    (a.mate l s h f).duo.Pairable := by
  have claim : ∀ (e : Stock.Exterior (warehouse p)) t, e.pair = t → ∀ j,
      (Fock.reelDuo (len _) l.reels t (a.C.P I) j f).Pairable := by
    rintro e _ rfl j
    exact h.pair (a.seat I) e j f
  obtain ⟨e,r⟩ := tk
  exact claim e _ r (h.projects (a.seat I) _).toPreserves

lemma extends_fee {b : Binder H} (hb : b.Solvent) (hc : c.Clear)
    (h : l.Tuned) (a : Fonts c) (s : Stroke S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E →ₗ[ℝ] (r.o.D.Obj → ℝ)}
    (sound : Bill.Sound ((pin r.o a.N).slot.P I) v) :
    ∃ f, Copies c v f ∧ ∀ plain, Bill.Paid (b.cast a l s plain) v f := by
  obtain ⟨k,bd⟩ := sound.bound
  have orig : r.o.price (hue F I) = (pin r.o a.N).slot.P I := by
    rw [hue_safe (by simp)]
    rfl
  obtain ⟨q,ch,m,read⟩ := hb.recharge v (fun w => k * ‖w‖) sound.charge (by rw [orig]; exact bd)
  let f (i) : E →ₗ[ℝ] (c.C.Obj → ℝ) :=
    { toFun := fun w u => q w ((c.u i).ob u)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have copy : Copies c v f :=
    fun i w _ Y e => ((ch w).iso e).trans (read w Y)
  have disp := hc.pin (hue F I)
  refine ⟨f, copy, fun plain => ⟨sound, ?_, ⟨k,?_⟩, ?_, ?_⟩⟩
  · intro i w A B C e
    exact ch w (e.map (disp i).exact)
  · intro i w u
    have hh := m w ((c.u i).h.obj u)
    rw [(disp i).mass] at hh
    exact hh
  · intro i w u
    exact copy i w _ _ (H.glue i u)
  · exact fun i j w u => h.fresh (ch w) (m w) s.l j i u

theorem luminous [Recording.HasReadPerm.{0}]
    {b : Binder H} (hb : b.Embossed) (sol : b.Solvent)
    (hc : c.Clear) (h : l.Tuned) {a : Fonts c} (ha : a.Fonted) (s : Stroke S) :
    b.Luminous a l s := by
  refine ⟨hb, h, fun plain => ?_, fun lens plain => lighting (fun _ => hb.left _) lens,
    fun sound => extends_fee sol hc h a s sound, rectangular a h s,
    fun _ _ _ pos ch bd => h.good (a.seat I) pos ch bd, pair a h s,
    fun _ q => Arch.armed p q⟩
  refine ⟨fun _ _ => hb.left _, ?_, ha.fiber, h.tint (a.seat I) s.l, ha.coals,
    divide a h s, reflects sol.playback⟩
  intro i t ge
  have hh := hb.right (hue F t) i
  rw [hue_safe ge] at hh
  exact hh

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
