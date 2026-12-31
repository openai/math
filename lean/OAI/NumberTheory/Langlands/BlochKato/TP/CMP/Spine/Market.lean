module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Brokers

/-!
# Color price tags and Laurent bounds

The leaf-oriented fee is crucial. Even when the *dual*
height of an edge becomes large in long-lag applications,
the fee for splitting that edge's colors stays controlled by
its original height. Off the ramification and small primes
the fee is zero.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}
variable {A : Type}

/-- No price for these color splits at such v. -/
def Calm (χ : AbsGal ℚ → A) (B : ℝ) (v : VPlace) :=
  ∃ q : FinPlace ℚ, v = q.toPlace ∧ B ≤ Real.log (q.p.val : ℝ) ∧
    ∀ τ ∈ AbsGal.inertia q.Comp, ∀ g h, χ (g * q.loc.galMap τ * h) = χ (g*h)

structure Price (χ : AbsGal ℚ → A) (B : ℝ) (b : Holes) : Prop where
  nonneg : 0 ≤ b
  calm : ∀ v, Calm χ B v → b v = 0
  pay (M : Coef) (X : Test) : ∀ i ∈ X.leaves, (X.win i).Short B → ∀ H, (∀ t, X.win i t ≤ H) →
    J.Budget M χ X i (H • b)

def Market :=
  ∀ ⦃A : Type⦄ (χ : AbsGal ℚ → A), IsLocallyConstant χ → ∀ B : ℝ, 0 < B → ∃ b, J.Price χ B b

lemma bounded_win (w : Win) : ∃ H, ∀ t, w t ≤ H := by
  obtain ⟨_,p⟩ := (w.compact.isCompact_range w.smooth.continuous).bddAbove
  exact ⟨_,fun _ => p (Set.mem_range_self _)⟩

variable {J}

lemma Market.dapper (m : J.Market) : J.Dapper := by
  intro _ χ lc M X i hi
  let w := X.win i
  obtain ⟨a,h⟩ := w.compact.bddBelow
  obtain ⟨b,g⟩ := w.compact.bddAbove
  obtain ⟨H,bd⟩ := bounded_win w
  obtain ⟨_,p⟩ := m χ lc (max (b-a) 0 + 1) (by positivity)
  exact ⟨_, p.pay M X i hi ⟨a,b,(le_max_left ..).trans_lt (lt_add_one _), fun _ t =>
    ⟨h (subset_tsupport _ t.ne'),g (subset_tsupport _ t.ne')⟩⟩ H bd⟩

variable {B : ℝ} {b : Holes} {a : Dye M}

variable (J) in
structure Wind (a : Dye M) (B : ℝ) (b : Holes) : Prop where
  nonneg : 0 ≤ b
  calm : ∀ v, Calm (hand a) B v → b v = 0
  fare {X Y : Test} (l : X ≤ Y) : X.root ≠ Y.root → (X.win Y.root).Short B →
    ∀ H, (∀ t, X.win Y.root t ≤ H) →
      (J.port M Y).Fare (J.port M X) (J.shift a l) (drip K Y.root (H • b))

lemma Market.wind (m : J.Market) (ha : a.Action) (h : 0 < B) :
    ∃ b, J.Wind a B b := by
  obtain ⟨b,p⟩ := m _ (hand_lc ha) B h
  refine ⟨(Test.paintSet (hand_lc ha)).card • b, nsmul_nonneg p.nonneg _,
    fun v c => by simp [p.calm v c], ?_⟩
  intro X Y l ne s H bd
  rw [smul_comm]
  exact Dapper.fare m.dapper ha (J.spend_turn ha l ne (p.pay _ _ _ (turn_leaf l ne) s H bd))

lemma calm_hand {P : Finset VPlace} (c : Scene P B) (h : a.Good P) (v) (n : v ∉ P) :
    Calm (hand a) B v := by
  cases v with
  | infinite v => exact (n (c.arch v)).elim
  | finite q =>
    refine ⟨q,rfl,c.avoids q n,fun τ t g k => AddMonoidHom.ext (fun x => ?_)⟩
    rw [hand,hand,mul_inv_rev,mul_inv_rev,mul_inv_rev,h.mul,h.mul,←map_inv,
      h.unram q n _ ((AbsGal.inertia q.Comp).inv_mem t),h.mul]

/-- Single-place depth payment. Only charge the price once in leaf units. -/
lemma Wind.moves (w : J.Wind a B b) (l : X ≤ Y) (ne : X.root ≠ Y.root)
    (s : (X.win Y.root).Short B) {H} (bd : ∀ t, X.win Y.root t ≤ H) (v)
    {t u : ℝ}
    (g : (J.port M X).Gain
      (tack K Y.root (t • Pin.base v) - tack K X.root (u • Pin.base v))) :
    (J.port M Y).raft.Moves (J.port M X).raft (J.shift a l) v (t + H * b v) u := by
  simpa using (w.fare l ne s H bd).moves (J.root M X)
    (d:=Finsupp.single v t + H • b) (e:=Finsupp.single v u)
    (by rwa [map_add, add_sub_right_comm,add_sub_cancel_right,drip_single,drip_single]) v

lemma Wind.tail (w : J.Wind a B b) (dp : J.Dapper) (basic : J.album.Basic)
    (ha : a.Action) (l : X ≤ Y) (ne : X.root ≠ Y.root)
    (s : (X.win Y.root).Short B) {H} (bd : ∀ t, X.win Y.root t ≤ H) (v)
    {t u : ℝ}
    (g : (J.port M X).Gain
      (tack K Y.root (t • Pin.base v) - tack K X.root (u • Pin.base v))) :
    (J.fil M Y).tail v (t + H * b v) ≤
      ((J.fil M X).tail v u).comap ((J.album.switch a l).loc v) :=
  (dp.sync_shift basic ha l).tail (J.on ..) (J.on ..) (w.moves l ne s bd v g)

lemma Market.sw_disk (m : J.Market) (basic : J.album.Basic)
    {P : Finset VPlace} (c : Scene P B) (ha : a.Good P) {v} (n : v ∉ P)
    (s : X.Short B) (l : X ≤ Y) :
    (J.fil M Y).tail v 0 ≤ ((J.fil M X).tail v 0).comap ((J.album.switch a l).loc v) := by
  obtain ⟨b,w⟩ := m.wind ha.toAction c.pos
  by_cases e : X.root = Y.root
  · rw [basic.switch_same ha.toAction _ e]
    exact J.thin_tail M l v 0 (Or.inl e)
  obtain ⟨_,bd⟩ := bounded_win (X.win Y.root)
  simpa [w.calm v (calm_hand c ha v n)] using
    w.tail m.dapper basic ha.toAction l e (s _ (turn_leaf l e)) bd v
      (t:=0) (u:=0) (by simpa using (J.port M X).gain_zero)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
