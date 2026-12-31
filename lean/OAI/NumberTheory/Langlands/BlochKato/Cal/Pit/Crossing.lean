module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Player

/-!
# Crossed emissions

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

section Belt

variable {d : Drum} {b a o : Bands d} (w : Belts b a)

abbrev Locator (o : Bands d) := ∀ k, Rayset d k → (o k).Cell

/-- A template can be quoted from a band. -/
def Quotes (o : Bands d) (c : Locator o) :=
  ∀ {A T} {x : Carton d A} {y : Carton d T} {v} {u},
    Sounds v x y o u → Coupon v w x y (fun k i => u k (c k i))

lemma Quotes.left : Quotes w b (fun k => (w k).l) := fun h => Coupon.left h

lemma Quotes.third {c : Locator o} {C}
    (z : ∀ᶠ k in home.f, (w k).Third (o k) (c k) C) :
    Quotes w o c :=
  fun h => Coupon.third z h

lemma ev_live (P : ∀ k, Rayset d k → Prop)
    (h : ∀ i, Active w i → ∀ᶠ k in home.f, P k (i k)) :
    ∀ᶠ k in home.f, ∀ j, (w k).Live j → P k j := by
  have : ∀ k, Nonempty (Rayset d k) := Studio.skies d
  refine ev_path _ fun j => ?_
  by_cases a : Active w j
  · exact (h j a).mono fun _ e _ => e
  · exact (Ultrafilter.eventually_not.mpr a).mono fun _ e l => (e l).elim

end Belt

variable {μ : Mission} {F : Floor μ} {I : Type} [Fintype I] {p m n : ℕ}
  {o : Bands F.drum}

abbrev BeamClip (F : Floor μ) (m n : ℕ) := ∀ k, Rayset F.drum k → Clip m n (Bar μ.D k)
abbrev Prefactor (F : Floor μ) := ∀ k, Rayset F.drum k → μ.D.R

section Columns

variable (r : Recipe F I 1 n) (w : Belts F.common o) (a b : Beat)

def Low (x : Prefactor F) :=
  ∀ i, Active w i → Small F.L (fun k => x k (i k))

def Cup (X : BeamClip F n 1) :=
  ∀ x, Low w x →
    Covers (cheap a.t) w (F.key.probe a.h) (r.player b) (F.key.probe b.h)
      (fun k i => beltIn (doubled μ.D k (x k i) • X k i))

variable {r w a b}
namespace Cup
variable {X Y : BeamClip F n 1}

lemma sum {J : Type} [Fintype J] {X : J → BeamClip F n 1}
    (h : ∀ j, Cup r w a b (X j)) :
    Cup r w a b (fun k i => ∑ j, X j k i) :=
  fun x d => (Covers.sum fun j => h j x d).congr
    (.of_forall fun _ _ _ => by beta_reduce; rw [Finset.smul_sum,map_sum])

lemma scale (h : Cup r w a b X) {y} (g : Low w y) :
    Cup r w a b (fun k i => doubled μ.D k (y k i) • X k i) :=
  fun x d => (h (fun k i => x k i * y k i) (fun i e => (d i e).mul (g i e))).congr
    (.of_forall fun _ _ _ => by beta_reduce; rw [map_mul,mul_smul])

lemma column (l : a.Step b) (j t) {c} (q : Quotes w (r.band j) c) :
    Cup r w a b (fun k i => r.column j t k (c k i)) := by
  intro x d
  have v : Coupon (cheap a.t) w (F.key.probe a.h) (F.key.probe b.h)
      (fun k i => micron μ.D k (μ.D.red k (x k i))) :=
    .localizes fun i e => F.send l (d i e)
  exact (Covers.chain v (q (r.receive b l.time j t))).congr
    (.of_forall fun _ _ _ => beltIn_micron ..)

lemma blank (l : a.Step b)
    (h : ∀ i, Active w i → Blank F.L 1 (fun k => X k (i k))) :
    Cup r w a b X := by
  have v (j : Sq n) : Cup r w a b (fun k _ => F.L.spur 1 j k) :=
    column l none (some j) (Quotes.left w)
  have s (j) : Low w (fun k i => F.L.part 1 (X k i j sole)) :=
    fun i e => (h i e j sole).part
  intro x d
  refine (sum (fun j => (v j).scale (s j)) x d).congr (ev_live w _ fun i e => ?_)
  exact (Blank.decompose (h i e)).mono fun _ u => by beta_reduce; rw [u]

lemma correct (l : a.Step b) (g : Cup r w a b Y)
    (h : ∀ i, Active w i → Blank F.L 1 (fun k => X k (i k) - Y k (i k))) :
    Cup r w a b X := by
  have c := blank (r := r) l (X := fun k i => X k i - Y k i) h
  intro x d
  exact ((c x d).add (g x d)).congr
    (.of_forall fun _ _ _ => by beta_reduce; rw [← map_add, ←smul_add, sub_add_cancel])

end Cup

private def commonBelt (s : Recipe F Empty 1 m) (w : Belts F.common o) :
    (i : Option Empty) → Belts (s.band i) o
| none => w

/-- Principal to principal on a hot band; need only pay for composite with primary.
Allows an additional scale multiplier. -/
lemma Recipe.cross_doubled (s : Recipe F Empty 1 m) (r : Recipe F I 1 n)
    (l : a.Step b) (hot : Hot a.t true o) (w : Belts F.common o)
    (hw : Bridges a.t w) {X : Staff F o n m} (g : Toned F o X)
    (h : Cup r w a b (fun k i =>
      X k ((w k).r i) * s.primary none k ((w k).l i)))
    {x} (hx : Small F.L x) :
    Sounds (cheap a.t) (s.player a) (r.player b) o
      (fun k c => play (doubled μ.D k (x k) • X k c)) := by
  have c (j) : Cup r w a b (fun k i =>
      X k ((w k).r i) * s.column none j k ((w k).l i)) := by
    cases j with
    | none => exact h
    | some t =>
      exact .blank l (fun i _ =>
        (Blank.spur t).left (g (fun k => (w k).r (i k))))
  refine (s.issue a).cross ((r.lease b).hear (late_strict l.time))
    ((F.key.lease b.h).care _ a.price.lease.2) hot
    (fun j => commonBelt s w j.1) ?_ ?_
  · rintro ⟨_|e,j⟩
    · exact hw
    · cases e
  · rintro ⟨_|e,j⟩ z hz; swap; · cases e
    refine (c j (fun k _ => z k * x k) (fun _ _ => (Small.wheel _ hz).mul hx)).congr
      (.of_forall fun k i _ => ?_)
    change _ = (play (doubled μ.D k (x k) • X k ((w k).r i))).comp
      (z k • beltIn (s.column none j k ((w k).l i)))
    beta_reduce
    rw [←map_nsmul, play_beltIn, Matrix.mul_smul,Matrix.smul_mul,
      map_mul,map_natCast,mul_smul,Nat.cast_smul_eq_nsmul]

lemma Recipe.cross (s : Recipe F Empty 1 m) (r : Recipe F I 1 n)
    (l : a.Step b) (hot : Hot a.t true o) (w : Belts F.common o)
    (hw : Bridges a.t w) {X : Staff F o n m} (g : Toned F o X)
    (h : Cup r w a b (fun k i =>
      X k ((w k).r i) * s.primary none k ((w k).l i))) :
    Sounds (cheap a.t) (s.player a) (r.player b) o (fun k c => play (X k c)) := by
  simpa only [map_one, one_smul] using s.cross_doubled r l hot w hw g h (.one F.L)

end Columns

namespace Echo

variable {w : Belts F.common o} (s : Echo F m) (r : Recipe F I 1 n)
    {a : Double} {b : Beat} (l : a.b.Step b)
include l

lemma local_coupon {X : BeamClip F n m}
    (h : ∀ i, Active w i → Blank F.L 1 (fun k => X k (i k))) {z} (hz : Wheel z) :
    Coupon (cheap a.t) w (s.driver a) (r.player b) (fun k i => play (z k • X k i)) :=
  .localizes fun i e =>
    (s.source.blank r l ((h i e).wheel_zero hz)).weaken (small_le a.before.le)

/-- Echo crossing by quoting driver coupons (against the primary). -/
lemma cross (hot : Hot a.t true o) (w : Belts F.common o) (hw : Bridges a.t w)
    {X : Staff F o n m} (g : Toned F o X)
    {Q : BeamClip F n m}
    (q : ∀ z, Wheel z → Coupon (cheap a.t) w (s.driver a) (r.player b)
      (fun k i => play (z k • Q k i)))
    (h : ∀ i, Active w i → Blank F.L 1 (fun k =>
      X k ((w k).r (i k)) * s.duo k ((w k).l (i k)) - Q k (i k))) :
    Sounds (cheap a.t) (s.player a) (r.player b) o (fun k c => play (X k c)) := by
  have recv := (r.lease b).hear (late_strict (a.before.trans l.time))
  refine (s.issue a).cross recv recv.care hot (fun _ => w) (fun _ => hw) fun j z hz => ?_
  let Y : Bool → BeamClip F n m :=
    fun c k i => X k ((w k).r i) * s.kit c k ((w k).l i)
  suffices Covers (cheap a.t) w (s.driver a) (r.player b) (r.player b)
      (fun k i => play (z k • Y j k i)) by
    refine this.congr (.of_forall fun k i _ => ?_)
    change play (z k • (_ * _)) = (play (X k ((w k).r i))).comp
      (z k • play (s.kit j k ((w k).l i)))
    rw [← map_nsmul,play_mul,Matrix.mul_smul]
  cases j
  · exact ((s.local_coupon r l (X := fun k i => Y false k i - Q k i) h hz).covers.add
      (q z hz).covers).congr (.of_forall fun _ _ _ => by
        rw [←map_add,←smul_add,sub_add_cancel])
  · exact (s.local_coupon r l (X := Y true) (fun i _ =>
      Blank.peg.left (g (fun k => (w k).r (i k)))) hz).covers

end Echo

section Rows

def Balanced (F : Floor μ) (X : Trail μ.D 1 1) :=
  ∃ x : ℕ → μ.D.R,
    Blank F.L 1 (fun k => X k - twin μ.D 1 k (x k))

lemma Balanced.blank {X} (h : Blank F.L 1 X) : Balanced F X :=
  ⟨fun _ => 0,by simpa only [twin,map_zero,crest,zero_smul,sub_zero]⟩

lemma Balanced.wheel {X} (h : Balanced F X) {z} (hz : Wheel z) :
    Balanced F (fun k => z k • X k) := by
  obtain ⟨x,h⟩ := h
  exact ⟨fun k => z k * x k, ((h.wheel_zero hz).congr (.of_forall fun k => by
    unfold twin crest
    rw [smul_sub,map_mul,map_natCast,mul_smul,Nat.cast_smul_eq_nsmul])
    (.of_forall fun _ => rfl))⟩

lemma Balanced.pay {X} (h : Balanced F X) {g t : Horn} (l : g.level < t.level) :
    Sings hush (F.key.probe g) (F.key.probe t)
      (fun k => micron μ.D k (balance (X k sole sole))) := by
  obtain ⟨x,h⟩ := h
  have a : Alias F.L 1 (fun k => doubled μ.D k (x k) - X k sole sole) (fun _ => 0) := by
    simpa only [Matrix.sub_apply, twin,crest_apply,↓reduceIte,neg_sub, Matrix.zero_apply, neg_zero]
      using (h sole sole).neg
  obtain ⟨z,k,t,e⟩ := a.balances
  exact (F.key.relay l (F.L.proper k.known) (Or.inr t)).congr
    (e.mono fun _ b => congrArg _ b.symm)

lemma Recipe.row (r : Recipe F I p m) (hp : 1 ≤ p) {a : Beat} {t : Horn}
    (l : a.h.level < t.level)
    (hot : Hot a.t true o) (w : ∀ j, Belts (r.band j) o) (hw : ∀ j, Bridges a.t (w j))
    {X : Staff F o 1 m} (g : Toned F o X)
    (h : ∀ j i, Active (w j) i → Balanced F (fun k =>
      X k ((w j k).r (i k)) * r.primary j k ((w j k).l (i k)))) :
    Sounds (cheap a.t) (r.player a) (F.key.probe t) o (fun k c => beltOut (X k c)) := by
  have v := (F.key.lease t).hear a.price.lease.2
  refine (r.issue a).cross v v.care hot (fun j => w j.1) (fun j => hw j.1) ?_
  rintro ⟨j,d⟩ z hz
  refine Coupon.covers (Coupon.localizes (fun i e => ?_))
  have b : Balanced F (fun k =>
      X k ((w j k).r (i k)) * r.column j d k ((w j k).l (i k))) := by
    cases d with
    | none => exact h j i e
    | some d => exact .blank (Tracks.weaken
        ((Blank.spur d).left (g (fun k => (w j k).r (i k)))) hp)
  refine (((b.wheel hz).pay l).weaken a.toMark.hush).congr (.of_forall fun k => ?_)
  change _ = (beltOut _).comp (z k • beltIn (r.column j d k _))
  rw [←map_nsmul,beltOut_in,Matrix.mul_smul]

end Rows

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
