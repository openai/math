module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Entry.Space
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Taps

/-!
# Producing voices from tap singing

A reduction of the slot-level winding certificate to tap-level conditions.
We will work at a sufficiently wide rectangular tap; we require a way to
take a top-low input and make a set of outputs for each array of live-tuple
labels. This is `SongAPI`: the outputs for each label must exist, be unique
modulo pin cuts, additive, scale-controlled, and when multiplying labels from
one tooth, satisfy the pinned matching condition.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Lens Envelope Fabric
open scoped ENNReal

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {J : Type} {R : Rates K} {c : Concert I K J}

namespace Writer

variable {R' : Type} [Ring R'] {F : Fabric R' (HD I K)}
variable (w : Writer F) {a : Dust F}

/-- Submodule of values supplied by voices. -/
def leads (R : Rates K) (c : Concert I K J) (g : a.Good c.pins) (d) :
    Submodule R' (F.slot c.pins d) where
  carrier := {x | ∃ σ, w.Voices R c g d σ ∧ σ 1 = x}
  zero_mem' := by
    refine ⟨0,⟨⟨fun _ _ => ?_,fun _ _ _ => zero_mem _⟩,?_⟩,rfl⟩
    · simp
    · intros; simp
  add_mem' := by
    rintro _ _ ⟨σ,f,rfl⟩ ⟨τ,h,rfl⟩
    refine ⟨σ+τ,⟨⟨fun _ _ => ?_,fun hs _ p => add_mem (f.skein.small hs p) (h.skein.small hs p)⟩,?_⟩,rfl⟩
    · simp [f.skein.uniform,h.skein.uniform]
    · intro k i _ u v z y; simp [f.act k i u v,h.act k i u v]
  smul_mem' := by
    rintro r _ ⟨σ,f,rfl⟩
    refine ⟨r • σ,⟨⟨fun _ _ => ?_,fun hs _ p => Submodule.smul_mem _ r (f.skein.small hs p)⟩,?_⟩,rfl⟩
    · simp [f.skein.uniform]
    · intro k i _ u v z y; simp [f.act k i u v]

end Writer

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T}
variable {a : Dust (U.F I)} {l : Line U I R}

local notation "bar₀" => P.hbar I b
local notation "sc₀" => hyperScore I K

/-- Tap opacity corresponding to a Dust. -/
structure Opacity (a : Dust (U.F I)) where
  low : HR → Submodule T.target.R (U.ambient I)
  warp_eq (r) : a.b r = warp (low r)
  hz : HZ → U.ambient I → U.ambient I
  tap_eq (z) {m} (j : Dot m) (x) :
    a.hz z (tap _ _ j x) = tap _ _ j (hz z x)

namespace Concert
variable (c)

def shade (U : Raw P b T) (t : HD I K) :=
  (P.hbar I b).sat U.w (t-mark c.x c.X) ⊔
  (P.hbar I b).sat U.w (t-mark c.y c.Y)

structure SongAPI (l : Line U I R) (o : Opacity a) (t : HD I K) (x : U.ambient I)
    (song : Zrows (c.cells R) → U.ambient I → Prop) : Prop where
  mem {z y} : song z y → y ∈ U.w t
  sings (z) : ∃ y, song z y
  one : song 1 x
  sub {z w y y'} : song z y → song w y' → song (z-w) (y-y')
  shade {y} : song 0 y → y ∈ c.shade U t
  hz (q : HZ) {z y} : song z y → song ((fun n _ => q.rep n)*z) (o.hz q y)
  small {s z} (hs : 1 ≤ s) (h : ∀ g : Selector (c.cells R), QP ((g.eval z).intReal * topCut/s)) :
    ∃ d, Den d ∧ ∃ y ∈ o.low (d.intReal * s), song ((fun n _ => d.rep n)*z) y
  pin (k) (z) {w y y'} :
    song w y → song (c.pull R k z * w) y' →
    (c.entry k).Pinned l c.X c.Y (t + (c.entry k).fee) z y y'

def Sings (l : Line U I R) (o : Opacity a) (t : HD I K) : Prop :=
  ∀ x ∈ U.w t, x ∈ o.low topCut → ∃ song, c.SongAPI l o t x song

variable (P b) in
structure Room (t : HD I K) : Prop where
  high : (P.hbar I b).High t
  ample (k) : (c.entry k).Ample P b (t + (c.entry k).fee)
  spacious (k) : (c.entry k).Spacious P b c.X c.Y (t + (c.entry k).fee)

-- Pins and bills.
structure Clear : Prop where
  X : 0 ≤ c.X
  Y : 0 ≤ c.Y
  bill (k) : (c.entry k).ClearBill c.X c.Y

variable {c} {o : Opacity a} {t d : HD I K} {w : Writer (U.F I)}

theorem Sings.lead (sings : c.Sings l o t) (v : c.Valid R)
    (cb : c.Clear) (r : c.Room P b t) (recpt : w.Receipts l)
    {m} {j : Dot m} (e : d + (sc₀).bill j = t)
    (g : a.Good c.pins) {x} (hx : x ∈ U.w t) (low : x ∈ o.low topCut) :
    ((U.F I).rf c.pins d).f ⟨_,U.tap_mem l.seed e r.high hx⟩ ∈ w.leads R c g d := by
  obtain ⟨song,k⟩ := sings x hx low
  choose y h using k.sings
  let lift {z y} (f : song z y) : ((U.F I).w d).space :=
    ⟨_,U.tap_mem l.seed e r.high (k.mem f)⟩
  let σ z := ((U.F I).rf c.pins d).f (lift (h z))
  have cert {z y'} (f : song z y') :
      σ z = ((U.F I).rf c.pins d).f (lift f) := by
    have t' : c.shade U t ≤ ((U.F I).den c.pins d).space.comap (tap _ _ j) :=
      sup_le
        (U.tap_den e (Set.mem_insert _ _) (mark_nonneg.mpr cb.X))
        (U.tap_den e (Set.mem_insert_of_mem _ rfl) (mark_nonneg.mpr cb.Y))
    unfold σ
    rw [← sub_eq_zero, ← map_sub, rf_zero]
    change tap _ _ _ _ - tap _ _ _ _ ∈ _
    rw [← map_sub]
    exact t' (k.shade (sub_self z ▸ k.sub (h z) f))
  have add (z w) : σ (z-w) = σ z - σ w := by
    rw [cert (k.sub (h z) (h w))]
    unfold σ
    rw [← map_sub]
    exact congrArg _ (Subtype.ext (map_sub (tap _ _ j) _ _))

  have uniform (q : HZ) (z) :
      σ ((fun n _ => q.rep n)*z) = (g.toOK.ball _ _).hz q (σ z) := by
    refine (cert (k.hz q (h z))).trans ?_
    change _ = (g.toOK.ball _ _).hz q (((U.F I).rf c.pins d).f _)
    rw [g.toOK.ball_hz_rf]
    exact congrArg _ (Subtype.ext (o.tap_eq _ _ _).symm)
  refine ⟨AddMonoidHom.ofMapSub σ add,⟨⟨uniform,?_⟩,?_⟩,cert k.one⟩
  · intro s hs z hz
    obtain ⟨_,den,_,small,f⟩ := k.small hs hz
    change σ z ∈ _
    apply (g.toOK.ball _ _).reflect den hs
    rw [← uniform,cert f]
    apply g.toOK.rf_mem_ball
    change tap _ _ _ _ ∈ (a.b _).space
    rwa [o.warp_eq,tap_warp]
  · intro j' i d' u u' z q
    have p := k.pin j' z (h q) (h _)
    have m := l.mono r.high (r.spacious j').high
      (le_add_of_nonneg_right (v.entry j').fee_nonneg)
    have ww := (p.writes (v.entry j') recpt i cb.X cb.Y (cb.bill j') r.high
      (r.ample j') (r.spacious j') (k.mem (h _)) (m (k.mem (h _))) e).post u
    exact ww.eqn

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

open Light

theorem coin_pos {v : Place ℚ} {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ coin K v s :=
  (Pole.pin_nonneg _).mpr fun _ => mul_nonneg hs (Pin.base_nonneg _ _)

theorem coin_off {v : Place ℚ} {s : ℝ} (hs : 0 ≤ s) {b}
    (h : Pole.pin K (Pin.base v) ⊓ b = 0) :
    coin K v s ⊓ b = 0 := by
  refine le_antisymm ?_ (le_inf (coin_pos hs) (h.ge.trans inf_le_right))
  refine ⟨fun z => ?_,h.le.2⟩
  rcases min_le_iff.mp (h.le.1 z) with p|p
  · exact min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos hs p)
  exact min_le_of_right_le p

open scoped Studio.Slices in
theorem ringsCoin_nn {q : Bells I} {s} {x : HP I K} (hs : 0 ≤ s)
    (h : RingsCoin q s x) : 0 ≤ x := by
  ultra [hs,Draw.eventually h] with n hs e i
  rw [e i]
  exact coin_pos (hs i)

end

open scoped Studio.Slices in
theorem Valid.clear (h : c.Valid R) : c.Clear := by
  refine ⟨ringsCoin_nn h.ha h.coinX,ringsCoin_nn h.hb h.coinY,fun k => ?_⟩
  unfold Entry.ClearBill
  ultra [h.ha,h.hb,Draw.eventually h.coinX,Draw.eventually h.coinY,h.away] with n a b x y p i
  rw [x i,y i]
  exact ⟨coin_off (a i) (p i k false),coin_off (b i) (p i k true)⟩

variable [Finite J]

variable (P b) in
theorem Valid.room (h : c.Valid R) (ok : (P.hbar I b).OK) (d) :
    ∀ᶠ u in (sc₀).late, (P.hbar I b).High (d+u) → c.Room P b (d+u) := by
  have t (k) : ∀ᶠ u in (sc₀).late,
      (c.entry k).Ample P b (d+u+(c.entry k).fee) ∧
      ((P.hbar I b).High (d+u) →
        (c.entry k).Spacious P b c.X c.Y (d+u+(c.entry k).fee)) := by
    obtain ⟨M,t⟩ := (h.entry k).threshold_spacious P b c.X c.Y
    filter_upwards [(h.entry k).late_ample P b ok (d+_),
      Entry.late_w P b ok (d+(c.entry k).fee) c.x M,
      Entry.late_w P b ok (d+(c.entry k).fee) c.y M]
      with u a x y
    rw [add_right_comm] at a x y
    exact ⟨a,fun hi => t _ ((h.entry k).high_add ok hi) x y⟩
  filter_upwards [eventually_all.mpr t] with _ h ht
  exact ⟨ht,fun k => (h k).1,fun k => (h k).2 ht⟩

end Concert

def Rehearsed (l : Line U I R) (o : Opacity a) : Prop :=
  ∀ {J : Type} [Finite J] [Nonempty J] (c : Concert I K J), c.Valid R →
    ∀ d, ∀ᶠ u in (hyperScore I K).late, (d+u).2 = 0 → (P.hbar I b).High (d+u) →
      c.Sings l o (d+u)

theorem Writer.Receipts.resonates {w : Writer (U.F I)} (h : w.Receipts l)
    {o : Opacity a} (r : Rehearsed l o) :
    w.Resonates R a := by
  intro J _ _ c v g d rd _ hs
  obtain ⟨x,sm,rfl⟩ := g.toOK.mem_ball.mp hs
  have null : (bar₀).Null d := by intro i; rw [rd]; exact zero_mem _
  let M := (w.leads R c g d).comap ((U.F I).rf c.pins d).f
  have k : x.val ∈ M.map ((U.F I).w d).space.subtype := by
    refine U.generate_taps_warp l.seed null (o.low topCut) ?_ ⟨x.property,?_⟩
    · filter_upwards [v.room P b l.seed.ok d,r c v d,(sc₀).late_can]
        with u t s can m j hj hi x hx low
      have sing := s (by simp [rd, ((P.hyperScore_loud I b).cost can).2]) hi
      exact ⟨_,sing.lead v v.clear (t hi) h (congrArg (d+·) hj) g hx low,rfl⟩
    rw [← o.warp_eq]
    exact sm
  obtain ⟨y,hy,e⟩ := k
  rw [← show y = x from Subtype.ext e]
  exact hy

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
