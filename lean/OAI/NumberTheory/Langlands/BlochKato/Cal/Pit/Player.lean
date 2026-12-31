module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Alias

/-!
# Players

Principal players (a finite list of input bands, including always the
common one), made to a column recipe.

Second players driven by a principal player with no extra bands, using
duo scores.

Generic emissions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

/-- A price label. -/
structure Mark where
  t : ℝ
  price : Price t

abbrev Warm {d} (b : Bands d) := ∀ r : Mark, Hot r.t false b

structure Beat extends Mark where
  h : Horn

structure Beat.Step (a b : Beat) : Prop where
  time : a.t < b.t
  level : a.h.level < b.h.level
  rank : a.h.rank < b.h.rank

lemma Mark.hush (r : Mark) : Pit.hush ≤ cheap r.t := small_le r.price.le
lemma Mark.tiny (r : Mark) : cheap r.t ≤ Grant.tiny home :=
  small_le ((by norm_num : (0.39:ℝ) ≤ 0.401).trans r.price.1.le)

structure Floor (μ : Mission) where
  key : Keyboard μ
  L : Ledger μ.D
  common : Bands key.drum
  warm : Warm common
  cams : Campaigns

variable {μ : Mission}

abbrev Floor.drum (F : Floor μ) := F.key.drum

/-- Aperture field. -/
abbrev Staff (F : Floor μ) (b : Bands F.drum) (m n : ℕ) :=
  ∀ k, (b k).Cell → Clip m n (Bar μ.D k)

def Toned (F : Floor μ) (b : Bands F.drum) {m n} (f : Staff F b m n) :=
  ∀ j : ∀ k, (b k).Cell, Sound F.L (fun k => f k (j k))

abbrev extras (F : Floor μ) {I : Type} (b : I → Bands F.drum) : Option I → Bands F.drum
  | none => F.common
  | some i => b i

/-- A column recipe; pure kicks at depth p. -/
structure Recipe (F : Floor μ) (I : Type) (p n : ℕ) where
  extra : I → Bands F.drum
  warm (i) : Warm (extra i)
  primary (i) : Staff F (extras F extra i) n 1
  toned (i) : Toned F _ (primary i)

/-- Second recipe. -/
structure Echo (F : Floor μ) (n : ℕ) where
  source : Recipe F Empty 1 n
  duo : Staff F F.common n n
  toned : Toned F _ duo

structure Double extends Mark where
  b : Beat
  before : t < b.t

structure Double.Step (a b : Double) : Prop where
  time : a.t < b.t
  src : a.b.Step b.b

variable {F : Floor μ} {I : Type} {p m n : ℕ}

namespace Recipe
variable (r : Recipe F I p n)

abbrev band := extras F r.extra

def column (i) : Option (Sq n) → Staff F (r.band i) n 1
  | none => r.primary i
  | some j => fun k _ => F.L.spur p j k

def campaign : Campaign F.drum (mic μ.D) (pair μ.D n) (Option I × Option (Sq n)) where
  band j := r.band j.1
  kick j k c := beltIn (r.column j.1 j.2 k c)

lemma column_sound (i j) : Toned F _ (r.column i j) := by
  cases j with
  | none => exact r.toned i
  | some j => exact fun _ => Tracks.sound (Blank.spur j)

lemma hot (i) : Warm (r.band i) := by
  cases i
  · exact F.warm
  · exact r.warm _

variable [Fintype I] (a : Beat)

lemma plays : ∃ q, Issues a.t r.campaign (F.key.probe a.h) q :=
  F.cams.produce a.price r.campaign (fun _ => r.hot _ a.toMark)
    (F.key.lease a.h) a.price.lease.2 (F.key.center a.price n)

def player := (r.plays a).choose
lemma issue : Issues a.t r.campaign (F.key.probe a.h) (r.player a) := (r.plays a).choose_spec

lemma lease : Lease (late a.t) (r.player a) := (r.issue a).lease

lemma receive {t} (h : t < a.t) (i j) :
    Sounds (cheap t) (F.key.probe a.h) (r.player a) (r.band i)
      (fun k c => beltIn (r.column i j k c)) :=
  (r.issue a).receive h (i,j)

lemma emit {T} {y : Carton F.drum T} (hy : Hear (late a.t) y) {f : Lead (pair μ.D n) T}
    (h : ∀ i j m, Wheel m →
      Sounds (cheap a.t) (F.key.probe a.h) y (r.band i)
        (fun k c => (f k).comp (beltIn (m k • r.column i j k c)))) :
    Sings (cheap a.t) (r.player a) y f :=
  (r.issue a).emit hy fun j m hm =>
    (h j.1 j.2 m hm).congr (.of_forall fun _ _ _ => by rw [map_nsmul];rfl)

end Recipe

namespace Echo
variable (r : Echo F n)

def kit : Bool → Staff F F.common n n
  | false => r.duo
  | true => fun k _ => F.L.peg n k

lemma kit_sound (j) : Toned F _ (r.kit j) := by
  cases j
  · exact r.toned
  · exact fun _ => Tracks.sound Blank.peg

def campaign : Campaign F.drum (pair μ.D n) (pair μ.D n) Bool where
  band _ := F.common
  kick j k c := play (r.kit j k c)

variable (a : Double)
abbrev driver := r.source.player a.b

lemma plays : ∃ q, Issues a.t r.campaign (r.driver a) q :=
  F.cams.produce a.price r.campaign (fun _ => F.warm a.toMark)
    (r.source.lease _) (late_strict a.before) (F.key.center a.price n)

def player := (r.plays a).choose
lemma issue : Issues a.t r.campaign (r.driver a) (r.player a) := (r.plays a).choose_spec

lemma lease : Lease (late a.t) (r.player a) := (r.issue a).lease

lemma receive {t} (h : t < a.t) (j) :
    Sounds (cheap t) (r.driver a) (r.player a) F.common (fun k c => play (r.kit j k c)) :=
  (r.issue a).receive h j

lemma emit {T} {y : Carton F.drum T} (hy : Hear (late a.t) y) {f : Lead (pair μ.D n) T}
    (h : ∀ j m, Wheel m →
      Sounds (cheap a.t) (r.driver a) y F.common
        (fun k c => (f k).comp (play (m k • r.kit j k c)))) :
    Sings (cheap a.t) (r.player a) y f :=
  (r.issue a).emit hy fun j m hm =>
    (h j m hm).congr (.of_forall fun _ _ _ => by rw [map_nsmul];rfl)

end Echo

/-! ## Generic emissions -/

lemma Floor.send {a b : Beat} (l : a.Step b) {x} (h : Small F.L x) :
    Sings (cheap a.t) (F.key.probe a.h) (F.key.probe b.h)
      (fun k => micron μ.D k (μ.D.red k (x k))) :=
  (F.key.relay l.level (F.L.proper h.known) (Or.inl ⟨l.rank,h.room⟩)).weaken a.toMark.hush

abbrev Volume (F : Floor μ) (B : Bands F.drum) (a : Beat)
    (y : Carton F.drum (pair μ.D n)) (X : Staff F B n 1) :=
  Sounds (cheap a.t) (F.key.probe a.h) y B (fun k j => beltIn (X k j))

/-- Compose into a received column with a scale-varying amplitude. -/
lemma amplify {B : Bands F.drum} {a b : Beat} {y : Carton F.drum (pair μ.D n)}
    (l : a.Step b) {X : Staff F B n 1}
    (h : Sounds (cheap a.t) (F.key.probe b.h) y B (fun k j => beltIn (X k j)))
    (x : ∀ k, (B k).Cell → μ.D.R)
    (hx : ∀ j : ∀ k, (B k).Cell, Small F.L (fun k => x k (j k))) :
    Volume F B a y (fun k c => doubled μ.D k (x k c) • X k c) := by
  have m : Sounds (cheap a.t) (F.key.probe a.h) (F.key.probe b.h) B
      (fun k c => micron μ.D k (μ.D.red k (x k c))) :=
    .localizes fun j _ => F.send l (hx j)
  exact (m.chain h).congr (.of_forall fun _ _ _ => beltIn_micron ..)

lemma ev_path {J : ℕ → Type} [∀ k, Nonempty (J k)] (P : ∀ k, J k → Prop)
    (h : ∀ j : ∀ k, J k, ∀ᶠ k in home.f, P k (j k)) :
    ∀ᶠ k in home.f, ∀ j, P k j := by
  have e k : ∃ j, P k j → ∀ v, P k v := by
    by_cases h : ∀ v, P k v
    · exact ⟨Classical.ofNonempty, fun _ => h⟩
    · push Not at h
      exact ⟨h.choose,fun a => (h.choose_spec a).elim⟩
  choose j hj using e
  exact (h j).mono fun k => hj k

lemma amplify_blank {B : Bands F.drum} {a b : Beat} {y : Carton F.drum (pair μ.D n)}
    (l : a.Step b)
    (h : ∀ i, Sounds (cheap a.t) (F.key.probe b.h) y B (fun k _ => beltIn (F.L.spur p i k)))
    {X : Staff F B n 1} (g : ∀ j : ∀ k, (B k).Cell, Blank F.L p (fun k => X k (j k))) :
    Volume F B a y X := by
  have : ∀ k, Nonempty (B k).Cell := fun k => (B k).p.nonempty
  refine (Sounds.sum (fun i => amplify l (X := fun k _ => F.L.spur p i k)
    (h i) (fun k c => F.L.part p (X k c i sole)) (fun j => (g j i sole).part))).congr ?_
  apply ev_path
  intro j
  exact (Blank.decompose (g j)).mono fun _ e _ =>
    (map_sum ..).symm.trans (congrArg _ e)

abbrev twin (D : Hub) (n k) (x : D.R) := crest n (doubled D k x)

lemma twin_mul {D : Hub} {k} (x) (i : ℕ) (X : Clip n m (Bar D k)) :
    twin D n k x * (i • X) = doubled D k (i * x) • X := by
  rw [map_mul,map_natCast,mul_smul,Nat.cast_smul_eq_nsmul,twin,crest_mul,smul_comm]

namespace Recipe
variable [Fintype I]

lemma scalar (r : Recipe F I p n) {a b : Beat} (l : a.Step b) {x} (h : Small F.L x) :
    Sings (cheap a.t) (r.player a) (r.player b) (fun k => play (twin μ.D n k (x k))) := by
  refine r.emit a ((r.lease b).hear (late_strict l.time)) fun i j m w => ?_
  have v := amplify l (X := r.column i j)
    (r.receive b l.time i j) (fun k _ => m k * x k) (fun _ => (Small.wheel _ w).mul h)
  exact Sounds.congr v (.of_forall fun _ _ _ => by rw [play_beltIn,twin_mul])

lemma blank (r : Recipe F Empty 1 n) (s : Recipe F I 1 m) {a b : Beat}
    (l : a.Step b) {X : Trail μ.D m n} (h : Blank F.L 1 X) :
    Sings (cheap a.t) (r.player a) (s.player b) (fun k => play (X k)) := by
  refine r.emit a ((s.lease b).hear (late_strict l.time)) fun i j z w => ?_
  obtain _|e := i; swap; · cases e
  have v := amplify_blank (p := 1) (B := F.common) l (fun i => s.receive b l.time none (some i))
    (X := fun k c => X k * (z k • r.column none j k c))
    (fun c => h.right (((r.column_sound none j c).hit (p := 1)).wheel w).sound)
  exact Sounds.congr v (.of_forall fun _ _ _ => (play_beltIn ..).symm)

end Recipe

namespace Echo

lemma scalar (r : Echo F n) {a b : Double} (l : a.Step b) {x} (h : Small F.L x) :
    Sings (cheap a.t) (r.player a) (r.player b) (fun k => play (twin μ.D n k (x k))) := by
  refine r.emit a ((r.lease b).hear (late_strict l.time)) fun j m w => ?_
  have v := (((r.source.scalar l.src ((Small.wheel _ w).mul h)).weaken
    (small_le a.before.le)).sounds F.common).chain (r.receive b l.time j)
  exact v.congr (.of_forall fun _ _ _ => by rw [play_mul,play_mul,twin_mul,twin,mul_crest])

lemma blank [Fintype I] (r : Echo F n) (s : Recipe F I 1 m) {a : Double} {b : Beat}
    (l : a.b.Step b) {X : Trail μ.D m n} (h : Blank F.L 1 X) :
    Sings (cheap a.t) (r.player a) (s.player b) (fun k => play (X k)) := by
  refine r.emit a ((s.lease b).hear (late_strict (a.before.trans l.time))) fun j z w => ?_
  refine Sounds.localizes fun c _ => ?_
  have v := r.source.blank s l (h.right (((r.kit_sound j c).hit (p := 1)).wheel w).sound)
  exact (v.weaken (small_le a.before.le)).congr (.of_forall fun _ => (play_mul ..).symm)

lemma both (r : Echo F n) (b : Double) {t} (h : t < b.t) (j i) :
    Sounds (cheap t) (F.key.probe b.b.h) (r.player b) F.common
      (fun k c => beltIn (r.kit j k c * r.source.column none i k c)) :=
  ((r.source.receive b.b (h.trans b.before) none i).chain
    (r.receive b h j)).congr (.of_forall fun _ _ _ => play_beltIn ..)

lemma both_pure (r : Echo F n) (b : Double) {t} (h : t < b.t) (i) :
    Sounds (cheap t) (F.key.probe b.b.h) (r.player b) F.common
      (fun k _ => beltIn (F.L.spur 2 i k)) :=
  (r.both b h true (some i)).congr (.of_forall fun _ _ _ =>
    congrArg _ (F.L.peg_spur ..))

private lemma correct {r : Echo F n} {a : Beat} {b : Double}
    (l : a.Step b.b) (e : a.t < b.t)
    {X Y : Staff F F.common n 1} (v : Volume F F.common a (r.player b) Y)
    (g : ∀ j : ∀ k, (F.common k).Cell,
      Blank F.L 2 (fun k => X k (j k) - Y k (j k))) :
    Volume F F.common a (r.player b) X :=
  ((amplify_blank l (r.both_pure b e) (X := fun k c => X k c - Y k c) g).add v).congr
    (.of_forall fun _ _ _ => by rw [← map_add,sub_add_cancel])

/-- Send from a principal (H) into an echo (D). -/
lemma source_into (s : Recipe F Empty 2 m) (r : Echo F n) {a : Beat} {b : Double}
    (l : a.Step b.b) (e : a.t < b.t)
    {X : Trail μ.D n m} (h : Sound F.L X)
    (g : ∀ j : ∀ k, (F.common k).Cell, Blank F.L 2 (fun k =>
      X k * s.primary none k (j k) - r.duo k (j k) * r.source.primary none k (j k))) :
    Sings (cheap a.t) (s.player a) (r.player b) (fun k => play (X k)) := by
  refine s.emit a ((r.lease b).hear (late_strict e)) fun i j z w => ?_
  obtain _|e := i; swap; · cases e
  suffices Volume F F.common a (r.player b)
      (fun k c => z k • (X k * s.column none j k c)) from
    Sounds.congr this (.of_forall fun _ _ _ => by rw [play_beltIn,Matrix.mul_smul])
  cases j with
  | some t =>
    exact amplify_blank l (r.both_pure b e) (fun _ => ((Blank.spur t).left h).wheel_zero w)
  | none =>
    let Y := fun k c => r.duo k c * r.source.primary none k c
    refine correct l e (Y := fun k c => z k • Y k c) ?_ (fun j =>
      ((g j).wheel_zero w).congr (.of_forall fun _ => smul_sub ..) (.of_forall fun _ => rfl))
    have v := amplify l (X := Y) (r.both b e false none) (fun k _ => z k)
      (fun _ => Small.wheel _ w)
    exact Sounds.congr v (.of_forall fun _ _ _ => by
      beta_reduce; rw [map_natCast,Nat.cast_smul_eq_nsmul])

end Echo

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
